module

public import Wowii.Encode
public meta import Wowii.Encode
public meta import Lean.Elab.Command

/-!
Loads the certificates from `certs/` and lets the **kernel** check each of them.
No `native_decide`: every check is `Eq.refl true`, verified by kernel reduction.

The meta code below is untrusted: it only builds literal data and states the facts to check.
-/

@[expose] public section

open Lean Elab Command Meta

namespace Wowii402

/-- The statement proved for every parameter tuple. -/
def Unsat (p : Nat × Nat × Nat × Nat) : Prop :=
  ∀ τ : Nat → Bool, ¬ ∀ c ∈ encode p.1 p.2.1 p.2.2.1 p.2.2.2, Rup.Sat τ c

def AllUnsat (l : List (Nat × Nat × Nat × Nat)) : Prop := ∀ p ∈ l, Unsat p

theorem forall_mem_cons_of {α} {P : α → Prop} {a : α} {l : List α} (h : P a)
    (t : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x :=
  List.forall_mem_cons.mpr ⟨h, t⟩

end Wowii402

end

meta section

open Lean Elab Command Meta

namespace Wowii402

private structure Row where
  key : Nat
  cls : List Nat
  hints : List Nat
  deriving Inhabited

/-- Largest number of database nodes checked by a single theorem. -/
private def chunk : Nat := 600

private def natList (l : List Nat) : Expr := toExpr l

private def define (name : Name) (type value : Expr) : TermElabM Unit :=
  addDecl <| .defnDecl
    { name, levelParams := [], type, value, hints := .regular 1, safety := .safe }

/-- Adds `name : lhs = rhs`, proved by `rfl` and checked by the kernel. -/
private def kernelRefl (name : Name) (lhs rhs : Expr) : TermElabM Unit := do
  addDecl <| .thmDecl
    { name, levelParams := [], type := ← mkEq lhs rhs, value := ← mkEqRefl rhs }

/-- A balanced literal tree over `rows[lo, hi)`. -/
private partial def dbExpr (rows : Array Row) (lo hi : Nat) : Expr :=
  if lo ≥ hi then mkConst ``Rup.Db.nil else
    let m := (lo + hi) / 2
    let r := rows[m]!
    mkApp5 (mkConst ``Rup.Db.node) (mkNatLit r.key) (natList r.cls) (natList r.hints)
      (dbExpr rows lo m) (dbExpr rows (m + 1) hi)

private partial def tabExpr (rows : Array (Nat × Nat)) (lo hi : Nat) : Expr :=
  if lo ≥ hi then mkConst ``Rup.Tab.nil else
    let m := (lo + hi) / 2
    mkApp4 (mkConst ``Rup.Tab.node) (mkNatLit rows[m]!.1) (mkNatLit rows[m]!.2)
      (tabExpr rows lo m) (tabExpr rows (m + 1) hi)

/-- Defines the tree over `rows[lo, hi)`, split into small constants, and proves
`checkTree db subtree = true` for each piece. Returns the constant and the proof. The full
database is not yet known while the pieces are built, so this is done in two passes. -/
private partial def pieces (pre : Name) (rows : Array Row) (lo hi : Nat) :
    StateT (Array Name) TermElabM Expr := do
  if hi - lo ≤ chunk then
    let name := pre.str s!"piece_{lo}"
    define name (mkConst ``Rup.Db) (dbExpr rows lo hi)
    modify (·.push name)
    return mkConst name
  let m := (lo + hi) / 2
  let r := rows[m]!
  let left ← pieces pre rows lo m
  let right ← pieces pre rows (m + 1) hi
  return mkApp5 (mkConst ``Rup.Db.node) (mkNatLit r.key) (natList r.cls) (natList r.hints)
    left right

/-- Proof of `checkTree db t = true`, following the shape of `t`. -/
private partial def glue (pre : Name) (db : Expr) (rows : Array Row) (lo hi : Nat) :
    TermElabM Expr := do
  let tru := mkConst ``Bool.true
  if hi - lo ≤ chunk then
    let t := mkConst (pre.str s!"piece_{lo}")
    let thm := pre.str s!"checked_{lo}"
    kernelRefl thm (mkApp2 (mkConst ``Rup.checkTree) db t) tru
    return mkConst thm
  let m := (lo + hi) / 2
  let r := rows[m]!
  let hl ← glue pre db rows lo m
  let hr ← glue pre db rows (m + 1) hi
  let thm := pre.str s!"node_{m}"
  let nodeCheck := mkApp4 (mkConst ``Rup.checkNode) db (mkNatLit r.key) (natList r.cls)
    (natList r.hints)
  kernelRefl thm nodeCheck tru
  mkAppM ``Rup.checkTree_node #[mkConst thm, hl, hr]

private def load (path : System.FilePath) : IO (Array Row × Array (Nat × Nat)) := do
  let mut rows := #[]
  let mut tab := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let nums (s : String) := (s.splitOn " ").filterMap String.toNat?
    match line.splitOn ";" with
    | [k, c, h] => rows := rows.push ⟨(nums k)[0]!, nums c, nums h⟩
    | _ =>
      match line.splitOn " " with
      | ["v", a, b] => tab := tab.push (a.toNat!, b.toNat!)
      | _ => pure ()
  return (rows, tab)

/-- `load_certificates` declares `c{n}_{t}_{a}_{b}.unsat` for every tuple in `cases`,
and `unsat_all : ∀ p ∈ cases, Unsat p`. -/
elab "load_certificates" : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "." / ".." / "certs"
  let mut facts : Array (Expr × Expr) := #[]
  for (n, t, a, b) in cases do
    let (rows, tab) ← load (dir / s!"{n}_{t}_{a}_{b}.txt")
    let some empty := rows.find? (·.cls.isEmpty) | throwError "no empty clause"
    liftTermElabM do
      let pre := `Wowii402 ++ Name.mkSimple s!"c{n}_{t}_{a}_{b}"
      let (body, _) ← (pieces pre rows 0 rows.size).run #[]
      define (pre.str "db") (mkConst ``Rup.Db) body
      define (pre.str "tab") (mkConst ``Rup.Tab) (tabExpr tab 0 tab.size)
      let db := mkConst (pre.str "db")
      let tb := mkConst (pre.str "tab")
      let tru := mkConst ``Bool.true
      let hcheck ← glue pre db rows 0 rows.size
      let cnf := mkApp4 (mkConst ``encode) (mkNatLit n) (mkNatLit t) (mkNatLit a) (mkNatLit b)
      let origs := mkApp2 (mkConst ``Rup.Db.origs) db (← mkListLit (mkConst ``Rup.Clause) [])
      kernelRefl (pre.str "orig") (mkApp3 (mkConst ``Rup.subseq) tb origs cnf) tru
      let get := mkApp2 (mkConst ``Rup.Db.get) db (mkNatLit empty.key)
      kernelRefl (pre.str "empty") get
        (← mkAppM ``Option.some #[← mkListLit (mkConst ``Nat) []])
      let pf ← mkAppM ``Rup.unsat
        #[hcheck, mkConst (pre.str "orig"), mkConst (pre.str "empty")]
      let p := toExpr (n, t, a, b)
      addDecl <| .thmDecl
        { name := pre.str "unsat", levelParams := [], type := mkApp (mkConst ``Unsat) p,
          value := pf }
    facts := facts.push (toExpr (n, t, a, b), mkConst (`Wowii402 ++ Name.mkSimple s!"c{n}_{t}_{a}_{b}" ++ `unsat))
  liftTermElabM do
    let ty := toTypeExpr (Nat × Nat × Nat × Nat)
    let motive := mkConst ``Unsat
    let mut list ← mkListLit ty []
    let mut pf ← mkAppM ``List.forall_mem_nil #[motive]
    for (p, h) in facts.reverse do
      pf ← mkAppM ``forall_mem_cons_of #[h, pf]
      list ← mkAppM ``List.cons #[p, list]
    -- the kernel also checks that the explicit list is `cases`
    let type ← mkAppM ``AllUnsat #[mkConst ``cases]
    addDecl <| .thmDecl { name := `Wowii402.unsat_all, levelParams := [], type, value := pf }

end Wowii402

end

@[expose] public section

namespace Wowii402

set_option maxRecDepth 100000 in
load_certificates

end Wowii402
