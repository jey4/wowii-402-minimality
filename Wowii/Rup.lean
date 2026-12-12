module

/-!
A tiny reverse-unit-propagation (RUP / LRAT without RAT steps) checker, meant to be run by the
kernel, together with its soundness proof. Nothing here depends on graphs or on Mathlib tactics
at run time: only `Nat` bit operations (GMP-accelerated in the kernel), lists and a binary search tree.

A literal is `2 * var + sign`; `sign = 0` is positive.
-/

@[expose] public section

namespace Rup

abbrev Clause := List Nat

/-- One added clause: its identifier, its literals and the identifiers that justify it. -/
structure Step where
  id : Nat
  cls : Clause
  hints : List Nat

def neg (l : Nat) : Nat := l ^^^ 1

def litTrue (τ : Nat → Bool) (l : Nat) : Bool := τ (l / 2) == (l % 2 == 0)

def Sat (τ : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, litTrue τ l = true

/-! ### Clause database

The whole database (original and derived clauses) is a literal search tree, so the kernel never
has to build it. A node with `hints = []` is an original clause. A node with hints is derived and
must follow by unit propagation from nodes with strictly smaller keys. -/

inductive Db where
  | nil : Db
  | node (key : Nat) (cls : Clause) (hints : List Nat) (left right : Db) : Db

namespace Db

/-- Nothing about the ordering of the tree is trusted: `get` can only return a stored clause
with the requested key. -/
def get : Db → Nat → Option Clause
  | nil, _ => none
  | node k c _ l r, q =>
    bif Nat.beq q k then some c else bif Nat.blt q k then l.get q else r.get q

def Mem (k : Nat) (c : Clause) (h : List Nat) : Db → Prop
  | nil => False
  | node k' c' h' l r => (k = k' ∧ c = c' ∧ h = h') ∨ Mem k c h l ∨ Mem k c h r

theorem mem_of_get {q c} : ∀ db : Db, db.get q = some c → ∃ h, Mem q c h db := by
  intro db
  induction db with
  | nil => intro h; simp [get] at h
  | node k c' h' l r ihl ihr =>
    intro hg
    simp only [get] at hg
    cases hb : Nat.beq q k with
    | true =>
      rw [hb] at hg
      simp only [Bool.cond_true, Option.some.injEq] at hg
      exact ⟨h', Or.inl ⟨Nat.eq_of_beq_eq_true hb, hg.symm, rfl⟩⟩
    | false =>
      rw [hb, Bool.cond_false] at hg
      cases hlt : Nat.blt q k with
      | true =>
        rw [hlt, Bool.cond_true] at hg
        obtain ⟨h, hm⟩ := ihl hg
        exact ⟨h, Or.inr (Or.inl hm)⟩
      | false =>
        rw [hlt, Bool.cond_false] at hg
        obtain ⟨h, hm⟩ := ihr hg
        exact ⟨h, Or.inr (Or.inr hm)⟩

/-- Original clauses, in key order. -/
def origs : Db → List Clause → List Clause
  | nil, acc => acc
  | node _ c h l r, acc =>
    l.origs (match h with | [] => c :: r.origs acc | _ :: _ => r.origs acc)

theorem subset_origs : ∀ (db : Db) acc, acc ⊆ db.origs acc := by
  intro db
  induction db with
  | nil => intro acc; simp [origs]
  | node k c h l r ihl ihr =>
    intro acc x hx
    simp only [origs]
    apply ihl
    cases h with
    | nil => exact List.mem_cons_of_mem _ (ihr _ hx)
    | cons _ _ => exact ihr _ hx

theorem mem_origs {k c} : ∀ (db : Db) acc, Mem k c [] db → c ∈ db.origs acc := by
  intro db
  induction db with
  | nil => intro _ h; exact h.elim
  | node k' c' h' l r ihl ihr =>
    intro acc hm
    simp only [origs]
    rcases hm with ⟨_, rfl, rfl⟩ | hm | hm
    · exact subset_origs _ _ (by simp)
    · exact ihl _ hm
    · apply subset_origs
      cases h' with
      | nil => exact List.mem_cons_of_mem _ (ihr _ hm)
      | cons _ _ => exact ihr _ hm

end Db

/-! ### Unit propagation along the hints

`a` is a bit mask: bit `l` is set when literal `l` is currently assumed true. -/

def assumed (a l : Nat) : Bool := Nat.beq ((a >>> l) &&& 1) 1

/-- The literals of `c` that are not yet false. -/
def open_ (a : Nat) (c : Clause) : Clause := c.filter fun l => !assumed a (neg l)

def propagate (db : Db) : Nat → List Nat → Bool
  | _, [] => false
  | a, h :: hs =>
    match db.get h with
    | none => false
    | some c =>
      match open_ a c with
      | [] => true
      | u :: rest =>
        bif rest.all (Nat.beq · u) then propagate db (a ||| (1 <<< u)) hs else false

def assumeNeg (c : Clause) : Nat := c.foldr (fun l a => a ||| (1 <<< neg l)) 0

def checkNode (db : Db) (k : Nat) (c : Clause) : List Nat → Bool
  | [] => true
  | h :: hs => (h :: hs).all (Nat.blt · k) && propagate db (assumeNeg c) (h :: hs)

/-- Check every node of the subtree `t` against the database `db`. -/
def checkTree (db : Db) : Db → Bool
  | .nil => true
  | .node k c h l r => checkNode db k c h && checkTree db l && checkTree db r

theorem checkTree_node {db k c h l r} (hn : checkNode db k c h = true)
    (hl : checkTree db l = true) (hr : checkTree db r = true) :
    checkTree db (.node k c h l r) = true := by
  simp [checkTree, hn, hl, hr]

/-! ### Renaming variables -/

/-- Variable renaming as a literal search tree. -/
inductive Tab where
  | nil : Tab
  | node (key value : Nat) (left right : Tab) : Tab

def Tab.get : Tab → Nat → Nat
  | .nil, _ => 0
  | .node k v l r, q => bif Nat.beq q k then v else bif Nat.blt q k then l.get q else r.get q

def back (tab : Tab) (l : Nat) : Nat := 2 * tab.get (l / 2) + l % 2

def sameClause : Clause → Clause → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && sameClause xs ys
  | _, _ => false

/-- Is the first list, renamed, a subsequence of the second? -/
def subseq (tab : Tab) : List Clause → List Clause → Bool
  | _, [] => false
  | [], _ :: _ => true
  | c :: cs, d :: ds =>
    bif sameClause (c.map (back tab)) d then
      (match cs with | [] => true | _ :: _ => subseq tab cs ds)
    else subseq tab (c :: cs) ds

/-! ### Soundness -/

theorem litTrue_neg (τ : Nat → Bool) (l : Nat) : litTrue τ (neg l) = !litTrue τ l := by
  have h1 : (l ^^^ 1) / 2 = l / 2 := by
    rw [Nat.xor_div_two]; simp
  have h2 : (l ^^^ 1) % 2 = 1 - l % 2 := by
    have h3 := Nat.xor_mod_two_eq_one (a := l) (b := 1)
    have h4 := Nat.mod_two_eq_zero_or_one (l ^^^ 1)
    omega
  unfold litTrue neg
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> rw [h] <;> cases τ (l / 2) <;> rfl

theorem assumed_eq (a l : Nat) : assumed a l = a.testBit l := by
  rw [Bool.eq_iff_iff]
  simp [assumed, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]

def Holds (τ : Nat → Bool) (a : Nat) : Prop := ∀ l, a.testBit l = true → litTrue τ l = true

theorem holds_set {τ a u} (h : Holds τ a) (hu : litTrue τ u = true) :
    Holds τ (a ||| (1 <<< u)) := by
  intro l hl
  rw [Nat.testBit_or, Bool.or_eq_true] at hl
  rcases hl with hl | hl
  · exact h l hl
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hl
    simp only [decide_eq_true_eq] at hl
    subst hl; exact hu

theorem propagate_sound {τ db} :
    ∀ hs a, Holds τ a → (∀ h ∈ hs, ∀ c, db.get h = some c → Sat τ c) →
      propagate db a hs = true → False := by
  intro hs
  induction hs with
  | nil => intro a _ _ h; simp [propagate] at h
  | cons h hs ih =>
    intro a ha hdb hp
    simp only [propagate] at hp
    split at hp
    · contradiction
    · rename_i c hc
      obtain ⟨l, hl, hlt⟩ := hdb h (by simp) c hc
      have hopen : l ∈ open_ a c := by
        refine List.mem_filter.mpr ⟨hl, ?_⟩
        rw [assumed_eq]
        cases hb : a.testBit (neg l) with
        | false => rfl
        | true =>
          have := ha _ hb
          rw [litTrue_neg, hlt] at this
          contradiction
      split at hp
      · rename_i he; rw [he] at hopen; simp at hopen
      · rename_i u rest he
        cases hall : rest.all (Nat.beq · u) with
        | false => rw [hall] at hp; simp at hp
        | true =>
          rw [hall, Bool.cond_true] at hp
          have hlu : l = u := by
            rw [he] at hopen
            rcases List.mem_cons.mp hopen with h' | h'
            · exact h'
            · exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp hall _ h')
          exact ih _ (holds_set ha (hlu ▸ hlt))
            (fun h' hh' => hdb h' (List.mem_cons_of_mem _ hh')) hp

theorem holds_assumeNeg {τ} :
    ∀ c : Clause, ¬ Sat τ c → Holds τ (assumeNeg c) := by
  intro c
  induction c with
  | nil => intro _ l hl; simp [assumeNeg] at hl
  | cons x xs ih =>
    intro hn
    have hx : litTrue τ x = false := by
      cases h : litTrue τ x with
      | false => rfl
      | true => exact absurd ⟨x, by simp, h⟩ hn
    have hxs : ¬ Sat τ xs := fun ⟨l, hl, h⟩ => hn ⟨l, List.mem_cons_of_mem _ hl, h⟩
    exact holds_set (ih hxs) (by rw [litTrue_neg, hx]; rfl)

theorem checkNode_of_mem {db k c h} :
    ∀ t : Db, checkTree db t = true → Db.Mem k c h t → checkNode db k c h = true := by
  intro t
  induction t with
  | nil => intro _ h; exact h.elim
  | node k' c' h' l r ihl ihr =>
    intro hc hm
    simp only [checkTree, Bool.and_eq_true] at hc
    rcases hm with ⟨rfl, rfl, rfl⟩ | hm | hm
    · exact hc.1.1
    · exact ihl hc.1.2 hm
    · exact ihr hc.2 hm

/-- If every node checks out and the original clauses hold, every stored clause holds. -/
theorem all_sat {τ db} (hcheck : checkTree db db = true)
    (horig : ∀ k c, Db.Mem k c [] db → Sat τ c) :
    ∀ k c h, Db.Mem k c h db → Sat τ c := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c h hm
    cases h with
    | nil => exact horig k c hm
    | cons x xs =>
      have hn := checkNode_of_mem db hcheck hm
      simp only [checkNode, Bool.and_eq_true] at hn
      obtain ⟨hlt, hp⟩ := hn
      apply Classical.byContradiction
      intro hns
      refine propagate_sound _ _ (holds_assumeNeg _ hns) (fun q hq c' hc' => ?_) hp
      obtain ⟨h', hm'⟩ := Db.mem_of_get db hc'
      exact ih q (by simpa using List.all_eq_true.mp hlt q hq) c' h' hm'

theorem sameClause_eq : ∀ a b : Clause, sameClause a b = true → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [sameClause]
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp [sameClause] at h
    | cons y ys =>
      simp only [sameClause, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih _ h.2]

theorem subseq_mem {tab} : ∀ (ds cs : List Clause), subseq tab cs ds = true →
    ∀ c ∈ cs, c.map (back tab) ∈ ds := by
  intro ds
  induction ds with
  | nil => intro cs h; simp [subseq] at h
  | cons d ds ih =>
    intro cs h c hc
    cases cs with
    | nil => simp at hc
    | cons c₀ cs =>
      simp only [subseq] at h
      cases hs : sameClause (c₀.map (back tab)) d with
      | true =>
        rw [hs, Bool.cond_true] at h
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [sameClause_eq _ _ hs]; simp
        · cases cs with
          | nil => simp at hc
          | cons c₁ cs => exact List.mem_cons_of_mem _ (ih _ h c hc)
      | false =>
        rw [hs, Bool.cond_false] at h
        exact List.mem_cons_of_mem _ (ih _ h c hc)

theorem sat_back {τ : Nat → Bool} {tab c} (h : Sat τ (c.map (back tab))) :
    Sat (fun v => τ (tab.get v)) c := by
  obtain ⟨l, hl, ht⟩ := h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  refine ⟨x, hx, ?_⟩
  have h1 : back tab x / 2 = tab.get (x / 2) := by unfold back; omega
  have h2 : back tab x % 2 = x % 2 := by unfold back; omega
  unfold litTrue at ht ⊢
  rwa [h1, h2] at ht

/-- The certificate theorem: a fully checked database that contains the empty clause and whose
original clauses all come from `cnf` shows that `cnf` is unsatisfiable. -/
theorem unsat {cnf : List Clause} {db : Db} {tab : Tab} {k : Nat}
    (hcheck : checkTree db db = true) (horig : subseq tab (db.origs []) cnf = true)
    (hempty : db.get k = some []) (τ : Nat → Bool) (hsat : ∀ c ∈ cnf, Sat τ c) : False := by
  have key := all_sat (τ := fun v => τ (tab.get v)) hcheck (fun k c hm =>
    sat_back (hsat _ (subseq_mem _ _ horig c (Db.mem_origs _ _ hm))))
  obtain ⟨h, hm⟩ := Db.mem_of_get db hempty
  obtain ⟨l, hl, _⟩ := key k [] h hm
  simp at hl

end Rup
