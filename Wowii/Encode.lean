module

public import Mathlib.Data.List.Sublists
public import Wowii.Rup

/-!
CNF saying: "there is a graph on `n` vertices in which `{0, …, t-1}` is totally dominating,
at most `a` minimum-degree vertices are isolated among the minimum-degree vertices, at most `b`
vertices have exactly one neighbour of maximum degree, and no set of `2(t+a+b)` vertices is
2-dominating" (plus lexicographic symmetry breaking).

Only correctness in one direction is needed (every such graph yields a satisfying assignment),
so nothing in this file has to be trusted or reviewed for completeness.
-/

@[expose] public section

namespace Wowii402

/-- Variable number from a tag and two fields. -/
def var (tag x y : Nat) : Nat := tag + 16 * (x + 16 * y)

def pos (v : Nat) : Nat := 2 * v
def nlit (v : Nat) : Nat := 2 * v + 1

/-- The edge variable of the unordered pair `{u, v}`. -/
def edge (u v : Nat) : Nat := var 0 (min u v) (max u v)

def mask (D : List Nat) : Nat := D.foldr (fun u m => m ||| (1 <<< u)) 0

def verts (n : Nat) : List Nat := List.range n
def others (n v : Nat) : List Nat := (List.range n).filter (· != v)
/-- Possible positive values of a degree. -/
def levels (n : Nat) : List Nat := (List.range n).filter (· != 0)

/-- `{0, …, t-1}` is totally dominating. -/
def tdsClauses (n t : Nat) : List Rup.Clause :=
  (verts n).map fun v => ((List.range t).filter (· != v)).map fun u => pos (edge v u)

/-- No set of size `k` is 2-dominating. Variable `var 1 v D`: `v` is outside `D` and has at most
one neighbour in `D`. -/
def domClauses (n k : Nat) : List Rup.Clause :=
  ((verts n).sublistsLen k).flatMap fun D =>
    let out := (verts n).filter fun v => !D.contains v
    (out.map fun v => pos (var 1 v (mask D))) ::
      out.flatMap fun v => (D.sublistsLen 2).map fun p =>
        nlit (var 1 v (mask D)) :: p.map fun u => nlit (edge v u)

/-- Variable `var 2 v j`: `j ≤ degree v`. -/
def degClauses (n : Nat) : List Rup.Clause :=
  (verts n).flatMap fun v => (levels n).flatMap fun j =>
    (((others n v).sublistsLen j).map fun S =>
      (S.map fun u => nlit (edge v u)) ++ [pos (var 2 v j)]) ++
    (((others n v).sublistsLen (n - j)).map fun S =>
      (S.map fun u => pos (edge v u)) ++ [nlit (var 2 v j)])

/-- `var 3 j`: `j ≤ Δ`; `var 4 j`: `j ≤ δ`; `var 5 v`: `v` has degree `Δ`;
`var 8 v`: `v` has degree `δ`; `var 6`, `var 7` are witnesses for the negations. -/
def extremeClauses (n : Nat) : List Rup.Clause :=
  ((levels n).flatMap fun j =>
    ((verts n).flatMap fun v =>
      [[nlit (var 2 v j), pos (var 3 j 0)], [nlit (var 4 j 0), pos (var 2 v j)]]) ++
    [nlit (var 3 j 0) :: (verts n).map (fun v => pos (var 2 v j)),
     pos (var 4 j 0) :: (verts n).map (fun v => nlit (var 2 v j))]) ++
  ((verts n).flatMap fun v =>
    ((levels n).flatMap fun j =>
      [[nlit (var 5 v 0), nlit (var 3 j 0), pos (var 2 v j)],
       [nlit (var 6 v j), pos (var 3 j 0)],
       [nlit (var 6 v j), nlit (var 2 v j)],
       [nlit (var 8 v 0), nlit (var 2 v j), pos (var 4 j 0)],
       [nlit (var 7 v j), nlit (var 4 j 0)],
       [nlit (var 7 v j), pos (var 2 v j)]]) ++
    [pos (var 5 v 0) :: (levels n).map (fun j => pos (var 6 v j)),
     pos (var 8 v 0) :: (levels n).map (fun j => pos (var 7 v j))])

/-- `var 9 v w`: `w` is a max-degree neighbour of `v`; `var 10 v w`: `w` is a min-degree
neighbour of `v`; `var 11 v`: `v` is a min-degree vertex with no min-degree neighbour;
`var 12 v`: `v` has exactly one max-degree neighbour. -/
def flagClauses (n : Nat) : List Rup.Clause :=
  (verts n).flatMap fun v =>
    ((others n v).flatMap fun u =>
      [(nlit (var 5 u 0) :: nlit (edge v u) :: pos (var 12 v 0) ::
          ((others n v).filter (· != u)).map fun w => pos (var 9 v w)),
       [nlit (var 9 v u), pos (edge v u)], [nlit (var 9 v u), pos (var 5 u 0)],
       [nlit (var 10 v u), pos (edge v u)], [nlit (var 10 v u), pos (var 8 u 0)]]) ++
    [nlit (var 8 v 0) :: pos (var 11 v 0) :: (others n v).map fun u => pos (var 10 v u)]

def atMost (n tag bound : Nat) : List Rup.Clause :=
  ((verts n).sublistsLen (bound + 1)).map fun F => F.map fun v => nlit (var tag v 0)

/-- All unordered pairs, in the order used for the lexicographic comparison. -/
def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun u => ((List.range n).filter (u < ·)).map fun v => (u, v)

def swapAt (i v : Nat) : Nat := if v = i then i + 1 else if v = i + 1 then i else v

/-- The positions that the transposition `(i, i+1)` actually moves. -/
def moved (n i : Nat) : List (Nat × Nat) :=
  (pairs n).filter fun p => edge p.1 p.2 != edge (swapAt i p.1) (swapAt i p.2)

/-- `var 13 i m`: the first `m + 1` moved positions agree with their images. -/
def lexChain (i : Nat) : List (Nat × Nat) → Nat → List Nat → List Rup.Clause
  | [], _, _ => []
  | p :: ps, m, pre =>
    let x := edge p.1 p.2
    let y := edge (swapAt i p.1) (swapAt i p.2)
    (pre ++ [nlit x, pos y]) ::
    (pre ++ [nlit x, pos (var 13 i m)]) ::
    (pre ++ [pos y, pos (var 13 i m)]) ::
    lexChain i ps (m + 1) [nlit (var 13 i m)]

def lexClauses (n t : Nat) : List Rup.Clause :=
  ((List.range (n - 1)).filter fun i => (decide (i < t)) == (decide (i + 1 < t))).flatMap
    fun i => lexChain i (moved n i) 0 []

/-- The whole formula. Degree information is only generated when `a` or `b` can matter, which is
always. -/
def encode (n t a b : Nat) : List Rup.Clause :=
  tdsClauses n t ++ domClauses n (2 * (t + a + b)) ++ degClauses n ++ extremeClauses n ++
    flagClauses n ++ atMost n 11 a ++ atMost n 12 b ++ lexClauses n t

/-- The finitely many parameter tuples that the main theorem needs. -/
def cases : List (Nat × Nat × Nat × Nat) :=
  [5, 6, 7, 8, 9, 10].flatMap fun n =>
    [2, 3, 4].flatMap fun t =>
      [0, 1, 2].flatMap fun a =>
        ([0, 1, 2].filter fun b => t + a + b ≤ 4 ∧ 2 * (t + a + b) < n).map fun b => (n, t, a, b)

end Wowii402
