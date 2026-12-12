module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Total domination and `k`-domination

The definitions below are copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean` in
google-deepmind/formal-conjectures (commit 4b7f4eea89c40e7bcb940da6d0e40c176664767d,
Apache-2.0), as are the two lemmas `kDominationNumber_le_of_isKDominating` and
`kDominationNumber_le_card`. They are copied rather than imported because formal-conjectures
pins Lean v4.33.1.
-/


@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}


omit [Fintype α] [DecidableEq α] in
/-- A `k`-dominating set bounds the `k`-domination number. -/
lemma kDominationNumber_le_of_isKDominating (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    {D : Finset α} (hD : G.IsKDominating k D) : G.kDominationNumber k ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

omit [DecidableEq α] in
/-- The vertex set is `k`-dominating, so the `k`-domination number is at most the order. -/
lemma kDominationNumber_le_card (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    G.kDominationNumber k ≤ Fintype.card α :=
  kDominationNumber_le_of_isKDominating G (D := Finset.univ) (by simp [IsKDominating])

end SimpleGraph
