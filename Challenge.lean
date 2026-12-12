module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Statement: the smallest counterexample to Written on the Wall II, Conjecture 402, has 11 vertices

Conjecture 402 of E. DeLaViña's *Written on the Wall II* (Graffiti.pc) claims that every connected
graph `G` on `n > 2` vertices satisfies
`γ₂(G) ≤ 2 * (isolates(G[A_δ]) + |{v : |N(v) ∩ A_Δ| = 1}| + γₜ(G))`,
where `γ₂` is the 2-domination number, `γₜ` the total domination number, and `A_δ`, `A_Δ` the
vertices of minimum and maximum degree. The inequality below is verbatim the one in
`FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean` of google-deepmind/formal-conjectures
(commit 4b7f4eea89c40e7bcb940da6d0e40c176664767d). The definitions it uses are reproduced below,
copied verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean` at the
same commit.

The theorem says that the inequality holds for every connected graph on 3 to 10 vertices, and that
it fails for some connected graph on at most 11 vertices.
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

end SimpleGraph

open SimpleGraph

/-- Conjecture 402 holds on at most 10 vertices and fails on 11 vertices. -/
theorem Wowii402.conjecture402_minimal_order :
    (∀ (β : Type) [Fintype β] [DecidableEq β] (G : SimpleGraph β) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card β → Fintype.card β ≤ 10 →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
      G.kDominationNumber 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
        (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
        G.totalDominationNumber)) ∧
    ¬ (∀ (β : Type) [Fintype β] [DecidableEq β] (G : SimpleGraph β) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card β → Fintype.card β ≤ 11 →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
      G.kDominationNumber 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
        (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
        G.totalDominationNumber)) := by
  sorry
