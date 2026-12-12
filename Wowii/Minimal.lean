module

public import Wowii.Main

/-!
11 is the smallest order of a counterexample to WOWII Conjecture 402.
The 11-vertex graph is the one from google-deepmind/formal-conjectures issue #10209.
-/

@[expose] public section

namespace Wowii402

open SimpleGraph

def edges11 : List (Fin 11 × Fin 11) :=
  [(0,1), (0,8), (1,8), (2,3), (2,7), (2,8), (3,9), (3,10), (4,7), (4,9), (4,10), (5,6), (5,9),
   (5,10), (6,9), (6,10), (7,9), (7,10), (8,9), (8,10)]

def G11 : SimpleGraph (Fin 11) := SimpleGraph.fromRel fun u v => (u, v) ∈ edges11

instance : DecidableRel G11.Adj := fun u v => by unfold G11; infer_instance

lemma G11_connected : G11.Connected := by
  have h : ∀ v : Fin 11, G11.Reachable 0 v := by
    have step : ∀ u v, G11.Reachable 0 u → G11.Adj u v → G11.Reachable 0 v :=
      fun u v hu huv => hu.trans huv.reachable
    have h0 : G11.Reachable 0 0 := Reachable.refl _
    have h1 := step 0 1 h0 (by decide)
    have h8 := step 0 8 h0 (by decide)
    have h2 := step 8 2 h8 (by decide)
    have h3 := step 2 3 h2 (by decide)
    have h7 := step 2 7 h2 (by decide)
    have h9 := step 8 9 h8 (by decide)
    have h10 := step 8 10 h8 (by decide)
    have h4 := step 9 4 h9 (by decide)
    have h5 := step 9 5 h9 (by decide)
    have h6 := step 9 6 h9 (by decide)
    intro v
    fin_cases v <;> assumption
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

/-- Neighbourhoods of `G11` as bit masks, for a kernel-friendly exhaustive check. -/
def nbr11 : List ℕ := [258, 257, 392, 1540, 1664, 1600, 1568, 1556, 1543, 504, 504]

lemma nbr11_spec : ∀ u v : Fin 11, G11.Adj u v ↔ (nbr11.getD u.val 0).testBit v.val = true := by
  decide +kernel

def noFour : Bool :=
  ((List.range 11).sublistsLen 4).all fun D =>
    (List.range 11).any fun v =>
      !D.contains v && ((D.filter fun u => (nbr11.getD v 0).testBit u).length).ble 1

lemma noFour_true : noFour = true := by decide +kernel

lemma G11_no_four (E : Finset (Fin 11)) (hE : E.card = 4) : ¬ G11.IsKDominating 2 E := by
  intro hdom
  let D := (List.range 11).filter fun u => decide (∃ h : u < 11, (⟨u, h⟩ : Fin 11) ∈ E)
  have hnd : D.Nodup := List.nodup_range.filter _
  have hmem : ∀ u (h : u < 11), u ∈ D ↔ (⟨u, h⟩ : Fin 11) ∈ E := by
    intro u h; simp [D, h]
  have hmap : D.toFinset = E.map Fin.valEmbedding := by
    ext u
    simp only [D, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨_, h, hu⟩; exact ⟨_, hu, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.isLt, w.isLt, hw⟩
  have hlen : D.length = 4 := by
    rw [← List.toFinset_card_of_nodup hnd, hmap, Finset.card_map, hE]
  have hD : D ∈ (List.range 11).sublistsLen 4 :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, hlen⟩
  have h := List.all_eq_true.mp noFour_true D hD
  obtain ⟨v, hv, h⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hv
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  have hvE : (⟨v, hv⟩ : Fin 11) ∉ E := by
    intro hc
    have := (hmem v hv).mpr hc
    simp [this] at h
  have h2 := hdom _ hvE
  have : (E.filter (G11.Adj ⟨v, hv⟩)).card
      = (D.filter fun u => (nbr11.getD v 0).testBit u).length := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter, hmap,
      Finset.filter_map, Finset.card_map]
    congr 1
    ext u
    simp [nbr11_spec]
  omega

lemma G11_five : 5 ≤ G11.kDominationNumber 2 := by
  refine le_csInf ⟨11, Finset.univ, by simp [IsKDominating], by simp⟩ ?_
  rintro m ⟨D, hD, rfl⟩
  by_contra hlt
  obtain ⟨E, hDE, -, hE⟩ := Finset.exists_subsuperset_card_eq (s := D) (t := Finset.univ) (n := 4)
    (Finset.subset_univ _) (by omega) (by simp)
  refine G11_no_four E hE fun v hv => ?_
  exact (hD v fun h => hv (hDE h)).trans
    (Finset.card_le_card (Finset.filter_subset_filter _ hDE))

lemma G11_total : G11.totalDominationNumber ≤ 2 := by
  refine Nat.sInf_le ⟨{8, 9}, ⟨?_, by decide⟩⟩
  have : ∀ v, G11.Adj v 8 ∨ G11.Adj v 9 := by decide
  intro v
  rcases this v with h | h
  · exact ⟨8, by simp, h⟩
  · exact ⟨9, by simp, h⟩

/-- The inequality of Conjecture 402 fails for `G11`. -/
theorem G11_counterexample :
    let Ad := Finset.univ.filter fun v => G11.degree v = G11.minDegree
    let AD := Finset.univ.filter fun v => G11.degree v = G11.maxDegree
    ¬ G11.kDominationNumber 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G11.Adj v u).card +
      (Finset.univ.filter fun v => (AD.filter (G11.Adj v)).card = 1).card +
      G11.totalDominationNumber) := by
  intro Ad AD
  have h1 : (Ad.filter fun v => ∀ u ∈ Ad, ¬ G11.Adj v u).card = 0 := by decide +kernel
  have h2 : (Finset.univ.filter fun v => (AD.filter (G11.Adj v)).card = 1).card = 0 := by
    decide +kernel
  have := G11_five
  have := G11_total
  omega

/-- Conjecture 402 holds on at most 10 vertices and fails on 11: 11 is the smallest order of a
counterexample. -/
theorem minimal_order :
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
        G.totalDominationNumber)) :=
  ⟨fun _ _ _ G _ h hn h10 => conjecture402_of_card_le_ten G h hn h10,
    fun H => G11_counterexample (H (Fin 11) G11 G11_connected (by decide) (by decide))⟩

end Wowii402
