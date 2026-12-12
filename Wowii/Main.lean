module

public import Wowii.Defs
public import Wowii.Sound
public import Wowii.Certs

/-!
There is no counterexample to Written on the Wall II, Conjecture 402, on at most 10 vertices.
-/

@[expose] public section

namespace Wowii402

open SimpleGraph

/-- The conjectured inequality holds for every connected graph on 3 to 10 vertices. -/
theorem conjecture402_of_card_le_ten {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) (h10 : Fintype.card α ≤ 10) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
    G.kDominationNumber 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
      (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
      G.totalDominationNumber) := by
  classical
  intro Ad AD
  by_contra hcon
  rw [not_le] at hcon
  set I := Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u with hI
  set M := Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1 with hM
  -- a minimum total dominating set
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnbr : ∀ v, ∃ w, G.Adj v w := fun v => h.preconnected.exists_adj_of_nontrivial v
  obtain ⟨T0, hT0⟩ : ∃ D : Finset α, G.IsTotalNDominatingSet G.totalDominationNumber D := by
    refine Nat.sInf_mem (s := {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}) ?_
    refine ⟨_, Finset.univ, ⟨fun v => ?_, rfl⟩⟩
    obtain ⟨w, hw⟩ := hnbr v
    exact ⟨w, by simp, hw⟩
  obtain ⟨t, ht⟩ : ∃ t, G.totalDominationNumber = t := ⟨_, rfl⟩
  have hTcard : T0.card = t := hT0.card_eq.trans ht
  have htds : ∀ v, ∃ w ∈ T0, G.Adj v w := hT0.isTotalDominating
  have ht2 : 2 ≤ t := by
    obtain ⟨v⟩ : Nonempty α := inferInstance
    obtain ⟨w, hw, _⟩ := htds v
    obtain ⟨u, hu, hwu⟩ := htds w
    have : 1 < T0.card := Finset.one_lt_card.mpr ⟨w, hw, u, hu, hwu.ne⟩
    omega
  -- the parameters are small
  have hγ := G.kDominationNumber_le_card 2
  have hsum : 2 * (t + I.card + M.card) < Fintype.card α := by omega
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card α = n := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  have htn : t ≤ n := by omega
  have hcases : (n, t, I.card, M.card) ∈ cases := by
    have h1 : n ∈ [5, 6, 7, 8, 9, 10] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have h2 : t ∈ [2, 3, 4] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have h3 : I.card ∈ [0, 1, 2] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have h4 : M.card ∈ [0, 1, 2] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    refine List.mem_flatMap.mpr ⟨n, h1, List.mem_flatMap.mpr ⟨t, h2,
      List.mem_flatMap.mpr ⟨_, h3, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h4, ?_⟩, rfl⟩⟩⟩⟩
    rw [decide_eq_true_eq]; omega
  -- label the vertices: the total dominating set first, lexicographically smallest
  let good : Finset (Fin n ≃ α) := Finset.univ.filter fun σ => ∀ v : Fin n, v.val < t ↔ σ v ∈ T0
  have hgood : good.Nonempty := by
    have e0 : Fin n ≃ α := (Fintype.equivFinOfCardEq hcard).symm
    let S : Finset (Fin n) := Finset.univ.filter fun v => v.val < t
    have hS : S.card = t := by
      rw [show S = (Finset.univ : Finset (Fin t)).map (Fin.castLEEmb htn) from ?_]
      · simp
      · ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        constructor
        · intro hv; exact ⟨⟨v.val, hv⟩, rfl⟩
        · rintro ⟨w, rfl⟩; exact w.isLt
    have hST : (S.map e0.toEmbedding).card = T0.card := by rw [Finset.card_map, hS, hTcard]
    let e := Finset.equivOfCardEq hST
    let p := e.extendSubtype
    refine ⟨e0.trans p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩⟩
    have key : v ∈ S ↔ e0 v ∈ S.map e0.toEmbedding := by simp
    have : v.val < t ↔ v ∈ S := by simp [S]
    rw [this, key]
    constructor
    · intro hv; exact e.extendSubtype_mem _ hv
    · intro hv
      by_contra hc
      exact e.extendSubtype_not_mem _ hc hv
  obtain ⟨σ, hσ, hmin⟩ := Finset.exists_min_image good
    (fun σ => num (fun p => adjN (G.comap σ) p.1 p.2) (pairs n)) hgood
  have hσT : ∀ v : Fin n, v.val < t ↔ σ v ∈ T0 := (Finset.mem_filter.mp hσ).2
  set H : SimpleGraph (Fin n) := G.comap σ with hH
  let iso : H ≃g G := SimpleGraph.Iso.comap σ G
  have hadj : ∀ u v : Fin n, H.Adj u v ↔ G.Adj (σ u) (σ v) := fun _ _ => Iff.rfl
  have hadjN : ∀ {u v} (hu : u < n) (hv : v < n), adjN H u v ↔ G.Adj (σ ⟨u, hu⟩) (σ ⟨v, hv⟩) :=
    fun hu hv => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hu, hv, h⟩⟩
  have hdeg : ∀ {v} (hv : v < n), degN H v = G.degree (σ ⟨v, hv⟩) := by
    intro v hv
    rw [degN_eq H hv]; exact (iso.degree_eq _).symm
  have hmax : maxD H = G.maxDegree := by
    unfold maxD; convert iso.maxDegree_eq
  have hmind : minD H = G.minDegree := by
    unfold minD; convert iso.minDegree_eq
  have good_H : Good n t I.card M.card H := by
    refine ⟨hn0, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨w, hw, hvw⟩ := htds (σ ⟨v, hv⟩)
      have hw' : σ (σ.symm w) ∈ T0 := by simpa using hw
      refine ⟨(σ.symm w).val, (hσT _).mpr hw', hv, (σ.symm w).isLt, ?_⟩
      show G.Adj (σ ⟨v, hv⟩) (σ (σ.symm w))
      simpa using hvw
    · intro D hD hDcard
      by_contra hc
      push Not at hc
      let D' : Finset α := Finset.univ.filter fun w => (σ.symm w).val ∈ D
      have hD' : D'.card = D.card := by
        refine Finset.card_bij (fun w _ => (σ.symm w).val) (fun w hw => ?_) ?_ ?_
        · exact (Finset.mem_filter.mp hw).2
        · intro x _ y _ hxy
          exact σ.symm.injective (Fin.val_injective hxy)
        · intro u hu
          have hun := Finset.mem_range.mp (hD hu)
          exact ⟨σ ⟨u, hun⟩, by simp [D', hu], by simp⟩
      have hdom : G.IsKDominating 2 D' := by
        intro w hw
        have hwD : (σ.symm w).val ∉ D := fun h => hw (by simp [D', h])
        have h2 := hc (σ.symm w).val (σ.symm w).isLt hwD
        refine le_trans (Nat.succ_le_of_lt h2) ?_
        refine Finset.card_le_card_of_injOn
          (fun u => if hu : u < n then σ ⟨u, hu⟩ else w) (fun u hu => ?_) ?_
        · rw [Finset.mem_coe, Finset.mem_filter] at hu
          have hun := Finset.mem_range.mp (hD hu.1)
          have h3 := (hadjN (σ.symm w).isLt hun).mp hu.2
          simp only [Fin.eta, Equiv.apply_symm_apply] at h3
          simp [hun, D', hu.1, h3]
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          have hxn := Finset.mem_range.mp (hD hx.1)
          have hyn := Finset.mem_range.mp (hD hy.1)
          simp only [dite_eq_left hxn, dite_eq_left hyn] at hxy
          exact Fin.mk.inj_iff.mp (σ.injective hxy)
      have hle := G.kDominationNumber_le_of_isKDominating hdom
      omega
    · refine Finset.card_le_card_of_injOn
        (fun u => if hu : u < n then σ ⟨u, hu⟩ else σ ⟨0, hn0⟩) (fun u hu => ?_) ?_
      · rw [Finset.mem_coe, isoSet, Finset.mem_filter, Finset.mem_range] at hu
        obtain ⟨hun, hd, hno⟩ := hu
        rw [hdeg hun, hmind] at hd
        simp only [dite_eq_left hun, Finset.mem_coe, hI, Finset.mem_filter]
        refine ⟨by simp [Ad, hd], fun w hw hadj' => ?_⟩
        have hwd : G.degree w = G.minDegree := by simpa [Ad] using hw
        have h4 : adjN H u (σ.symm w).val :=
          (hadjN hun (σ.symm w).isLt).mpr (by simpa using hadj')
        refine hno _ h4 ?_
        rw [hdeg (σ.symm w).isLt, hmind, Fin.eta, Equiv.apply_symm_apply]; exact hwd
      · intro x hx y hy hxy
        rw [Finset.mem_coe, isoSet, Finset.mem_filter, Finset.mem_range] at hx hy
        simp only [dite_eq_left hx.1, dite_eq_left hy.1] at hxy
        exact Fin.mk.inj_iff.mp (σ.injective hxy)
    · refine Finset.card_le_card_of_injOn
        (fun u => if hu : u < n then σ ⟨u, hu⟩ else σ ⟨0, hn0⟩) (fun u hu => ?_) ?_
      · rw [Finset.mem_coe, oneSet, Finset.mem_filter, Finset.mem_range] at hu
        obtain ⟨hun, hone⟩ := hu
        simp only [dite_eq_left hun, Finset.mem_coe, hM, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hone]
        refine (Finset.card_bij (fun x hx => if hx' : x < n then σ ⟨x, hx'⟩ else σ ⟨0, hn0⟩)
          (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun w hw => ?_)).symm
        · rw [Finset.mem_filter, Finset.mem_range] at hx
          obtain ⟨hxn, hax, hdx⟩ := hx
          rw [hdeg hxn, hmax] at hdx
          simp only [dite_eq_left hxn, Finset.mem_filter]
          exact ⟨by simp [AD, hdx], (hadjN hun hxn).mp hax⟩
        · rw [Finset.mem_filter, Finset.mem_range] at hx hy
          simp only [dite_eq_left hx.1, dite_eq_left hy.1] at hxy
          exact Fin.mk.inj_iff.mp (σ.injective hxy)
        · rw [Finset.mem_filter] at hw
          have hwd : G.degree w = G.maxDegree := by simpa [AD] using hw.1
          refine ⟨(σ.symm w).val, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (σ.symm w).isLt, ?_, ?_⟩, by simp⟩
          · exact (hadjN hun (σ.symm w).isLt).mpr (by simpa using hw.2)
          · rw [hdeg (σ.symm w).isLt, hmax, Fin.eta, Equiv.apply_symm_apply]; exact hwd
      · intro x hx y hy hxy
        rw [Finset.mem_coe, oneSet, Finset.mem_filter, Finset.mem_range] at hx hy
        simp only [dite_eq_left hx.1, dite_eq_left hy.1] at hxy
        exact Fin.mk.inj_iff.mp (σ.injective hxy)
    · intro i hi hp
      let s : Equiv.Perm (Fin n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
      have hs : ∀ v : Fin n, (s v).val = swapAt i v.val := by
        intro v
        simp only [s, Equiv.swap_apply_def, swapAt, Fin.ext_iff]
        split
        · rfl
        · split <;> rfl
      have hmem : s.trans σ ∈ good := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
        rw [Equiv.trans_apply, ← hσT, hs]
        unfold swapAt
        split
        · rename_i h; rw [h]; exact hp
        · split
          · rename_i h; rw [h]; exact hp.symm
          · rfl
      have hle := hmin _ hmem
      have hsw : (fun p : ℕ × ℕ => adjN H (swapAt i p.1) (swapAt i p.2))
          = fun p => adjN (G.comap (s.trans σ)) p.1 p.2 := by
        funext p
        apply propext
        have hlt : ∀ v, swapAt i v < n ↔ v < n := by
          intro v
          unfold swapAt
          split
          · omega
          · split <;> omega
        constructor
        · rintro ⟨h1, h2, h3⟩
          have h1' := (hlt _).mp h1
          have h2' := (hlt _).mp h2
          refine ⟨h1', h2', ?_⟩
          show G.Adj (σ (s ⟨p.1, h1'⟩)) (σ (s ⟨p.2, h2'⟩))
          rwa [show s ⟨p.1, h1'⟩ = ⟨_, h1⟩ from Fin.ext (hs _),
            show s ⟨p.2, h2'⟩ = ⟨_, h2⟩ from Fin.ext (hs _)]
        · rintro ⟨h1, h2, h3⟩
          have h1' := (hlt _).mpr h1
          have h2' := (hlt _).mpr h2
          refine ⟨h1', h2', ?_⟩
          change G.Adj (σ (s ⟨p.1, h1⟩)) (σ (s ⟨p.2, h2⟩)) at h3
          rwa [show s ⟨p.1, h1⟩ = ⟨_, h1'⟩ from Fin.ext (hs _),
            show s ⟨p.2, h2⟩ = ⟨_, h2'⟩ from Fin.ext (hs _)] at h3
      rw [hsw]
      exact hle
  exact unsat_all _ hcases (τ H) (sat_encode H good_H)

end Wowii402
