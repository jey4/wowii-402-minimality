module

public import Mathlib
public import Wowii.Encode

/-!
Every graph with the stated properties yields a satisfying assignment of `encode n t a b`.
-/

@[expose] public section

namespace Wowii402

open Rup

variable {n : ℕ} (H : SimpleGraph (Fin n))

/-- Adjacency on naturals. -/
def adjN (u v : ℕ) : Prop := ∃ (hu : u < n) (hv : v < n), H.Adj ⟨u, hu⟩ ⟨v, hv⟩

lemma adjN_comm (u v : ℕ) : adjN H u v ↔ adjN H v u := by
  constructor <;> rintro ⟨h1, h2, h⟩ <;> exact ⟨h2, h1, h.symm⟩

lemma adjN_irrefl (u : ℕ) : ¬ adjN H u u := by
  rintro ⟨_, _, h⟩; exact h.ne rfl

lemma adjN_lt {u v} (h : adjN H u v) : u < n ∧ v < n := ⟨h.1, h.2.1⟩

open Classical in
noncomputable def degN (v : ℕ) : ℕ := ((Finset.range n).filter (adjN H v)).card

open Classical in
noncomputable def maxD : ℕ := H.maxDegree

open Classical in
noncomputable def minD : ℕ := H.minDegree

open Classical in
noncomputable def isoSet : Finset ℕ :=
  (Finset.range n).filter fun v => degN H v = minD H ∧ ∀ u, adjN H v u → degN H u ≠ minD H

open Classical in
noncomputable def oneSet : Finset ℕ :=
  (Finset.range n).filter fun v =>
    ((Finset.range n).filter fun u => adjN H v u ∧ degN H u = maxD H).card = 1

/-- Adjacency bits of a list of pairs, read as a binary number. -/
noncomputable def num (f : ℕ × ℕ → Prop) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => (open Classical in if f p then 2 ^ ps.length else 0) + num f ps

lemma num_lt (f) : ∀ L, num f L < 2 ^ L.length := by
  intro L
  induction L with
  | nil => simp [num]
  | cons p ps ih =>
    simp only [num, List.length_cons, pow_succ]
    split <;> omega

lemma num_lt_of_split {f g : ℕ × ℕ → Prop} {p suf} (hf : f p) (hg : ¬ g p) :
    ∀ pre : List (ℕ × ℕ), (∀ q ∈ pre, f q ↔ g q) →
      num g (pre ++ p :: suf) < num f (pre ++ p :: suf) := by
  intro pre
  induction pre with
  | nil =>
    intro _
    simp only [List.nil_append, num, ite_eq_left hf, ite_eq_right hg]
    have := num_lt g suf
    omega
  | cons q qs ih =>
    intro h
    have hq := h q (by simp)
    have := ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    simp only [List.cons_append, num]
    by_cases hfq : f q
    · rw [ite_eq_left hfq, ite_eq_left (hq.mp hfq)]; omega
    · rw [ite_eq_right hfq, ite_eq_right (mt hq.mpr hfq)]; omega

/-- The hypotheses about the graph. -/
structure Good (n t a b : ℕ) (H : SimpleGraph (Fin n)) : Prop where
  hn : 0 < n
  hn10 : n ≤ 10
  tds : ∀ v, v < n → ∃ u, u < t ∧ adjN H v u
  dom : ∀ D : Finset ℕ, D ⊆ Finset.range n → D.card = 2 * (t + a + b) →
    ∃ v, v < n ∧ v ∉ D ∧ (open Classical in (D.filter (adjN H v)).card ≤ 1)
  iso : (isoSet H).card ≤ a
  one : (oneSet H).card ≤ b
  lex : ∀ i, i + 1 < n → (i < t ↔ i + 1 < t) →
    num (fun p => adjN H p.1 p.2) (pairs n) ≤
      num (fun p => adjN H (swapAt i p.1) (swapAt i p.2)) (pairs n)

/-! ### The assignment -/

open Classical in
noncomputable def val (tag x y : ℕ) : Prop :=
  match tag with
  | 0 => adjN H x y
  | 1 => y.testBit x = false ∧ ((Finset.range n).filter fun u => y.testBit u ∧ adjN H x u).card ≤ 1
  | 2 => y ≤ degN H x
  | 3 => x ≤ maxD H
  | 4 => x ≤ minD H
  | 5 => degN H x = maxD H
  | 6 => y ≤ maxD H ∧ ¬ y ≤ degN H x
  | 7 => y ≤ degN H x ∧ ¬ y ≤ minD H
  | 8 => degN H x = minD H
  | 9 => adjN H x y ∧ degN H y = maxD H
  | 10 => adjN H x y ∧ degN H y = minD H
  | 11 => degN H x = minD H ∧ ∀ u, adjN H x u → degN H u ≠ minD H
  | 12 => ((Finset.range n).filter fun u => adjN H x u ∧ degN H u = maxD H).card = 1
  | 13 => ∀ k, k ≤ y → ∀ p, (moved n x)[k]? = some p →
      (adjN H p.1 p.2 ↔ adjN H (swapAt x p.1) (swapAt x p.2))
  | _ => False

open Classical in
noncomputable def τ (m : ℕ) : Bool := decide (val H (m % 16) (m / 16 % 16) (m / 256))

lemma τ_var {tag x y : ℕ} (ht : tag < 16) (hx : x < 16) :
    τ H (var tag x y) = true ↔ val H tag x y := by
  have h1 : var tag x y % 16 = tag := by unfold var; omega
  have h2 : var tag x y / 16 % 16 = x := by unfold var; omega
  have h3 : var tag x y / 256 = y := by unfold var; omega
  simp only [τ, h1, h2, h3, decide_eq_true_eq]

lemma sat_pos {c : Clause} {tag x y : ℕ} (h : pos (var tag x y) ∈ c) (ht : tag < 16)
    (hx : x < 16) (hv : val H tag x y) : Sat (τ H) c := by
  refine ⟨_, h, ?_⟩
  have h1 : pos (var tag x y) / 2 = var tag x y := by unfold pos; omega
  have h2 : pos (var tag x y) % 2 = 0 := by unfold pos; omega
  unfold litTrue
  rw [h1, h2, (τ_var H ht hx).mpr hv]
  rfl

lemma sat_neg {c : Clause} {tag x y : ℕ} (h : nlit (var tag x y) ∈ c) (ht : tag < 16)
    (hx : x < 16) (hv : ¬ val H tag x y) : Sat (τ H) c := by
  refine ⟨_, h, ?_⟩
  have h1 : nlit (var tag x y) / 2 = var tag x y := by unfold nlit; omega
  have h2 : nlit (var tag x y) % 2 = 1 := by unfold nlit; omega
  have h3 : τ H (var tag x y) = false := by
    rw [← Bool.not_eq_true, τ_var H ht hx]; exact hv
  unfold litTrue
  rw [h1, h2, h3]
  rfl

lemma sat_edge {c : Clause} {u v : ℕ} (h : pos (edge u v) ∈ c) (hu : u < 16) (hv : v < 16)
    (ha : adjN H u v) : Sat (τ H) c := by
  refine sat_pos H h (by omega) (by omega) ?_
  show adjN H (min u v) (max u v)
  rcases le_total u v with h | h
  · rwa [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, adjN_comm]; exact ha

lemma sat_nedge {c : Clause} {u v : ℕ} (h : nlit (edge u v) ∈ c) (hu : u < 16) (hv : v < 16)
    (ha : ¬ adjN H u v) : Sat (τ H) c := by
  refine sat_neg H h (by omega) (by omega) ?_
  show ¬ adjN H (min u v) (max u v)
  rcases le_total u v with h | h
  · rwa [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, adjN_comm]; exact ha

/-! ### Degrees -/

lemma degN_eq {v : ℕ} (hv : v < n) [DecidableRel H.Adj] : degN H v = H.degree ⟨v, hv⟩ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
  unfold degN
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, SimpleGraph.mem_neighborFinset,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨_, _, hu, h⟩; exact ⟨⟨u, hu⟩, h, rfl⟩
  · rintro ⟨w, h, rfl⟩; exact ⟨w.isLt, hv, w.isLt, h⟩

lemma degN_le_max {v : ℕ} (hv : v < n) : degN H v ≤ maxD H := by
  classical
  rw [degN_eq H hv]; exact H.degree_le_maxDegree _

lemma min_le_degN {v : ℕ} (hv : v < n) : minD H ≤ degN H v := by
  classical
  rw [degN_eq H hv]; exact H.minDegree_le_degree _

lemma exists_max (hn : 0 < n) : ∃ v, v < n ∧ degN H v = maxD H := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
  exact ⟨v.val, v.isLt, by rw [degN_eq H v.isLt]; exact hv.symm⟩

lemma exists_min (hn : 0 < n) : ∃ v, v < n ∧ degN H v = minD H := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
  exact ⟨v.val, v.isLt, by rw [degN_eq H v.isLt]; exact hv.symm⟩

lemma degN_lt {v : ℕ} (hv : v < n) : degN H v < n := by
  classical
  rw [degN_eq H hv]; simpa using H.degree_lt_card_verts ⟨v, hv⟩

lemma maxD_lt (hn : 0 < n) : maxD H < n := by
  obtain ⟨v, hv, h⟩ := exists_max H hn
  rw [← h]; exact degN_lt H hv

lemma mem_others {v u : ℕ} : u ∈ others n v ↔ u < n ∧ u ≠ v := by
  simp [others]

lemma mem_levels {j : ℕ} : j ∈ levels n ↔ j < n ∧ j ≠ 0 := by
  simp [levels]

lemma mem_verts {v : ℕ} : v ∈ verts n ↔ v < n := by simp [verts]

lemma testBit_mask (D : List ℕ) (u : ℕ) : (mask D).testBit u = decide (u ∈ D) := by
  induction D with
  | nil => simp [mask]
  | cons x xs ih =>
    have : mask (x :: xs) = mask xs ||| (1 <<< x) := rfl
    rw [this, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : x = u
    · subst h; simp
    · have h' : u ≠ x := fun e => h e.symm
      simp [h, h']

variable {t a b : ℕ}

/-! ### One lemma per block of clauses -/

lemma sat_tds (g : Good n t a b H) : ∀ c ∈ tdsClauses n t, Sat (τ H) c := by
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  rw [mem_verts] at hv
  obtain ⟨u, hu, hadj⟩ := g.tds v hv
  have hun := (adjN_lt H hadj).2
  have h10 := g.hn10
  refine sat_edge H (u := v) (v := u) (List.mem_map.mpr ⟨u, ?_, rfl⟩) (by omega) (by omega) hadj
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hu, ?_⟩
  have : u ≠ v := fun e => adjN_irrefl H v (e ▸ hadj)
  simpa using this

lemma sat_dom (g : Good n t a b H) : ∀ c ∈ domClauses n (2 * (t + a + b)), Sat (τ H) c := by
  classical
  intro c hc
  have h10 := g.hn10
  obtain ⟨D, hD, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hD
  have hnd : D.Nodup := hsub.nodup (by simp [verts, List.nodup_range])
  have hDlt : ∀ u ∈ D, u < n := fun u hu => mem_verts.mp (hsub.subset hu)
  have hfilter : ∀ v, (Finset.range n).filter (fun u => (mask D).testBit u ∧ adjN H v u)
      = D.toFinset.filter (adjN H v) := by
    intro v
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, testBit_mask,
      decide_eq_true_eq]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hDlt u h1, h1, h2⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · obtain ⟨v, hv, hvD, hcard⟩ := g.dom D.toFinset
      (fun u hu => Finset.mem_range.mpr (hDlt u (List.mem_toFinset.mp hu)))
      (by rw [List.toFinset_card_of_nodup hnd, hlen])
    rw [List.mem_toFinset] at hvD
    refine sat_pos H (tag := 1) (x := v) (y := mask D) (List.mem_map.mpr ⟨v, ?_, rfl⟩)
      (by omega) (by omega) ?_
    · exact List.mem_filter.mpr ⟨mem_verts.mpr hv, by simpa using hvD⟩
    · refine ⟨by simp [testBit_mask, hvD], ?_⟩
      rw [hfilter]; exact hcard
  · obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hc
    have hv' := mem_verts.mp (List.mem_filter.mp hv).1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hpsub, hplen⟩ := List.mem_sublistsLen.mp hp
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hplen
    have hxy : x ≠ y := by
      have := hpsub.nodup hnd
      simpa using this
    have hx : x ∈ D := hpsub.subset (by simp)
    have hy : y ∈ D := hpsub.subset (by simp)
    have hxn := hDlt x hx
    have hyn := hDlt y hy
    by_cases h1 : val H 1 v (mask D)
    · by_cases hax : adjN H v x
      · by_cases hay : adjN H v y
        · exfalso
          have h2 := h1.2
          rw [hfilter] at h2
          have : 1 < (D.toFinset.filter (adjN H v)).card :=
            Finset.one_lt_card.mpr ⟨x, by simp [hx, hax], y, by simp [hy, hay], hxy⟩
          omega
        · exact sat_nedge H (u := v) (v := y) (by simp) (by omega) (by omega) hay
      · exact sat_nedge H (u := v) (v := x) (by simp) (by omega) (by omega) hax
    · exact sat_neg H (tag := 1) (x := v) (y := mask D) (by simp) (by omega) (by omega) h1

lemma sat_deg (g : Good n t a b H) : ∀ c ∈ degClauses n, Sat (τ H) c := by
  classical
  intro c hc
  have h10 := g.hn10
  obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hc
  rw [mem_verts] at hv
  obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
  rw [mem_levels] at hj
  have hS : ∀ {S : List ℕ} {m}, S ∈ (others n v).sublistsLen m →
      S.Nodup ∧ S.length = m ∧ ∀ u ∈ S, u < n ∧ u ≠ v := by
    intro S m h
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp h
    exact ⟨hsub.nodup (List.Nodup.filter _ List.nodup_range), hlen,
      fun u hu => mem_others.mp (hsub.subset hu)⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨S, hSm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hnd, hlen, hmem⟩ := hS hSm
    by_cases hall : ∀ u ∈ S, adjN H v u
    · refine sat_pos H (tag := 2) (x := v) (y := j) (by simp) (by omega) (by omega) ?_
      show j ≤ degN H v
      rw [← hlen, ← List.toFinset_card_of_nodup hnd]
      apply Finset.card_le_card
      intro u hu
      rw [List.mem_toFinset] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hmem u hu).1, hall u hu⟩
    · push Not at hall
      obtain ⟨u, hu, hnadj⟩ := hall
      have := (hmem u hu).1
      exact sat_nedge H (u := v) (v := u)
        (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)) (by omega) (by omega) hnadj
  · obtain ⟨S, hSm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hnd, hlen, hmem⟩ := hS hSm
    by_cases hdeg : j ≤ degN H v
    · by_cases hex : ∃ u ∈ S, adjN H v u
      · obtain ⟨u, hu, hadj⟩ := hex
        have := (hmem u hu).1
        exact sat_edge H (u := v) (v := u)
          (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)) (by omega) (by omega) hadj
      · exfalso
        have hsub : (Finset.range n).filter (adjN H v) ⊆ (Finset.range n).erase v \ S.toFinset := by
          intro u hu
          rw [Finset.mem_filter] at hu
          rw [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]
          refine ⟨⟨fun e => adjN_irrefl H v (e ▸ hu.2), hu.1⟩, fun h => hex ⟨u, h, hu.2⟩⟩
        have hS' : S.toFinset ⊆ (Finset.range n).erase v := by
          intro u hu
          rw [List.mem_toFinset] at hu
          exact Finset.mem_erase.mpr ⟨(hmem u hu).2, Finset.mem_range.mpr (hmem u hu).1⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hS', Finset.card_erase_of_mem (Finset.mem_range.mpr hv),
          Finset.card_range, List.toFinset_card_of_nodup hnd, hlen] at h1
        unfold degN at hdeg
        have := hj.2
        omega
    · exact sat_neg H (tag := 2) (x := v) (y := j) (by simp) (by omega) (by omega) hdeg

lemma sat_extreme (g : Good n t a b H) : ∀ c ∈ extremeClauses n, Sat (τ H) c := by
  intro c hc
  have h10 := g.hn10
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
    rw [mem_levels] at hj
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hc
      rw [mem_verts] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · by_cases h : j ≤ degN H v
        · exact sat_pos H (tag := 3) (x := j) (y := 0) (by simp) (by omega) (by omega)
            (show j ≤ maxD H from h.trans (degN_le_max H hv))
        · exact sat_neg H (tag := 2) (x := v) (y := j) (by simp) (by omega) (by omega) h
      · by_cases h : j ≤ minD H
        · exact sat_pos H (tag := 2) (x := v) (y := j) (by simp) (by omega) (by omega)
            (show j ≤ degN H v from h.trans (min_le_degN H hv))
        · exact sat_neg H (tag := 4) (x := j) (y := 0) (by simp) (by omega) (by omega) h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · by_cases h : j ≤ maxD H
        · obtain ⟨v, hv, hd⟩ := exists_max H g.hn
          refine sat_pos H (tag := 2) (x := v) (y := j)
            (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, mem_verts.mpr hv, rfl⟩))
            (by omega) (by omega) (show j ≤ degN H v by omega)
        · exact sat_neg H (tag := 3) (x := j) (y := 0) (by simp) (by omega) (by omega) h
      · by_cases h : j ≤ minD H
        · exact sat_pos H (tag := 4) (x := j) (y := 0) (by simp) (by omega) (by omega) h
        · obtain ⟨v, hv, hd⟩ := exists_min H g.hn
          refine sat_neg H (tag := 2) (x := v) (y := j)
            (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, mem_verts.mpr hv, rfl⟩))
            (by omega) (by omega) (show ¬ j ≤ degN H v by omega)
  · obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hc
    rw [mem_verts] at hv
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
      rw [mem_levels] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · by_cases h1 : degN H v = maxD H
        · by_cases h2 : j ≤ maxD H
          · exact sat_pos H (tag := 2) (x := v) (y := j) (by simp) (by omega) (by omega)
              (show j ≤ degN H v by omega)
          · exact sat_neg H (tag := 3) (x := j) (y := 0) (by simp) (by omega) (by omega) h2
        · exact sat_neg H (tag := 5) (x := v) (y := 0) (by simp) (by omega) (by omega) h1
      · by_cases h : val H 6 v j
        · exact sat_pos H (tag := 3) (x := j) (y := 0) (by simp) (by omega) (by omega) h.1
        · exact sat_neg H (tag := 6) (x := v) (y := j) (by simp) (by omega) (by omega) h
      · by_cases h : val H 6 v j
        · exact sat_neg H (tag := 2) (x := v) (y := j) (by simp) (by omega) (by omega) h.2
        · exact sat_neg H (tag := 6) (x := v) (y := j) (by simp) (by omega) (by omega) h
      · by_cases h1 : degN H v = minD H
        · by_cases h2 : j ≤ degN H v
          · exact sat_pos H (tag := 4) (x := j) (y := 0) (by simp) (by omega) (by omega)
              (show j ≤ minD H by omega)
          · exact sat_neg H (tag := 2) (x := v) (y := j) (by simp) (by omega) (by omega) h2
        · exact sat_neg H (tag := 8) (x := v) (y := 0) (by simp) (by omega) (by omega) h1
      · by_cases h : val H 7 v j
        · exact sat_neg H (tag := 4) (x := j) (y := 0) (by simp) (by omega) (by omega) h.2
        · exact sat_neg H (tag := 7) (x := v) (y := j) (by simp) (by omega) (by omega) h
      · by_cases h : val H 7 v j
        · exact sat_pos H (tag := 2) (x := v) (y := j) (by simp) (by omega) (by omega) h.1
        · exact sat_neg H (tag := 7) (x := v) (y := j) (by simp) (by omega) (by omega) h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · by_cases h : degN H v = maxD H
        · exact sat_pos H (tag := 5) (x := v) (y := 0) (by simp) (by omega) (by omega) h
        · have hlt : degN H v < maxD H := lt_of_le_of_ne (degN_le_max H hv) h
          have hmn := maxD_lt H g.hn
          refine sat_pos H (tag := 6) (x := v) (y := maxD H)
            (List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨maxD H, mem_levels.mpr ⟨hmn, by omega⟩, rfl⟩))
            (by omega) (by omega) ⟨le_rfl, by omega⟩
      · by_cases h : degN H v = minD H
        · exact sat_pos H (tag := 8) (x := v) (y := 0) (by simp) (by omega) (by omega) h
        · have hlt : minD H < degN H v := lt_of_le_of_ne (min_le_degN H hv) (Ne.symm h)
          have hdn := degN_lt H hv
          refine sat_pos H (tag := 7) (x := v) (y := degN H v)
            (List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨degN H v, mem_levels.mpr ⟨hdn, by omega⟩, rfl⟩))
            (by omega) (by omega) ⟨le_rfl, by omega⟩

lemma sat_flags (g : Good n t a b H) : ∀ c ∈ flagClauses n, Sat (τ H) c := by
  classical
  intro c hc
  have h10 := g.hn10
  obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hc
  rw [mem_verts] at hv
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨u, hu, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨hun, huv⟩ := mem_others.mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · by_cases h1 : degN H u = maxD H
      swap
      · exact sat_neg H (tag := 5) (x := u) (y := 0) (by simp) (by omega) (by omega) h1
      by_cases h2 : adjN H v u
      swap
      · exact sat_nedge H (u := v) (v := u) (by simp) (by omega) (by omega) h2
      by_cases h3 : val H 12 v 0
      · exact sat_pos H (tag := 12) (x := v) (y := 0) (by simp) (by omega) (by omega) h3
      have humem : u ∈ (Finset.range n).filter fun w => adjN H v w ∧ degN H w = maxD H :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hun, h2, h1⟩
      have h4 : 1 < ((Finset.range n).filter fun w => adjN H v w ∧ degN H w = maxD H).card := by
        have h5 := Finset.card_pos.mpr ⟨u, humem⟩
        have h6 : ((Finset.range n).filter fun w => adjN H v w ∧ degN H w = maxD H).card ≠ 1 := h3
        omega
      obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne h4 u
      rw [Finset.mem_filter, Finset.mem_range] at hw
      have hwv : w ≠ v := fun e => adjN_irrefl H v (e ▸ hw.2.1)
      refine sat_pos H (tag := 9) (x := v) (y := w) ?_ (by omega) (by omega) hw.2
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
      exact List.mem_map.mpr ⟨w, List.mem_filter.mpr
        ⟨mem_others.mpr ⟨hw.1, hwv⟩, by simpa using hwu⟩, rfl⟩
    · by_cases h : val H 9 v u
      · exact sat_edge H (u := v) (v := u) (by simp) (by omega) (by omega) h.1
      · exact sat_neg H (tag := 9) (x := v) (y := u) (by simp) (by omega) (by omega) h
    · by_cases h : val H 9 v u
      · exact sat_pos H (tag := 5) (x := u) (y := 0) (by simp) (by omega) (by omega) h.2
      · exact sat_neg H (tag := 9) (x := v) (y := u) (by simp) (by omega) (by omega) h
    · by_cases h : val H 10 v u
      · exact sat_edge H (u := v) (v := u) (by simp) (by omega) (by omega) h.1
      · exact sat_neg H (tag := 10) (x := v) (y := u) (by simp) (by omega) (by omega) h
    · by_cases h : val H 10 v u
      · exact sat_pos H (tag := 8) (x := u) (y := 0) (by simp) (by omega) (by omega) h.2
      · exact sat_neg H (tag := 10) (x := v) (y := u) (by simp) (by omega) (by omega) h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    by_cases h1 : degN H v = minD H
    swap
    · exact sat_neg H (tag := 8) (x := v) (y := 0) (by simp) (by omega) (by omega) h1
    by_cases h2 : ∀ u, adjN H v u → degN H u ≠ minD H
    · exact sat_pos H (tag := 11) (x := v) (y := 0) (by simp) (by omega) (by omega) ⟨h1, h2⟩
    push Not at h2
    obtain ⟨u, hadj, hd⟩ := h2
    have hun := (adjN_lt H hadj).2
    have huv : u ≠ v := fun e => adjN_irrefl H v (e ▸ hadj)
    refine sat_pos H (tag := 10) (x := v) (y := u) ?_ (by omega) (by omega) ⟨hadj, hd⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨u, mem_others.mpr ⟨hun, huv⟩, rfl⟩))

lemma sat_atMost (g : Good n t a b H) {tag bound : ℕ} (htag : tag < 16) (S : Finset ℕ)
    (hS : ∀ v, v < n → val H tag v 0 → v ∈ S) (hcard : S.card ≤ bound) :
    ∀ c ∈ atMost n tag bound, Sat (τ H) c := by
  classical
  intro c hc
  have h10 := g.hn10
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hF
  have hnd : F.Nodup := hsub.nodup (by simp [verts, List.nodup_range])
  have hFlt : ∀ u ∈ F, u < n := fun u hu => mem_verts.mp (hsub.subset hu)
  by_cases hall : ∀ v ∈ F, val H tag v 0
  · exfalso
    have : F.toFinset ⊆ S := fun v hv => by
      rw [List.mem_toFinset] at hv
      exact hS v (hFlt v hv) (hall v hv)
    have := Finset.card_le_card this
    rw [List.toFinset_card_of_nodup hnd, hlen] at this
    omega
  · push Not at hall
    obtain ⟨v, hv, h⟩ := hall
    have := hFlt v hv
    exact sat_neg H (tag := tag) (x := v) (y := 0) (List.mem_map.mpr ⟨v, hv, rfl⟩) htag
      (by omega) h

/-! ### Symmetry breaking -/

lemma mem_pairs {p : ℕ × ℕ} (h : p ∈ pairs n) : p.1 < n ∧ p.2 < n := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h
  obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := h
  exact ⟨hu, hv⟩

lemma swapAt_lt {i v : ℕ} (hi : i + 1 < n) (hv : v < n) : swapAt i v < n := by
  unfold swapAt; split
  · omega
  · split <;> omega

lemma adjN_of_edge_eq {u v u' v' : ℕ} (hu : u < 16) (hv : v < 16) (hu' : u' < 16)
    (hv' : v' < 16) (h : edge u v = edge u' v') : adjN H u v ↔ adjN H u' v' := by
  have : (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
    unfold edge var at h; omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact adjN_comm H _ _

abbrev Agree (i : ℕ) (p : ℕ × ℕ) : Prop :=
  adjN H p.1 p.2 ↔ adjN H (swapAt i p.1) (swapAt i p.2)

/-- Lexicographic minimality: after agreeing on all earlier moved positions, a present edge
stays present in the image. -/
lemma first_diff (g : Good n t a b H) {i m : ℕ} (hi : i + 1 < n) (hp : i < t ↔ i + 1 < t)
    {p : ℕ × ℕ} {ps : List (ℕ × ℕ)} (hdrop : (moved n i).drop m = p :: ps)
    (hagree : ∀ q ∈ (moved n i).take m, Agree H i q) (hx : adjN H p.1 p.2) :
    adjN H (swapAt i p.1) (swapAt i p.2) := by
  have h10 := g.hn10
  by_contra hy
  have hsplit : moved n i = (moved n i).take m ++ p :: ps := by
    rw [← hdrop, List.take_append_drop]
  unfold moved at hsplit
  obtain ⟨l₁, l₂, hpairs, h₁, h₂⟩ := List.filter_eq_append_iff.mp hsplit
  obtain ⟨l₃, l₄, hl₂, h₃, _, _⟩ := List.filter_eq_cons_iff.mp h₂
  have hfull : pairs n = (l₁ ++ l₃) ++ p :: l₄ := by rw [hpairs, hl₂, List.append_assoc]
  have hpre : ∀ q ∈ l₁ ++ l₃, Agree H i q := by
    intro q hq
    have hqp : q ∈ pairs n := by rw [hfull]; exact List.mem_append_left _ hq
    obtain ⟨hq1, hq2⟩ := mem_pairs hqp
    have h1 := swapAt_lt hi hq1
    have h2 := swapAt_lt hi hq2
    have unmoved : ¬ (edge q.1 q.2 != edge (swapAt i q.1) (swapAt i q.2)) = true →
        Agree H i q := by
      intro h
      rw [bne_iff_ne, not_not] at h
      exact adjN_of_edge_eq H (by omega) (by omega) (by omega) (by omega) h
    rcases List.mem_append.mp hq with hq | hq
    · by_cases hm : (edge q.1 q.2 != edge (swapAt i q.1) (swapAt i q.2)) = true
      · apply hagree
        show q ∈ (moved n i).take m
        unfold moved
        rw [← h₁]
        exact List.mem_filter.mpr ⟨hq, hm⟩
      · exact unmoved hm
    · exact unmoved (h₃ q hq)
  have hlt := num_lt_of_split (f := fun p => adjN H p.1 p.2)
    (g := fun p => adjN H (swapAt i p.1) (swapAt i p.2)) (p := p) (suf := l₄) hx hy (l₁ ++ l₃) hpre
  rw [← hfull] at hlt
  exact absurd (g.lex i hi hp) (not_le.mpr hlt)

lemma sat_lexChain (g : Good n t a b H) {i : ℕ} (hi : i + 1 < n) (hp : i < t ↔ i + 1 < t) :
    ∀ (L : List (ℕ × ℕ)) (m : ℕ) (pre : List ℕ), (moved n i).drop m = L →
      (∀ p ∈ L, p.1 < n ∧ p.2 < n) →
      (pre = [] → m = 0) →
      (pre ≠ [] → ∃ m', m = m' + 1 ∧ pre = [nlit (var 13 i m')]) →
      ∀ c ∈ lexChain i L m pre, Sat (τ H) c := by
  have h10 := g.hn10
  intro L
  induction L with
  | nil => intro m pre _ _ _ _ c hc; simp [lexChain] at hc
  | cons p ps ih =>
    intro m pre hdrop hlt h0 h1 c hc
    obtain ⟨hp1, hp2⟩ := hlt p (by simp)
    have hs1 := swapAt_lt hi hp1
    have hs2 := swapAt_lt hi hp2
    have hget : (moved n i)[m]? = some p := by
      have h := congrArg (fun l : List (ℕ × ℕ) => l[0]?) hdrop
      simpa using h
    have hrest : ∀ c ∈ lexChain i ps (m + 1) [nlit (var 13 i m)], Sat (τ H) c := by
      apply ih
      · rw [← List.tail_drop, hdrop]; rfl
      · exact fun q hq => hlt q (List.mem_cons_of_mem _ hq)
      · intro h; simp at h
      · intro _; exact ⟨m, rfl, rfl⟩
    -- either the guard literal is true, or all earlier moved positions agree
    have guard : ∀ d : List ℕ, (∀ l ∈ pre, l ∈ d) →
        ((∀ q ∈ (moved n i).take m, Agree H i q) → Sat (τ H) d) → Sat (τ H) d := by
      intro d hsub k
      by_cases hpre : pre = []
      · exact k (by rw [h0 hpre]; simp)
      obtain ⟨m', hm, hpre'⟩ := h1 hpre
      by_cases hv : val H 13 i m'
      swap
      · exact sat_neg H (tag := 13) (x := i) (y := m') (hsub _ (by rw [hpre']; simp))
          (by omega) (by omega) hv
      refine k fun q hq => ?_
      obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq
      rw [List.length_take] at hj
      rw [List.getElem_take] at hjq
      refine hv j (by omega) q ?_
      rw [List.getElem?_eq_some_iff]
      exact ⟨by omega, hjq⟩
    have extend : (∀ q ∈ (moved n i).take m, Agree H i q) → Agree H i p → val H 13 i m := by
      intro hag hap k hk q hq
      rcases Nat.lt_or_ge k m with hk' | hk'
      · apply hag q
        have h2 : ((moved n i).take m)[k]? = some q := by
          rw [List.getElem?_take, ite_eq_left hk']; exact hq
        exact List.mem_of_getElem? h2
      · have : k = m := by omega
        subst this
        rw [hget] at hq
        cases hq
        exact hap
    simp only [lexChain, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · refine guard _ (fun l hl => List.mem_append_left _ hl) fun hag => ?_
      by_cases hx : adjN H p.1 p.2
      · exact sat_edge H (u := swapAt i p.1) (v := swapAt i p.2) (by simp) (by omega) (by omega)
          (first_diff H g hi hp hdrop hag hx)
      · exact sat_nedge H (u := p.1) (v := p.2) (by simp) (by omega) (by omega) hx
    · refine guard _ (fun l hl => List.mem_append_left _ hl) fun hag => ?_
      by_cases hx : adjN H p.1 p.2
      · refine sat_pos H (tag := 13) (x := i) (y := m) (by simp) (by omega) (by omega)
          (extend hag ?_)
        exact ⟨fun _ => first_diff H g hi hp hdrop hag hx, fun _ => hx⟩
      · exact sat_nedge H (u := p.1) (v := p.2) (by simp) (by omega) (by omega) hx
    · refine guard _ (fun l hl => List.mem_append_left _ hl) fun hag => ?_
      by_cases hy : adjN H (swapAt i p.1) (swapAt i p.2)
      · exact sat_edge H (u := swapAt i p.1) (v := swapAt i p.2) (by simp) (by omega) (by omega)
          hy
      · refine sat_pos H (tag := 13) (x := i) (y := m) (by simp) (by omega) (by omega)
          (extend hag ?_)
        exact ⟨fun hx => first_diff H g hi hp hdrop hag hx, fun h => absurd h hy⟩
    · exact hrest c hc

lemma sat_lex (g : Good n t a b H) : ∀ c ∈ lexClauses n t, Sat (τ H) c := by
  intro c hc
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
  rw [List.mem_filter, List.mem_range] at hi
  have hin : i + 1 < n := by omega
  have hp : i < t ↔ i + 1 < t := by
    have h := hi.2
    rw [beq_iff_eq, decide_eq_decide] at h
    exact h
  refine sat_lexChain H g hin hp _ 0 [] (by simp) ?_ (fun _ => rfl) (fun h => absurd rfl h) c hc
  intro p hpm
  exact mem_pairs (List.mem_filter.mp hpm).1

theorem sat_encode (g : Good n t a b H) : ∀ c ∈ encode n t a b, Sat (τ H) c := by
  classical
  intro c hc
  simp only [encode, List.mem_append] at hc
  rcases hc with ((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc
  · exact sat_tds H g c hc
  · exact sat_dom H g c hc
  · exact sat_deg H g c hc
  · exact sat_extreme H g c hc
  · exact sat_flags H g c hc
  · refine sat_atMost H g (by omega) (isoSet H) (fun v hv h => ?_) g.iso c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, h⟩
  · refine sat_atMost H g (by omega) (oneSet H) (fun v hv h => ?_) g.one c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, h⟩
  · exact sat_lex H g c hc

end Wowii402
