import Mathlib
import Definitions.Def_ViscosityPPDE_Comparison_Perron
import Definitions.Def_ViscosityPPDE_Comparison_Standing

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

open ViscosityPPDE.Comparison

namespace Gc7Ex25

lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Set.Iic T) := by
  have : Set.Iic T = Set.Icc 0 T := by
    ext x; simp
  rw [this]; exact isCompact_Icc

lemma path_unif {d : ℕ} {T t : ℝ≥0} (ω : Omega d T t) :
    ∀ ε > 0, ∃ δ > 0, ∀ a b : ℝ≥0, a ≤ T → b ≤ T → dist a b < δ → ‖ω.1 a - ω.1 b‖ < ε := by
  have hu : UniformContinuousOn ω.1 (Set.Iic T) :=
    (isCompact_Iic_nnreal T).uniformContinuousOn_of_continuous ω.2.1.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨δ, hδ, fun a b ha hb hab => ?_⟩
  have := h a ha b hb hab
  rwa [dist_eq_norm] at this

lemma dist_min_le (a b ρ : ℝ≥0) : dist (min a ρ) (min b ρ) ≤ dist a b := by
  rw [NNReal.dist_eq, NNReal.dist_eq]
  have h := abs_min_sub_min_le_max (a : ℝ) ρ b ρ
  simp only [sub_self, abs_zero] at h
  push_cast
  exact h.trans (le_of_eq (max_eq_left (abs_nonneg _)))

lemma time_cont {d : ℕ} {T : ℝ≥0} {u : ℝ≥0 → Omega d T 0 → ℝ} (hu : IsC0 T 0 u)
    (ω : Omega d T 0) : ContinuousOn (fun r => u r ω) (Set.Iic T) := by
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  obtain ⟨δ, hδ, hδu⟩ := hu.2 r ω (zero_le) hr ε hε
  obtain ⟨δ1, hδ1, h1⟩ := path_unif ω (δ / 2) (by linarith)
  refine ⟨min (δ / 2) δ1, lt_min (by linarith) hδ1, fun r' hr' hd => ?_⟩
  have hd1 : dist r' r < δ / 2 := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : dist r' r < δ1 := lt_of_lt_of_le hd (min_le_right _ _)
  have hr'T : r' ≤ T := hr'
  have hrT : r ≤ T := hr
  have key : DInfLt T r ω.1 r' ω.1 δ := by
    unfold DInfLt
    refine ⟨δ / 2, ?_, fun ρ _ => ?_⟩
    · rw [NNReal.dist_eq] at hd1
      rw [abs_sub_comm]; linarith
    · have := h1 (min r ρ) (min r' ρ) ((min_le_left _ _).trans hrT)
        ((min_le_left _ _).trans hr'T)
        ((dist_min_le _ _ _).trans_lt (by rw [dist_comm]; exact hd2))
      exact this.le
  have := hδu r' ω (zero_le) hr'T key
  rw [Real.dist_eq, abs_sub_comm]; exact this

lemma hit_le_T {d : ℕ} {T : ℝ≥0} (u : ℝ≥0 → Omega d T 0 → ℝ) (c : ℝ) (ω : Omega d T 0) :
    hitTime T u c ω ≤ T := by
  unfold hitTime; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

lemma hit_le_iff {d : ℕ} {T : ℝ≥0} {u : ℝ≥0 → Omega d T 0 → ℝ} (hu : IsC0 T 0 u) (c : ℝ)
    (ω : Omega d T 0) {s : ℝ≥0} (hs : s < T) :
    hitTime T u c ω ≤ s ↔ ∃ r ≤ s, c ≤ u r ω := by
  have hclosed : IsClosed {r | r ≤ T ∧ c ≤ u r ω} := by
    have := (time_cont hu ω).preimage_isClosed_of_isClosed isClosed_Iic (isClosed_Ici (a := c))
    exact this
  unfold hitTime
  split_ifs with h
  · constructor
    · intro hle
      have h1 : sInf {r | r ≤ T ∧ c ≤ u r ω} ≤ s := by
        rcases min_le_iff.1 hle with h2 | h2
        · exact h2
        · exact absurd h2 (not_le.2 hs)
      have hne : ({r | r ≤ T ∧ c ≤ u r ω} : Set ℝ≥0).Nonempty := by
        obtain ⟨r, hr⟩ := h; exact ⟨r, hr⟩
      have hmem := hclosed.csInf_mem hne (OrderBot.bddBelow _)
      exact ⟨_, h1, hmem.2⟩
    · rintro ⟨r, hrs, hr⟩
      have : sInf {r | r ≤ T ∧ c ≤ u r ω} ≤ r :=
        csInf_le (OrderBot.bddBelow _) ⟨hrs.trans hs.le, hr⟩
      exact (min_le_left _ _).trans (this.trans hrs)
  · constructor
    · intro hle; exact absurd hle (not_le.2 hs)
    · rintro ⟨r, hrs, hr⟩
      exact absurd ⟨r, hrs.trans hs.le, hr⟩ h

lemma adapted_u {d : ℕ} {T : ℝ≥0} {u : ℝ≥0 → Omega d T 0 → ℝ} (hu : IsC0 T 0 u) {r s : ℝ≥0}
    (hr : r ≤ T) (hrs : r ≤ s) : Measurable[filt d T 0 s] (fun ω => u r ω) := by
  have h : StronglyMeasurable[filt d T 0 r] (fun ω => u (clampT T 0 r) ω) :=
    IsStronglyProgressive.stronglyAdapted hu.1 r
  have hc : clampT T 0 r = r := by
    unfold clampT; rw [min_eq_left hr]; exact max_eq_right (zero_le)
  rw [hc] at h
  exact (h.mono ((filt d T 0).mono hrs)).measurable

lemma meas_exists {d : ℕ} {T : ℝ≥0} {u : ℝ≥0 → Omega d T 0 → ℝ} (hu : IsC0 T 0 u) (c : ℝ)
    {s : ℝ≥0} (hs : s ≤ T) :
    MeasurableSet[filt d T 0 s] {ω | ∃ r ≤ s, c ≤ u r ω} := by
  let tq : ℚ → ℝ≥0 := fun q => min (Real.toNNReal q) s
  have htq : ∀ q, tq q ≤ s := fun q => min_le_right _ _
  have heq : {ω | ∃ r ≤ s, c ≤ u r ω} =
      ⋂ n : ℕ, ⋃ q : ℚ, {ω | c - 1 / ((n : ℝ) + 1) < u (tq q) ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨r, hrs, hr⟩ n
      have hcont := time_cont hu ω
      rw [Metric.continuousOn_iff] at hcont
      obtain ⟨δ, hδ, hδc⟩ := hcont r (hrs.trans hs) (1 / ((n:ℝ) + 1)) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (r : ℝ) - δ < r by linarith)
      refine ⟨q, ?_⟩
      have hle : Real.toNNReal q ≤ r := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hq2.le
      have htq_eq : tq q = Real.toNNReal q := min_eq_left (hle.trans hrs)
      rw [htq_eq]
      have hd : dist (Real.toNNReal q) r < δ := by
        rw [NNReal.dist_eq, Real.coe_toNNReal']
        rw [abs_lt]; constructor
        · have := le_max_left (q:ℝ) 0; linarith
        · have : max (q:ℝ) 0 ≤ r := max_le hq2.le r.2; linarith
      have := hδc (Real.toNNReal q) (hle.trans (hrs.trans hs)) hd
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
    · intro h
      by_contra hne
      push_neg at hne
      have hK : IsCompact (Set.Iic s) := isCompact_Iic_nnreal s
      obtain ⟨r0, hr0, hmax⟩ := hK.exists_isMaxOn ⟨0, (zero_le : (0:ℝ≥0) ≤ s)⟩
        ((time_cont hu ω).mono (Set.Iic_subset_Iic.2 hs))
      have hlt : u r0 ω < c := hne r0 hr0
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      obtain ⟨q, hq⟩ := h n
      have := isMaxOn_iff.1 hmax _ (htq q)
      linarith
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  exact measurableSet_lt measurable_const (adapted_u hu ((htq q).trans hs) (htq q))

lemma open_part {d : ℕ} {T : ℝ≥0} {u : ℝ≥0 → Omega d T 0 → ℝ} (hu : IsC0 T 0 u) (c : ℝ)
    {s : ℝ≥0} (hs : s ≤ T) (ω : Omega d T 0) (hω : ∀ r ≤ s, u r ω < c) :
    ∃ η > 0, ∀ ω' : Omega d T 0, SupNormLt T (ω'.1 - ω.1) η → ∀ r ≤ s, u r ω' < c := by
  by_contra hcon
  push_neg at hcon
  have hc' : ∀ n : ℕ, ∃ ω' : Omega d T 0, ∃ r : ℝ≥0,
      SupNormLt T (ω'.1 - ω.1) (1 / ((n:ℝ) + 1)) ∧ r ≤ s ∧ c ≤ u r ω' := by
    intro n
    obtain ⟨ω', h1, r, h2, h3⟩ := hcon (1 / ((n:ℝ)+1)) (by positivity)
    exact ⟨ω', r, h1, h2, h3⟩
  choose ωs rs hsn hrs hcs using hc'
  obtain ⟨r0, hr0, φ, hφ, hlim⟩ := (isCompact_Iic_nnreal s).tendsto_subseq (x := rs) hrs
  have hr0s : r0 ≤ s := hr0
  have hr0T : r0 ≤ T := hr0s.trans hs
  obtain ⟨δ, hδ, hδu⟩ := hu.2 r0 ω (zero_le) hr0T (c - u r0 ω) (sub_pos.2 (hω r0 hr0s))
  obtain ⟨δ1, hδ1, h1⟩ := path_unif ω (δ / 4) (by linarith)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N1, hN1⟩ := hlim (min (δ / 4) δ1) (lt_min (by linarith) hδ1)
  obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (show (0:ℝ) < δ / 4 by linarith)
  have hn1 := hN1 (max N1 N2) (le_max_left _ _)
  have hφn : max N1 N2 ≤ φ (max N1 N2) := hφ.id_le _
  have hN2' : 1 / ((φ (max N1 N2) : ℝ) + 1) < δ / 4 := by
    have : (N2 : ℝ) ≤ φ (max N1 N2) := by exact_mod_cast (le_max_right N1 N2).trans hφn
    calc 1 / ((φ (max N1 N2) : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity); linarith
      _ < δ / 4 := hN2
  set m := φ (max N1 N2) with hm
  obtain ⟨c', hc'lt, hc'b⟩ := hsn m
  have hd1 : dist (rs m) r0 < δ / 4 := lt_of_lt_of_le hn1 (min_le_left _ _)
  have hd2 : dist (rs m) r0 < δ1 := lt_of_lt_of_le hn1 (min_le_right _ _)
  have hrsT : rs m ≤ T := (hrs m).trans hs
  have key : DInfLt T r0 ω.1 (rs m) (ωs m).1 δ := by
    unfold DInfLt
    refine ⟨δ / 2, ?_, fun ρ _ => ?_⟩
    · rw [NNReal.dist_eq] at hd1
      rw [abs_sub_comm]; linarith
    · have e1 : ‖ω.1 (min r0 ρ) - ω.1 (min (rs m) ρ)‖ < δ / 4 :=
        h1 _ _ ((min_le_left _ _).trans hr0T) ((min_le_left _ _).trans hrsT)
          ((dist_min_le _ _ _).trans_lt (by rw [dist_comm]; exact hd2))
      have e2 : ‖(ωs m).1 (min (rs m) ρ) - ω.1 (min (rs m) ρ)‖ ≤ c' :=
        hc'b _ ((min_le_left _ _).trans hrsT)
      have e3 := norm_sub_le_norm_sub_add_norm_sub (ω.1 (min r0 ρ)) (ω.1 (min (rs m) ρ))
        ((ωs m).1 (min (rs m) ρ))
      rw [norm_sub_rev (ω.1 (min (rs m) ρ))] at e3
      linarith
  have := hδu (rs m) (ωs m) (zero_le) hrsT key
  have h3 := hcs m
  rw [abs_lt] at this
  linarith [this.1, this.2]

end Gc7Ex25

open Gc7Ex25 in
theorem solution {d : ℕ} {T : ℝ≥0} (u : ℝ≥0 → Omega d T 0 → ℝ) (hu : IsC0 T 0 u)
    (c : ℝ) : IsStopT T 0 (hitTime T u c) := by
  unfold IsStopT IsStop
  refine ⟨⟨fun ω => ⟨zero_le, hit_le_T u c ω⟩, fun s => ?_⟩, ?_⟩
  · by_cases hs : s < T
    · have : {ω | hitTime T u c ω ≤ s} = {ω | ∃ r ≤ s, c ≤ u r ω} := by
        ext ω; exact hit_le_iff hu c ω hs
      rw [this]; exact meas_exists hu c hs.le
    · have : {ω | hitTime T u c ω ≤ s} = Set.univ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact (hit_le_T u c ω).trans (not_lt.1 hs)
      rw [this]; exact MeasurableSet.univ
  · intro s _ hsT ω hω
    have hω' : ∀ r ≤ s, u r ω < c := by
      intro r hr
      by_contra h
      push_neg at h
      exact absurd ((hit_le_iff hu c ω hsT).2 ⟨r, hr, h⟩) (not_le.2 hω)
    obtain ⟨η, hη, hη'⟩ := open_part hu c hsT.le ω hω'
    refine ⟨η, hη, fun ω' hω'' => ?_⟩
    by_contra h
    push_neg at h
    obtain ⟨r, hr, hcr⟩ := (hit_le_iff hu c ω' hsT).1 h
    exact absurd (hη' ω' hω'' r hr) (not_lt.2 hcr)
