import Mathlib
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra
import Theorems.Thm_Moise_schoenflies_2d_disk
import Theorems.Thm_JordanCurve_jordan_curve_theorem
import Theorems.Thm_Moise_abstractComplex_realization
import Theorems.Thm_Moise_manifold2_locally_finite_chart_cover
import Theorems.Thm_Moise_manifoldBoundary_chart_invariant

section RadoPart1
open Set Metric Topology Filter

namespace Rado

section arcs
variable {X : Type*} [MetricSpace X]

/-- closed sets whose gaps have endpoints identified by `g` -/
def Red (g : ℝ → X) (C : Set ℝ) : Prop :=
  IsClosed C ∧ C ⊆ Icc 0 1 ∧ (0:ℝ) ∈ C ∧ (1:ℝ) ∈ C ∧
  ∀ s ∈ C, ∀ t ∈ C, s < t → (∀ u ∈ Ioo s t, u ∉ C) → g s = g t

lemma red_sInter (g : ℝ → X) (hg : Continuous g) (c : Set (Set ℝ)) (hc : ∀ C ∈ c, Red g C)
    (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : Red g (⋂₀ c) := by
  obtain ⟨C0, hC0⟩ := hne
  refine ⟨isClosed_sInter fun C hC => (hc C hC).1, fun x hx => (hc C0 hC0).2.1 (hx C0 hC0),
    fun C hC => (hc C hC).2.2.1, fun C hC => (hc C hC).2.2.2.1, ?_⟩
  intro s hs t ht hst hgap
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuous_iff.1 hg s (ε/2) (by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuous_iff.1 hg t (ε/2) (by positivity)
  obtain ⟨δ, hδ, hd1, hd2, hd3⟩ : ∃ δ > 0, δ < δ1 ∧ δ < δ2 ∧ 2 * δ < t - s := by
    refine ⟨min (min (δ1/2) (δ2/2)) ((t-s)/3), by
      have : 0 < t - s := by linarith
      positivity, ?_, ?_, ?_⟩
    · have := min_le_left (min (δ1/2) (δ2/2)) ((t-s)/3)
      have := min_le_left (δ1/2) (δ2/2); linarith
    · have := min_le_left (min (δ1/2) (δ2/2)) ((t-s)/3)
      have := min_le_right (δ1/2) (δ2/2); linarith
    · have := min_le_right (min (δ1/2) (δ2/2)) ((t-s)/3)
      linarith
  have : Nonempty c := ⟨⟨C0, hC0⟩⟩
  have key : ∃ C : c, Icc (s+δ) (t-δ) ∩ (C : Set ℝ) = ∅ := by
    refine (isCompact_Icc).elim_directed_family_closed (fun C : c => (C : Set ℝ))
      (fun C => (hc _ C.2).1) ?_ ?_
    · rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx1, hx2⟩
      refine hgap x ⟨by linarith [hx1.1], by linarith [hx1.2]⟩ ?_
      intro C hC
      exact (Set.mem_iInter.1 hx2) ⟨C, hC⟩
    · intro C D
      rcases hch.total C.2 D.2 with h | h
      · exact ⟨C, subset_rfl, h⟩
      · exact ⟨D, h, subset_rfl⟩
  obtain ⟨⟨C, hC⟩, hCe⟩ := key
  have hR := hc C hC
  obtain ⟨s', hs'⟩ := (isCompact_Icc.inter_left hR.1 : IsCompact (C ∩ Icc s (s+δ))).exists_isGreatest
    ⟨s, hs C hC, le_rfl, by linarith⟩
  obtain ⟨t', ht'⟩ := (isCompact_Icc.inter_left hR.1 : IsCompact (C ∩ Icc (t-δ) t)).exists_isLeast
    ⟨t, ht C hC, by linarith, le_rfl⟩
  have e : g s' = g t' := by
    refine hR.2.2.2.2 s' hs'.1.1 t' ht'.1.1 (by linarith [hs'.1.2.2, ht'.1.2.1]) ?_
    intro u hu huC
    by_cases h1 : u ≤ s + δ
    · have := hs'.2 ⟨huC, by linarith [hs'.1.2.1, hu.1], h1⟩
      linarith [hu.1]
    · by_cases h2 : t - δ ≤ u
      · have := ht'.2 ⟨huC, h2, by linarith [ht'.1.2.2, hu.2]⟩
        linarith [hu.2]
      · have : u ∈ Icc (s+δ) (t-δ) ∩ C := ⟨⟨by linarith, by linarith⟩, huC⟩
        rw [hCe] at this; exact this
  have d1 := h1 s' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs'.1.2.1, hs'.1.2.2])
  have d2 := h2 t' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht'.1.2.1, ht'.1.2.2])
  calc dist (g s) (g t) ≤ dist (g s) (g s') + dist (g s') (g t) := dist_triangle _ _ _
    _ = dist (g s') (g s) + dist (g t') (g t) := by rw [dist_comm (g s), e]
    _ ≤ ε := by linarith

lemma exists_min_red (g : ℝ → X) (hg : Continuous g) :
    ∃ C, Red g C ∧ ∀ p ∈ C, ∀ q ∈ C, p < q → g p = g q → ∀ u ∈ Ioo p q, u ∉ C := by
  have h0 : Red g (Icc 0 1) := by
    refine ⟨isClosed_Icc, subset_rfl, by simp, by simp, ?_⟩
    intro s hs t ht hst h
    exact absurd ⟨by linarith [hs.1], by linarith [ht.2]⟩
      (h ((s+t)/2) ⟨by linarith, by linarith⟩)
  obtain ⟨C, -, hC⟩ := zorn_superset_nonempty {C | Red g C}
    (fun c hc hch hne => ⟨⋂₀ c, red_sInter g hg c hc hch hne, fun s hs => sInter_subset_of_mem hs⟩)
    _ h0
  refine ⟨C, hC.1, ?_⟩
  intro p hp q hq hpq he u hu huC
  have hR : Red g C := hC.1
  have : Red g (C \ Ioo p q) := by
    refine ⟨hR.1.sdiff isOpen_Ioo, fun x hx => hR.2.1 hx.1, ⟨hR.2.2.1, ?_⟩, ⟨hR.2.2.2.1, ?_⟩, ?_⟩
    · intro h; linarith [h.1, (hR.2.1 hp).1]
    · intro h; linarith [h.2, (hR.2.1 hq).2]
    · intro s hs t ht hst hgap
      by_cases hh : ∃ v ∈ Ioo s t, v ∈ C
      · obtain ⟨v, hv, hvC⟩ := hh
        have hv2 : v ∈ Ioo p q := by
          by_contra h; exact hgap v hv ⟨hvC, h⟩
        have h1 : ¬ (p ∈ Ioo s t) := fun h => hgap p h ⟨hp, fun h => lt_irrefl _ h.1⟩
        have h2 : ¬ (q ∈ Ioo s t) := fun h => hgap q h ⟨hq, fun h => lt_irrefl _ h.2⟩
        have e1 : s = p := by
          apply le_antisymm
          · by_contra h
            push Not at h
            exact hs.2 ⟨h, by linarith [hv.1, hv2.2]⟩
          · by_contra h
            push Not at h
            exact h1 ⟨h, by linarith [hv.2, hv2.1]⟩
        have e2 : t = q := by
          apply le_antisymm
          · by_contra h
            push Not at h
            exact h2 ⟨by linarith [hv.1, hv2.2], h⟩
          · by_contra h
            push Not at h
            exact ht.2 ⟨by linarith [hv.2, hv2.1], h⟩
        rw [e1, e2, he]
      · push Not at hh
        exact hR.2.2.2.2 s hs.1 t ht.1 hst hh
  have h3 := hC.2 this (fun x hx => hx.1) huC
  exact h3.2 hu

/-- a "light" reparametrised path -/
lemma exists_light (g : ℝ → X) (hg : Continuous g) :
    ∃ h : ℝ → X, Continuous h ∧ h 0 = g 0 ∧ h 1 = g 1 ∧ range h ⊆ g '' Icc 0 1 ∧
      ∀ s t, s ≤ t → h s = h t → ∀ u ∈ Icc s t, h u = h s := by
  obtain ⟨C, hR, hC⟩ := exists_min_red g hg
  have hCc : IsCompact C := isCompact_Icc.of_isClosed_subset hR.1 hR.2.1
  have hL : ∀ t : ℝ, ∃ l, 0 ≤ t → IsGreatest (C ∩ Iic t) l := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨l, hl⟩ := (hCc.inter_right isClosed_Iic : IsCompact (C ∩ Iic t)).exists_isGreatest
        ⟨0, hR.2.2.1, ht⟩
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose L hL using hL
  let p : ℝ → ℝ := fun t => max 0 (min t 1)
  have hpc : Continuous p := by fun_prop
  have hp0 : ∀ t, 0 ≤ p t := fun t => le_max_left _ _
  have hp1 : ∀ t, p t ≤ 1 := fun t => max_le (by norm_num) (min_le_right _ _)
  have hpm : Monotone p := fun s t h => max_le_max le_rfl (min_le_min h le_rfl)
  have hLC : ∀ t, L (p t) ∈ C := fun t => (hL _ (hp0 t)).1.1
  have hLm : ∀ s t, s ≤ t → L (p s) ≤ L (p t) := fun s t h =>
    (hL _ (hp0 t)).2 ⟨hLC s, le_trans (hL _ (hp0 s)).1.2 (hpm h)⟩
  have hfix : ∀ c ∈ C, L c = c := fun c hc =>
    le_antisymm (hL c (hR.2.1 hc).1).1.2 ((hL c (hR.2.1 hc).1).2 ⟨hc, mem_Iic.2 le_rfl⟩)
  -- modulus
  have hmod : ∀ s t, s ≤ t → L (p s) = L (p t) ∨
      ∃ a b, p s ≤ a ∧ a ≤ b ∧ b ≤ p t ∧ g (L (p s)) = g a ∧ g (L (p t)) = g b := by
    intro s t hst
    by_cases he : L (p s) = L (p t)
    · exact Or.inl he
    right
    have h1 : p s < L (p t) := by
      by_contra h
      push Not at h
      exact he (le_antisymm (hLm s t hst) ((hL _ (hp0 s)).2 ⟨hLC t, h⟩))
    obtain ⟨a, ha⟩ := (hCc.inter_right isClosed_Ici : IsCompact (C ∩ Ici (p s))).exists_isLeast
      ⟨L (p t), hLC t, h1.le⟩
    refine ⟨a, L (p t), ha.1.2, ha.2 ⟨hLC t, h1.le⟩, (hL _ (hp0 t)).1.2, ?_, rfl⟩
    have h2 : L (p s) ≤ a := le_trans (hL _ (hp0 s)).1.2 ha.1.2
    rcases h2.eq_or_lt with h2 | h2
    · rw [h2]
    · refine hR.2.2.2.2 _ (hLC s) _ ha.1.1 h2 ?_
      intro u hu huC
      by_cases h3 : u ≤ p s
      · linarith [(hL _ (hp0 s)).2 ⟨huC, h3⟩, hu.1]
      · push Not at h3
        linarith [ha.2 ⟨huC, h3.le⟩, hu.2]
  refine ⟨fun t => g (L (p t)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Metric.continuous_iff]
    intro t ε hε
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Icc (0:ℝ) 1))
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨δ, hδ, hu⟩ := hu ε hε
    obtain ⟨δ', hδ', hpu⟩ := Metric.continuous_iff.1 hpc t δ hδ
    refine ⟨δ', hδ', fun s hs => ?_⟩
    have hd := hpu s hs
    rw [Real.dist_eq, abs_lt] at hd
    rcases le_total s t with h | h
    · rcases hmod s t h with e | ⟨a, b, h1, h2, h3, h4, h5⟩
      · simp only [e, dist_self]; exact hε
      · simp only [h4, h5]
        refine hu a ⟨(hp0 s).trans h1, (h2.trans h3).trans (hp1 t)⟩ b
          ⟨((hp0 s).trans h1).trans h2, h3.trans (hp1 t)⟩ ?_
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · rcases hmod t s h with e | ⟨a, b, h1, h2, h3, h4, h5⟩
      · simp only [e, dist_self]; exact hε
      · simp only [h4, h5]
        rw [dist_comm]
        refine hu a ⟨(hp0 t).trans h1, (h2.trans h3).trans (hp1 s)⟩ b
          ⟨((hp0 t).trans h1).trans h2, h3.trans (hp1 s)⟩ ?_
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · have : p 0 = 0 := by simp [p]
    simp only [this, hfix 0 hR.2.2.1]
  · have : p 1 = 1 := by simp [p]
    simp only [this, hfix 1 hR.2.2.2.1]
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, hR.2.1 (hLC t), rfl⟩
  · intro s t hst he u hu
    have h1 := hLm s u hu.1
    have h2 := hLm u t hu.2
    by_cases h3 : L (p s) < L (p t)
    · have := hC _ (hLC s) _ (hLC t) h3 he (L (p u))
      by_cases h4 : L (p u) = L (p s)
      · simp only [h4]
      · by_cases h5 : L (p u) = L (p t)
        · simp only [h5]; exact he.symm
        · exact absurd (hLC u) (this ⟨lt_of_le_of_ne h1 (Ne.symm h4), lt_of_le_of_ne h2 h5⟩)
    · have : L (p u) = L (p s) := by linarith
      simp only [this]

lemma exists_gauge (h : ℝ → X) (hh : Continuous h)
    (hl : ∀ s t, s ≤ t → h s = h t → ∀ u ∈ Icc s t, h u = h s) :
    ∃ m : ℝ → ℝ, Continuous m ∧ (∀ s t, 0 ≤ s → s ≤ t → m s ≤ m t) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → (m s = m t ↔ h s = h t) := by
  let f : ℝ → ℝ → ℝ → ℝ := fun a t s => min 1 (dist (h (max a (min s t))) (h a))
  have hf0 : ∀ a t s, 0 ≤ f a t s := fun a t s => le_min zero_le_one dist_nonneg
  have hf1 : ∀ a t s, f a t s ≤ 1 := fun a t s => min_le_left _ _
  let M : ℝ → ℝ → ℝ := fun a t => sSup (f a t '' Icc 0 1)
  have hbd : ∀ a t, BddAbove (f a t '' Icc 0 1) := fun a t => ⟨1, by rintro _ ⟨s, -, rfl⟩; exact hf1 a t s⟩
  have hneI : (Icc (0:ℝ) 1).Nonempty := ⟨0, by simp⟩
  have hMc : ∀ a, Continuous (M a) := by
    intro a
    refine IsCompact.continuous_sSup isCompact_Icc ?_
    show Continuous fun q : ℝ × ℝ => min 1 (dist (h (max a (min q.2 q.1))) (h a))
    fun_prop
  have hM0 : ∀ a t, 0 ≤ M a t := fun a t =>
    le_csSup_of_le (hbd a t) ⟨0, by simp, rfl⟩ (hf0 a t 0)
  have hM1 : ∀ a t, M a t ≤ 1 := fun a t => csSup_le (hneI.image _) (by rintro _ ⟨s, -, rfl⟩; exact hf1 a t s)
  have hMm : ∀ a s t, 0 ≤ s → s ≤ t → M a s ≤ M a t := by
    intro a s t hs hst
    refine csSup_le (hneI.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_csSup (hbd a t) ⟨min u s, ⟨le_min hu.1 hs, (min_le_left _ _).trans hu.2⟩, ?_⟩
    simp only [f]
    rw [min_eq_left ((min_le_right u s).trans hst)]
  let q : ℕ → ℝ := TopologicalSpace.denseSeq ℝ
  have hsum : ∀ t, Summable fun n => (1/2:ℝ)^n * M (q n) t := fun t =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hM0 _ _))
      (fun n => mul_le_of_le_one_right (by positivity) (hM1 _ _)) summable_geometric_two
  refine ⟨fun t => ∑' n, (1/2:ℝ)^n * M (q n) t, ?_, ?_, ?_⟩
  · refine continuous_tsum (u := fun n => (1/2:ℝ)^n) (fun n => continuous_const.mul (hMc _))
      summable_geometric_two ?_
    intro n t
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hM0 _ _))]
    exact mul_le_of_le_one_right (by positivity) (hM1 _ _)
  · intro s t hs hst
    exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hMm _ _ _ hs hst) (by positivity))
      (hsum s) (hsum t)
  · intro s t hs hst ht1
    constructor
    · intro he
      by_contra hne
      have hst' : s < t := lt_of_le_of_ne hst (fun e => hne (by rw [e]))
      -- find a rational point
      obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, s < q n ∧ q n < t ∧ h (q n) ≠ h t := by
        have ho : IsOpen {a | h a ≠ h t} := isOpen_ne_fun hh continuous_const
        have hcl : s ∈ closure (Ioo s t) := by
          rw [closure_Ioo hst'.ne]; exact ⟨le_rfl, hst⟩
        obtain ⟨a, ha1, ha2⟩ := mem_closure_iff.1 hcl _ ho hne
        obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open
          (ho.inter isOpen_Ioo) ⟨a, ha1, ha2⟩
        exact ⟨n, hn.2.1, hn.2.2, hn.1⟩
      have h1 : M (q n) s < M (q n) t := by
        have e1 : M (q n) s = 0 := by
          refine le_antisymm (csSup_le (hneI.image _) ?_) (hM0 _ _)
          rintro _ ⟨u, hu, rfl⟩
          simp only [f]
          rw [max_eq_left ((min_le_right u s).trans hn1.le), dist_self]
          simp
        rw [e1]
        refine lt_of_lt_of_le ?_ (le_csSup (hbd (q n) t) ⟨t, ⟨hs.trans hst, ht1⟩, rfl⟩)
        simp only [f]
        rw [min_self, max_eq_right hn2.le]
        exact lt_min one_pos (dist_pos.2 (Ne.symm hn3))
      have := Summable.tsum_lt_tsum (i := n)
        (fun n => mul_le_mul_of_nonneg_left (hMm (q n) _ _ hs hst) (by positivity : (0:ℝ) ≤ (1/2)^n))
        (mul_lt_mul_of_pos_left h1 (by positivity)) (hsum s) (hsum t)
      exact absurd he this.ne
    · intro he
      refine tsum_congr fun n => ?_
      congr 1
      refine le_antisymm (hMm _ _ _ hs hst) (csSup_le (hneI.image _) ?_)
      rintro _ ⟨u, hu, rfl⟩
      have hc := hl s t hst he
      set a := q n
      by_cases h1 : max a (min u t) ≤ s
      · refine le_csSup (hbd a s) ⟨min u t, ⟨le_min hu.1 (hs.trans hst), (min_le_left _ _).trans hu.2⟩, ?_⟩
        simp only [f]
        rw [min_eq_left ((le_max_right _ _).trans h1)]
      · push Not at h1
        by_cases h2 : a ≤ s
        · refine le_csSup (hbd a s) ⟨s, ⟨hs, hst.trans ht1⟩, ?_⟩
          simp only [f]
          rw [min_self, max_eq_right h2, hc (max a (min u t)) ⟨h1.le, max_le (h2.trans hst) (min_le_right _ _)⟩]
        · push Not at h2
          have h3 : f a t u ≤ 0 := by
            simp only [f]
            by_cases h4 : a ≤ t
            · rw [hc (max a (min u t)) ⟨h1.le, max_le h4 (min_le_right _ _)⟩, hc a ⟨h2.le, h4⟩, dist_self]
              simp
            · push Not at h4
              rw [max_eq_left ((min_le_right u t).trans h4.le), dist_self]; simp
          exact h3.trans (hM0 _ _)

/-- a path contains an arc with the same end points -/
theorem exists_arc (g : ℝ → X) (hg : ContinuousOn g (Icc 0 1)) (hne : g 0 ≠ g 1) :
    ∃ A : ℝ → X, ContinuousOn A (Icc 0 1) ∧ InjOn A (Icc 0 1) ∧ A 0 = g 0 ∧ A 1 = g 1 ∧
      A '' Icc 0 1 ⊆ g '' Icc 0 1 := by
  let g' : ℝ → X := fun t => g (max 0 (min t 1))
  have hg' : Continuous g' := by
    refine hg.comp_continuous (by fun_prop) fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  obtain ⟨h, hh, h0, h1, hr, hl⟩ := exists_light g' hg'
  have hrg : g' '' Icc 0 1 ⊆ g '' Icc 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rfl⟩
  have e0 : g' 0 = g 0 := by simp [g']
  have e1 : g' 1 = g 1 := by simp [g']
  rw [e0] at h0; rw [e1] at h1
  obtain ⟨m, hm, hmm, hmi⟩ := exists_gauge h hh hl
  have h01 : m 0 < m 1 := lt_of_le_of_ne (hmm 0 1 le_rfl zero_le_one) fun e =>
    hne (by rw [← h0, ← h1]; exact (hmi 0 1 le_rfl zero_le_one le_rfl).1 e)
  have hmi' : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, (m s = m t ↔ h s = h t) := by
    intro s hs t ht
    rcases le_total s t with hst | hst
    · exact hmi s t hs.1 hst ht.2
    · rw [eq_comm, hmi t s ht.1 hst hs.2, eq_comm]
  let φ : ℝ → ℝ := fun t => (m t - m 0) / (m 1 - m 0)
  have hφ : Continuous φ := by
    have : m 1 - m 0 ≠ 0 := by linarith
    fun_prop
  have hd : 0 < m 1 - m 0 := by linarith
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ, hd.ne']
  have hφi : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, (φ s = φ t ↔ h s = h t) := by
    intro s hs t ht
    rw [← hmi' s hs t ht]
    simp only [φ]
    rw [div_left_inj' hd.ne', sub_left_inj]
  have hsurj : ∀ y ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, φ t = y := by
    intro y hy
    have := intermediate_value_Icc (zero_le_one (α := ℝ)) hφ.continuousOn
    rw [hφ0, hφ1] at this
    exact this hy
  have hr' : ∀ y, ∃ t, y ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 ∧ φ t = y := by
    intro y
    by_cases hy : y ∈ Icc (0:ℝ) 1
    · obtain ⟨t, ht⟩ := hsurj y hy; exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose r hr' using hr'
  refine ⟨fun y => h (r y), ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_isClosed]
    intro K hK
    refine ⟨φ '' (h ⁻¹' K ∩ Icc 0 1), ((isCompact_Icc.inter_left (hK.preimage hh)).image hφ).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨h2, hy⟩
      exact ⟨⟨r y, ⟨h2, (hr' y hy).1⟩, (hr' y hy).2⟩, hy⟩
    · rintro ⟨⟨t, ⟨htK, ht⟩, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      have := (hφi _ (hr' _ hy).1 t ht).1 (hr' _ hy).2
      show h (r (φ t)) ∈ K
      rw [this]; exact htK
  · intro y hy z hz e
    have := (hφi _ (hr' _ hy).1 _ (hr' _ hz).1).2 e
    rwa [(hr' _ hy).2, (hr' _ hz).2] at this
  · have h2 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    show h (r 0) = g 0
    rw [← h0]
    exact (hφi _ (hr' _ h2).1 0 h2).1 (by rw [(hr' _ h2).2, hφ0])
  · have h2 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    show h (r 1) = g 1
    rw [← h1]
    exact (hφi _ (hr' _ h2).1 1 h2).1 (by rw [(hr' _ h2).2, hφ1])
  · rintro _ ⟨y, -, rfl⟩
    exact hrg (hr ⟨r y, rfl⟩)

end arcs
end Rado

end RadoPart1

section RadoPart2
open Set Metric Topology Filter

namespace Rado

abbrev Q2 := Fin 2 → ℝ
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- a closed disk with open interior -/
structure IsFace {M : Type*} [TopologicalSpace M] (θ : Q2 → M) : Prop where
  cont : ContinuousOn θ (closedBall 0 1)
  inj : InjOn θ (closedBall 0 1)
  op : IsOpen (θ '' ball 0 1)

lemma exists_model : ∃ h : Q2 ≃ₜ E2, h '' ball 0 1 = ball 0 1 ∧ h '' closedBall 0 1 = closedBall 0 1 ∧
    h '' sphere 0 1 = sphere 0 1 := by
  let L : Q2 ≃L[ℝ] E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hc : Convex ℝ (L '' closedBall 0 1) := (convex_closedBall 0 1).is_linear_image L.toLinearMap.isLinear
  have hLh : ∀ s, L.toHomeomorph '' s = L '' s := fun s => rfl
  have hi : interior (L '' closedBall 0 1) = L '' ball 0 1 := by
    rw [← hLh, ← L.toHomeomorph.image_interior, interior_closedBall _ one_ne_zero, hLh]
  have hcl : closure (L '' closedBall 0 1) = L '' closedBall 0 1 := by
    rw [← hLh, ← L.toHomeomorph.image_closure, closure_closedBall, hLh]
  have hf : frontier (L '' closedBall 0 1) = L '' sphere 0 1 := by
    rw [← hLh, ← L.toHomeomorph.image_frontier, frontier_closedBall _ one_ne_zero, hLh]
  obtain ⟨e, h1, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    (by rw [hi]; exact ⟨L 0, 0, by simp, rfl⟩)
    ((isCompact_closedBall (0:Q2) 1).image L.continuous).isBounded
  refine ⟨L.toHomeomorph.trans e, ?_, ?_, ?_⟩
  · rw [← h1, hi, image_image]; rfl
  · rw [← h2, hcl, image_image]; rfl
  · rw [← h3, hf, image_image]; rfl

lemma inv_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X]
    {f : X → Y} {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro T hT
  refine ⟨f '' (K ∩ T), ((hK.inter_right hT).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, x, hx, rfl⟩
    have := hi.leftInvOn_invFunOn hx
    rw [mem_preimage, this] at h1; exact h1
  · rintro ⟨⟨x, ⟨hx, hxT⟩, rfl⟩, h⟩
    refine ⟨?_, h⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx]; exact hxT

noncomputable def cE : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

lemma exists_circle : Nonempty (sphere (0:E2) 1 ≃ₜ AddCircle (1:ℝ)) := by
  have h1 : ∀ x : sphere (0:E2) 1, ‖cE.symm x.1‖ = 1 := fun x => by
    rw [LinearIsometryEquiv.norm_map]; simp
  have h2 : ∀ z : Circle, cE (z:ℂ) ∈ sphere (0:E2) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact Circle.norm_coe z
  let e : sphere (0:E2) 1 ≃ₜ Circle :=
    { toFun := fun x => ⟨cE.symm x.1, by simpa [Submonoid.unitSphere] using h1 x⟩
      invFun := fun z => ⟨cE (z:ℂ), h2 z⟩
      left_inv := fun x => by ext1; simp
      right_inv := fun z => by ext1; simp
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact cE.symm.continuous.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact cE.continuous.comp continuous_subtype_val }
  exact ⟨e.trans (AddCircle.homeomorphCircle one_ne_zero).symm⟩

lemma jordan_face (f : ℝ → ℂ) (hc : ContinuousOn f (Icc 0 1)) (h01 : f 0 = f 1)
    (hi : InjOn f (Ico 0 1)) :
    ∃ θ : Q2 → ℂ, IsFace θ ∧ θ '' sphere 0 1 = f '' Icc 0 1 := by
  obtain ⟨e⟩ := exists_circle
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let F : AddCircle (1:ℝ) → ℂ := AddCircle.liftIco 1 0 f
  have hF : Continuous F := AddCircle.liftIco_zero_continuous h01 hc
  have hFv : ∀ t ∈ Ico (0:ℝ) 1, F t = f t := fun t ht => AddCircle.liftIco_zero_coe_apply ht
  have hrep : ∀ a : AddCircle (1:ℝ), ∃ t ∈ Ico (0:ℝ) 1, (t : AddCircle (1:ℝ)) = a := by
    intro a
    have := (AddCircle.equivIco 1 0 a).2
    exact ⟨_, ⟨this.1, by simpa using this.2⟩, (AddCircle.equivIco 1 0).symm_apply_apply a⟩
  have hFi : Function.Injective F := by
    intro a b hab
    obtain ⟨s, hs, rfl⟩ := hrep a
    obtain ⟨t, ht, rfl⟩ := hrep b
    rw [hFv s hs, hFv t ht] at hab
    rw [hi hs ht hab]
  have hFr : range F = f '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hrep a
      exact ⟨s, ⟨hs.1, hs.2.le⟩, (hFv s hs).symm⟩
    · rintro ⟨s, hs, rfl⟩
      rcases hs.2.eq_or_lt with h | h
      · exact ⟨((0:ℝ) : AddCircle (1:ℝ)), by rw [hFv 0 (by simp), h01, h]⟩
      · exact ⟨s, hFv s ⟨hs.1, h⟩⟩
  let γ : sphere (0:E2) 1 → E2 := fun x => cE (F (e x))
  have hγ : Continuous γ := cE.continuous.comp (hF.comp e.continuous)
  have hγi : Function.Injective γ := cE.injective.comp (hFi.comp e.injective)
  have hγr : range γ = cE '' (f '' Icc 0 1) := by
    rw [← hFr]
    have : γ = cE ∘ F ∘ e := rfl
    rw [this, range_comp, range_comp, e.surjective.range_eq, image_univ]
  obtain ⟨I, O, hIo, hOo, hIc, hOc, hIb, hOb, hd, hu, hfI, hfO⟩ :=
    JordanCurve.jordan_curve_theorem γ hγ hγi
  have hIs : I ⊆ (range γ)ᶜ := hu ▸ subset_union_left
  obtain ⟨φ, hφ⟩ := Moise.schoenflies_2d_disk γ hγ hγi I hIo hIc hIb hfI hIs
  obtain ⟨h, h1, h2, h3⟩ := exists_model
  have hmem : ∀ q ∈ closedBall (0:Q2) 1, h q ∈ closedBall (0:E2) 1 := fun q hq =>
    h2 ▸ mem_image_of_mem h hq
  have hms : ∀ q ∈ closedBall (0:Q2) 1, (h q ∈ sphere (0:E2) 1 ↔ q ∈ sphere (0:Q2) 1) := by
    intro q hq
    rw [← h3]
    exact h.injective.mem_set_image
  classical
  let θ : Q2 → ℂ := fun q => if hq : q ∈ closedBall (0:Q2) 1 then cE.symm (φ ⟨h q, hmem q hq⟩).1 else 0
  have hθ : ∀ q (hq : q ∈ closedBall (0:Q2) 1), θ q = cE.symm (φ ⟨h q, hmem q hq⟩).1 := fun q hq => by
    simp only [θ, dif_pos hq]
  have hθs : ∀ q (hq : q ∈ closedBall (0:Q2) 1), (θ q ∈ f '' Icc 0 1 ↔ q ∈ sphere (0:Q2) 1) := by
    intro q hq
    rw [← hms q hq, hθ q hq]
    have : cE.symm (φ ⟨h q, hmem q hq⟩).1 ∈ f '' Icc 0 1 ↔ (φ ⟨h q, hmem q hq⟩).1 ∈ range γ := by
      rw [hγr]
      constructor
      · intro hh; exact ⟨_, hh, by simp⟩
      · rintro ⟨z, hz, hz'⟩; rw [← hz']; simpa using hz
    rw [this]
    constructor
    · rintro ⟨x, hx⟩
      rw [← hφ x] at hx
      have := φ.injective (Subtype.ext hx)
      have h5 := congrArg Subtype.val this
      simp only at h5
      rw [← h5]; exact x.2
    · intro hs
      exact ⟨⟨h q, hs⟩, (hφ ⟨h q, hs⟩).symm⟩
  have hθsurj : ∀ y ∈ closure I, ∃ q ∈ closedBall (0:Q2) 1, θ q = cE.symm y := by
    intro y hy
    have h5 : (φ.symm ⟨y, hy⟩).1 ∈ h '' closedBall 0 1 := by rw [h2]; exact (φ.symm ⟨y, hy⟩).2
    obtain ⟨q, hq, hq'⟩ := h5
    refine ⟨q, hq, ?_⟩
    rw [hθ q hq]
    congr 1
    have : (⟨h q, hmem q hq⟩ : closedBall (0:E2) 1) = φ.symm ⟨y, hy⟩ := Subtype.ext hq'
    rw [this]; simp
  have hθcl : ∀ q (hq : q ∈ closedBall (0:Q2) 1), cE (θ q) ∈ closure I := by
    intro q hq
    rw [hθ q hq]; simp
  have himS : θ '' sphere 0 1 = f '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hθs q (sphere_subset_closedBall hq)).2 hq
    · intro hz
      have h5 : cE z ∈ closure I := by
        apply frontier_subset_closure
        rw [hfI, hγr]; exact ⟨z, hz, rfl⟩
      obtain ⟨q, hq, hq'⟩ := hθsurj _ h5
      rw [LinearIsometryEquiv.symm_apply_apply] at hq'
      exact ⟨q, (hθs q hq).1 (by rw [hq']; exact hz), hq'⟩
  have himB : θ '' ball 0 1 = cE ⁻¹' I := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' := ball_subset_closedBall hq
      have h6 : cE (θ q) ∉ frontier I := by
        rw [hfI, hγr]
        rintro ⟨w, hw, hw'⟩
        rw [cE.injective hw', hθs q hq', mem_sphere_iff_norm] at hw
        rw [mem_ball_iff_norm] at hq; linarith
      by_contra h7
      exact h6 ⟨hθcl q hq', by rw [hIo.interior_eq]; exact h7⟩
    · intro hz
      obtain ⟨q, hq, hq'⟩ := hθsurj _ (subset_closure hz)
      rw [LinearIsometryEquiv.symm_apply_apply] at hq'
      refine ⟨q, ?_, hq'⟩
      by_contra h7
      have h8 : q ∈ sphere (0:Q2) 1 := by
        rw [mem_sphere_iff_norm]; rw [mem_ball_iff_norm] at h7; rw [mem_closedBall_iff_norm] at hq
        linarith
      rw [← hθs q hq, hq'] at h8
      exact hIs hz (by rw [hγr]; exact ⟨z, h8, rfl⟩)
  refine ⟨θ, ⟨?_, ?_, ?_⟩, himS⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : domRestrict (closedBall 0 1) θ = fun q : closedBall (0:Q2) 1 =>
        cE.symm (φ ⟨h q.1, hmem q.1 q.2⟩).1 := by
      ext1 q; exact hθ q.1 q.2
    rw [this]
    refine cE.symm.continuous.comp (continuous_subtype_val.comp (φ.continuous.comp ?_))
    exact Continuous.subtype_mk (h.continuous.comp continuous_subtype_val) _
  · intro q hq q' hq' he
    rw [hθ q hq, hθ q' hq'] at he
    have h5 := congrArg Subtype.val (φ.injective (Subtype.ext (cE.symm.injective he)))
    exact h.injective h5
  · rw [himB]; exact hIo.preimage cE.continuous

lemma exists_log (θ : Q2 → ℂ) (hc : ContinuousOn θ (closedBall 0 1))
    (h0 : ∀ q ∈ closedBall (0:Q2) 1, θ q ≠ 0) :
    ∃ L : Q2 → ℂ, ContinuousOn L (closedBall 0 1) ∧ ∀ q ∈ closedBall (0:Q2) 1, Complex.exp (L q) = θ q := by
  let r : Q2 → Q2 := fun q => (max 1 ‖q‖)⁻¹ • q
  have hpos : ∀ q : Q2, 0 < max 1 ‖q‖ := fun q => lt_max_of_lt_left one_pos
  have hr : Continuous r := by
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun q => (hpos q).ne') continuous_id
  have hrm : ∀ q, r q ∈ closedBall (0:Q2) 1 := by
    intro q
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos q).le, inv_mul_le_iff₀ (hpos q), mul_one]
    exact le_max_right _ _
  have hrf : ∀ q ∈ closedBall (0:Q2) 1, r q = q := by
    intro q hq
    rw [mem_closedBall_zero_iff] at hq
    simp only [r, max_eq_left hq, inv_one, one_smul]
  let g : C(Q2, {z : ℂ // z ≠ 0}) := ⟨fun q => ⟨θ (r q), h0 _ (hrm q)⟩,
    Continuous.subtype_mk (hc.comp_continuous hr hrm) _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0
    (Complex.log (θ (r 0))) (Subtype.ext (Complex.exp_log (h0 _ (hrm 0))))
  refine ⟨F, F.continuous.continuousOn, fun q hq => ?_⟩
  have := congrArg Subtype.val (congrFun hF q)
  simp only [Function.comp, g, ContinuousMap.coe_mk] at this
  rw [this, hrf q hq]

lemma const_of_exp_eq {u v : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (h : ∀ t ∈ Icc a b, Complex.exp (u t) = Complex.exp (v t)) :
    u a - v a = u b - v b := by
  refine isPreconnected_Icc.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * Real.pi * Complex.I) : Set ℂ))
    (f := fun t => u t - v t) ⟨NormedSpace.discreteTopology_zmultiples _⟩ (hu.sub hv) ?_ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  intro t ht
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h t ht)
  simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  exact ⟨n, by rw [hn]; simp⟩

end Rado

end RadoPart2

section RadoPart3
open Set Metric Topology Filter

namespace Rado

section face
variable {M : Type*} [TopologicalSpace M] {θ : Q2 → M}

lemma cb_eq : closedBall (0:Q2) 1 = ball 0 1 ∪ sphere 0 1 := ball_union_sphere.symm

lemma IsFace.compact (h : IsFace θ) : IsCompact (θ '' closedBall 0 1) :=
  (isCompact_closedBall _ _).image_of_continuousOn h.cont

lemma IsFace.compactS (h : IsFace θ) : IsCompact (θ '' sphere 0 1) :=
  (isCompact_sphere _ _).image_of_continuousOn (h.cont.mono sphere_subset_closedBall)

omit [TopologicalSpace M] in
lemma IsFace.union (θ : Q2 → M) : θ '' closedBall 0 1 = θ '' ball 0 1 ∪ θ '' sphere 0 1 := by
  rw [cb_eq, image_union]

lemma IsFace.disj (h : IsFace θ) : Disjoint (θ '' ball 0 1) (θ '' sphere 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have := h.inj (sphere_subset_closedBall hy) (ball_subset_closedBall hx) hxy
  subst this
  rw [mem_ball] at hx; rw [mem_sphere] at hy; linarith

lemma IsFace.subset_closure (h : IsFace θ) : θ '' closedBall 0 1 ⊆ closure (θ '' ball 0 1) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : x ∈ closure (ball (0:Q2) 1) := by rwa [closure_ball _ one_ne_zero]
  have h2 : ContinuousWithinAt θ (ball 0 1) x := (h.cont x hx).mono ball_subset_closedBall
  exact h2.mem_closure_image h1

lemma IsFace.connB (h : IsFace θ) : IsPreconnected (θ '' ball 0 1) :=
  (convex_ball (0:Q2) 1).isPreconnected.image _ (h.cont.mono ball_subset_closedBall)

lemma IsFace.conn_in [T2Space M] (h : IsFace θ) {S : Set M} (hS : IsPreconnected S)
    (hd : Disjoint S (θ '' sphere 0 1)) (hne : (S ∩ θ '' ball 0 1).Nonempty) : S ⊆ θ '' ball 0 1 := by
  refine hS.subset_left_of_subset_union h.op h.compact.isClosed.isOpen_compl ?_ ?_ hne
  · rw [Set.disjoint_left]; intro x hx hx'
    exact hx' (image_mono ball_subset_closedBall hx)
  · intro x hx
    by_cases h1 : x ∈ θ '' closedBall 0 1
    · rw [IsFace.union] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact absurd h1 (Set.disjoint_left.1 hd hx)
    · exact Or.inr h1

end face

lemma no_ray {θ : Q2 → ℂ} (h : IsFace θ) {z d : ℂ} (hz : z ∈ θ '' ball 0 1) (hd : d ≠ 0)
    (hr : ∀ t : ℝ, 0 ≤ t → z + t * d ∉ θ '' sphere 0 1) : False := by
  have h1 : IsPreconnected ((fun t : ℝ => z + t * d) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have h2 := h.conn_in h1 (by
    rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩; exact hr t ht) ⟨z, ⟨0, by simp, by simp⟩, hz⟩
  have h3 := (h.compact.isBounded).subset (image_mono ball_subset_closedBall)
  obtain ⟨R, hR⟩ := h3.exists_norm_le
  have hdp : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR z hz)
  have h4 := hR _ (h2 ⟨(R + ‖z‖ + 1) / ‖d‖, by
    show (0:ℝ) ≤ _
    positivity, rfl⟩)
  have h5 : ‖(((R + ‖z‖ + 1) / ‖d‖ : ℝ) : ℂ) * d‖ = R + ‖z‖ + 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hdp.ne']
  have h6 := norm_sub_norm_le ((((R + ‖z‖ + 1) / ‖d‖ : ℝ) : ℂ) * d) (-z)
  rw [sub_neg_eq_add, add_comm _ z, norm_neg, h5] at h6
  linarith

/-- logarithm on the image of a face -/
lemma face_log {θ : Q2 → ℂ} (h : IsFace θ) (w : ℂ) (hw : w ∉ θ '' closedBall 0 1) :
    ∃ l : ℂ → ℂ, ContinuousOn l (θ '' closedBall 0 1) ∧
      ∀ z ∈ θ '' closedBall 0 1, Complex.exp (l z) = z - w := by
  obtain ⟨L, hL, hLe⟩ := exists_log (fun q => θ q - w) (h.cont.sub continuousOn_const)
    (fun q hq h0 => hw ⟨q, hq, sub_eq_zero.1 h0⟩)
  refine ⟨fun z => L (Function.invFunOn θ (closedBall 0 1) z), ?_, ?_⟩
  · refine hL.comp (inv_cont (isCompact_closedBall _ _) h.cont h.inj) ?_
    intro z hz
    exact Function.invFunOn_mem hz
  · intro z hz
    rw [hLe _ (Function.invFunOn_mem hz), Function.invFunOn_eq hz]

theorem chart_full (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1) (R ε r1 r2 : ℝ)
    (hε : ε < R) (h : ∀ t ∈ Icc (0:ℝ) 1, ‖γ t - R * Complex.exp (2 * Real.pi * Complex.I * t)‖ < ε)
    (hr0 : 0 < r1) (hr1 : r1 ≤ R - ε) (hr2 : R + ε ≤ r2) :
    ∃ θ : Q2 → ℂ, IsFace θ ∧ θ '' closedBall 0 1 ⊆ ball 0 r2 ∧
      ball 0 r1 ⊆ θ '' closedBall 0 1 ∧ θ '' sphere 0 1 ⊆ γ '' Icc 0 1 ∧
      ∀ x ∈ θ '' sphere 0 1, r1 < ‖x‖ := by
  have hε0 : 0 < ε := lt_of_le_of_lt (norm_nonneg _) (h 0 (by simp))
  have hR0 : 0 < R := hε0.trans hε
  have hnexp : ∀ t : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
    intro t
    have : (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hγn : ∀ t ∈ Icc (0:ℝ) 1, r1 < ‖γ t‖ ∧ ‖γ t‖ < r2 := by
    intro t ht
    have h1 := h t ht
    have h2 : ‖(R:ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)‖ = R := by
      rw [norm_mul, hnexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    have h3 := norm_sub_norm_le (γ t) ((R:ℂ) * Complex.exp (2 * Real.pi * Complex.I * t))
    have h4 := norm_sub_norm_le ((R:ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) (γ t)
    rw [norm_sub_rev] at h4
    constructor <;> linarith
  -- the lift
  let w : ℝ → ℂ := fun t => γ t * Complex.exp (-(2 * Real.pi * Complex.I * t))
  have hw : ∀ t ∈ Icc (0:ℝ) 1, w t ∈ Complex.slitPlane := by
    intro t ht
    have h1 : ‖w t - R‖ < ε := by
      have : w t - R = (γ t - R * Complex.exp (2 * Real.pi * Complex.I * t)) *
          Complex.exp (-(2 * Real.pi * Complex.I * t)) := by
        simp only [w]
        rw [sub_mul, mul_assoc (R:ℂ), ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      rw [this, norm_mul]
      have h2 : ‖Complex.exp (-(2 * Real.pi * Complex.I * t))‖ = 1 := by
        have := hnexp (-t)
        rwa [Complex.ofReal_neg, mul_neg] at this
      rw [h2, mul_one]; exact h t ht
    have h2 := (Complex.abs_re_le_norm (w t - R)).trans_lt h1
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h2
    exact Or.inl (by linarith)
  have hwc : ContinuousOn w (Icc 0 1) := hγ.mul (by fun_prop)
  let g : ℝ → ℂ := fun t => 2 * Real.pi * Complex.I * t + Complex.log (w t)
  have hgc : ContinuousOn g (Icc 0 1) := (by fun_prop : Continuous fun t : ℝ => (2 * Real.pi * Complex.I * t : ℂ)).continuousOn.add
    (hwc.clog hw)
  have hge : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (g t) = γ t := by
    intro t ht
    simp only [g]
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hw t ht))]
    simp only [w]
    rw [mul_left_comm, ← Complex.exp_add]; simp
  have hg01 : g 1 - g 0 = 2 * Real.pi * Complex.I := by
    have e1 : w 1 = w 0 := by
      simp only [w]
      rw [h01]
      congr 1
      rw [Complex.ofReal_one, mul_one, Complex.exp_neg, Complex.exp_two_pi_mul_I]; simp
    simp only [g, e1]; simp
  -- minimal pair
  let T : Set ℂ := {z | Complex.exp z = 1 ∧ 1 ≤ ‖z‖}
  have hT : IsClosed T := (isClosed_eq Complex.continuous_exp continuous_const).inter
    (isClosed_le continuous_const continuous_norm)
  have hT2 : ∀ z, Complex.exp z = 1 → z ≠ 0 → z ∈ T := by
    intro z hz hz0
    refine ⟨hz, ?_⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hz
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact hz0 hn
    rw [hn, norm_mul]
    have h1 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; simp
    have h2 : (1:ℝ) ≤ ‖(n:ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hn0
    rw [h1]
    nlinarith [Real.pi_gt_three]
  let Z : Set (ℝ × ℝ) := {p | (p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧ p.1 ≤ p.2) ∧ g p.2 - g p.1 ∈ T}
  have hZc : IsCompact Z := by
    have hK : IsClosed ((Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) :=
      (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd)
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).of_isClosed_subset ?_
      (fun p hp => hp.1.1)
    refine ContinuousOn.preimage_isClosed_of_isClosed
      (s := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) ?_ hK hT
    exact (hgc.comp continuous_snd.continuousOn fun p hp => hp.1.2).sub
      (hgc.comp continuous_fst.continuousOn fun p hp => hp.1.1)
  have hZn : Z.Nonempty := ⟨(0, 1), ⟨⟨by simp, by simp⟩, zero_le_one⟩, by
    refine hT2 _ ?_ ?_
    · show Complex.exp (g 1 - g 0) = 1
      rw [hg01, Complex.exp_two_pi_mul_I]
    · show g 1 - g 0 ≠ 0
      rw [hg01]; simp [Real.pi_ne_zero]⟩
  obtain ⟨⟨s0, t0⟩, hst, hmin⟩ := hZc.exists_isMinOn hZn
    (f := fun p : ℝ × ℝ => p.2 - p.1) (by fun_prop)
  obtain ⟨⟨⟨hs0, ht0⟩, hle⟩, hTst⟩ := hst
  simp only at hs0 ht0 hle hTst
  have hmin' : ∀ s t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → s ≤ t → g t - g s ∈ T → t0 - s0 ≤ t - s :=
    fun s t hs ht h1 h2 => hmin (show (s, t) ∈ Z from ⟨⟨⟨hs, ht⟩, h1⟩, h2⟩)
  have hgne : g s0 ≠ g t0 := by
    intro e
    rw [e, sub_self] at hTst
    have := hTst.2
    simp at this; linarith
  let af : ℝ → ℝ := fun u => s0 + (t0 - s0) * u
  have haf : ∀ u ∈ Icc (0:ℝ) 1, af u ∈ Icc s0 t0 := by
    intro u hu
    constructor
    · simp only [af]; nlinarith [hu.1]
    · simp only [af]; nlinarith [hu.2]
  have hafI : ∀ u ∈ Icc (0:ℝ) 1, af u ∈ Icc (0:ℝ) 1 := fun u hu =>
    ⟨hs0.1.trans (haf u hu).1, (haf u hu).2.trans ht0.2⟩
  obtain ⟨A, hAc, hAi, hA0, hA1, hAr⟩ := exists_arc (g ∘ af)
    (hgc.comp (by fun_prop) hafI) (by simpa [af] using hgne)
  have eA0 : A 0 = g s0 := by rw [hA0]; simp [af]
  have eA1 : A 1 = g t0 := by rw [hA1]; simp [af]
  have hAr' : ∀ u ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc s0 t0, A u = g s := by
    intro u hu
    obtain ⟨v, hv, hv'⟩ := hAr ⟨u, hu, rfl⟩
    exact ⟨af v, haf v hv, hv'.symm⟩
  have hsub : ∀ s ∈ Icc s0 t0, s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨hs0.1.trans hs.1, hs.2.trans ht0.2⟩
  have hinj : InjOn (fun u => Complex.exp (A u)) (Ico 0 1) := by
    intro u hu v hv he
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.le⟩
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1, hv.2.le⟩
    by_contra hne
    have hAne : A u ≠ A v := fun e => hne (hAi hu' hv' e)
    simp only at he
    obtain ⟨s, hs, es⟩ := hAr' u hu'
    obtain ⟨t, ht, et⟩ := hAr' v hv'
    have h1 : A v - A u ∈ T := hT2 _ (by rw [Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)])
      (sub_ne_zero.2 (Ne.symm hAne))
    have h2 : A u - A v ∈ T := hT2 _ (by rw [Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)])
      (sub_ne_zero.2 hAne)
    rcases le_total s t with hle' | hle'
    · rw [es, et] at h1
      have h3 := hmin' s t (hsub s hs) (hsub t ht) hle' h1
      have h4 : t = t0 := by linarith [hs.1, ht.2]
      have : v = 1 := hAi hv' (by simp) (by rw [et, h4, eA1])
      linarith [hv.2]
    · rw [es, et] at h2
      have h3 := hmin' t s (hsub t ht) (hsub s hs) hle' h2
      have h4 : s = t0 := by linarith [ht.1, hs.2]
      have : u = 1 := hAi hu' (by simp) (by rw [es, h4, eA1])
      linarith [hu.2]
  have hloop : Complex.exp (A 0) = Complex.exp (A 1) := by
    rw [eA0, eA1]
    have := hTst.1
    rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at this
    exact this.symm
  obtain ⟨θ, hθ, hS⟩ := jordan_face (fun u => Complex.exp (A u)) hAc.cexp hloop hinj
  have hSγ : θ '' sphere 0 1 ⊆ γ '' Icc 0 1 := by
    rw [hS]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨s, hs, es⟩ := hAr' u hu
    exact ⟨s, hsub s hs, by simp only [es, hge s (hsub s hs)]⟩
  have hSn : ∀ x ∈ θ '' sphere 0 1, r1 < ‖x‖ ∧ ‖x‖ < r2 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hSγ hx
    exact hγn t ht
  have h0S : (0:ℂ) ∉ θ '' sphere 0 1 := fun hh => by
    have := (hSn _ hh).1; rw [norm_zero] at this; linarith
  have h0 : (0:ℂ) ∈ θ '' ball 0 1 := by
    by_contra hh
    have h1 : (0:ℂ) ∉ θ '' closedBall 0 1 := by
      rw [IsFace.union]; rintro (h | h)
      · exact hh h
      · exact h0S h
    obtain ⟨l, hl, hle⟩ := face_log hθ 0 h1
    have h2 : ∀ u ∈ Icc (0:ℝ) 1, Complex.exp (A u) ∈ θ '' closedBall 0 1 := fun u hu =>
      image_mono sphere_subset_closedBall (hS ▸ ⟨u, hu, rfl⟩)
    have h3 := const_of_exp_eq (u := fun u => l (Complex.exp (A u))) (v := A) zero_le_one
      (hl.comp hAc.cexp h2) hAc (fun u hu => by simp only [hle _ (h2 u hu), sub_zero])
    simp only [hloop] at h3
    have h4 : A 0 = A 1 := by linear_combination -h3
    exact hgne (by rw [← eA0, ← eA1, h4])
  refine ⟨θ, hθ, ?_, ?_, hSγ, fun x hx => (hSn x hx).1⟩
  · intro x hx
    rw [IsFace.union] at hx
    rw [mem_ball_zero_iff]
    rcases hx with hx | hx
    · by_contra hh
      push Not at hh
      have hr2' : 0 < r2 := by linarith
      refine no_ray hθ hx (d := x) (by rintro rfl; rw [norm_zero] at hh; linarith) ?_
      intro t ht hm
      have h1 := (hSn _ hm).2
      have h2 : x + t * x = ((1 + t : ℝ) : ℂ) * x := by push_cast; ring
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
      nlinarith [norm_nonneg x]
    · exact (hSn x hx).2
  · refine Subset.trans ?_ (image_mono ball_subset_closedBall)
    refine hθ.conn_in (convex_ball _ _).isPreconnected ?_ ⟨0, by simpa using hr0, h0⟩
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_ball_zero_iff] at hx
    linarith [(hSn x hx').1]

end Rado

end RadoPart3

section RadoPart4
open Set Metric Topology Filter

namespace Rado

lemma half_closure {T : Set ℂ} (hT : IsClosed T) {c z : ℂ} {δ : ℝ} (hz : z ∈ ball c δ) (hz0 : 0 ≤ z.im)
    (h : {w : ℂ | 0 < w.im} ∩ ball c δ ⊆ T) : z ∈ T := by
  have h1 : Tendsto (fun s : ℝ => z + s * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun s : ℝ => z + s * Complex.I) (𝓝 0) (𝓝 (z + (0:ℝ) * Complex.I)) :=
      Continuous.tendsto (by fun_prop) 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hT.mem_of_tendsto h1 ?_
  filter_upwards [h1.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with s hs hs0
  refine h ⟨?_, hs⟩
  show 0 < (z + s * Complex.I).im
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero]
  have : (0:ℝ) < s := hs0
  linarith

theorem chart_half (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1)) (r1 r2 : ℝ) (hr0 : 0 < r1)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (γ t).im ∧ r1 < ‖γ t‖ ∧ ‖γ t‖ < r2)
    (h0 : (γ 0).im = 0) (h0' : 0 ≤ (γ 0).re) (h1 : (γ 1).im = 0) (h1' : (γ 1).re ≤ 0) :
    ∃ (θ : Q2 → ℂ) (P : Set ℂ), IsFace θ ∧ P.Finite ∧ P ⊆ γ '' Icc 0 1 ∧
      θ '' closedBall 0 1 ⊆ {z | 0 ≤ z.im} ∩ ball 0 r2 ∧ θ '' ball 0 1 ⊆ {z | 0 < z.im} ∧
      {z | 0 ≤ z.im} ∩ ball 0 r1 ⊆ θ '' closedBall 0 1 ∧
      (∀ x ∈ θ '' sphere 0 1, x ∈ γ '' Icc 0 1 ∨ x.im = 0) ∧
      ∀ x ∈ θ '' sphere 0 1, x ∉ P →
        (x ∈ γ '' Icc 0 1 ∧ ∀ᶠ y in 𝓝 x, y ∈ θ '' sphere 0 1 → y ∈ γ '' Icc 0 1) ∨
        (∀ᶠ y in 𝓝 x, 0 ≤ y.im → y ∈ θ '' closedBall 0 1) := by
  -- a real point of norm > r1 has nonzero real part
  have hre : ∀ z : ℂ, z.im = 0 → r1 < ‖z‖ → z.re ≠ 0 := by
    intro z hz hz' h
    have : z = 0 := Complex.ext h hz
    rw [this, norm_zero] at hz'; linarith
  -- choose t0
  have hcl1 : IsCompact (Icc (0:ℝ) 1 ∩ γ ⁻¹' {z | z.im = 0 ∧ 0 ≤ z.re}) :=
    isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc
      ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re))) inter_subset_left
  obtain ⟨t0, ht0, hmax⟩ := hcl1.exists_isGreatest ⟨0, by simp, h0, h0'⟩
  have hsub0 : Icc t0 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht0.1.1
  have hcl2 : IsCompact (Icc t0 1 ∩ γ ⁻¹' {z | z.im = 0 ∧ z.re ≤ 0}) :=
    isCompact_Icc.of_isClosed_subset ((hγ.mono hsub0).preimage_isClosed_of_isClosed isClosed_Icc
      ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re continuous_const))) inter_subset_left
  obtain ⟨t1, ht1, hmin⟩ := hcl2.exists_isLeast ⟨1, ⟨ht0.1.2, le_rfl⟩, h1, h1'⟩
  have ht1' := hsub0 ht1.1
  have ha0 : 0 < (γ t0).re := lt_of_le_of_ne ht0.2.2 (Ne.symm (hre _ ht0.2.1 (hn _ ht0.1).2.1))
  have hb0 : (γ t1).re < 0 := lt_of_le_of_ne ht1.2.2 (hre _ ht1.2.1 (hn _ ht1').2.1)
  have ht01 : t0 < t1 := by
    refine lt_of_le_of_ne ht1.1.1 ?_
    rintro rfl; linarith
  have hsub : Icc t0 t1 ⊆ Icc 0 1 := Icc_subset_Icc ht0.1.1 ht1'.2
  have hpos : ∀ t ∈ Ioo t0 t1, 0 < (γ t).im := by
    intro t ht
    have ht' := hsub ⟨ht.1.le, ht.2.le⟩
    refine lt_of_le_of_ne (hn t ht').1 ?_
    intro he
    rcases le_total 0 (γ t).re with h | h
    · linarith [hmax ⟨ht', he.symm, h⟩, ht.1]
    · linarith [hmin ⟨⟨ht.1.le, ht'.2⟩, he.symm, h⟩, ht.2]
  let af : ℝ → ℝ := fun u => t0 + (t1 - t0) * u
  have haf : ∀ u ∈ Icc (0:ℝ) 1, af u ∈ Icc t0 t1 := by
    intro u hu
    constructor
    · simp only [af]; nlinarith [hu.1]
    · simp only [af]; nlinarith [hu.2]
  obtain ⟨A, hAc, hAi, hA0, hA1, hAr⟩ := exists_arc (γ ∘ af)
    (hγ.comp (by fun_prop) fun u hu => hsub (haf u hu)) (by
      simp only [Function.comp, af, mul_zero, add_zero, mul_one, add_sub_cancel]
      intro e; rw [e] at ha0; linarith)
  have eA0 : A 0 = γ t0 := by rw [hA0]; simp [af]
  have eA1 : A 1 = γ t1 := by rw [hA1]; simp [af]
  have hAr' : ∀ u ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc t0 t1, A u = γ s := by
    intro u hu
    obtain ⟨v, hv, hv'⟩ := hAr ⟨u, hu, rfl⟩
    exact ⟨af v, haf v hv, hv'.symm⟩
  have hAγ : A '' Icc 0 1 ⊆ γ '' Icc 0 1 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨s, hs, es⟩ := hAr' u hu
    exact ⟨s, hsub hs, es.symm⟩
  have hAn : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (A u).im ∧ r1 < ‖A u‖ ∧ ‖A u‖ < r2 := by
    intro u hu
    obtain ⟨s, hs, es⟩ := hAr' u hu
    rw [es]; exact hn s (hsub hs)
  have hAp : ∀ u ∈ Ioo (0:ℝ) 1, 0 < (A u).im := by
    intro u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    obtain ⟨s, hs, es⟩ := hAr' u hu'
    rw [es]
    refine hpos s ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      have := hAi hu' (by simp) (es.trans eA0.symm)
      linarith [hu.1]
    · rintro rfl
      have := hAi hu' (by simp) (es.trans eA1.symm)
      linarith [hu.2]
  set a := (γ t0).re with ha
  set b := (γ t1).re with hb
  have eA0' : A 0 = (a:ℂ) := by rw [eA0]; exact Complex.ext rfl ht0.2.1
  have eA1' : A 1 = (b:ℂ) := by rw [eA1]; exact Complex.ext rfl ht1.2.1
  -- the loop
  let f : ℝ → ℂ := fun t => if t ≤ 1/2 then A (2*t) else ((b + (2*t-1)*(a-b) : ℝ) : ℂ)
  have hf1 : ∀ t, t ≤ 1/2 → f t = A (2*t) := fun t ht => by simp only [f, if_pos ht]
  have hf2 : ∀ t, 1/2 ≤ t → f t = ((b + (2*t-1)*(a-b) : ℝ) : ℂ) := by
    intro t ht
    rcases ht.eq_or_lt with h | h
    · rw [hf1 t h.symm.le, ← h]; norm_num; exact eA1'
    · simp only [f, if_neg (not_le.2 h)]
  have hfc1 : ContinuousOn f (Icc 0 (1/2)) := by
    refine ContinuousOn.congr (f := fun t => A (2*t)) ?_ (fun t ht => hf1 t ht.2)
    exact hAc.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hfc2 : ContinuousOn f (Icc (1/2) 1) := by
    refine ContinuousOn.congr (f := fun t => ((b + (2*t-1)*(a-b) : ℝ) : ℂ)) ?_ (fun t ht => hf2 t ht.1)
    exact Continuous.continuousOn (by fun_prop)
  have hfc : ContinuousOn f (Icc 0 1) := by
    have : Icc (0:ℝ) 1 = Icc 0 (1/2) ∪ Icc (1/2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [this]
    exact hfc1.union_of_isClosed hfc2 isClosed_Icc isClosed_Icc
  have hf01 : f 0 = f 1 := by
    rw [hf1 0 (by norm_num), hf2 1 (by norm_num), mul_zero, eA0']; norm_num
  have hfi : InjOn f (Ico 0 1) := by
    have key : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, s ≤ t → f s = f t → s = t := by
      intro s hs t ht hst he
      by_cases h2 : t ≤ 1/2
      · rw [hf1 s (hst.trans h2), hf1 t h2] at he
        have := hAi ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ he
        linarith
      · push Not at h2
        rw [hf2 t h2.le] at he
        by_cases h3 : s ≤ 1/2
        · exfalso
          rw [hf1 s h3] at he
          have hs' : 2*s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
          by_cases h4 : 2*s = 0
          · rw [h4, eA0', Complex.ofReal_inj] at he
            nlinarith [ht.2]
          by_cases h5 : 2*s = 1
          · rw [h5, eA1', Complex.ofReal_inj] at he
            nlinarith
          have := hAp (2*s) ⟨lt_of_le_of_ne hs'.1 (Ne.symm h4), lt_of_le_of_ne hs'.2 h5⟩
          rw [he, Complex.ofReal_im] at this
          exact lt_irrefl _ this
        · push Not at h3
          rw [hf2 s h3.le, Complex.ofReal_inj] at he
          have : (2*s - 2*t) * (a - b) = 0 := by linear_combination he
          rcases mul_eq_zero.1 this with h | h <;> linarith
    intro s hs t ht he
    rcases le_total s t with h | h
    · exact key s hs t ht h he
    · exact (key t ht s hs h he.symm).symm
  obtain ⟨θ, hθ, hS⟩ := jordan_face f hfc hf01 hfi
  have hS1 : ∀ x ∈ θ '' sphere 0 1, x ∈ A '' Icc 0 1 ∨ ∃ c : ℝ, x = c ∧ b ≤ c ∧ c ≤ a := by
    intro x hx
    rw [hS] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    by_cases h : t ≤ 1/2
    · left; exact ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, (hf1 t h).symm⟩
    · push Not at h
      right; exact ⟨_, hf2 t h.le, by nlinarith, by nlinarith [ht.2]⟩
  have hba : ∀ c : ℝ, b ≤ c → c ≤ a → |c| < r2 := by
    intro c hc1 hc2
    have h2 := (hAn 0 (by simp)).2.2
    have h3 := (hAn 1 (by simp)).2.2
    rw [eA0', Complex.norm_real, Real.norm_eq_abs, abs_lt] at h2
    rw [eA1', Complex.norm_real, Real.norm_eq_abs, abs_lt] at h3
    rw [abs_lt]; constructor <;> linarith
  have hSi : ∀ x ∈ θ '' sphere 0 1, 0 ≤ x.im ∧ ‖x‖ < r2 := by
    intro x hx
    rcases hS1 x hx with ⟨u, hu, rfl⟩ | ⟨c, rfl, h2, h3⟩
    · exact ⟨(hAn u hu).1, (hAn u hu).2.2⟩
    · rw [Complex.ofReal_im, Complex.norm_real]; exact ⟨le_rfl, hba c h2 h3⟩
  have hSp : ∀ x ∈ θ '' sphere 0 1, 0 < x.im → r1 < ‖x‖ := by
    intro x hx hx'
    rcases hS1 x hx with ⟨u, hu, rfl⟩ | ⟨c, rfl, h2, h3⟩
    · exact (hAn u hu).2.1
    · rw [Complex.ofReal_im] at hx'; exact absurd hx' (lt_irrefl _)
  -- the base point
  let w : ℂ := ((r1/2 : ℝ) : ℂ) * Complex.I
  have hwre : w.re = 0 := by simp [w]
  have hwim : w.im = r1/2 := by simp [w]
  have hwn : ‖w‖ = r1/2 := by
    simp only [w]; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hwS : w ∉ θ '' sphere 0 1 := fun hh => by
    have := hSp w hh (by rw [hwim]; linarith)
    rw [hwn] at this; linarith
  have hwB : w ∈ θ '' ball 0 1 := by
    by_contra hh
    have h2 : w ∉ θ '' closedBall 0 1 := by
      rw [IsFace.union]; rintro (h | h)
      · exact hh h
      · exact hwS h
    obtain ⟨l, hl, hle⟩ := face_log hθ w h2
    have hfm : ∀ u ∈ Icc (0:ℝ) 1, f u ∈ θ '' closedBall 0 1 := fun u hu =>
      image_mono sphere_subset_closedBall (hS ▸ ⟨u, hu, rfl⟩)
    have hs1 : ∀ u ∈ Icc (0:ℝ) (1/2), (f u - w) * (-Complex.I) ∈ Complex.slitPlane := by
      intro u hu
      rw [hf1 u hu.2, Complex.mem_slitPlane_iff]
      have h3 := hAn (2*u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have e1 : ((A (2*u) - w) * (-Complex.I)).re = (A (2*u)).im - r1/2 := by
        simp [Complex.mul_re, hwim]
      have e2 : ((A (2*u) - w) * (-Complex.I)).im = -(A (2*u)).re := by
        simp [Complex.mul_im, hwre]
      rw [e1, e2]
      by_cases h4 : (A (2*u)).re = 0
      · left
        have h5 : ‖A (2*u)‖ = (A (2*u)).im := by
          have : A (2*u) = ((A (2*u)).im : ℂ) * Complex.I := Complex.ext (by simp [h4]) (by simp)
          rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h3.1]; simp
        rw [h5] at h3; linarith [h3.2.1]
      · right; simpa using h4
    have hs2 : ∀ u ∈ Icc (1/2:ℝ) 1, (f u - w) * Complex.I ∈ Complex.slitPlane := by
      intro u hu
      rw [hf2 u hu.1, Complex.mem_slitPlane_iff]
      left
      have : ((((b + (2*u-1)*(a-b) : ℝ) : ℂ) - w) * Complex.I).re = r1/2 := by
        rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im, hwim]; ring
      rw [this]; linarith
    have hI : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
    have c1 := const_of_exp_eq (u := fun u => l (f u))
      (v := fun u => Complex.log ((f u - w) * (-Complex.I)) + Real.pi / 2 * Complex.I)
      (by norm_num : (0:ℝ) ≤ 1/2)
      (hl.comp hfc1 fun u hu => hfm u ⟨hu.1, by linarith [hu.2]⟩)
      ((((hfc1.sub continuousOn_const).mul continuousOn_const).clog hs1).add continuousOn_const)
      (fun u hu => by
        beta_reduce
        rw [hle _ (hfm u ⟨hu.1, by linarith [hu.2]⟩), Complex.exp_add, hI,
          Complex.exp_log (Complex.slitPlane_ne_zero (hs1 u hu)), mul_assoc, neg_mul, Complex.I_mul_I]
        ring)
    have c2 := const_of_exp_eq (u := fun u => l (f u))
      (v := fun u => Complex.log ((f u - w) * Complex.I) + -(Real.pi / 2 * Complex.I))
      (by norm_num : (1/2:ℝ) ≤ 1)
      (hl.comp hfc2 fun u hu => hfm u ⟨by linarith [hu.1], hu.2⟩)
      ((((hfc2.sub continuousOn_const).mul continuousOn_const).clog hs2).add continuousOn_const)
      (fun u hu => by
        beta_reduce
        rw [hle _ (hfm u ⟨by linarith [hu.1], hu.2⟩), Complex.exp_add, Complex.exp_neg, hI,
          Complex.exp_log (Complex.slitPlane_ne_zero (hs2 u hu)), mul_assoc,
          mul_inv_cancel₀ Complex.I_ne_zero, mul_one])
    simp only [hf01] at c1
    have ef1 : f 1 = (a:ℂ) := by rw [← hf01, hf1 0 (by norm_num), mul_zero, eA0']
    have ef2 : f (1/2) = (b:ℂ) := by rw [hf1 _ le_rfl]; norm_num; exact eA1'
    rw [ef1, ef2] at c1 c2
    have g1 : Complex.arg (((b:ℂ) - w) * (-Complex.I)) = Complex.arg (((b:ℂ) - w) * Complex.I) + Real.pi := by
      rw [mul_neg]
      refine Complex.arg_neg_eq_arg_add_pi_of_im_neg ?_
      simp [Complex.mul_im, hwre]; exact hb0
    have g2 : Complex.arg (((a:ℂ) - w) * (-Complex.I)) = Complex.arg (((a:ℂ) - w) * Complex.I) - Real.pi := by
      rw [mul_neg]
      refine Complex.arg_neg_eq_arg_sub_pi_of_im_pos ?_
      simp [Complex.mul_im, hwre]; exact ha0
    have c4 := congrArg Complex.im c1
    have c5 := congrArg Complex.im c2
    simp only [Complex.sub_im, Complex.add_im, Complex.log_im, Complex.neg_im] at c4 c5
    rw [g1, g2] at c4
    linarith [Real.pi_pos]
  have hI1 : {z : ℂ | 0 < z.im} ∩ ball 0 r1 ⊆ θ '' ball 0 1 := by
    refine hθ.conn_in ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected ?_
      ⟨w, ⟨by show 0 < w.im; rw [hwim]; linarith, by rw [mem_ball_zero_iff, hwn]; linarith⟩, hwB⟩
    rw [Set.disjoint_left]
    rintro x ⟨hx, hx2⟩ hx'
    rw [mem_ball_zero_iff] at hx2
    linarith [hSp x hx' hx]
  have hneg : ∀ z ∈ θ '' ball 0 1, 0 ≤ z.im := by
    intro z hz
    by_contra hh
    push Not at hh
    refine no_ray hθ hz (d := -Complex.I) (by simp) ?_
    intro t ht hm
    have := (hSi _ hm).1
    simp at this; linarith
  have hI2 : θ '' ball 0 1 ⊆ {z | 0 < z.im} := by
    intro z hz
    refine lt_of_le_of_ne (hneg z hz) ?_
    intro he
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hθ.op z hz
    have := hneg (z - ((ε/2:ℝ):ℂ) * Complex.I) (hb (by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]; linarith))
    simp at this; linarith
  refine ⟨θ, {(a:ℂ), (b:ℂ)}, hθ, by simp, ?_, ?_, hI2, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact hAγ ⟨0, by simp, eA0'⟩
    · exact hAγ ⟨1, by simp, eA1'⟩
  · intro x hx
    rw [IsFace.union] at hx
    rcases hx with hx | hx
    · have hx9 : 0 < x.im := hI2 hx
      refine ⟨show 0 ≤ x.im from hx9.le, ?_⟩
      rw [mem_ball_zero_iff]
      by_contra hh
      push Not at hh
      have hr2' : 0 < r2 := hr0.trans ((hn 0 (by simp)).2.1.trans (hn 0 (by simp)).2.2)
      refine no_ray hθ hx (d := x) (by rintro rfl; rw [norm_zero] at hh; linarith) ?_
      intro t ht hm
      have h1 := (hSi _ hm).2
      have h2 : x + t * x = ((1 + t : ℝ) : ℂ) * x := by push_cast; ring
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
      nlinarith [norm_nonneg x]
    · refine ⟨(hSi x hx).1, ?_⟩
      rw [mem_ball_zero_iff]; exact (hSi x hx).2
  · rintro x ⟨hx, hx2⟩
    exact half_closure hθ.compact.isClosed hx2 hx (hI1.trans (image_mono ball_subset_closedBall))
  · intro x hx
    rcases hS1 x hx with h | ⟨c, rfl, -, -⟩
    · exact Or.inl (hAγ h)
    · exact Or.inr (Complex.ofReal_im c)
  · intro x hx hxP
    have hxa : x ≠ a := fun h => hxP (Or.inl h)
    have hxb : x ≠ b := fun h => hxP (Or.inr h)
    by_cases hxi : 0 < x.im
    · left
      have hxA : x ∈ A '' Icc 0 1 := by
        rcases hS1 x hx with h | ⟨c, rfl, -, -⟩
        · exact h
        · rw [Complex.ofReal_im] at hxi; exact absurd hxi (lt_irrefl _)
      refine ⟨hAγ hxA, ?_⟩
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hxi] with y hy hyS
      rcases hS1 y hyS with h | ⟨c, rfl, -, -⟩
      · exact hAγ h
      · exact absurd hy (by simp)
    · right
      have hxA : x ∉ A '' Icc 0 1 := by
        rintro ⟨u, hu, rfl⟩
        by_cases h2 : u = 0
        · rw [h2] at hxa; exact hxa eA0'
        by_cases h3 : u = 1
        · rw [h3] at hxb; exact hxb eA1'
        exact hxi (hAp u ⟨lt_of_le_of_ne hu.1 (Ne.symm h2), lt_of_le_of_ne hu.2 h3⟩)
      have hKc : IsClosed (A '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hAc).isClosed
      obtain ⟨δ, hδ, hδ2⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl x hxA
      have h2 : {z : ℂ | 0 < z.im} ∩ ball x δ ⊆ θ '' ball 0 1 := by
        refine hθ.conn_in ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected ?_ ?_
        · rw [Set.disjoint_left]
          rintro y ⟨hy, hy2⟩ hy'
          rcases hS1 y hy' with h | ⟨c, rfl, -, -⟩
          · exact hδ2 hy2 h
          · exact absurd hy (by simp)
        · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1
            (hθ.subset_closure (image_mono sphere_subset_closedBall hx)) _ isOpen_ball (mem_ball_self hδ)
          exact ⟨y, ⟨hI2 hy2, hy1⟩, hy2⟩
      filter_upwards [ball_mem_nhds x hδ] with y hy hy0
      exact half_closure hθ.compact.isClosed hy hy0 (h2.trans (image_mono ball_subset_closedBall))

end Rado

end RadoPart4

section RadoPart5
open Set Metric Topology Filter

namespace Rado

structure Fam {M : Type*} [TopologicalSpace M] (B V : Set M) (F : Set (Q2 → M)) : Prop where
  face : ∀ θ ∈ F, IsFace θ
  bd : ∀ θ ∈ F, Disjoint (θ '' ball 0 1) B
  dis : ∀ θ ∈ F, ∀ θ' ∈ F, θ ≠ θ' → Disjoint (θ '' ball 0 1) (θ' '' ball 0 1)
  edge : ∀ θ ∈ F, ∀ θ' ∈ F, ∀ x ∈ θ '' sphere 0 1, x ∈ θ' '' sphere 0 1 → x ∉ V →
    ∀ᶠ y in 𝓝 x, (y ∈ θ '' sphere 0 1 ↔ y ∈ θ' '' sphere 0 1)

lemma Fam.dis' {M : Type*} [TopologicalSpace M] {B V : Set M} {F : Set (Q2 → M)} (h : Fam B V F)
    {θ θ' : Q2 → M} (hθ : θ ∈ F) (hθ' : θ' ∈ F) (hne : θ ≠ θ') :
    Disjoint (θ '' ball 0 1) (θ' '' closedBall 0 1) :=
  ((h.dis θ hθ θ' hθ' hne).closure_right (h.face θ hθ).op).mono_right (h.face θ' hθ').subset_closure

lemma IsFace.open_image {M : Type*} [TopologicalSpace M] [T2Space M] {θ : Q2 → M} (h : IsFace θ)
    {U : Set Q2} (hU : IsOpen U) (hs : U ⊆ closedBall 0 1) : IsOpen (θ '' U) := by
  have h1 : U ⊆ ball 0 1 := by
    rw [← interior_closedBall (0:Q2) one_ne_zero]; exact hU.subset_interior_iff.2 hs
  have h2 : IsClosed (θ '' (closedBall 0 1 \ U)) :=
    (((isCompact_closedBall (0:Q2) 1).diff hU).image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed
  have h3 : θ '' U = θ '' ball 0 1 ∩ (θ '' (closedBall 0 1 \ U))ᶜ := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, h1 hu, rfl⟩, ?_⟩
      rintro ⟨v, hv, hv'⟩
      rw [h.inj hv.1 (hs hu) hv'] at hv
      exact hv.2 hu
    · rintro ⟨⟨u, hu, rfl⟩, hy⟩
      by_contra hh
      exact hy ⟨u, ⟨ball_subset_closedBall hu, fun h' => hh ⟨u, h', rfl⟩⟩, rfl⟩
  rw [h3]; exact h.op.inter h2.isOpen_compl

lemma IsFace.transport {M : Type*} [TopologicalSpace M] [T2Space M] {θ : Q2 → M} (h : IsFace θ)
    {S T : Set Q2} (hS : S ⊆ closedBall 0 1) (hT : T ⊆ closedBall 0 1) {z : Q2} (hz : z ∈ closedBall (0:Q2) 1)
    (he : ∀ᶠ y in 𝓝 z, (y ∈ S ↔ y ∈ T)) : ∀ᶠ y in 𝓝 (θ z), (y ∈ θ '' S ↔ y ∈ θ '' T) := by
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 he
  have h2 : IsClosed (θ '' (closedBall 0 1 \ U)) :=
    (((isCompact_closedBall (0:Q2) 1).diff hUo).image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed
  have h3 : θ z ∉ θ '' (closedBall 0 1 \ U) := by
    rintro ⟨v, hv, hv'⟩
    rw [h.inj hv.1 hz hv'] at hv
    exact hv.2 hzU
  filter_upwards [h2.isOpen_compl.mem_nhds h3] with y hy
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, (hU s ?_).1 hs, rfl⟩
    by_contra hh; exact hy ⟨s, ⟨hS hs, hh⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, (hU s ?_).2 hs, rfl⟩
    by_contra hh; exact hy ⟨s, ⟨hT hs, hh⟩, rfl⟩

/-- local form of a sup-norm sphere away from corners -/
lemma sphere_local {c x : Q2} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere c r) {i j : Fin 2}
    (hij : ∀ l, l = j ∨ l = i) (hj : |x j - c j| < r) :
    ∀ᶠ y in 𝓝 x, (y ∈ sphere c r ↔ y i = x i) := by
  have hle : ∀ l, |x l - c l| ≤ r := by
    have : dist x c ≤ r := (mem_sphere.1 hx).le
    rw [dist_pi_le_iff hr.le] at this
    exact fun l => by rw [← Real.dist_eq]; exact this l
  have hi : |x i - c i| = r := by
    refine le_antisymm (hle i) ?_
    by_contra hh
    push Not at hh
    have : dist x c < r := by
      rw [dist_pi_lt_iff hr]
      intro l
      rw [Real.dist_eq]
      rcases hij l with rfl | rfl
      · exact hj
      · exact hh
    rw [mem_sphere.1 hx] at this; exact lt_irrefl _ this
  have e1 : ∀ᶠ y in 𝓝 x, |y j - c j| < r :=
    (continuous_abs.comp ((continuous_apply j).sub continuous_const)).tendsto x |>.eventually (gt_mem_nhds hj)
  have e2 : ∀ᶠ y in 𝓝 x, |y i - x i| < r :=
    (continuous_abs.comp ((continuous_apply i).sub continuous_const)).tendsto x |>.eventually
      (gt_mem_nhds (by simpa using hr))
  filter_upwards [e1, e2] with y h1 h2
  constructor
  · intro hy
    have hle' : |y i - c i| ≤ r := by
      have : dist y c ≤ r := (mem_sphere.1 hy).le
      rw [dist_pi_le_iff hr.le] at this
      rw [← Real.dist_eq]; exact this i
    have h3 : |y i - c i| = r := by
      refine le_antisymm hle' ?_
      by_contra hh
      push Not at hh
      have : dist y c < r := by
        rw [dist_pi_lt_iff hr]
        intro l
        rw [Real.dist_eq]
        rcases hij l with rfl | rfl
        · exact h1
        · exact hh
      rw [mem_sphere.1 hy] at this; exact lt_irrefl _ this
    rw [abs_lt] at h2
    rcases abs_eq hr.le |>.1 h3 with h4 | h4 <;> rcases abs_eq hr.le |>.1 hi with h5 | h5 <;> linarith
  · intro hy
    rw [mem_sphere]
    refine le_antisymm ?_ ?_
    · rw [dist_pi_le_iff hr.le]
      intro l
      rw [Real.dist_eq]
      rcases hij l with rfl | rfl
      · exact h1.le
      · rw [hy, hi]
    · calc r = dist (y i) (c i) := by rw [Real.dist_eq, hy, hi]
        _ ≤ dist y c := dist_le_pi_dist y c i

lemma other2 : ∀ j : Fin 2, ∃ i : Fin 2, ∀ l, l = j ∨ l = i := by decide

/-! ### the grid -/

def Gc (k : ℕ) : Set ℝ := {x | ∃ a : ℕ, a < k ∧ x = -1 + (2 * a + 1) / k}
def Gl (k : ℕ) : Set ℝ := {x | ∃ a : ℕ, a ≤ k ∧ x = -1 + 2 * a / k}
def Cts (k : ℕ) : Set Q2 := {c | ∀ j, c j ∈ Gc k}
def Crn (k : ℕ) : Set Q2 := {c | ∀ j, c j ∈ Gl k}

lemma Gc_finite (k : ℕ) : (Gc k).Finite :=
  ((Set.finite_lt_nat k).image fun a : ℕ => (-1 + (2 * a + 1) / k : ℝ)).subset (by
    rintro x ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)

lemma Gl_finite (k : ℕ) : (Gl k).Finite :=
  ((Set.finite_le_nat k).image fun a : ℕ => (-1 + 2 * a / k : ℝ)).subset (by
    rintro x ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)

lemma pi_finite {S : Set ℝ} (hS : S.Finite) : {c : Q2 | ∀ j, c j ∈ S}.Finite := by
  have := Set.Finite.pi' (fun _ : Fin 2 => hS)
  exact this

variable {k : ℕ}

lemma Gc_le (hk : 0 < k) {c x : ℝ} (hc : c ∈ Gc k) (hx : |x - c| ≤ 1 / k) : |x| ≤ 1 := by
  obtain ⟨a, ha, rfl⟩ := hc
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : (a:ℝ) + 1 ≤ k := by exact_mod_cast ha
  have h0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  rw [abs_le] at hx ⊢
  have h2 : (2 * (a:ℝ) + 1) / k + 1 / k ≤ 2 := by
    rw [← add_div, div_le_iff₀ hk']; linarith
  have h3 : 0 ≤ (2 * (a:ℝ) + 1) / k - 1 / k := by
    rw [← sub_div]; apply div_nonneg <;> linarith
  constructor <;> linarith [hx.1, hx.2]

lemma Gc_eq (hk : 0 < k) {c c' x : ℝ} (hc : c ∈ Gc k) (hc' : c' ∈ Gc k) (hx : |x - c| < 1 / k)
    (hx' : |x - c'| < 1 / k) : c = c' := by
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨b, hb, rfl⟩ := hc'
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [abs_lt] at hx hx'
  have h1 : (2 * (a:ℝ) + 1) / k < (2 * (b:ℝ) + 1) / k + 2 / k := by
    have : (2:ℝ) / k = 1 / k + 1 / k := by ring
    linarith [hx.1, hx'.2]
  have h2 : (2 * (b:ℝ) + 1) / k < (2 * (a:ℝ) + 1) / k + 2 / k := by
    have : (2:ℝ) / k = 1 / k + 1 / k := by ring
    linarith [hx'.1, hx.2]
  rw [← add_div, div_lt_div_iff_of_pos_right hk'] at h1 h2
  have h3 : a < b + 1 := by exact_mod_cast (by linarith : (a:ℝ) < b + 1)
  have h4 : b < a + 1 := by exact_mod_cast (by linarith : (b:ℝ) < a + 1)
  have : a = b := by omega
  rw [this]

lemma Gc_edge (hk : 0 < k) {c x : ℝ} (hc : c ∈ Gc k) (hx : |x - c| = 1 / k) : x ∈ Gl k := by
  obtain ⟨a, ha, rfl⟩ := hc
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rcases abs_eq (by positivity) |>.1 hx with h | h
  · exact ⟨a + 1, ha, by push_cast; linear_combination h⟩
  · exact ⟨a, ha.le, by linear_combination h⟩

lemma Gc_cov (hk : 0 < k) {x : ℝ} (hx : |x| ≤ 1) : ∃ c ∈ Gc k, |x - c| ≤ 1 / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [abs_le] at hx
  by_cases h1 : x = 1
  · refine ⟨_, ⟨k - 1, by omega, rfl⟩, ?_⟩
    rw [h1, Nat.cast_sub hk]
    have : (1 - (-1 + (2 * ((k:ℝ) - (1:ℕ)) + 1) / k)) = 1 / k := by field_simp; push_cast; ring
    rw [this, abs_of_pos (by positivity)]
  · have h2 : x < 1 := lt_of_le_of_ne hx.2 h1
    have h3 : 0 ≤ (x + 1) * k / 2 := by have := hx.1; have : 0 ≤ x + 1 := by linarith
                                        positivity
    have f1 := Nat.floor_le h3
    have f2 := Nat.lt_floor_add_one ((x + 1) * k / 2)
    set a := ⌊(x + 1) * k / 2⌋₊
    refine ⟨_, ⟨a, ?_, rfl⟩, ?_⟩
    · have : (a:ℝ) < k := by nlinarith
      exact_mod_cast this
    · have : x - (-1 + (2 * (a:ℝ) + 1) / k) = ((x + 1) * k - 2 * a - 1) / k := by field_simp; ring
      rw [this, abs_div, abs_of_pos hk', div_le_div_iff_of_pos_right hk', abs_le]
      constructor <;> linarith

lemma cell_sub (hk : 0 < k) {c : Q2} (hc : c ∈ Cts k) : closedBall c (1/k) ⊆ closedBall 0 1 := by
  intro x hx
  rw [mem_closedBall, dist_pi_le_iff (by positivity)] at hx
  rw [mem_closedBall, dist_pi_le_iff zero_le_one]
  intro j
  have := Gc_le hk (hc j) (by rw [← Real.dist_eq]; exact hx j)
  rw [Real.dist_eq]; simpa using this

lemma cell_cov (hk : 0 < k) {x : Q2} (hx : x ∈ closedBall (0:Q2) 1) : ∃ c ∈ Cts k, x ∈ closedBall c (1/k) := by
  rw [mem_closedBall, dist_pi_le_iff zero_le_one] at hx
  have : ∀ j, ∃ c ∈ Gc k, |x j - c| ≤ 1 / k := fun j => Gc_cov hk (by
    have := hx j; rw [Real.dist_eq] at this; simpa using this)
  choose c hc hc' using this
  refine ⟨c, hc, ?_⟩
  rw [mem_closedBall, dist_pi_le_iff (by positivity)]
  intro j; rw [Real.dist_eq]; exact hc' j

lemma cell_dis (hk : 0 < k) {c c' : Q2} (hc : c ∈ Cts k) (hc' : c' ∈ Cts k) (hne : c ≠ c') :
    Disjoint (ball c (1/k)) (ball c' (1/k)) := by
  have hk' : (0:ℝ) < 1 / k := by positivity
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_ball, dist_pi_lt_iff hk'] at hx hx'
  exact hne (funext fun j => Gc_eq hk (hc j) (hc' j) (by rw [← Real.dist_eq]; exact hx j)
    (by rw [← Real.dist_eq]; exact hx' j))

lemma cell_lt (hk : 0 < k) {c x : Q2} (hc : c ∈ Cts k) (hx : x ∈ sphere c (1/k)) {j : Fin 2} (hj : x j ∉ Gl k) :
    |x j - c j| < 1 / k := by
  have hk' : (0:ℝ) < 1 / k := by positivity
  have h1 : dist x c ≤ 1 / k := (mem_sphere.1 hx).le
  rw [dist_pi_le_iff hk'.le] at h1
  refine lt_of_le_of_ne (by rw [← Real.dist_eq]; exact h1 j) fun e => hj (Gc_edge hk (hc j) e)

lemma cell_edge (hk : 0 < k) {c c' x : Q2} (hc : c ∈ Cts k) (hc' : c' ∈ Cts k) (hx : x ∈ sphere c (1/k))
    (hx' : x ∈ sphere c' (1/k)) (hxn : x ∉ Crn k) :
    ∀ᶠ y in 𝓝 x, (y ∈ sphere c (1/k) ↔ y ∈ sphere c' (1/k)) := by
  have hk' : (0:ℝ) < 1 / k := by positivity
  simp only [Crn, mem_ofPred_eq, not_forall] at hxn
  obtain ⟨j, hj⟩ := hxn
  obtain ⟨i, hi⟩ := other2 j
  filter_upwards [sphere_local hk' hx hi (cell_lt hk hc hx hj),
    sphere_local hk' hx' hi (cell_lt hk hc' hx' hj)] with y h1 h2
  rw [h1, h2]

lemma cell_edge0 (hk : 0 < k) {c x : Q2} (hc : c ∈ Cts k) (hx : x ∈ sphere c (1/k))
    (hx' : x ∈ sphere (0:Q2) 1) (hxn : x ∉ Crn k) :
    ∀ᶠ y in 𝓝 x, (y ∈ sphere c (1/k) ↔ y ∈ sphere (0:Q2) 1) := by
  have hk' : (0:ℝ) < 1 / k := by positivity
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  simp only [Crn, mem_ofPred_eq, not_forall] at hxn
  obtain ⟨j, hj⟩ := hxn
  obtain ⟨i, hi⟩ := other2 j
  have h3 : |x j - (0:Q2) j| < 1 := by
    have h1 : dist x 0 ≤ 1 := (mem_sphere.1 hx').le
    rw [dist_pi_le_iff zero_le_one] at h1
    have h2 := h1 j
    rw [Real.dist_eq] at h2
    refine lt_of_le_of_ne h2 fun e => hj ?_
    rw [Pi.zero_apply, sub_zero] at e
    rcases abs_eq zero_le_one |>.1 e with h | h
    · exact ⟨k, le_rfl, by rw [h]; field_simp; ring⟩
    · exact ⟨0, Nat.zero_le _, by rw [h]; simp⟩
  filter_upwards [sphere_local hk' hx hi (cell_lt hk hc hx hj),
    sphere_local one_pos hx' hi h3] with y h1 h2
  rw [h1, h2]

/-! ### rescaled faces -/

def sc (c : Q2) (r : ℝ) (z : Q2) : Q2 := c + r • z

lemma sc_dist (c : Q2) {r : ℝ} (hr : 0 < r) (z : Q2) : dist (sc c r z) c = r * ‖z‖ := by
  rw [sc, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]

lemma sc_inj (c : Q2) {r : ℝ} (hr : 0 < r) : Function.Injective (sc c r) := by
  intro x y h
  have := add_left_cancel h
  exact smul_right_injective Q2 hr.ne' this

lemma sc_surj (c : Q2) {r : ℝ} (hr : 0 < r) (x : Q2) : sc c r (r⁻¹ • (x - c)) = x := by
  rw [sc, smul_inv_smul₀ hr.ne', add_sub_cancel]

lemma sc_ball (c : Q2) {r : ℝ} (hr : 0 < r) : sc c r '' ball 0 1 = ball c r := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, sc_dist c hr]; nlinarith
  · intro hx
    refine ⟨_, ?_, sc_surj c hr x⟩
    rw [mem_ball_zero_iff]
    rw [mem_ball, ← sc_surj c hr x, sc_dist c hr] at hx
    by_contra hh; push Not at hh; nlinarith

lemma sc_closedBall (c : Q2) {r : ℝ} (hr : 0 < r) : sc c r '' closedBall 0 1 = closedBall c r := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, sc_dist c hr]; nlinarith
  · intro hx
    refine ⟨_, ?_, sc_surj c hr x⟩
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, ← sc_surj c hr x, sc_dist c hr] at hx
    by_contra hh; push Not at hh; nlinarith

lemma sc_sphere (c : Q2) {r : ℝ} (hr : 0 < r) : sc c r '' sphere 0 1 = sphere c r := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_sphere, sc_dist c hr, hz, mul_one]
  · intro hx
    refine ⟨_, ?_, sc_surj c hr x⟩
    rw [mem_sphere_zero_iff_norm]
    rw [mem_sphere, ← sc_surj c hr x, sc_dist c hr] at hx
    exact mul_left_cancel₀ hr.ne' (by rw [hx, mul_one])

lemma IsFace.sc {M : Type*} [TopologicalSpace M] [T2Space M] {θ : Q2 → M} (h : IsFace θ) {c : Q2} {r : ℝ}
    (hr : 0 < r) (hs : closedBall c r ⊆ closedBall 0 1) : IsFace (θ ∘ sc c r) := by
  have hm : MapsTo (Rado.sc c r) (closedBall 0 1) (closedBall 0 1) := fun x hx =>
    hs (sc_closedBall c hr ▸ mem_image_of_mem _ hx)
  refine ⟨h.cont.comp (by unfold Rado.sc; fun_prop) hm, h.inj.comp (sc_inj c hr).injOn hm, ?_⟩
  rw [image_comp, sc_ball c hr]
  exact h.open_image isOpen_ball (ball_subset_closedBall.trans hs)

end Rado

end RadoPart5

section RadoPart6
open Set Metric Topology Filter

namespace Rado

/-- clamp retraction to the unit ball -/
lemma exists_retr : ∃ r : Q2 → Q2, Continuous r ∧ (∀ q, r q ∈ closedBall (0:Q2) 1) ∧
    ∀ q ∈ closedBall (0:Q2) 1, r q = q := by
  have hpos : ∀ q : Q2, 0 < max 1 ‖q‖ := fun q => lt_max_of_lt_left one_pos
  refine ⟨fun q => (max 1 ‖q‖)⁻¹ • q, ?_, ?_, ?_⟩
  · exact Continuous.smul (Continuous.inv₀ (by fun_prop) fun q => (hpos q).ne') continuous_id
  · intro q
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos q).le, inv_mul_le_iff₀ (hpos q), mul_one]
    exact le_max_right _ _
  · intro q hq
    rw [mem_closedBall_zero_iff] at hq
    simp only [max_eq_left hq, inv_one, one_smul]

variable {M : Type*} [TopologicalSpace M] [T2Space M]

lemma IsFace.lebesgue {θ : Q2 → M} (h : IsFace θ) (W : Set (Set M)) (hW : ∀ w ∈ W, IsOpen w)
    (hcov : ∀ x, ∃ w ∈ W, x ∈ w) : ∃ δ > 0, ∀ c ∈ closedBall (0:Q2) 1, ∃ w ∈ W,
      ∀ x ∈ closedBall (0:Q2) 1, dist x c < δ → θ x ∈ w := by
  obtain ⟨r, hr, hrm, hrf⟩ := exists_retr
  have hc : Continuous (θ ∘ r) := h.cont.comp_continuous hr hrm
  obtain ⟨δ, hδ, hl⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0:Q2) 1)
    (c := fun w : W => (θ ∘ r) ⁻¹' w.1) (fun w => (hW _ w.2).preimage hc) (by
      intro x _
      obtain ⟨w, hw, hx⟩ := hcov ((θ ∘ r) x)
      exact mem_iUnion.2 ⟨⟨w, hw⟩, hx⟩)
  refine ⟨δ, hδ, fun c hc => ?_⟩
  obtain ⟨⟨w, hw⟩, hl⟩ := hl c hc
  refine ⟨w, hw, fun x hx hxc => ?_⟩
  have := hl (mem_ball.2 hxc)
  simpa [hrf x hx] using this

theorem Fam.refine {B V : Set M} {F : Set (Q2 → M)} (hF : Fam B V F) (hfin : F.Finite) (hV : V.Finite)
    (F0 : Set (Q2 → M)) (hF0 : F0 ⊆ F) (W : Set (Set M)) (hW : ∀ w ∈ W, IsOpen w)
    (hcov : ∀ x, ∃ w ∈ W, x ∈ w) :
    ∃ (V' : Set M) (F' : Set (Q2 → M)), Fam B V' F' ∧ F'.Finite ∧ V'.Finite ∧ V ⊆ V' ∧
      (V' ⊆ V ∪ ⋃ θ ∈ F0, θ '' closedBall 0 1) ∧ F \ F0 ⊆ F' ∧
      (∀ θ' ∈ F', θ' ∈ F \ F0 ∨ ((∃ θ ∈ F0, θ' '' closedBall 0 1 ⊆ θ '' closedBall 0 1) ∧
        ∃ w ∈ W, θ' '' closedBall 0 1 ⊆ w)) ∧
      (⋃ θ ∈ F', θ '' closedBall 0 1) = ⋃ θ ∈ F, θ '' closedBall 0 1 := by
  have hF0f := hfin.subset hF0
  have h1 : ∀ θ : Q2 → M, ∃ δ > 0, θ ∈ F0 → ∀ c ∈ closedBall (0:Q2) 1, ∃ w ∈ W,
      ∀ x ∈ closedBall (0:Q2) 1, dist x c < δ → θ x ∈ w := by
    intro θ
    by_cases h : θ ∈ F0
    · obtain ⟨δ, hδ, h2⟩ := (hF.face θ (hF0 h)).lebesgue W hW hcov
      exact ⟨δ, hδ, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose δ hδ hl using h1
  obtain ⟨k, hk, hkδ⟩ : ∃ k : ℕ, 0 < k ∧ ∀ θ ∈ F0, (1 / k : ℝ) < δ θ := by
    have h2 : ∀ᶠ k : ℕ in atTop, ∀ θ ∈ F0, (1 / k : ℝ) < δ θ := by
      rw [eventually_all_finite hF0f]
      intro θ _
      exact tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hδ θ))
    obtain ⟨k, hk1, hk2⟩ := (h2.and (eventually_gt_atTop 0)).exists
    exact ⟨k, hk2, hk1⟩
  have hk' : (0:ℝ) < 1 / k := by positivity
  -- index set
  let I : Set ((Q2 → M) × Q2 × ℝ) := {p | (p.1 ∈ F \ F0 ∧ p.2 = (0, 1)) ∨ (p.1 ∈ F0 ∧ p.2.1 ∈ Cts k ∧ p.2.2 = 1 / k)}
  let V' : Set M := V ∪ ⋃ θ ∈ F0, θ '' (Crn k ∩ closedBall 0 1)
  have hIF : ∀ p ∈ I, p.1 ∈ F := by
    rintro p (h | h)
    · exact h.1.1
    · exact hF0 h.1
  have hIr : ∀ p ∈ I, 0 < p.2.2 ∧ closedBall p.2.1 p.2.2 ⊆ closedBall 0 1 := by
    rintro p (h | h)
    · rw [h.2]; exact ⟨one_pos, subset_rfl⟩
    · rw [h.2.2]; exact ⟨hk', cell_sub hk h.2.1⟩
  have hIp : ∀ θ c r, (θ, c, r) ∈ I → ∀ c' r', (θ, c', r') ∈ I → (c, r) ≠ (c', r') →
      Disjoint (ball c r) (ball c' r') := by
    rintro θ c r (h | h) c' r' (h' | h') hne
    · exact absurd (h.2.trans h'.2.symm) hne
    · exact absurd h'.1 h.1.2
    · exact absurd h.1 h'.1.2
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨h1', h2', h3'⟩ := h'
      simp only at h1 h2 h3 h1' h2' h3'
      subst h3; subst h3'
      exact cell_dis hk h2 h2' fun e => hne (by rw [e])
  have hIe : ∀ θ c r, (θ, c, r) ∈ I → ∀ c' r', (θ, c', r') ∈ I → ∀ x ∈ sphere c r, x ∈ sphere c' r' →
      θ x ∉ V' → ∀ᶠ y in 𝓝 x, (y ∈ sphere c r ↔ y ∈ sphere c' r') := by
    rintro θ c r (h | h) c' r' (h' | h') x hx hx' hxV
    · have : (c, r) = (c', r') := h.2.trans h'.2.symm
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]; exact Eventually.of_forall fun _ => Iff.rfl
    · exact absurd h'.1 h.1.2
    · exact absurd h.1 h'.1.2
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨h1', h2', h3'⟩ := h'
      simp only at h1 h2 h3 h1' h2' h3'
      subst h3; subst h3'
      refine cell_edge hk h2 h2' hx hx' fun hc => hxV (Or.inr ?_)
      exact mem_iUnion₂.2 ⟨θ, h1, x, ⟨hc, cell_sub hk h2 (sphere_subset_closedBall hx)⟩, rfl⟩
  have hIe0 : ∀ θ c r, (θ, c, r) ∈ I → ∀ x ∈ sphere c r, x ∈ sphere (0:Q2) 1 →
      θ x ∉ V' → ∀ᶠ y in 𝓝 x, (y ∈ sphere c r ↔ y ∈ sphere (0:Q2) 1) := by
    rintro θ c r (h | h) x hx hx' hxV
    · have : (c, r) = (0, 1) := h.2
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]; exact Eventually.of_forall fun _ => Iff.rfl
    · obtain ⟨h1, h2, h3⟩ := h
      simp only at h1 h2 h3
      subst h3
      refine cell_edge0 hk h2 hx hx' fun hc => hxV (Or.inr ?_)
      exact mem_iUnion₂.2 ⟨θ, h1, x, ⟨hc, cell_sub hk h2 (sphere_subset_closedBall hx)⟩, rfl⟩
  have hIfin : I.Finite := by
    refine ((hfin.prod ((pi_finite (Gc_finite k)).insert 0 |>.prod ((finite_singleton (1/k:ℝ)).insert 1)))).subset ?_
    rintro ⟨θ, c, r⟩ (h | h)
    · have h2 : (c, r) = (0, 1) := h.2
      rw [Prod.mk.injEq] at h2
      exact ⟨h.1.1, Or.inl h2.1, Or.inl h2.2⟩
    · exact ⟨hF0 h.1, Or.inr h.2.1, Or.inr h.2.2⟩
  let Φ : ((Q2 → M) × Q2 × ℝ) → (Q2 → M) := fun p => p.1 ∘ sc p.2.1 p.2.2
  have hball : ∀ p ∈ I, Φ p '' ball 0 1 = p.1 '' ball p.2.1 p.2.2 := fun p hp => by
    simp only [Φ]; rw [image_comp, sc_ball _ (hIr p hp).1]
  have hcball : ∀ p ∈ I, Φ p '' closedBall 0 1 = p.1 '' closedBall p.2.1 p.2.2 := fun p hp => by
    simp only [Φ]; rw [image_comp, sc_closedBall _ (hIr p hp).1]
  have hsph : ∀ p ∈ I, Φ p '' sphere 0 1 = p.1 '' sphere p.2.1 p.2.2 := fun p hp => by
    simp only [Φ]; rw [image_comp, sc_sphere _ (hIr p hp).1]
  have hbs : ∀ p ∈ I, ball p.2.1 p.2.2 ⊆ ball 0 1 := by
    intro p hp
    rw [← interior_closedBall (0:Q2) one_ne_zero]
    exact isOpen_ball.subset_interior_iff.2 (ball_subset_closedBall.trans (hIr p hp).2)
  have hid : ∀ θ ∈ F \ F0, (θ, (0:Q2), (1:ℝ)) ∈ I ∧ Φ (θ, (0:Q2), (1:ℝ)) = θ := by
    intro θ hθ
    refine ⟨Or.inl ⟨hθ, rfl⟩, ?_⟩
    ext1 z; simp [Φ, sc]
  refine ⟨V', Φ '' I, ⟨?_, ?_, ?_, ?_⟩, hIfin.image _, ?_, subset_union_left, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hF.face _ (hIF p hp)).sc (hIr p hp).1 (hIr p hp).2
  · rintro _ ⟨p, hp, rfl⟩
    rw [hball p hp]
    exact (hF.bd _ (hIF p hp)).mono_left (image_mono (hbs p hp))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ hne
    rw [hball p hp, hball p' hp']
    by_cases h : p.1 = p'.1
    · obtain ⟨θ, c, r⟩ := p
      obtain ⟨θ', c', r'⟩ := p'
      simp only at h
      subst h
      have h2 := hIp θ c r hp c' r' hp' fun e => hne (by simp only [Φ]; rw [Prod.mk.injEq] at e; rw [e.1, e.2])
      have hi := (hF.face θ (hIF _ hp)).inj
      rw [Set.disjoint_left] at h2 ⊢
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have := hi (ball_subset_closedBall (hbs _ hp' hy)) (ball_subset_closedBall (hbs _ hp hx)) hxy
      subst this
      exact h2 hx hy
    · exact (hF.dis _ (hIF p hp) _ (hIF p' hp') h).mono (image_mono (hbs p hp)) (image_mono (hbs p' hp'))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ x hx hx' hxV
    rw [hsph p hp] at hx ⊢
    rw [hsph p' hp'] at hx' ⊢
    obtain ⟨θ, c, r⟩ := p
    obtain ⟨θ', c', r'⟩ := p'
    simp only at hx hx' ⊢
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', hzz⟩ := hx'
    replace hzz : θ' z' = θ z := hzz
    replace hxV : θ z ∉ V' := hxV
    have hfθ := hF.face θ (hIF _ hp)
    have hs1 : sphere c r ⊆ closedBall 0 1 := sphere_subset_closedBall.trans (hIr _ hp).2
    have hs1' : sphere c' r' ⊆ closedBall 0 1 := sphere_subset_closedBall.trans (hIr _ hp').2
    by_cases h : θ = θ'
    · subst h
      have := hfθ.inj (hs1' hz') (hs1 hz) hzz
      subst this
      exact hfθ.transport hs1 hs1' (hs1 hz) (hIe θ c r hp c' r' hp' _ hz hz' hxV)
    · have hfθ' := hF.face θ' (hIF _ hp')
      have k1 : z ∈ sphere (0:Q2) 1 := by
        rcases (cb_eq ▸ hs1 hz : z ∈ ball (0:Q2) 1 ∪ sphere 0 1) with h2 | h2
        · exact absurd ⟨z', hs1' hz', hzz⟩ (Set.disjoint_left.1 (hF.dis' (hIF _ hp) (hIF _ hp') h) ⟨z, h2, rfl⟩)
        · exact h2
      have k2 : z' ∈ sphere (0:Q2) 1 := by
        rcases (cb_eq ▸ hs1' hz' : z' ∈ ball (0:Q2) 1 ∪ sphere 0 1) with h2 | h2
        · exact absurd ⟨z, hs1 hz, hzz.symm⟩
            (Set.disjoint_left.1 (hF.dis' (hIF _ hp') (hIF _ hp) (Ne.symm h)) ⟨z', h2, rfl⟩)
        · exact h2
      have g1 := hfθ.transport hs1 sphere_subset_closedBall (hs1 hz) (hIe0 θ c r hp z hz k1 hxV)
      have g2 := hfθ'.transport hs1' sphere_subset_closedBall (hs1' hz') (hIe0 θ' c' r' hp' z' hz' k2 (by rw [hzz]; exact hxV))
      have g3 := hF.edge θ (hIF _ hp) θ' (hIF _ hp') (θ z) ⟨z, k1, rfl⟩ ⟨z', k2, hzz⟩ fun h => hxV (Or.inl h)
      rw [hzz] at g2
      filter_upwards [g1, g2, g3] with y e1 e2 e3
      rw [e1, e2, e3]
  · refine hV.union (hF0f.biUnion fun θ _ => ?_)
    exact ((pi_finite (Gl_finite k)).inter_of_left _).image _
  · refine union_subset_union_right _ (iUnion₂_mono fun θ _ => image_mono inter_subset_right)
  · intro θ hθ
    exact ⟨_, (hid θ hθ).1, (hid θ hθ).2⟩
  · rintro _ ⟨p, hp, rfl⟩
    rcases hp with h | h
    · left
      obtain ⟨θ, q⟩ := p
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      subst h2
      rw [(hid θ h1).2]; exact h1
    · right
      rw [hcball p (Or.inr h)]
      refine ⟨⟨p.1, h.1, image_mono (hIr p (Or.inr h)).2⟩, ?_⟩
      have hc := (hIr p (Or.inr h)).2 (mem_closedBall_self (hIr p (Or.inr h)).1.le)
      obtain ⟨w, hw, hw2⟩ := hl p.1 h.1 _ hc
      refine ⟨w, hw, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      refine hw2 x ((hIr p (Or.inr h)).2 hx) (lt_of_le_of_lt hx ?_)
      rw [h.2.2]; exact hkδ p.1 h.1
  · ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩
      rw [hcball p hp] at hy
      exact ⟨p.1, hIF p hp, image_mono (hIr p hp).2 hy⟩
    · rintro ⟨θ, hθ, hy⟩
      by_cases h : θ ∈ F0
      · obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨c, hc, hxc⟩ := cell_cov hk hx
        have hp : (θ, c, (1/k:ℝ)) ∈ I := Or.inr ⟨h, hc, rfl⟩
        refine ⟨_, ⟨_, hp, rfl⟩, ?_⟩
        rw [hcball _ hp]; exact ⟨x, hxc, rfl⟩
      · refine ⟨_, ⟨_, (hid θ ⟨hθ, h⟩).1, rfl⟩, ?_⟩
        rw [(hid θ ⟨hθ, h⟩).2]; exact hy

end Rado

end RadoPart6

section RadoPart7
open Set Metric Topology Filter

namespace Rado

lemma exists_sigma : ∃ σ : ℝ → Q2, Continuous σ ∧ (∀ t, ∀ n : ℤ, σ (t + n) = σ t) ∧
    (∀ s t, σ s = σ t → ∃ n : ℤ, s = t + n) ∧ range σ = sphere 0 1 := by
  obtain ⟨h, h1, h2, h3⟩ := exists_model
  let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * t)
  have hen : ∀ t, ‖e t‖ = 1 := by
    intro t
    have : (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [e]
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hsur : ∀ z : ℂ, ‖z‖ = 1 → ∃ t, e t = z := by
    intro z hz
    refine ⟨z.arg / (2 * Real.pi), ?_⟩
    have h4 : (2 * Real.pi * Complex.I * ((z.arg / (2 * Real.pi) : ℝ) : ℂ) : ℂ) = z.arg * Complex.I := by
      push_cast
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    simp only [e]
    rw [h4]
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  refine ⟨fun t => h.symm (cE (e t)), ?_, ?_, ?_, ?_⟩
  · exact h.symm.continuous.comp (cE.continuous.comp (by fun_prop))
  · intro t n
    have : e (t + n) = e t := by
      simp only [e]
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    simp only [this]
  · intro s t hst
    have h5 := cE.injective (h.symm.injective hst)
    simp only [e] at h5
    rw [Complex.exp_eq_exp_iff_exists_int] at h5
    obtain ⟨n, hn⟩ := h5
    refine ⟨n, ?_⟩
    have h6 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h7 : (s : ℂ) = t + n := mul_left_cancel₀ h6 (by rw [hn]; ring)
    exact_mod_cast h7
  · ext q
    constructor
    · rintro ⟨t, rfl⟩
      have : cE (e t) ∈ h '' sphere 0 1 := by
        rw [h3, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hen]
      obtain ⟨q, hq, hq'⟩ := this
      simp only [← hq', Homeomorph.symm_apply_apply]; exact hq
    · intro hq
      have : h q ∈ sphere (0:E2) 1 := h3 ▸ mem_image_of_mem h hq
      obtain ⟨t, ht⟩ := hsur (cE.symm (h q)) (by
        rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 this)
      exact ⟨t, by simp [ht]⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- one-dimensional invariance of domain for boundary circles -/
lemma local_rev {θ θ' : Q2 → M} (hθ : IsFace θ) (hθ' : IsFace θ') {x : M} (hx : x ∈ θ '' sphere 0 1)
    (hx' : x ∈ θ' '' sphere 0 1) (h : ∀ᶠ y in 𝓝 x, y ∈ θ '' sphere 0 1 → y ∈ θ' '' sphere 0 1) :
    ∀ᶠ y in 𝓝 x, y ∈ θ' '' sphere 0 1 → y ∈ θ '' sphere 0 1 := by
  obtain ⟨σ, hσc, hσp, hσi, hσr⟩ := exists_sigma
  have hσs : ∀ t, σ t ∈ sphere (0:Q2) 1 := fun t => hσr ▸ mem_range_self t
  have hcirc : ∀ {θ : Q2 → M}, IsFace θ → ∀ {x : M}, x ∈ θ '' sphere 0 1 → ∃ a : ℝ → M, Continuous a ∧
      a 0 = x ∧ (∀ s t, a s = a t → ∃ n : ℤ, s = t + n) ∧ (∀ t, ∀ n : ℤ, a (t + n) = a t) ∧
      range a = θ '' sphere 0 1 := by
    intro θ hθ x hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [← hσr] at hq
    obtain ⟨t0, rfl⟩ := hq
    refine ⟨fun t => θ (σ (t0 + t)), ?_, by simp, ?_, ?_, ?_⟩
    · exact hθ.cont.comp_continuous (hσc.comp (by fun_prop)) fun t => sphere_subset_closedBall (hσs _)
    · intro s t hst
      obtain ⟨n, hn⟩ := hσi _ _ (hθ.inj (sphere_subset_closedBall (hσs _)) (sphere_subset_closedBall (hσs _)) hst)
      exact ⟨n, by linarith⟩
    · intro t n
      simp only [← add_assoc, hσp]
    · ext y
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, hσs _, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        rw [← hσr] at hq
        obtain ⟨s, rfl⟩ := hq
        exact ⟨s - t0, by simp⟩
  obtain ⟨a, hac, ha0, hai, -, har⟩ := hcirc hθ hx
  obtain ⟨b, hbc, hb0, hbi, hbp, hbr⟩ := hcirc hθ' hx'
  rw [← har, ← hbr] at h ⊢
  -- near x, range b is parametrised by (-1/3,1/3)
  have hKc : IsClosed (b '' Icc (1/3) (2/3)) := (isCompact_Icc.image hbc).isClosed
  have hKx : x ∉ b '' Icc (1/3) (2/3) := by
    rintro ⟨t, ht, htx⟩
    obtain ⟨n, hn⟩ := hbi t 0 (htx.trans hb0.symm)
    rw [zero_add] at hn
    have h1 : (0:ℝ) < n := by rw [← hn]; linarith [ht.1]
    have h2 : (n:ℝ) < 1 := by rw [← hn]; linarith [ht.2]
    have h3 : 0 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    omega
  have hloc : ∀ y, y ∉ b '' Icc (1/3) (2/3) → y ∈ range b → ∃ u ∈ Ioo (-1/3:ℝ) (1/3), b u = y := by
    rintro y hy ⟨t, rfl⟩
    have h1 := hbp t (-⌊t + 1/3⌋)
    have f1 := Int.floor_le (t + 1/3)
    have f2 := Int.lt_floor_add_one (t + 1/3)
    push_cast at h1
    set u := t + -(⌊t + 1/3⌋:ℝ)
    by_cases h2 : u < 1/3
    · refine ⟨u, ⟨?_, h2⟩, h1⟩
      rcases (show -1/3 ≤ u by simp only [u]; linarith).eq_or_lt with h3 | h3
      · exfalso
        refine hy ⟨2/3, by constructor <;> norm_num, ?_⟩
        rw [← h1, ← h3]
        have := hbp (-1/3) 1
        rw [← this]; norm_num
      · exact h3
    · exact absurd ⟨u, ⟨not_lt.1 h2, by simp only [u]; linarith⟩, h1⟩ hy
  have hbinj : InjOn b (Icc (-1/3) (1/3)) := by
    intro s hs t ht hst
    obtain ⟨n, hn⟩ := hbi s t hst
    have h1 : (-1:ℝ) < n := by linarith [hs.1, ht.2]
    have h2 : (n:ℝ) < 1 := by linarith [hs.2, ht.1]
    have h3 : -1 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    have : n = 0 := by omega
    rw [hn, this]; simp
  let β := Function.invFunOn b (Icc (-1/3) (1/3))
  have hβc : ContinuousOn β (b '' Icc (-1/3) (1/3)) := inv_cont isCompact_Icc hbc.continuousOn hbinj
  have hβ : ∀ y ∈ b '' Icc (-1/3:ℝ) (1/3), b (β y) = y := fun y hy => Function.invFunOn_eq hy
  have h0m : (0:ℝ) ∈ Icc (-1/3:ℝ) (1/3) := by constructor <;> norm_num
  have hβx : β x = 0 := by rw [← hb0]; exact hbinj.leftInvOn_invFunOn h0m
  have hxm : x ∈ b '' Icc (-1/3:ℝ) (1/3) := ⟨0, h0m, hb0⟩
  -- a neighbourhood in a
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), a t ∈ b '' Icc (-1/3:ℝ) (1/3) := by
    have h2 : Tendsto a (𝓝 0) (𝓝 x) := ha0 ▸ hac.tendsto 0
    filter_upwards [h2.eventually h, h2.eventually (hKc.isOpen_compl.mem_nhds hKx)] with t ht1 ht2
    obtain ⟨u, hu, hu'⟩ := hloc _ ht2 (ht1 (mem_range_self t))
    exact ⟨u, ⟨hu.1.le, hu.2.le⟩, hu'⟩
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨δ, hδp, hδ1, hδ2⟩ : ∃ δ > 0, δ < δ0 ∧ δ < 1/3 := by
    refine ⟨min (δ0/2) (1/4), by positivity, ?_, ?_⟩
    · have := min_le_left (δ0/2) (1/4); linarith
    · have := min_le_right (δ0/2) (1/4); linarith
  have hδm : ∀ t ∈ Icc (-δ) δ, a t ∈ b '' Icc (-1/3:ℝ) (1/3) := by
    intro t ht
    refine hδ ?_
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  let φ : ℝ → ℝ := fun t => β (a t)
  have hφc : ContinuousOn φ (Icc (-δ) δ) := hβc.comp hac.continuousOn hδm
  have hφi : InjOn φ (Icc (-δ) δ) := by
    intro s hs t ht hst
    have h3 : a s = a t := by rw [← hβ _ (hδm s hs), ← hβ _ (hδm t ht)]; exact congrArg b hst
    obtain ⟨n, hn⟩ := hai s t h3
    have h1 : (-1:ℝ) < n := by linarith [hs.1, ht.2]
    have h2 : (n:ℝ) < 1 := by linarith [hs.2, ht.1]
    have h3 : -1 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    have : n = 0 := by omega
    rw [hn, this]; simp
  have hφ0 : φ 0 = 0 := by simp only [φ, ha0, hβx]
  have m0 : (0:ℝ) ∈ Icc (-δ) δ := by constructor <;> linarith
  have m1 : (-δ) ∈ Icc (-δ) δ := by constructor <;> linarith
  have m2 : δ ∈ Icc (-δ) δ := by constructor <;> linarith
  have key : ∀ᶠ u in 𝓝 (0:ℝ), u ∈ φ '' Icc (-δ) δ := by
    rcases hφc.strictMonoOn_of_injOn_Icc' (by linarith) hφi with hm | hm
    · have h1 := hm m1 m0 (by linarith)
      have h2 := hm m0 m2 (by linarith)
      rw [hφ0] at h1 h2
      filter_upwards [Ioo_mem_nhds h1 h2] with u hu
      exact intermediate_value_Icc (by linarith) hφc ⟨hu.1.le, hu.2.le⟩
    · have h1 := hm m1 m0 (by linarith)
      have h2 := hm m0 m2 (by linarith)
      rw [hφ0] at h1 h2
      filter_upwards [Ioo_mem_nhds h2 h1] with u hu
      exact intermediate_value_Icc' (by linarith) hφc ⟨hu.1.le, hu.2.le⟩
  have h5 : ∀ᶠ y in 𝓝 x, y ∈ b '' Icc (-1/3:ℝ) (1/3) → β y ∈ φ '' Icc (-δ) δ := by
    have := hβc x hxm
    unfold ContinuousWithinAt at this
    rw [hβx] at this
    exact eventually_nhdsWithin_iff.1 (this.eventually key)
  filter_upwards [h5, hKc.isOpen_compl.mem_nhds hKx] with y hy1 hy2 hy3
  obtain ⟨u, hu, hu'⟩ := hloc y hy2 hy3
  have hym : y ∈ b '' Icc (-1/3:ℝ) (1/3) := ⟨u, ⟨hu.1.le, hu.2.le⟩, hu'⟩
  obtain ⟨t, ht, ht'⟩ := hy1 hym
  exact ⟨t, by rw [← hβ _ (hδm t ht), ← hβ y hym]; exact congrArg b ht'⟩

/-- push a path off the open faces -/
lemma retr_path {B V : Set M} {F : Set (Q2 → M)} (hF : Fam B V F) (hfin : F.Finite) (γ : ℝ → M)
    (hγ : ContinuousOn γ (Icc 0 1)) (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ θ ∈ F, γ t ≠ θ 0) :
    ∃ γ' : ℝ → M, ContinuousOn γ' (Icc 0 1) ∧ (∀ s t, γ s = γ t → γ' s = γ' t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, (γ' t = γ t ∧ ∀ θ ∈ F, γ t ∉ θ '' ball 0 1) ∨
        ∃ θ ∈ F, γ t ∈ θ '' ball 0 1 ∧ γ' t ∈ θ '' sphere 0 1 := by
  classical
  let ρ : M → M := fun x => if h : ∃ θ ∈ F, x ∈ θ '' ball 0 1 then
      h.choose (‖Function.invFunOn h.choose (closedBall 0 1) x‖⁻¹ • Function.invFunOn h.choose (closedBall 0 1) x)
    else x
  have hρ1 : ∀ θ ∈ F, ∀ x ∈ θ '' ball 0 1, ρ x = θ (‖Function.invFunOn θ (closedBall 0 1) x‖⁻¹ •
      Function.invFunOn θ (closedBall 0 1) x) := by
    intro θ hθ x hx
    have h : ∃ θ ∈ F, x ∈ θ '' ball 0 1 := ⟨θ, hθ, hx⟩
    have h2 : h.choose = θ := by
      by_contra hne
      exact Set.disjoint_left.1 (hF.dis _ h.choose_spec.1 θ hθ hne) h.choose_spec.2 hx
    simp only [ρ, dif_pos h, h2]
  have hρ2 : ∀ x, (∀ θ ∈ F, x ∉ θ '' ball 0 1) → ρ x = x := by
    intro x hx
    have h : ¬ ∃ θ ∈ F, x ∈ θ '' ball 0 1 := by push Not; exact hx
    simp only [ρ, dif_neg h]
  have hinv : ∀ θ ∈ F, ∀ z ∈ closedBall (0:Q2) 1, Function.invFunOn θ (closedBall 0 1) (θ z) = z :=
    fun θ hθ z hz => (hF.face θ hθ).inj.leftInvOn_invFunOn hz
  have hρ3 : ∀ θ ∈ F, ∀ x ∈ θ '' closedBall 0 1, ρ x = θ (‖Function.invFunOn θ (closedBall 0 1) x‖⁻¹ •
      Function.invFunOn θ (closedBall 0 1) x) := by
    rintro θ hθ _ ⟨z, hz, rfl⟩
    rcases (cb_eq ▸ hz : z ∈ ball (0:Q2) 1 ∪ sphere 0 1) with h | h
    · exact hρ1 θ hθ _ ⟨z, h, rfl⟩
    · rw [hinv θ hθ z hz, mem_sphere_zero_iff_norm.1 h, inv_one, one_smul]
      refine hρ2 _ fun θ' hθ' hx => ?_
      by_cases h2 : θ' = θ
      · subst h2
        exact Set.disjoint_left.1 (hF.face _ hθ').disj hx ⟨z, h, rfl⟩
      · exact Set.disjoint_left.1 (hF.dis' hθ' hθ h2) hx ⟨z, hz, rfl⟩
  refine ⟨ρ ∘ γ, ?_, fun s t h => congrArg ρ h, ?_⟩
  · -- continuity by a finite closed cover
    haveI := hfin.to_subtype
    let D : Option F → Set ℝ := fun o => match o with
      | none => Icc 0 1 ∩ γ ⁻¹' (⋃ θ ∈ F, θ '' ball 0 1)ᶜ
      | some θ => Icc 0 1 ∩ γ ⁻¹' (θ.1 '' closedBall 0 1)
    have hD : Icc (0:ℝ) 1 = ⋃ o, D o := by
      ext t
      constructor
      · intro ht
        by_cases h : ∃ θ ∈ F, γ t ∈ θ '' ball 0 1
        · obtain ⟨θ, hθ, h⟩ := h
          exact mem_iUnion.2 ⟨some ⟨θ, hθ⟩, ht, image_mono ball_subset_closedBall h⟩
        · refine mem_iUnion.2 ⟨none, ht, ?_⟩
          simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
          intro θ hθ h2; exact h ⟨θ, hθ, h2⟩
      · intro ht
        obtain ⟨o, ho⟩ := mem_iUnion.1 ht
        cases o
        · exact ho.1
        · exact ho.1
    rw [hD]
    refine (locallyFinite_of_finite D).continuousOn_iUnion ?_ ?_
    · rintro (_ | θ)
      · exact hγ.preimage_isClosed_of_isClosed isClosed_Icc
          (isOpen_biUnion fun θ hθ => (hF.face θ hθ).op).isClosed_compl
      · exact hγ.preimage_isClosed_of_isClosed isClosed_Icc (hF.face θ.1 θ.2).compact.isClosed
    · rintro (_ | θ)
      · refine (hγ.mono inter_subset_left).congr ?_
        intro t ht
        refine hρ2 _ fun θ hθ h => ht.2 (mem_iUnion₂.2 ⟨θ, hθ, h⟩)
      · obtain ⟨θ, hθ⟩ := θ
        have hf := hF.face θ hθ
        have hc1 : ContinuousOn (fun t => Function.invFunOn θ (closedBall 0 1) (γ t))
            (Icc 0 1 ∩ γ ⁻¹' (θ '' closedBall 0 1)) :=
          (inv_cont (isCompact_closedBall _ _) hf.cont hf.inj).comp (hγ.mono inter_subset_left) (fun t ht => ht.2)
        have hne : ∀ t ∈ Icc 0 1 ∩ γ ⁻¹' (θ '' closedBall 0 1),
            ‖Function.invFunOn θ (closedBall 0 1) (γ t)‖ ≠ 0 := by
          intro t ht h0
          rw [norm_eq_zero] at h0
          have := Function.invFunOn_eq ht.2
          rw [h0] at this
          exact hc t ht.1 θ hθ this.symm
        have hc2 : ContinuousOn (fun t => θ (‖Function.invFunOn θ (closedBall 0 1) (γ t)‖⁻¹ •
            Function.invFunOn θ (closedBall 0 1) (γ t))) (Icc 0 1 ∩ γ ⁻¹' (θ '' closedBall 0 1)) := by
          refine hf.cont.comp ((hc1.norm.inv₀ hne).smul hc1) ?_
          intro t ht
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne t ht)]
        exact hc2.congr fun t ht => hρ3 θ hθ _ ht.2
  · intro t ht
    by_cases h : ∃ θ ∈ F, γ t ∈ θ '' ball 0 1
    · right
      obtain ⟨θ, hθ, h⟩ := h
      refine ⟨θ, hθ, h, ?_⟩
      show ρ (γ t) ∈ _
      rw [hρ1 θ hθ _ h]
      obtain ⟨z, hz, hz'⟩ := h
      have hz0 : z ≠ 0 := by rintro rfl; exact hc t ht θ hθ hz'.symm
      rw [← hz', hinv θ hθ z (ball_subset_closedBall hz)]
      refine ⟨_, ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
    · left
      push Not at h
      exact ⟨hρ2 _ h, h⟩

end Rado

end RadoPart7

section RadoPart8
open Set Metric Topology Filter

namespace Rado

structure Chart {M : Type*} [TopologicalSpace M] (B : Set M) (S : Set ℂ) (κ : ℂ → M) : Prop where
  cont : ContinuousOn κ (S ∩ ball 0 3)
  inj : InjOn κ (S ∩ ball 0 3)
  op : ∀ U : Set ℂ, IsOpen U → IsOpen (κ '' (S ∩ ball 0 3 ∩ U))
  bd : (S = univ ∧ ∀ z ∈ S ∩ ball 0 3, κ z ∉ B) ∨ (S = {z | 0 ≤ z.im} ∧ ∀ z ∈ S ∩ ball 0 3, κ z ∈ B ↔ z.im = 0)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {M : Type*} [TopologicalSpace M] [T2Space M] {B : Set M} {S : Set ℂ} {κ : ℂ → M}

lemma Chart.closed (h : Chart B S κ) : IsClosed S := by
  rcases h.bd with h | h
  · rw [h.1]; exact isClosed_univ
  · rw [h.1]; exact isClosed_le continuous_const Complex.continuous_im

lemma Chart.sub (h : Chart B S κ) {r : ℝ} (hr : r < 3) : S ∩ closedBall 0 r ⊆ S ∩ ball 0 3 :=
  inter_subset_inter_right _ (closedBall_subset_ball hr)

lemma Chart.cpt (h : Chart B S κ) {r : ℝ} (hr : r < 3) : IsCompact (κ '' (S ∩ closedBall 0 r)) :=
  ((isCompact_closedBall _ _).inter_left h.closed).image_of_continuousOn (h.cont.mono (h.sub hr))

lemma Chart.ev (h : Chart B S κ) {z : ℂ} (hz : z ∈ S ∩ ball 0 3) {p : ℂ → Prop} (hp : ∀ᶠ y in 𝓝 z, y ∈ S → p y) :
    ∀ᶠ y in 𝓝 (κ z), ∃ z' ∈ S ∩ ball 0 3, κ z' = y ∧ p z' := by
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 hp
  filter_upwards [(h.op U hUo).mem_nhds ⟨z, ⟨hz, hzU⟩, rfl⟩]
  rintro _ ⟨z', ⟨h1, h2⟩, rfl⟩
  exact ⟨z', h1, rfl, hU z' h2 h1.1⟩

lemma Chart.face (h : Chart B S κ) {θ : Q2 → ℂ} (hθ : IsFace θ) (hs : θ '' closedBall 0 1 ⊆ S ∩ ball 0 3) :
    IsFace (κ ∘ θ) := by
  have hm : MapsTo θ (closedBall 0 1) (S ∩ ball 0 3) := fun x hx => hs ⟨x, hx, rfl⟩
  refine ⟨h.cont.comp hθ.cont hm, h.inj.comp hθ.inj hm, ?_⟩
  have : κ ∘ θ '' ball 0 1 = κ '' (S ∩ ball 0 3 ∩ θ '' ball 0 1) := by
    rw [image_comp, inter_eq_self_of_subset_right ((image_mono ball_subset_closedBall).trans hs)]
  rw [this]; exact h.op _ hθ.op

/-- the new disc -/
lemma Chart.disc (h : Chart B S κ) {F : Set (Q2 → M)} {V : Set M} (hF : Fam B V F) (hfin : F.Finite)
    (hsm : ∀ θ ∈ F, ∀ z ∈ S ∩ ball 0 3, ‖z‖ ∈ Icc (19/10 : ℝ) (21/10) → κ z ∈ θ '' closedBall 0 1 →
      ∃ c, θ '' closedBall 0 1 ⊆ κ '' (S ∩ ball 0 3 ∩ ball c (1/8))) :
    ∃ (θ : Q2 → ℂ) (P J : Set ℂ), IsFace θ ∧ P.Finite ∧ P ⊆ J ∧ J ⊆ S ∩ ball 0 (5/2) ∧
      θ '' closedBall 0 1 ⊆ S ∩ ball 0 (5/2) ∧ (∀ z ∈ θ '' ball 0 1, κ z ∉ B) ∧
      S ∩ ball 0 (3/2) ⊆ θ '' closedBall 0 1 ∧
      (∀ x ∈ θ '' sphere 0 1, x ∈ J ∨ κ x ∈ B) ∧
      (∀ x ∈ θ '' sphere 0 1, x ∉ P →
        (x ∈ J ∧ ∀ᶠ y in 𝓝 x, y ∈ θ '' sphere 0 1 → y ∈ J) ∨
        (∀ᶠ y in 𝓝 x, y ∈ S → y ∈ θ '' closedBall 0 1)) ∧
      (∀ x ∈ J, (∀ θ ∈ F, κ x ∉ θ '' ball 0 1) ∨ ∃ θ ∈ F, κ x ∈ θ '' sphere 0 1) := by
  let g : M → ℂ := Function.invFunOn κ (S ∩ ball 0 3)
  have hg : ∀ z ∈ S ∩ ball 0 3, g (κ z) = z := fun z hz => h.inj.leftInvOn_invFunOn hz
  obtain ⟨R, hR, hRn⟩ : ∃ R ∈ Icc (19/10 : ℝ) (21/10), R ∉ (fun θ : Q2 → M => ‖g (θ 0)‖) '' F := by
    have : (Icc (19/10 : ℝ) (21/10) \ (fun θ : Q2 → M => ‖g (θ 0)‖) '' F).Infinite :=
      (Icc_infinite (by norm_num)).sdiff (hfin.image _)
    obtain ⟨R, hR⟩ := this.nonempty
    exact ⟨R, hR.1, hR.2⟩
  -- main part for an arbitrary path on the circle of radius R
  have main : ∀ γ₀ : ℝ → ℂ, Continuous γ₀ → (∀ t ∈ Icc (0:ℝ) 1, γ₀ t ∈ S ∧ ‖γ₀ t‖ = R) →
      ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, γ t ∈ S ∩ ball 0 3 ∧ ‖γ t - γ₀ t‖ < 1/4) ∧
        (γ₀ 0 = γ₀ 1 → γ 0 = γ 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, κ (γ₀ t) ∈ B → γ t = γ₀ t) ∧
        ∀ t ∈ Icc (0:ℝ) 1, (∀ θ ∈ F, κ (γ t) ∉ θ '' ball 0 1) ∨ ∃ θ ∈ F, κ (γ t) ∈ θ '' sphere 0 1 := by
    intro γ₀ hc hn
    have hm : ∀ t ∈ Icc (0:ℝ) 1, γ₀ t ∈ S ∩ ball 0 3 := fun t ht =>
      ⟨(hn t ht).1, by rw [mem_ball_zero_iff, (hn t ht).2]; linarith [hR.2]⟩
    obtain ⟨γ', hγ', he, hcase⟩ := retr_path hF hfin (κ ∘ γ₀) (h.cont.comp hc.continuousOn hm) (by
      intro t ht θ hθ hh
      refine hRn ⟨θ, hθ, ?_⟩
      show ‖g (θ 0)‖ = R
      rw [← hh, Function.comp, hg _ (hm t ht)]; exact (hn t ht).2)
    have hclose : ∀ t ∈ Icc (0:ℝ) 1, ∃ z ∈ S ∩ ball 0 3, κ z = γ' t ∧ ‖z - γ₀ t‖ < 1/4 := by
      intro t ht
      rcases hcase t ht with ⟨h1, -⟩ | ⟨θ, hθ, h1, h2⟩
      · exact ⟨γ₀ t, hm t ht, h1.symm, by simp⟩
      · obtain ⟨c, hc⟩ := hsm θ hθ (γ₀ t) (hm t ht) (by rw [(hn t ht).2]; exact hR)
          (image_mono ball_subset_closedBall h1)
        obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := hc (image_mono sphere_subset_closedBall h2)
        obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := hc (image_mono ball_subset_closedBall h1)
        have : w = γ₀ t := h.inj hw1 (hm t ht) hw3
        subst this
        refine ⟨z, hz1, hz3, ?_⟩
        rw [← dist_eq_norm]
        calc dist z (γ₀ t) ≤ dist z c + dist (γ₀ t) c := dist_triangle_right _ _ _
          _ < 1/8 + 1/8 := add_lt_add hz2 hw2
          _ = 1/4 := by norm_num
    have hg' : ∀ t ∈ Icc (0:ℝ) 1, g (γ' t) ∈ S ∩ ball 0 3 ∧ κ (g (γ' t)) = γ' t ∧ ‖g (γ' t) - γ₀ t‖ < 1/4 := by
      intro t ht
      obtain ⟨z, hz, hz2, hz3⟩ := hclose t ht
      rw [← hz2, hg z hz]; exact ⟨hz, rfl, hz3⟩
    refine ⟨g ∘ γ', ?_, fun t ht => ⟨(hg' t ht).1, (hg' t ht).2.2⟩, ?_, ?_, ?_⟩
    · have hsub : S ∩ closedBall 0 (5/2) ⊆ S ∩ ball 0 3 := h.sub (by norm_num)
      have hco : ContinuousOn g (κ '' (S ∩ closedBall 0 (5/2))) := by
        have := inv_cont ((isCompact_closedBall (0:ℂ) (5/2)).inter_left h.closed) (h.cont.mono hsub) (h.inj.mono hsub)
        refine this.congr ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [hg z (hsub hz)]
        exact ((h.inj.mono hsub).leftInvOn_invFunOn hz).symm
      refine hco.comp hγ' fun t ht => ⟨g (γ' t), ⟨(hg' t ht).1.1, ?_⟩, (hg' t ht).2.1⟩
      rw [mem_closedBall_zero_iff]
      have h1 := norm_le_norm_sub_add (g (γ' t)) (γ₀ t)
      have h2 := (hg' t ht).2.2
      rw [(hn t ht).2] at h1
      linarith [hR.2]
    · intro e
      exact congrArg g (he 0 1 (congrArg κ e))
    · intro t ht hB
      show g (γ' t) = _
      rcases hcase t ht with ⟨h1, -⟩ | ⟨θ, hθ, h1, h2⟩
      · rw [h1, Function.comp, hg _ (hm t ht)]
      · exact absurd hB (Set.disjoint_left.1 (hF.bd θ hθ) h1)
    · intro t ht
      show (∀ θ ∈ F, κ (g (γ' t)) ∉ _) ∨ ∃ θ ∈ F, κ (g (γ' t)) ∈ _
      rw [(hg' t ht).2.1]
      rcases hcase t ht with ⟨h1, h2⟩ | ⟨θ, hθ, h1, h2⟩
      · left; rw [h1]; exact h2
      · right; exact ⟨θ, hθ, h2⟩
  have hR0 : 0 < R := by linarith [hR.1]
  have hnorm : ∀ {a b : ℂ}, ‖b‖ = R → ‖a - b‖ < 1/4 → 3/2 < ‖a‖ ∧ ‖a‖ < 5/2 := by
    intro a b h1 h2
    have h3 := norm_le_norm_sub_add a b
    have h4 := norm_le_norm_sub_add b a
    rw [norm_sub_rev, h1] at h4
    rw [h1] at h3
    constructor <;> linarith [hR.1, hR.2]
  rcases h.bd with ⟨hS, hB⟩ | ⟨hS, hB⟩
  · -- interior chart
    obtain ⟨γ, hγ, hγ1, hγ2, -, hγ3⟩ := main (fun t => R * Complex.exp (2 * Real.pi * Complex.I * t))
      (by fun_prop) (by
        intro t _
        refine ⟨hS ▸ mem_univ _, ?_⟩
        have : (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR0.le])
    have hnn : ∀ t ∈ Icc (0:ℝ) 1, ‖(R * Complex.exp (2 * Real.pi * Complex.I * t) : ℂ)‖ = R := by
      intro t _
      have : (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    obtain ⟨θ, hθ, h1, h2, h3, h4⟩ := chart_full γ hγ (hγ2 (by simp [Complex.exp_two_pi_mul_I])) R (1/4) (3/2) (5/2)
      (by linarith [hR.1]) (fun t ht => (hγ1 t ht).2) (by norm_num) (by linarith [hR.1]) (by linarith [hR.2])
    have hin : θ '' closedBall 0 1 ⊆ S ∩ ball 0 (5/2) := fun x hx => ⟨hS ▸ mem_univ _, h1 hx⟩
    refine ⟨θ, ∅, γ '' Icc 0 1, hθ, finite_empty, empty_subset _, ?_, hin, ?_, inter_subset_right.trans h2,
      fun x hx => Or.inl (h3 hx), fun x hx _ => Or.inl ⟨h3 hx, Eventually.of_forall fun y hy => h3 hy⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hγ1 t ht).1.1, by rw [mem_ball_zero_iff]; exact (hnorm (hnn t ht) (hγ1 t ht).2).2⟩
    · intro z hz
      have := hin (image_mono ball_subset_closedBall hz)
      exact hB z ⟨this.1, ball_subset_ball (by norm_num) this.2⟩
    · rintro _ ⟨t, ht, rfl⟩; exact hγ3 t ht
  · -- half chart
    let γ₀ : ℝ → ℂ := fun t => R * Complex.exp ((Real.pi * t : ℝ) * Complex.I)
    have hnn : ∀ t, ‖γ₀ t‖ = R := by
      intro t
      simp only [γ₀]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    have him : ∀ t, (γ₀ t).im = R * Real.sin (Real.pi * t) := by
      intro t
      simp only [γ₀]
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have e0 : γ₀ 0 = R := by simp [γ₀]
    have e1 : γ₀ 1 = -R := by simp [γ₀, Complex.exp_pi_mul_I]
    obtain ⟨γ, hγ, hγ1, -, hγ2, hγ3⟩ := main γ₀ (by fun_prop) (by
        intro t ht
        refine ⟨?_, hnn t⟩
        rw [hS]
        show 0 ≤ (γ₀ t).im
        rw [him]
        refine mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
        · exact mul_nonneg Real.pi_pos.le ht.1
        · nlinarith [Real.pi_pos, ht.2])
    have hR3 : R < 3 := by linarith [hR.2]
    have g0 : γ 0 = R := by
      rw [← e0]
      refine hγ2 0 (by simp) ((hB _ ⟨?_, ?_⟩).2 ?_)
      · rw [hS, e0]; simp
      · rw [mem_ball_zero_iff, hnn]; exact hR3
      · rw [e0]; simp
    have g1 : γ 1 = -R := by
      rw [← e1]
      refine hγ2 1 (by simp) ((hB _ ⟨?_, ?_⟩).2 ?_)
      · rw [hS, e1]; simp
      · rw [mem_ball_zero_iff, hnn]; exact hR3
      · rw [e1]; simp
    obtain ⟨θ, P, hθ, hP, hPJ, h1, h2, h3, h4, h5⟩ := chart_half γ hγ (3/2) (5/2) (by norm_num)
      (fun t ht => ⟨by have := (hγ1 t ht).1.1; rw [hS] at this; exact this, hnorm (hnn t) (hγ1 t ht).2⟩)
      (by rw [g0]; simp) (by rw [g0]; simpa using hR0.le) (by rw [g1]; simp) (by rw [g1]; simpa using hR0.le)
    rw [← hS] at h1 h3
    refine ⟨θ, P, γ '' Icc 0 1, hθ, hP, hPJ, ?_, h1, ?_, h3, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hγ1 t ht).1.1, by rw [mem_ball_zero_iff]; exact (hnorm (hnn t) (hγ1 t ht).2).2⟩
    · intro z hz
      have := h1 (image_mono ball_subset_closedBall hz)
      rw [hB z ⟨this.1, ball_subset_ball (by norm_num) this.2⟩]
      exact (show 0 < z.im from h2 hz).ne'
    · intro x hx
      refine (h4 x hx).imp id fun h6 => ?_
      have := h1 (image_mono sphere_subset_closedBall hx)
      exact (hB x ⟨this.1, ball_subset_ball (by norm_num) this.2⟩).2 h6
    · intro x hx hxP
      refine (h5 x hx hxP).imp id fun h6 => ?_
      rw [hS]; exact h6
    · rintro _ ⟨t, ht, rfl⟩; exact hγ3 t ht

end Rado

end RadoPart8

section RadoPart9
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {M : Type*} [TopologicalSpace M] [T2Space M] {B : Set M} {S : Set ℂ} {κ : ℂ → M}

lemma step_edge {F : Set (Q2 → M)} {V J : Set M} (hF : Fam B V F) (hfin : F.Finite)
    (hJ : ∀ x ∈ J, (∀ θ ∈ F, x ∉ θ '' ball 0 1) ∨ ∃ θ ∈ F, x ∈ θ '' sphere 0 1)
    {θ θn : Q2 → M} (hθ : θ ∈ F) (hθn : IsFace θn) (hint : θ '' closedBall 0 1 ⊆ interior (⋃ θ ∈ F, θ '' closedBall 0 1))
    {x : M} (hx : x ∈ θ '' sphere 0 1) (hxn : x ∈ θn '' sphere 0 1) (hxV : x ∉ V)
    (hev : ∀ᶠ y in 𝓝 x, y ∈ θn '' sphere 0 1 → y ∈ J) :
    ∀ᶠ y in 𝓝 x, (y ∈ θ '' sphere 0 1 ↔ y ∈ θn '' sphere 0 1) := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ θ' ∈ F, y ∈ θ' '' closedBall 0 1 → x ∈ θ' '' closedBall 0 1 := by
    rw [eventually_all_finite hfin]
    intro θ' hθ'
    by_cases h : x ∈ θ' '' closedBall 0 1
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(hF.face θ' hθ').compact.isClosed.isOpen_compl.mem_nhds h] with y hy hy'
      exact absurd hy' hy
  have hno : ∀ θ' ∈ F, x ∉ θ' '' ball 0 1 := by
    intro θ' hθ' h
    by_cases he : θ' = θ
    · subst he; exact Set.disjoint_left.1 hθn.disj |> fun _ => Set.disjoint_left.1 (hF.face _ hθ').disj h hx
    · exact Set.disjoint_left.1 (hF.dis' hθ' hθ he) h (image_mono sphere_subset_closedBall hx)
  have h2 : ∀ᶠ y in 𝓝 x, ∀ θ' ∈ F, x ∈ θ' '' sphere 0 1 → (y ∈ θ' '' sphere 0 1 → y ∈ θ '' sphere 0 1) := by
    rw [eventually_all_finite hfin]
    intro θ' hθ'
    by_cases h : x ∈ θ' '' sphere 0 1
    · filter_upwards [hF.edge θ' hθ' θ hθ x h hx hxV] with y hy _ using hy.1
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have h3 : ∀ᶠ y in 𝓝 x, y ∈ ⋃ θ ∈ F, θ '' closedBall 0 1 :=
    mem_interior_iff_mem_nhds.1 (hint (image_mono sphere_subset_closedBall hx))
  have key : ∀ᶠ y in 𝓝 x, y ∈ θn '' sphere 0 1 → y ∈ θ '' sphere 0 1 := by
    filter_upwards [h1, h2, h3, hev] with y e1 e2 e3 e4 hy
    have h5 : ∃ θ' ∈ F, y ∈ θ' '' sphere 0 1 := by
      rcases hJ y (e4 hy) with h | h
      · obtain ⟨θ', hθ', h6⟩ := mem_iUnion₂.1 e3
        rw [IsFace.union] at h6
        exact ⟨θ', hθ', h6.resolve_left (h θ' hθ')⟩
      · exact h
    obtain ⟨θ', hθ', h6⟩ := h5
    have h7 := e1 θ' hθ' (image_mono sphere_subset_closedBall h6)
    rw [IsFace.union] at h7
    exact e2 θ' hθ' (h7.resolve_left (hno θ' hθ')) h6
  filter_upwards [key, local_rev hθn (hF.face θ hθ) hxn hx key] with y a b using ⟨b, a⟩

theorem step (h : Chart B S κ) {F : Set (Q2 → M)} {V X : Set M} (hF : Fam B V F) (hfin : F.Finite) (hV : V.Finite)
    (hX : IsCompact X) (hXi : X ⊆ interior (⋃ θ ∈ F, θ '' closedBall 0 1)) :
    ∃ (V' : Set M) (F' : Set (Q2 → M)), Fam B V' F' ∧ F'.Finite ∧ V'.Finite ∧ V ⊆ V' ∧
      X ∪ κ '' (S ∩ closedBall 0 1) ⊆ interior (⋃ θ ∈ F', θ '' closedBall 0 1) ∧
      (∀ θ ∈ F, Disjoint (θ '' closedBall 0 1) (κ '' (S ∩ closedBall 0 (14/5))) → θ ∈ F') ∧
      (∀ θ' ∈ F', θ' ∈ F ∨ θ' '' closedBall 0 1 ⊆ κ '' (S ∩ closedBall 0 (14/5)) ∨
        ∃ θ ∈ F, ¬ Disjoint (θ '' closedBall 0 1) (κ '' (S ∩ closedBall 0 (14/5))) ∧
          θ' '' closedBall 0 1 ⊆ θ '' closedBall 0 1) ∧
      (∀ x ∈ V', x ∈ V ∨ x ∈ κ '' (S ∩ closedBall 0 (14/5)) ∨
        ∃ θ ∈ F, ¬ Disjoint (θ '' closedBall 0 1) (κ '' (S ∩ closedBall 0 (14/5))) ∧ x ∈ θ '' closedBall 0 1) := by
  set Rg := κ '' (S ∩ closedBall 0 (14/5)) with hRg
  set N := ⋃ θ ∈ F, θ '' closedBall 0 1 with hN
  let A := κ '' (S ∩ closedBall 0 (21/10) ∩ {z | 19/10 ≤ ‖z‖})
  have hdom : S ∩ closedBall 0 (14/5) ⊆ S ∩ ball 0 3 := h.sub (by norm_num)
  have hdom2 : S ∩ ball 0 (5/2) ⊆ S ∩ closedBall 0 (14/5) :=
    inter_subset_inter_right _ (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hAc : IsClosed A := by
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_ (h.cont.mono ?_))
    · exact ((isCompact_closedBall _ _).inter_left h.closed).inter_right (isClosed_le continuous_const continuous_norm)
    · exact inter_subset_left.trans (h.sub (by norm_num))
  have hAR : A ⊆ Rg := image_mono (inter_subset_left.trans (inter_subset_inter_right _
    (closedBall_subset_closedBall (by norm_num))))
  -- refine
  let F0 : Set (Q2 → M) := {θ ∈ F | ¬ Disjoint (θ '' closedBall 0 1) Rg}
  let W : Set (Set M) := {w | IsOpen w ∧ (w ⊆ interior N ∨ Disjoint w X) ∧
    (Disjoint w A ∨ ∃ c, w ⊆ κ '' (S ∩ ball 0 3 ∩ ball c (1/8)))}
  obtain ⟨V1, F1, hF1, hF1f, hV1f, hVV1, hV1, hkeep, hnew, hun⟩ := hF.refine hfin hV F0 (sep_subset _ _) W
    (fun w hw => hw.1) (by
      intro x
      have h1 : ∃ w1, IsOpen w1 ∧ x ∈ w1 ∧ (w1 ⊆ interior N ∨ Disjoint w1 X) := by
        by_cases hx : x ∈ X
        · exact ⟨_, isOpen_interior, hXi hx, Or.inl subset_rfl⟩
        · exact ⟨Xᶜ, hX.isClosed.isOpen_compl, hx, Or.inr disjoint_compl_left⟩
      have h2 : ∃ w2, IsOpen w2 ∧ x ∈ w2 ∧ (Disjoint w2 A ∨ ∃ c, w2 ⊆ κ '' (S ∩ ball 0 3 ∩ ball c (1/8))) := by
        by_cases hx : x ∈ A
        · obtain ⟨c, hc, rfl⟩ := hx
          exact ⟨_, h.op _ isOpen_ball, ⟨c, ⟨h.sub (by norm_num) hc.1, mem_ball_self (by norm_num)⟩, rfl⟩,
            Or.inr ⟨c, subset_rfl⟩⟩
        · exact ⟨Aᶜ, hAc.isOpen_compl, hx, Or.inl disjoint_compl_left⟩
      obtain ⟨w1, a1, a2, a3⟩ := h1
      obtain ⟨w2, b1, b2, b3⟩ := h2
      refine ⟨w1 ∩ w2, ⟨a1.inter b1, ?_, ?_⟩, a2, b2⟩
      · exact a3.imp (fun h => inter_subset_left.trans h) fun h => h.mono_left inter_subset_left
      · exact b3.imp (fun h => h.mono_left inter_subset_right) fun ⟨c, h⟩ => ⟨c, inter_subset_right.trans h⟩)
  have hun' : (⋃ θ ∈ F1, θ '' closedBall 0 1) = N := hun
  -- every face of F1 is either disjoint from Rg or small
  have hdich : ∀ θ ∈ F1, Disjoint (θ '' closedBall 0 1) Rg ∨ ∃ w ∈ W, θ '' closedBall 0 1 ⊆ w := by
    intro θ hθ
    rcases hnew θ hθ with h1 | ⟨-, h1⟩
    · left
      by_contra hh
      exact h1.2 ⟨h1.1, hh⟩
    · exact Or.inr h1
  obtain ⟨θc, P, J, hθc, hP, hPJ, hJ, hin, hB, hr1, hsJ, hloc, hJF⟩ := h.disc hF1 hF1f (by
    intro θ hθ z hz hzn hzθ
    have hzA : κ z ∈ A := ⟨z, ⟨⟨hz.1, by rw [mem_closedBall_zero_iff]; exact hzn.2⟩, hzn.1⟩, rfl⟩
    rcases hdich θ hθ with h1 | ⟨w, ⟨-, -, hw⟩, h1⟩
    · exact absurd (hAR hzA) (Set.disjoint_left.1 h1 hzθ)
    · rcases hw with hw | ⟨c, hw⟩
      · exact absurd hzA (Set.disjoint_left.1 hw (h1 hzθ))
      · exact ⟨c, h1.trans hw⟩)
  let θn : Q2 → M := κ ∘ θc
  have hθn : IsFace θn := h.face hθc (hin.trans (hdom2.trans hdom))
  have hcbR : θn '' closedBall 0 1 ⊆ Rg := by
    simp only [θn]; rw [image_comp]; exact image_mono (hin.trans hdom2)
  have hsphJ : ∀ x ∈ θn '' sphere 0 1, x ∈ κ '' J ∨ x ∈ B := by
    simp only [θn]; rw [image_comp]
    rintro _ ⟨z, hz, rfl⟩
    exact (hsJ z hz).imp (fun h => ⟨z, h, rfl⟩) id
  have hJF' : ∀ x ∈ κ '' J, (∀ θ ∈ F1, x ∉ θ '' ball 0 1) ∨ ∃ θ ∈ F1, x ∈ θ '' sphere 0 1 := by
    rintro _ ⟨z, hz, rfl⟩; exact hJF z hz
  -- an old open face does not meet the boundary of the new one
  have hopS : ∀ θ ∈ F1, Disjoint (θ '' ball 0 1) (θn '' sphere 0 1) := by
    intro θ hθ
    rw [Set.disjoint_right]
    intro x hx hx'
    rcases hsphJ x hx with h1 | h1
    · rcases hJF' x h1 with h2 | ⟨θ', hθ', h2⟩
      · exact h2 θ hθ hx'
      · by_cases he : θ = θ'
        · subst he; exact Set.disjoint_left.1 (hF1.face _ hθ).disj hx' h2
        · exact Set.disjoint_left.1 (hF1.dis' hθ hθ' he) hx' (image_mono sphere_subset_closedBall h2)
    · exact Set.disjoint_left.1 (hF1.bd θ hθ) hx' h1
  have hopD : ∀ θ ∈ F1, ¬ Disjoint (θ '' ball 0 1) (θn '' closedBall 0 1) →
      θ '' closedBall 0 1 ⊆ θn '' closedBall 0 1 := by
    intro θ hθ hh
    rw [Set.not_disjoint_iff] at hh
    obtain ⟨x, hx, hx'⟩ := hh
    rw [IsFace.union] at hx'
    have hx2 := hx'.resolve_right (Set.disjoint_left.1 (hopS θ hθ) hx)
    have h1 : θ '' ball 0 1 ⊆ θn '' ball 0 1 :=
      hθn.conn_in (hF1.face θ hθ).connB (hopS θ hθ) ⟨x, hx, hx2⟩
    exact (hF1.face θ hθ).subset_closure.trans (closure_minimal
      (h1.trans (image_mono ball_subset_closedBall)) hθn.compact.isClosed)
  let F2 : Set (Q2 → M) := {θ ∈ F1 | Disjoint (θ '' ball 0 1) (θn '' closedBall 0 1) ∧
    (θ '' closedBall 0 1 ⊆ interior N ∨ Disjoint (θ '' closedBall 0 1) Rg)}
  have hF2 : F2 ⊆ F1 := sep_subset _ _
  -- edges between old and new
  have hed : ∀ θ ∈ F2, ∀ x ∈ θ '' sphere 0 1, x ∈ θn '' sphere 0 1 → x ∉ V1 ∪ κ '' P →
      ∀ᶠ y in 𝓝 x, (y ∈ θ '' sphere 0 1 ↔ y ∈ θn '' sphere 0 1) := by
    rintro θ ⟨hθ, hθd, hθi⟩ x hx hxn hxV
    have hxn' := hxn
    simp only [θn] at hxn'
    rw [image_comp] at hxn'
    obtain ⟨z, hz, rfl⟩ := hxn'
    have hzd : z ∈ S ∩ ball 0 3 := hdom (hdom2 (hin (image_mono sphere_subset_closedBall hz)))
    have hzR : κ z ∈ Rg := ⟨z, hdom2 (hin (image_mono sphere_subset_closedBall hz)), rfl⟩
    have hint : θ '' closedBall 0 1 ⊆ interior N := hθi.resolve_right fun hd =>
      Set.disjoint_left.1 hd (image_mono sphere_subset_closedBall hx) hzR
    rcases hloc z hz (fun hzP => hxV (Or.inr ⟨z, hzP, rfl⟩)) with ⟨h1, h2⟩ | h1
    · refine step_edge hF1 hF1f hJF' hθ hθn (hun'.symm ▸ hint) hx hxn (fun h' => hxV (Or.inl h')) ?_
      filter_upwards [h.ev hzd (h2.mono fun y hy _ => hy)] with y hy hyn
      obtain ⟨z', hz', rfl, h3⟩ := hy
      simp only [θn] at hyn
      rw [image_comp] at hyn
      obtain ⟨z'', hz'', h4⟩ := hyn
      have := h.inj (hdom (hdom2 (hin (image_mono sphere_subset_closedBall hz'')))) hz' h4
      subst this
      exact ⟨_, h3 hz'', rfl⟩
    · exfalso
      have h2 : ∀ᶠ y in 𝓝 (κ z), y ∈ θn '' closedBall 0 1 := by
        filter_upwards [h.ev hzd h1] with y hy
        obtain ⟨z', hz', rfl, h3⟩ := hy
        simp only [θn]; rw [image_comp]; exact ⟨z', h3, rfl⟩
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1
        ((hF1.face θ hθ).subset_closure (image_mono sphere_subset_closedBall hx)) _ h2
      exact Set.disjoint_left.1 hθd hy2 hy1
  refine ⟨V1 ∪ κ '' P, insert θn F2, ⟨?_, ?_, ?_, ?_⟩, (hF1f.subset hF2).insert _, hV1f.union (hP.image _),
    hVV1.trans subset_union_left, ?_, ?_, ?_, ?_⟩
  · rintro θ (rfl | hθ)
    · exact hθn
    · exact hF1.face θ (hF2 hθ)
  · rintro θ (rfl | hθ)
    · rw [Set.disjoint_left]; simp only [θn]; rw [image_comp]
      rintro _ ⟨z, hz, rfl⟩; exact hB z hz
    · exact hF1.bd θ (hF2 hθ)
  · rintro θ (rfl | hθ) θ' (rfl | hθ') hne
    · exact absurd rfl hne
    · exact (hθ'.2.1.mono_right (image_mono ball_subset_closedBall)).symm
    · exact hθ.2.1.mono_right (image_mono ball_subset_closedBall)
    · exact hF1.dis θ (hF2 hθ) θ' (hF2 hθ') hne
  · rintro θ (rfl | hθ) θ' (rfl | hθ') x hx hx' hxV
    · exact Eventually.of_forall fun _ => Iff.rfl
    · filter_upwards [hed θ' hθ' x hx' hx hxV] with y hy using hy.symm
    · exact hed θ hθ x hx hx' hxV
    · exact hF1.edge θ (hF2 hθ) θ' (hF2 hθ') x hx hx' fun h' => hxV (Or.inl h')
  · rintro x (hx | hx)
    · have hxN := hXi hx
      have h1 : ∀ᶠ y in 𝓝 x, ∀ θ' ∈ F1, y ∈ θ' '' closedBall 0 1 → x ∈ θ' '' closedBall 0 1 := by
        rw [eventually_all_finite hF1f]
        intro θ' hθ'
        by_cases h : x ∈ θ' '' closedBall 0 1
        · exact Eventually.of_forall fun _ _ => h
        · filter_upwards [(hF1.face θ' hθ').compact.isClosed.isOpen_compl.mem_nhds h] with y hy hy'
          exact absurd hy' hy
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [h1, mem_interior_iff_mem_nhds.1 hxN] with y e1 e2
      rw [← hun'] at e2
      obtain ⟨θ, hθ, hy⟩ := mem_iUnion₂.1 e2
      have hxθ := e1 θ hθ hy
      by_cases hd : Disjoint (θ '' ball 0 1) (θn '' closedBall 0 1)
      · refine mem_iUnion₂.2 ⟨θ, Or.inr ⟨hθ, hd, ?_⟩, hy⟩
        rcases hdich θ hθ with h2 | ⟨w, ⟨-, hw, -⟩, h2⟩
        · exact Or.inr h2
        · rcases hw with hw | hw
          · exact Or.inl (h2.trans hw)
          · exact absurd hx (Set.disjoint_left.1 hw (h2 hxθ))
      · exact mem_iUnion₂.2 ⟨θn, Or.inl rfl, hopD θ hθ hd hy⟩
    · refine interior_mono (subset_iUnion₂_of_subset θn (Or.inl rfl) subset_rfl) ?_
      refine mem_interior.2 ⟨_, ?_, h.op _ (isOpen_ball (x := (0:ℂ)) (ε := 3/2)), ?_⟩
      · simp only [θn]; rw [image_comp]
        exact image_mono fun z hz => hr1 ⟨hz.1.1, hz.2⟩
      · obtain ⟨z, hz, rfl⟩ := hx
        exact ⟨z, ⟨h.sub (by norm_num) hz, closedBall_subset_ball (by norm_num) hz.2⟩, rfl⟩
  · intro θ hθ hd
    right
    refine ⟨hkeep ⟨hθ, fun h' => h'.2 hd⟩, ?_, Or.inr hd⟩
    exact hd.mono (image_mono ball_subset_closedBall) hcbR
  · rintro θ (rfl | hθ)
    · exact Or.inr (Or.inl hcbR)
    · rcases hnew θ (hF2 hθ) with h1 | ⟨⟨θ', h1, h2⟩, -⟩
      · exact Or.inl h1.1
      · exact Or.inr (Or.inr ⟨θ', h1.1, h1.2, h2⟩)
  · rintro x (hx | ⟨z, hz, rfl⟩)
    · rcases hV1 hx with h1 | h1
      · exact Or.inl h1
      · obtain ⟨θ, hθ, h2⟩ := mem_iUnion₂.1 h1
        exact Or.inr (Or.inr ⟨θ, hθ.1, hθ.2, h2⟩)
    · exact Or.inr (Or.inl ⟨z, hdom2 (hJ (hPJ hz)), rfl⟩)

end Rado

end RadoPart9

section RadoPart10
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {M : Type*} [TopologicalSpace M] [T2Space M] {B : Set M}

def StepP (B R D : Set M) : Prop := ∀ (F : Set (Q2 → M)) (V X : Set M), Fam B V F → F.Finite → V.Finite →
    IsCompact X → X ⊆ interior (⋃ θ ∈ F, θ '' closedBall 0 1) →
    ∃ (V' : Set M) (F' : Set (Q2 → M)), Fam B V' F' ∧ F'.Finite ∧ V'.Finite ∧ V ⊆ V' ∧
      X ∪ D ⊆ interior (⋃ θ ∈ F', θ '' closedBall 0 1) ∧
      (∀ θ ∈ F, Disjoint (θ '' closedBall 0 1) R → θ ∈ F') ∧
      (∀ θ' ∈ F', θ' ∈ F ∨ θ' '' closedBall 0 1 ⊆ R ∨
        ∃ θ ∈ F, ¬ Disjoint (θ '' closedBall 0 1) R ∧ θ' '' closedBall 0 1 ⊆ θ '' closedBall 0 1) ∧
      (∀ x ∈ V', x ∈ V ∨ x ∈ R ∨ ∃ θ ∈ F, ¬ Disjoint (θ '' closedBall 0 1) R ∧ x ∈ θ '' closedBall 0 1)

theorem limit (R D : ℕ → Set M) (hR : ∀ n, IsCompact (R n)) (hD : ∀ n, IsCompact (D n))
    (hlf : LocallyFinite R) (hcov : ∀ x, ∃ n, x ∈ D n) (hstep : ∀ n, StepP B (R n) (D n)) :
    ∃ (V : Set M) (F : Set (Q2 → M)), Fam B V F ∧ (∀ x, ∃ θ ∈ F, x ∈ θ '' closedBall 0 1) ∧
      ∀ x, ∃ U ∈ 𝓝 x, {θ ∈ F | (θ '' closedBall 0 1 ∩ U).Nonempty}.Finite ∧ (V ∩ U).Finite := by
  classical
  let P : ℕ → Set M × Set (Q2 → M) → Prop := fun n s => Fam B s.1 s.2 ∧ s.2.Finite ∧ s.1.Finite ∧
    (⋃ m ∈ Finset.range n, D m) ⊆ interior (⋃ θ ∈ s.2, θ '' closedBall 0 1) ∧
    (∀ θ ∈ s.2, ∃ m, m < n ∧ θ '' closedBall 0 1 ⊆ R m)
  let Q : ℕ → Set M × Set (Q2 → M) → Set M × Set (Q2 → M) → Prop := fun n s s' => s.1 ⊆ s'.1 ∧
    (∀ θ ∈ s.2, Disjoint (θ '' closedBall 0 1) (R n) → θ ∈ s'.2) ∧
    (∀ θ' ∈ s'.2, θ' ∈ s.2 ∨ θ' '' closedBall 0 1 ⊆ R n ∨
        ∃ θ ∈ s.2, ¬ Disjoint (θ '' closedBall 0 1) (R n) ∧ θ' '' closedBall 0 1 ⊆ θ '' closedBall 0 1) ∧
    (∀ x ∈ s'.1, x ∈ s.1 ∨ x ∈ R n ∨ ∃ θ ∈ s.2, ¬ Disjoint (θ '' closedBall 0 1) (R n) ∧ x ∈ θ '' closedBall 0 1)
  have h0 : P 0 (∅, ∅) := by
    refine ⟨⟨by simp, by simp, by simp, by simp⟩, by simp, by simp, by simp, by simp⟩
  have hs : ∀ n (s : {s // P n s}), ∃ s' : {s // P (n+1) s}, Q n s.1 s'.1 := by
    rintro n ⟨⟨V, F⟩, h1, h2, h3, h4, h5⟩
    obtain ⟨V', F', a1, a2, a3, a4, a5, a6, a7, a8⟩ := hstep n F V (⋃ m ∈ Finset.range n, D m) h1 h2 h3
      ((Finset.range n).isCompact_biUnion fun m _ => hD m) h4
    refine ⟨⟨(V', F'), a1, a2, a3, ?_, ?_⟩, a4, a6, a7, a8⟩
    · refine subset_trans ?_ a5
      intro x hx
      obtain ⟨m, hm, hx'⟩ := mem_iUnion₂.1 hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hm) with h | h
      · exact Or.inl (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 h, hx'⟩)
      · exact Or.inr (h ▸ hx')
    · intro θ hθ
      rcases a7 θ hθ with h | h | ⟨θ', h, -, h'⟩
      · obtain ⟨m, hm, h⟩ := h5 θ h
        exact ⟨m, by omega, h⟩
      · exact ⟨n, by omega, h⟩
      · obtain ⟨m, hm, h⟩ := h5 θ' h
        exact ⟨m, by omega, h'.trans h⟩
  choose nxt hnxt using hs
  let sq : ∀ n, {s // P n s} := fun n => Nat.rec ⟨(∅, ∅), h0⟩ (fun n s => nxt n s) n
  have hsq : ∀ n, Q n (sq n).1 (sq (n+1)).1 := fun n => hnxt n (sq n)
  let Vs : ℕ → Set M := fun n => (sq n).1.1
  let Fs : ℕ → Set (Q2 → M) := fun n => (sq n).1.2
  have hP : ∀ n, P n (Vs n, Fs n) := fun n => (sq n).2
  have hQ : ∀ n, Q n (Vs n, Fs n) (Vs (n+1), Fs (n+1)) := hsq
  have hVm : Monotone Vs := monotone_nat_of_le_succ fun n => (hQ n).1
  let V : Set M := ⋃ n, Vs n
  let F : Set (Q2 → M) := {θ | ∃ n, ∀ m, n ≤ m → θ ∈ Fs m}
  -- the local statement
  have hloc : ∀ x, ∃ U ∈ 𝓝 x, ∃ n0, (∀ m, n0 ≤ m → ∀ θ, (θ '' closedBall 0 1 ∩ U).Nonempty → (θ ∈ Fs m ↔ θ ∈ Fs n0)) ∧
      ∀ m, n0 ≤ m → ∀ y ∈ U, y ∈ Vs m → y ∈ Vs n0 := by
    intro x
    obtain ⟨U, hU, hT⟩ := hlf x
    refine ⟨U, hU, ?_⟩
    let K : Set M := ⋃ m ∈ hT.toFinset, R m
    have hK : IsCompact K := hT.toFinset.isCompact_biUnion fun m _ => hR m
    have hKf := hlf.finite_nonempty_inter_compact hK
    obtain ⟨n0, hn0⟩ := hKf.bddAbove
    have hdisK : ∀ m, n0 + 1 ≤ m → Disjoint K (R m) := by
      intro m hm
      by_contra hh
      rw [Set.not_disjoint_iff] at hh
      obtain ⟨y, h1, h2⟩ := hh
      have : m ≤ n0 := hn0 ⟨y, h2, h1⟩
      omega
    have hdisU : ∀ m, n0 + 1 ≤ m → ∀ y ∈ U, y ∉ R m := by
      intro m hm y hy hy'
      refine Set.disjoint_left.1 (hdisK m hm) (mem_iUnion₂.2 ⟨m, ?_, hy'⟩) hy'
      exact hT.mem_toFinset.2 ⟨y, hy', hy⟩
    have hA : ∀ m, ∀ θ ∈ Fs m, (θ '' closedBall 0 1 ∩ U).Nonempty → θ '' closedBall 0 1 ⊆ K := by
      rintro m θ hθ ⟨y, hy, hyU⟩
      obtain ⟨j, -, hj⟩ := (hP m).2.2.2.2 θ hθ
      exact hj.trans (subset_iUnion₂_of_subset j (hT.mem_toFinset.2 ⟨y, hj hy, hyU⟩) subset_rfl)
    have hB : ∀ m, n0 + 1 ≤ m → ∀ θ, (θ '' closedBall 0 1 ∩ U).Nonempty → (θ ∈ Fs (m+1) ↔ θ ∈ Fs m) := by
      intro m hm θ hθU
      constructor
      · intro hθ
        rcases (hQ m).2.2.1 θ hθ with h | h | ⟨θ', h, h', h''⟩
        · exact h
        · obtain ⟨y, hy, hyU⟩ := hθU
          exact absurd (h hy) (hdisU m hm y hyU)
        · obtain ⟨y, hy, hyU⟩ := hθU
          exact absurd ((hdisK m hm).mono_left (hA m θ' h ⟨y, h'' hy, hyU⟩)) h'
      · intro hθ
        exact (hQ m).2.1 θ hθ ((hdisK m hm).mono_left (hA m θ hθ hθU))
    have hC : ∀ m, n0 + 1 ≤ m → ∀ y ∈ U, y ∈ Vs (m+1) → y ∈ Vs m := by
      intro m hm y hyU hy
      rcases (hQ m).2.2.2 y hy with h | h | ⟨θ', h, h', h''⟩
      · exact h
      · exact absurd h (hdisU m hm y hyU)
      · exact absurd ((hdisK m hm).mono_left (hA m θ' h ⟨y, h'', hyU⟩)) h'
    refine ⟨n0 + 1, ?_, ?_⟩
    · intro m hm θ hθ
      induction m, hm using Nat.le_induction with
      | base => exact Iff.rfl
      | succ m hm ih => exact (hB m hm θ hθ).trans ih
    · intro m hm y hy
      induction m, hm using Nat.le_induction with
      | base => exact id
      | succ m hm ih => exact fun h => ih (hC m hm y hy h)
  refine ⟨V, F, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro θ ⟨n, hn⟩
    exact (hP n).1.face θ (hn n le_rfl)
  · rintro θ ⟨n, hn⟩
    exact (hP n).1.bd θ (hn n le_rfl)
  · rintro θ ⟨n, hn⟩ θ' ⟨n', hn'⟩ hne
    exact (hP (max n n')).1.dis θ (hn _ (le_max_left _ _)) θ' (hn' _ (le_max_right _ _)) hne
  · rintro θ ⟨n, hn⟩ θ' ⟨n', hn'⟩ x hx hx' hxV
    exact (hP (max n n')).1.edge θ (hn _ (le_max_left _ _)) θ' (hn' _ (le_max_right _ _)) x hx hx'
      fun h => hxV (mem_iUnion.2 ⟨_, h⟩)
  · intro x
    obtain ⟨U, hU, n0, h1, h2⟩ := hloc x
    obtain ⟨j, hj⟩ := hcov x
    have h3 := interior_subset ((hP (max n0 (j+1))).2.2.2.1 (mem_iUnion₂.2 ⟨j, Finset.mem_range.2
      (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)), hj⟩))
    obtain ⟨θ, hθ, hx⟩ := mem_iUnion₂.1 h3
    have h4 : (θ '' closedBall 0 1 ∩ U).Nonempty := ⟨x, hx, mem_of_mem_nhds hU⟩
    have h5 := (h1 _ (le_max_left _ _) θ h4).1 hθ
    exact ⟨θ, ⟨n0, fun m hm => (h1 m hm θ h4).2 h5⟩, hx⟩
  · intro x
    obtain ⟨U, hU, n0, h1, h2⟩ := hloc x
    refine ⟨U, hU, (hP n0).2.1.subset ?_, (hP n0).2.2.1.subset ?_⟩
    · rintro θ ⟨⟨n, hn⟩, h4⟩
      exact (h1 (max n n0) (le_max_right _ _) θ h4).1 (hn _ (le_max_left _ _))
    · rintro y ⟨hy, hyU⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hy
      exact h2 (max n n0) (le_max_right _ _) y hyU (hVm (le_max_left _ _) hn)

end Rado

end RadoPart10

section RadoPart11
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {M : Type*} [TopologicalSpace M] [T2Space M]

lemma circ_param {θ : Q2 → M} (hθ : IsFace θ) : ∃ a : ℝ → M, Continuous a ∧
      (∀ s t, a s = a t → ∃ n : ℤ, s = t + n) ∧ (∀ t, ∀ n : ℤ, a (t + n) = a t) ∧
      range a = θ '' sphere 0 1 := by
  obtain ⟨σ, hσc, hσp, hσi, hσr⟩ := exists_sigma
  have hσs : ∀ t, σ t ∈ sphere (0:Q2) 1 := fun t => hσr ▸ mem_range_self t
  refine ⟨fun t => θ (σ t), hθ.cont.comp_continuous hσc fun t => sphere_subset_closedBall (hσs _), ?_, ?_, ?_⟩
  · intro s t hst
    exact hσi _ _ (hθ.inj (sphere_subset_closedBall (hσs _)) (sphere_subset_closedBall (hσs _)) hst)
  · intro t n; simp only [hσp]
  · rw [← hσr, ← range_comp]; rfl

lemma closure_arc {g : ℝ → M} (hg : ContinuousOn g (Icc 0 1)) : closure (g '' Ioo 0 1) = g '' Icc 0 1 := by
  refine subset_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
    (isCompact_Icc.image_of_continuousOn hg).isClosed) ?_
  have : Icc (0:ℝ) 1 = closure (Ioo 0 1) := (closure_Ioo zero_ne_one).symm
  rw [this] at hg ⊢
  exact hg.image_closure

lemma arc_split {g : ℝ → M} : g '' Icc 0 1 = g '' Ioo 0 1 ∪ {g 0, g 1} := by
  have : Icc (0:ℝ) 1 = Ioo 0 1 ∪ {0, 1} := by
    rw [Ioo_union_both zero_le_one]
  rw [this, image_union, image_pair]

def IsEdge (V C e : Set M) : Prop := ∃ g : ℝ → M, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
  g '' Ioo 0 1 = e ∧ g 0 ∈ V ∧ g 1 ∈ V ∧ Disjoint e V ∧ e ⊆ C ∧ ∃ O, IsOpen O ∧ O ∩ C = e

lemma circle_edges {θ : Q2 → M} (hθ : IsFace θ) {V : Set M} (hV : (V ∩ θ '' sphere 0 1).Finite)
    {v v' : M} (hv : v ∈ V ∩ θ '' sphere 0 1) (hv' : v' ∈ V ∩ θ '' sphere 0 1) (hne : v ≠ v') :
    ∃ E : Set (Set M), E.Finite ∧ (∀ e ∈ E, IsEdge V (θ '' sphere 0 1) e) ∧
      ∀ x ∈ θ '' sphere 0 1, ∃ e ∈ E, x ∈ closure e ∧ (x ∉ V → x ∈ e) := by
  obtain ⟨a, hac, hai, hap, har⟩ := circ_param hθ
  rw [← har] at hV hv hv' ⊢
  let Z : Set ℝ := {t | a t ∈ V}
  have hZp : ∀ t ∈ Z, ∀ n : ℤ, t + n ∈ Z := fun t ht n => by
    show a (t + n) ∈ V
    rw [hap]; exact ht
  have hZ3 : (Z ∩ Icc 0 3).Finite := by
    have : Z ∩ Icc 0 3 ⊆ ⋃ w ∈ V ∩ range a, {t | t ∈ Icc (0:ℝ) 3 ∧ a t = w} := by
      rintro t ⟨ht, ht'⟩
      exact mem_iUnion₂.2 ⟨a t, ⟨ht, mem_range_self t⟩, ht', rfl⟩
    refine Set.Finite.subset (hV.biUnion fun w _ => ?_) this
    by_cases h : ∃ t0, t0 ∈ Icc (0:ℝ) 3 ∧ a t0 = w
    · obtain ⟨t0, ht0, rfl⟩ := h
      refine ((Set.finite_Icc (-3:ℤ) 3).image fun n : ℤ => t0 + n).subset ?_
      rintro t ⟨ht, ht'⟩
      obtain ⟨n, hn⟩ := hai t t0 ht'
      refine ⟨n, ⟨?_, ?_⟩, hn.symm⟩
      · have : (-3:ℝ) ≤ n := by linarith [ht.1, ht0.2]
        exact_mod_cast this
      · have : (n:ℝ) ≤ 3 := by linarith [ht.2, ht0.1]
        exact_mod_cast this
    · push Not at h
      have : {t | t ∈ Icc (0:ℝ) 3 ∧ a t = w} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun ht => h t ht
      rw [this]; exact finite_empty
  let E : Set (Set M) := {e | ∃ l ∈ Z ∩ Icc 0 3, ∃ r ∈ Z ∩ Icc 0 3, l < r ∧ r < l + 1 ∧ (∀ t ∈ Ioo l r, t ∉ Z) ∧
    e = a '' Ioo l r}
  have hinj : ∀ l r, r < l + 1 → InjOn a (Icc l r) := by
    intro l r hlr s hs t ht hst
    obtain ⟨n, hn⟩ := hai s t hst
    have h1 : (-1:ℝ) < n := by linarith [hs.1, ht.2]
    have h2 : (n:ℝ) < 1 := by linarith [hs.2, ht.1]
    have h3 : -1 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    have : n = 0 := by omega
    rw [hn, this]; simp
  -- shifting into a half open interval
  have hshift : ∀ t c : ℝ, ∃ n : ℤ, t + n ∈ Ioc (c - 1) c := by
    intro t c
    refine ⟨⌊c - t⌋, ?_, ?_⟩
    · have := Int.lt_floor_add_one (c - t); linarith
    · have := Int.floor_le (c - t); linarith
  refine ⟨E, ?_, ?_, ?_⟩
  · refine ((hZ3.prod hZ3).image fun p : ℝ × ℝ => a '' Ioo p.1 p.2).subset ?_
    rintro e ⟨l, hl, r, hr, -, -, -, rfl⟩
    exact ⟨(l, r), ⟨hl, hr⟩, rfl⟩
  · rintro e ⟨l, hl, r, hr, hlr, hlr1, hno, rfl⟩
    have hrl : 0 < r - l := by linarith
    refine ⟨fun u => a (l + (r - l) * u), (hac.comp (by fun_prop)).continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs t ht hst
      have := hinj l r hlr1 ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ hst
      have h2 : (r - l) * s = (r - l) * t := by linarith
      exact mul_left_cancel₀ hrl.ne' h2
    · ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨_, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(t - l) / (r - l), ⟨div_pos (by linarith [ht.1]) hrl, (div_lt_one hrl).2 (by linarith [ht.2])⟩, ?_⟩
        show a (l + (r - l) * ((t - l) / (r - l))) = a t
        rw [mul_div_cancel₀ _ hrl.ne']; congr 1; ring
    · show a _ ∈ V
      rw [mul_zero, add_zero]; exact hl.1
    · show a _ ∈ V
      rw [mul_one, add_sub_cancel]; exact hr.1
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩; exact hno t ht
    · rintro _ ⟨t, -, rfl⟩; exact mem_range_self t
    · refine ⟨(a '' Icc r (l + 1))ᶜ, (isCompact_Icc.image hac).isClosed.isOpen_compl, ?_⟩
      ext y; constructor
      · rintro ⟨h1, ⟨t, rfl⟩⟩
        obtain ⟨n, hn1, hn2⟩ := hshift t (l + 1)
        have h3 := hap t n
        refine ⟨t + n, ⟨by linarith, ?_⟩, h3⟩
        by_contra hh
        push Not at hh
        exact h1 ⟨t + n, ⟨hh, hn2⟩, h3⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨?_, mem_range_self t⟩
        rintro ⟨s, hs, hst⟩
        obtain ⟨n, hn⟩ := hai s t hst
        have h1 : (0:ℝ) < n := by linarith [hs.1, ht.2]
        have h2 : (n:ℝ) < 1 := by linarith [hs.2, ht.1]
        have h3 : 0 < n := by exact_mod_cast h1
        have h4 : n < 1 := by exact_mod_cast h2
        omega
  · rintro _ ⟨t', rfl⟩
    -- shift to `(1,2]`
    obtain ⟨n, hn1, hn2⟩ := hshift t' 2
    rw [← hap t' n]
    set t := t' + n
    have hsub : ∀ s ∈ Z, s ∈ Ioc (t - 1) (t + 1) → s ∈ Z ∩ Icc 0 3 := fun s hs h =>
      ⟨hs, by linarith [h.1], by linarith [h.2]⟩
    have hvZ : ∀ w ∈ V ∩ range a, ∀ c, ∃ s ∈ Z, s ∈ Ioc (c - 1) c ∧ a s = w := by
      rintro w ⟨hw, ⟨s, rfl⟩⟩ c
      obtain ⟨m, hm⟩ := hshift s c
      exact ⟨s + m, hZp s hw m, hm, hap s m⟩
    obtain ⟨l, ⟨hlZ, hl1⟩, hlmax⟩ := Set.exists_max_image (Z ∩ Ioc (t - 1) t) id
      (hZ3.subset fun s hs => hsub s hs.1 ⟨hs.2.1, by linarith [hs.2.2]⟩)
      (by obtain ⟨s, h1, h2, -⟩ := hvZ v hv t; exact ⟨s, h1, h2⟩)
    have hl1Z : l + 1 ∈ Z := by have := hZp l hlZ 1; push_cast at this; exact this
    obtain ⟨r, ⟨hrZ, hr1⟩, hrmin⟩ := Set.exists_min_image (Z ∩ Ioc t (t + 1)) id
      (hZ3.subset fun s hs => hsub s hs.1 ⟨by linarith [hs.2.1], hs.2.2⟩)
      ⟨l + 1, hl1Z, by linarith [hl1.1], by linarith [hl1.2]⟩
    have hno : ∀ s ∈ Ioo l r, s ∉ Z := by
      intro s hs hsZ
      rcases le_or_gt s t with h | h
      · have := hlmax s ⟨hsZ, by linarith [hl1.1, hs.1], h⟩
        simp only [id] at this; linarith [hs.1]
      · have := hrmin s ⟨hsZ, h, by linarith [hr1.2, hs.2]⟩
        simp only [id] at this; linarith [hs.2]
    have hrl : r ≤ l + 1 := hrmin (l + 1) ⟨hl1Z, by linarith [hl1.1], by linarith [hl1.2]⟩
    have hrl' : r < l + 1 := by
      refine lt_of_le_of_ne hrl fun he => hne ?_
      have h1 : ∀ w ∈ V ∩ range a, w = a (l + 1) := by
        intro w hw
        obtain ⟨s, hs1, hs2, rfl⟩ := hvZ w hw (l + 1)
        by_contra hh
        refine hno s ⟨by linarith [hs2.1], ?_⟩ hs1
        rw [he]
        exact lt_of_le_of_ne hs2.2 fun h => hh (by rw [h])
      rw [h1 v hv, h1 v' hv']
    refine ⟨a '' Ioo l r, ⟨l, hsub l hlZ ⟨hl1.1, by linarith [hl1.2]⟩, r, hsub r hrZ ⟨by linarith [hr1.1], hr1.2⟩,
      lt_of_le_of_lt hl1.2 hr1.1, hrl', hno, rfl⟩, ?_, ?_⟩
    · have h1 : t ∈ closure (Ioo l r) := by
        rw [closure_Ioo (lt_of_le_of_lt hl1.2 hr1.1).ne]; exact ⟨hl1.2, hr1.1.le⟩
      exact image_closure_subset_closure_image hac ⟨t, h1, rfl⟩
    · intro h
      refine ⟨t, ⟨lt_of_le_of_ne hl1.2 fun e => h ?_, hr1.1⟩, rfl⟩
      rw [← e]; exact hlZ

/-- two edges sharing a point agree -/
lemma edge_sub {V C C' e e' : Set M} (he : IsEdge V C e) (he' : IsEdge V C' e')
    (hed : ∀ x ∈ C, x ∈ C' → x ∉ V → ∀ᶠ y in 𝓝 x, (y ∈ C ↔ y ∈ C')) (hx : (e ∩ e').Nonempty) : e ⊆ e' := by
  obtain ⟨g, hg, -, hge, -, -, hdV, heC, -⟩ := he
  obtain ⟨g', hg', -, hge', h0', h1', hdV', heC', O, hO, hOe⟩ := he'
  have hcl : closure e' ⊆ e' ∪ V := by
    rw [← hge', closure_arc hg', arc_split]
    refine union_subset_union_right _ ?_
    rintro y (rfl | rfl)
    · exact h0'
    · exact h1'
  have hcon : IsPreconnected e := by
    rw [← hge]; exact isPreconnected_Ioo.image g (hg.mono Ioo_subset_Icc_self)
  have hO2 : ∀ y ∈ e ∩ e', ∃ W, IsOpen W ∧ y ∈ W ∧ W ∩ e ⊆ e' := by
    rintro y ⟨hy, hy'⟩
    have h1 := hed y (heC hy) (heC' hy') (Set.disjoint_left.1 hdV hy)
    obtain ⟨W, hW, hWo, hyW⟩ := _root_.eventually_nhds_iff.1 h1
    refine ⟨W ∩ O, hWo.inter hO, ⟨hyW, (hOe.symm ▸ hy' : y ∈ O ∩ C').1⟩, ?_⟩
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    rw [← hOe]; exact ⟨hz2, (hW z hz1).1 (heC hz3)⟩
  choose! W hW1 hW2 hW3 using hO2
  let u : Set M := ⋃ y ∈ e ∩ e', W y
  have hu : IsOpen u := isOpen_biUnion hW1
  have hue : e ∩ u ⊆ e' := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz'
    exact hW3 y hy ⟨hzy, hz⟩
  have hsub : e ⊆ u ∪ (closure e')ᶜ := by
    intro z hz
    by_cases h : z ∈ closure e'
    · left
      have := (hcl h).resolve_right (Set.disjoint_left.1 hdV hz)
      exact mem_iUnion₂.2 ⟨z, ⟨hz, this⟩, hW2 z ⟨hz, this⟩⟩
    · exact Or.inr h
  intro z hz
  by_contra hh
  have hzc : z ∉ closure e' := fun h => ((hcl h).elim hh) (Set.disjoint_left.1 hdV hz)
  obtain ⟨y, hy⟩ := hx
  obtain ⟨w, hw1, hw2, hw3⟩ := hcon u (closure e')ᶜ hu isClosed_closure.isOpen_compl hsub
    ⟨y, hy.1, mem_iUnion₂.2 ⟨y, hy, hW2 y hy⟩⟩ ⟨z, hz, hzc⟩
  exact hw3 (subset_closure (hue ⟨hw1, hw2⟩))

structure Cell (V : Set M) (E : Set (Set M)) (F : Set (Q2 → M)) (h : Set M → ℝ → M) : Prop where
  face : ∀ θ ∈ F, IsFace θ
  dis : ∀ θ ∈ F, ∀ θ' ∈ F, θ ≠ θ' → Disjoint (θ '' ball 0 1) (θ' '' closedBall 0 1)
  hc : ∀ e ∈ E, ContinuousOn (h e) (Icc 0 1)
  hi : ∀ e ∈ E, InjOn (h e) (Icc 0 1)
  he : ∀ e ∈ E, h e '' Ioo 0 1 = e
  h0 : ∀ e ∈ E, h e 0 ∈ V
  h1 : ∀ e ∈ E, h e 1 ∈ V
  eV : ∀ e ∈ E, Disjoint e V
  ee : ∀ e ∈ E, ∀ e' ∈ E, (e ∩ e').Nonempty → e = e'
  eF : ∀ e ∈ E, ∃ θ ∈ F, e ⊆ θ '' sphere 0 1
  Fe : ∀ θ ∈ F, {e ∈ E | e ⊆ θ '' sphere 0 1}.Finite
  bd : ∀ θ ∈ F, ∀ x ∈ θ '' sphere 0 1, ∃ e ∈ E, e ⊆ θ '' sphere 0 1 ∧ x ∈ closure e
  cov : ∀ x, ∃ θ ∈ F, x ∈ θ '' closedBall 0 1
  lf : ∀ x, ∃ U ∈ 𝓝 x, {θ ∈ F | (θ '' closedBall 0 1 ∩ U).Nonempty}.Finite

theorem cells [Nonempty M] {B V : Set M} {F : Set (Q2 → M)} (hF : Fam B V F) (hcov : ∀ x, ∃ θ ∈ F, x ∈ θ '' closedBall 0 1)
    (hlf : ∀ x, ∃ U ∈ 𝓝 x, {θ ∈ F | (θ '' closedBall 0 1 ∩ U).Nonempty}.Finite ∧ (V ∩ U).Finite) :
    ∃ V' E h, Cell V' E F h := by
  classical
  let q0 : Q2 := fun _ => 1
  let q1 : Q2 := fun _ => -1
  have hq0 : q0 ∈ sphere (0:Q2) 1 := by
    rw [mem_sphere_zero_iff_norm]; simp only [q0]; rw [pi_norm_const, norm_one]
  have hq1 : q1 ∈ sphere (0:Q2) 1 := by
    rw [mem_sphere_zero_iff_norm]; simp only [q1]; rw [pi_norm_const, norm_neg, norm_one]
  have hq01 : q0 ≠ q1 := fun e => by have := congrFun e 0; simp only [q0, q1] at this; norm_num at this
  let V1 : Set M := V ∪ ⋃ θ ∈ F, θ '' {q0, q1}
  have hnO : ∀ θ ∈ F, ∀ x ∈ θ '' sphere 0 1, ∀ θ' ∈ F, x ∉ θ' '' ball 0 1 := by
    intro θ hθ x hx θ' hθ' hx'
    by_cases he : θ' = θ
    · subst he; exact Set.disjoint_left.1 (hF.face _ hθ').disj hx' hx
    · exact Set.disjoint_left.1 (hF.dis' hθ' hθ he) hx' (image_mono sphere_subset_closedBall hx)
  have hfin : ∀ θ ∈ F, (V1 ∩ θ '' sphere 0 1).Finite := by
    intro θ hθ
    have hloc : ∀ x ∈ θ '' closedBall 0 1, ∃ U ∈ 𝓝 x, (V1 ∩ U).Finite := by
      intro x _
      obtain ⟨U, hU, h1, h2⟩ := hlf x
      refine ⟨U, hU, ?_⟩
      have : V1 ∩ U ⊆ (V ∩ U) ∪ ⋃ θ ∈ {θ ∈ F | (θ '' closedBall 0 1 ∩ U).Nonempty}, θ '' {q0, q1} := by
        rintro y ⟨hy | hy, hyU⟩
        · exact Or.inl ⟨hy, hyU⟩
        · obtain ⟨θ', hθ', hy⟩ := mem_iUnion₂.1 hy
          refine Or.inr (mem_iUnion₂.2 ⟨θ', ⟨hθ', y, ?_, hyU⟩, hy⟩)
          refine image_mono ?_ hy
          rintro z (rfl | rfl)
          · exact sphere_subset_closedBall hq0
          · exact sphere_subset_closedBall hq1
      exact (h2.union (h1.biUnion fun θ' _ => (Set.toFinite {q0, q1}).image θ')).subset this
    choose! U hU1 hU2 using hloc
    obtain ⟨t, ht, ht2⟩ := (hF.face θ hθ).compact.elim_nhds_subcover U hU1
    refine (t.finite_toSet.biUnion fun x hx => hU2 x (ht x hx)).subset ?_
    rintro y ⟨hy, hy'⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht2 (image_mono sphere_subset_closedBall hy'))
    exact mem_iUnion₂.2 ⟨x, hx, hy, hyx⟩
  let V' : Set M := V1 \ ⋃ θ ∈ F, θ '' ball 0 1
  have hV' : ∀ θ ∈ F, ∀ x ∈ θ '' sphere 0 1, (x ∈ V' ↔ x ∈ V1) := by
    intro θ hθ x hx
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro h'
    obtain ⟨θ', hθ', h'⟩ := mem_iUnion₂.1 h'
    exact hnO θ hθ x hx θ' hθ' h'
  have hE : ∀ θ ∈ F, ∃ E : Set (Set M), E.Finite ∧ (∀ e ∈ E, IsEdge V' (θ '' sphere 0 1) e) ∧
      ∀ x ∈ θ '' sphere 0 1, ∃ e ∈ E, x ∈ closure e ∧ (x ∉ V' → x ∈ e) := by
    intro θ hθ
    refine circle_edges (hF.face θ hθ) (v := θ q0) (v' := θ q1) ((hfin θ hθ).subset fun x hx => ⟨hx.1.1, hx.2⟩) ?_ ?_ ?_
    · refine ⟨(hV' θ hθ _ ⟨q0, hq0, rfl⟩).2 (Or.inr (mem_iUnion₂.2 ⟨θ, hθ, q0, Or.inl rfl, rfl⟩)), ⟨q0, hq0, rfl⟩⟩
    · refine ⟨(hV' θ hθ _ ⟨q1, hq1, rfl⟩).2 (Or.inr (mem_iUnion₂.2 ⟨θ, hθ, q1, Or.inr rfl, rfl⟩)), ⟨q1, hq1, rfl⟩⟩
    · exact fun e => hq01 ((hF.face θ hθ).inj (sphere_subset_closedBall hq0) (sphere_subset_closedBall hq1) e)
  choose! Eθ hE1 hE2 hE3 using hE
  let E : Set (Set M) := ⋃ θ ∈ F, Eθ θ
  have hedge : ∀ θ ∈ F, ∀ θ' ∈ F, ∀ x ∈ θ '' sphere 0 1, x ∈ θ' '' sphere 0 1 → x ∉ V' →
      ∀ᶠ y in 𝓝 x, (y ∈ θ '' sphere 0 1 ↔ y ∈ θ' '' sphere 0 1) := by
    intro θ hθ θ' hθ' x hx hx' hxV
    exact hF.edge θ hθ θ' hθ' x hx hx' fun h => hxV ((hV' θ hθ x hx).2 (Or.inl h))
  have hee : ∀ e ∈ E, ∀ e' ∈ E, (e ∩ e').Nonempty → e = e' := by
    intro e he e' he' hne
    obtain ⟨θ, hθ, he⟩ := mem_iUnion₂.1 he
    obtain ⟨θ', hθ', he'⟩ := mem_iUnion₂.1 he'
    exact subset_antisymm (edge_sub (hE2 θ hθ e he) (hE2 θ' hθ' e' he') (hedge θ hθ θ' hθ') hne)
      (edge_sub (hE2 θ' hθ' e' he') (hE2 θ hθ e he) (hedge θ' hθ' θ hθ) (by rwa [inter_comm]))
  have hEE : ∀ e ∈ E, ∃ θ ∈ F, IsEdge V' (θ '' sphere 0 1) e := by
    intro e he
    obtain ⟨θ, hθ, he⟩ := mem_iUnion₂.1 he
    exact ⟨θ, hθ, hE2 θ hθ e he⟩
  have hh : ∀ e ∈ E, ∃ g : ℝ → M, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
      g '' Ioo 0 1 = e ∧ g 0 ∈ V' ∧ g 1 ∈ V' := by
    intro e he
    obtain ⟨θ, hθ, g, h1, h2, h3, h4, h5, -⟩ := hEE e he
    exact ⟨g, h1, h2, h3, h4, h5⟩
  choose! h hh1 hh2 hh3 hh4 hh5 using hh
  refine ⟨V', E, h, ⟨hF.face, fun θ hθ θ' hθ' hne => hF.dis' hθ hθ' hne, hh1, hh2, hh3, hh4, hh5, ?_, hee, ?_, ?_, ?_,
    hcov, fun x => ?_⟩⟩
  · intro e he
    obtain ⟨θ, hθ, g, h1, h2, h3, h4, h5, h6, -⟩ := hEE e he
    exact h6
  · intro e he
    obtain ⟨θ, hθ, g, h1, h2, h3, h4, h5, h6, h7, -⟩ := hEE e he
    exact ⟨θ, hθ, h7⟩
  · intro θ hθ
    refine (hE1 θ hθ).subset ?_
    rintro e ⟨he, heθ⟩
    have hx : h e (1/2) ∈ e := by
      have : h e (1/2) ∈ h e '' Ioo 0 1 := ⟨1/2, by norm_num, rfl⟩
      rwa [hh3 e he] at this
    have hxV : h e (1/2) ∉ V' := by
      obtain ⟨θ', hθ', g, h1, h2, h3, h4, h5, h6, -⟩ := hEE e he
      exact Set.disjoint_left.1 h6 hx
    obtain ⟨e', he', -, h2⟩ := hE3 θ hθ _ (heθ hx)
    rw [hee e he e' (mem_iUnion₂.2 ⟨θ, hθ, he'⟩) ⟨_, hx, h2 hxV⟩]; exact he'
  · intro θ hθ x hx
    obtain ⟨e, he, h1, -⟩ := hE3 θ hθ x hx
    obtain ⟨g, _, _, _, _, _, _, h7, -⟩ := hE2 θ hθ e he
    exact ⟨e, mem_iUnion₂.2 ⟨θ, hθ, he⟩, h7, h1⟩
  · obtain ⟨U, hU, h1, -⟩ := hlf x
    exact ⟨U, hU, h1⟩

end Rado

end RadoPart11

section RadoPart12
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {M : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]

open Classical in
/-- weights on the 1-skeleton -/
noncomputable def W1 (V : Set M) (E : Set (Set M)) (h : Set M → ℝ → M) (q : M) : (M ⊕ Set M ⊕ (Q2 → M)) →₀ ℝ :=
  if q ∈ V then Finsupp.single (Sum.inl q) 1 else
    if H : ∃ e ∈ E, q ∈ e then
      let t := Function.invFunOn (h H.choose) (Icc 0 1) q
      Finsupp.single (Sum.inr (Sum.inl H.choose)) (1 - |2 * t - 1|) +
      Finsupp.single (Sum.inl (h H.choose 0)) (max 0 (1 - 2 * t)) +
      Finsupp.single (Sum.inl (h H.choose 1)) (max 0 (2 * t - 1))
    else 0

open Classical in
noncomputable def W2 (V : Set M) (E : Set (Set M)) (F : Set (Q2 → M)) (h : Set M → ℝ → M) (p : M) :
    (M ⊕ Set M ⊕ (Q2 → M)) →₀ ℝ :=
  if H : ∃ θ ∈ F, p ∈ θ '' ball 0 1 then
    let z := Function.invFunOn H.choose (closedBall 0 1) p
    Finsupp.single (Sum.inr (Sum.inr H.choose)) (1 - ‖z‖) + ‖z‖ • W1 V E h (H.choose (‖z‖⁻¹ • z))
  else W1 V E h p

variable {V : Set M} {E : Set (Set M)} {F : Set (Q2 → M)} {h : Set M → ℝ → M}

lemma W1_V {q : M} (hq : q ∈ V) : W1 V E h q = Finsupp.single (Sum.inl q) 1 := by
  simp only [W1, if_pos hq]

lemma Cell.W1_e (H : Cell V E F h) {e : Set M} (he : e ∈ E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    W1 V E h (h e t) = Finsupp.single (Sum.inr (Sum.inl e)) (1 - |2 * t - 1|) +
      Finsupp.single (Sum.inl (h e 0)) (max 0 (1 - 2 * t)) +
      Finsupp.single (Sum.inl (h e 1)) (max 0 (2 * t - 1)) := by
  by_cases h0 : t = 0
  · subst h0
    rw [W1_V (H.h0 e he)]; norm_num
  by_cases h1 : t = 1
  · subst h1
    rw [W1_V (H.h1 e he)]; norm_num
  have hte : h e t ∈ e := by
    have : h e t ∈ h e '' Ioo 0 1 := ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩, rfl⟩
    rwa [H.he e he] at this
  have hV : h e t ∉ V := Set.disjoint_left.1 (H.eV e he) hte
  have Hx : ∃ e' ∈ E, h e t ∈ e' := ⟨e, he, hte⟩
  have hch : Hx.choose = e := H.ee _ Hx.choose_spec.1 e he ⟨_, Hx.choose_spec.2, hte⟩
  simp only [W1, if_neg hV, dif_pos Hx, hch]
  rw [(H.hi e he).leftInvOn_invFunOn ht]

lemma Cell.notO (H : Cell V E F h) {θ θ' : Q2 → M} (hθ : θ ∈ F) (hθ' : θ' ∈ F) {x : M} (hx : x ∈ θ '' sphere 0 1) :
    x ∉ θ' '' ball 0 1 := by
  intro hx'
  by_cases he : θ' = θ
  · subst he; exact Set.disjoint_left.1 (H.face _ hθ').disj hx' hx
  · exact Set.disjoint_left.1 (H.dis θ' hθ' θ hθ he) hx' (image_mono sphere_subset_closedBall hx)

lemma Cell.W2_b (H : Cell V E F h) {θ : Q2 → M} (hθ : θ ∈ F) {x : M} (hx : x ∈ θ '' sphere 0 1) :
    W2 V E F h x = W1 V E h x := by
  have : ¬ ∃ θ ∈ F, x ∈ θ '' ball 0 1 := by
    rintro ⟨θ', hθ', h'⟩; exact H.notO hθ hθ' hx h'
  simp only [W2, dif_neg this]

lemma Cell.W2_f (H : Cell V E F h) {θ : Q2 → M} (hθ : θ ∈ F) {z : Q2} (hz : z ∈ closedBall (0:Q2) 1) :
    W2 V E F h (θ z) = Finsupp.single (Sum.inr (Sum.inr θ)) (1 - ‖z‖) + ‖z‖ • W1 V E h (θ (‖z‖⁻¹ • z)) := by
  rcases (cb_eq ▸ hz : z ∈ ball (0:Q2) 1 ∪ sphere 0 1) with h1 | h1
  · have Hx : ∃ θ' ∈ F, θ z ∈ θ' '' ball 0 1 := ⟨θ, hθ, z, h1, rfl⟩
    have hch : Hx.choose = θ := by
      by_contra hne
      exact Set.disjoint_left.1 (H.dis _ Hx.choose_spec.1 θ hθ hne) Hx.choose_spec.2 ⟨z, hz, rfl⟩
    simp only [W2, dif_pos Hx, hch]
    rw [(H.face θ hθ).inj.leftInvOn_invFunOn hz]
  · rw [H.W2_b hθ ⟨z, h1, rfl⟩, mem_sphere_zero_iff_norm.1 h1]; simp

/-- flags -/
def Flag (E : Set (Set M)) (F : Set (Q2 → M)) (h : Set M → ℝ → M) (v : M) (e : Set M) (θ : Q2 → M) : Prop :=
  e ∈ E ∧ θ ∈ F ∧ e ⊆ θ '' sphere 0 1 ∧ (v = h e 0 ∨ v = h e 1)

lemma Cell.half (H : Cell V E F h) {e : Set M} (he : e ∈ E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ v, (v = h e 0 ∨ v = h e 1) ∧ W1 V E h (h e t) = Finsupp.single (Sum.inr (Sum.inl e)) (1 - |2 * t - 1|) +
      Finsupp.single (Sum.inl v) (|2 * t - 1|) := by
  rw [H.W1_e he ht]
  rcases le_total (2 * t) 1 with h1 | h1
  · refine ⟨h e 0, Or.inl rfl, ?_⟩
    rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    simp
  · refine ⟨h e 1, Or.inr rfl, ?_⟩
    rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    simp

lemma Cell.edge_mem (H : Cell V E F h) {e : Set M} (he : e ∈ E) {x : M} (hx : x ∈ closure e) :
    ∃ t ∈ Icc (0:ℝ) 1, h e t = x := by
  rw [← H.he e he, closure_arc (H.hc e he)] at hx; exact hx

lemma Cell.edge_bd (H : Cell V E F h) {e : Set M} (he : e ∈ E) {θ : Q2 → M} (hθ : θ ∈ F)
    (heθ : e ⊆ θ '' sphere 0 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : h e t ∈ θ '' sphere 0 1 := by
  have : h e t ∈ closure (h e '' Ioo 0 1) := by
    rw [closure_arc (H.hc e he)]; exact ⟨t, ht, rfl⟩
  rw [H.he e he] at this
  exact closure_minimal heθ (H.face θ hθ).compactS.isClosed this

/-- each point is carried by a flag -/
lemma Cell.rep (H : Cell V E F h) {θ : Q2 → M} (hθ : θ ∈ F) {p : M} (hp : p ∈ θ '' closedBall 0 1) :
    ∃ v e, Flag E F h v e θ ∧ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a + b + c = 1 ∧ W2 V E F h p = Finsupp.single (Sum.inl v) a + Finsupp.single (Sum.inr (Sum.inl e)) b +
      Finsupp.single (Sum.inr (Sum.inr θ)) c := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  obtain ⟨u, hu, huz⟩ : ∃ u ∈ sphere (0:Q2) 1, ‖z‖ • W1 V E h (θ (‖z‖⁻¹ • z)) = ‖z‖ • W1 V E h (θ u) := by
    by_cases h0 : z = 0
    · refine ⟨fun _ => 1, ?_, by simp [h0]⟩
      rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]
    · refine ⟨_, ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  obtain ⟨e, he, heθ, hx⟩ := H.bd θ hθ _ ⟨u, hu, rfl⟩
  obtain ⟨t, ht, htx⟩ := H.edge_mem he hx
  obtain ⟨v, hv, hW⟩ := H.half he ht
  have h2 : |2 * t - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  refine ⟨v, e, ⟨he, hθ, heθ, hv⟩, ‖z‖ * |2 * t - 1|, ‖z‖ * (1 - |2 * t - 1|), 1 - ‖z‖,
    by positivity, mul_nonneg (norm_nonneg _) (by linarith), by linarith, by ring, ?_⟩
  rw [H.W2_f hθ hz, huz, ← htx, hW, smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
  abel

lemma Cell.surj (H : Cell V E F h) {v e θ} (hf : Flag E F h v e θ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) : ∃ p, W2 V E F h p = Finsupp.single (Sum.inl v) a + Finsupp.single (Sum.inr (Sum.inl e)) b +
      Finsupp.single (Sum.inr (Sum.inr θ)) c := by
  obtain ⟨he, hθ, heθ, hv⟩ := hf
  by_cases hr : a + b = 0
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    have h3 : c = 1 := by linarith
    refine ⟨θ 0, ?_⟩
    rw [H.W2_f hθ (mem_closedBall_self zero_le_one), h1, h2, h3]; simp
  have hr0 : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hr)
  obtain ⟨t, ht, hW⟩ : ∃ t ∈ Icc (0:ℝ) 1, W1 V E h (h e t) = Finsupp.single (Sum.inl v) (a / (a + b)) +
      Finsupp.single (Sum.inr (Sum.inl e)) (b / (a + b)) := by
    have h1 : b / (a + b) ≤ 1 := (div_le_one hr0).2 (by linarith)
    have h0 : 0 ≤ b / (a + b) := by positivity
    have h2 : a / (a + b) = 1 - b / (a + b) := by field_simp; ring
    rw [h2]
    set s := b / (a + b)
    rcases hv with rfl | rfl
    · refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [H.W1_e he ⟨by linarith, by linarith⟩, max_eq_right (by linarith), max_eq_left (by linarith),
        abs_of_nonpos (by linarith)]
      rw [Finsupp.single_zero, add_zero, add_comm]
      congr 2 <;> ring
    · refine ⟨1 - s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [H.W1_e he ⟨by linarith, by linarith⟩, max_eq_left (by linarith), max_eq_right (by linarith),
        abs_of_nonneg (by linarith)]
      rw [Finsupp.single_zero, add_zero, add_comm]
      congr 2 <;> ring
  obtain ⟨u, hu, hue⟩ := H.edge_bd he hθ heθ ht
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  have hn : ‖(a + b) • u‖ = a + b := by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr0.le]
  refine ⟨θ ((a + b) • u), ?_⟩
  rw [H.W2_f hθ (by rw [mem_closedBall_zero_iff, hn]; linarith), hn, inv_smul_smul₀ hr, hue, hW, smul_add,
    Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr,
    add_comm]
  congr 2; linarith

lemma Cell.W1_noF (H : Cell V E F h) {e : Set M} (he : e ∈ E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (θ : Q2 → M) :
    W1 V E h (h e t) (Sum.inr (Sum.inr θ)) = 0 := by
  rw [H.W1_e he ht]; simp

lemma Cell.W1_inj (H : Cell V E F h) {e e' : Set M} (he : e ∈ E) (he' : e' ∈ E) {t t' : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ht' : t' ∈ Icc (0:ℝ) 1) (hW : W1 V E h (h e t) = W1 V E h (h e' t')) : h e t = h e' t' := by
  have h01 : ∀ e ∈ E, h e 0 ≠ h e 1 := fun e he h' => by
    have := H.hi e he (by simp) (by simp) h'; norm_num at this
  have hcase : ∀ e ∈ E, ∀ t ∈ Icc (0:ℝ) 1, h e t ∈ V ∨ (|2 * t - 1| < 1) := by
    intro e he t ht
    by_cases h0 : t = 0
    · left; rw [h0]; exact H.h0 e he
    by_cases h1 : t = 1
    · left; rw [h1]; exact H.h1 e he
    · right
      have a1 := lt_of_le_of_ne ht.1 (Ne.symm h0)
      have a2 := lt_of_le_of_ne ht.2 h1
      rw [abs_lt]; constructor <;> linarith
  have hVe : ∀ q ∈ V, ∀ e', W1 V E h q (Sum.inr (Sum.inl e')) = 0 := by
    intro q hq e'; rw [W1_V hq]; simp
  have hEe : ∀ e ∈ E, ∀ t ∈ Icc (0:ℝ) 1, ∀ e', e' ≠ e → W1 V E h (h e t) (Sum.inr (Sum.inl e')) = 0 := by
    intro e he t ht e' hne
    rw [H.W1_e he ht]
    simp [hne.symm]
  have hEs : ∀ e ∈ E, ∀ t ∈ Icc (0:ℝ) 1, W1 V E h (h e t) (Sum.inr (Sum.inl e)) = 1 - |2 * t - 1| := by
    intro e he t ht
    rw [H.W1_e he ht]; simp
  rcases hcase e he t ht with hv | hl
  · rcases hcase e' he' t' ht' with hv' | hl'
    · rw [W1_V hv, W1_V hv'] at hW
      have := Finsupp.single_left_injective (one_ne_zero) hW
      exact Sum.inl_injective this
    · have h1 := DFunLike.congr_fun hW (Sum.inr (Sum.inl e'))
      rw [hVe _ hv, hEs e' he' t' ht'] at h1; linarith
  · have h1 := DFunLike.congr_fun hW (Sum.inr (Sum.inl e))
    rw [hEs e he t ht] at h1
    have hee : e = e' := by
      by_contra hne
      rw [hEe e' he' t' ht' e hne] at h1; linarith
    subst hee
    rw [hEs e he t' ht'] at h1
    have h2 := DFunLike.congr_fun hW (Sum.inl (h e 0))
    rw [H.W1_e he ht, H.W1_e he ht'] at h2
    simp [(h01 e he).symm] at h2
    have : t = t' := by
      rcases le_total (2 * t) 1 with a1 | a1 <;> rcases le_total (2 * t') 1 with a2 | a2
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h2; linarith
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at h2
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at h1; linarith
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at h2
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at h1; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1; linarith
    rw [this]

lemma Cell.W2_inj (H : Cell V E F h) : Function.Injective (W2 V E F h) := by
  classical
  have hbd : ∀ θ ∈ F, ∀ x ∈ θ '' sphere 0 1, ∃ e ∈ E, ∃ t ∈ Icc (0:ℝ) 1, h e t = x := by
    intro θ hθ x hx
    obtain ⟨e, he, -, h1⟩ := H.bd θ hθ x hx
    obtain ⟨t, ht, h2⟩ := H.edge_mem he h1
    exact ⟨e, he, t, ht, h2⟩
  have hS : ∀ θ ∈ F, ∀ θ' ∈ F, ∀ x ∈ θ '' sphere 0 1, ∀ x' ∈ θ' '' sphere 0 1, W1 V E h x = W1 V E h x' → x = x' := by
    intro θ hθ θ' hθ' x hx x' hx' hW
    obtain ⟨e, he, t, ht, rfl⟩ := hbd θ hθ x hx
    obtain ⟨e', he', t', ht', rfl⟩ := hbd θ' hθ' x' hx'
    exact H.W1_inj he he' ht ht' hW
  have hF0 : ∀ θ ∈ F, ∀ x ∈ θ '' sphere 0 1, ∀ θ', W1 V E h x (Sum.inr (Sum.inr θ')) = 0 := by
    intro θ hθ x hx θ'
    obtain ⟨e, he, t, ht, rfl⟩ := hbd θ hθ x hx
    exact H.W1_noF he ht θ'
  have hnorm : ∀ z : Q2, z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere (0:Q2) 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  -- value at a face
  have hval : ∀ θ ∈ F, ∀ z ∈ closedBall (0:Q2) 1, ∀ θ', W2 V E F h (θ z) (Sum.inr (Sum.inr θ')) =
      if θ = θ' then 1 - ‖z‖ else 0 := by
    intro θ hθ z hz θ'
    rw [H.W2_f hθ hz]
    have h1 : (‖z‖ • W1 V E h (θ (‖z‖⁻¹ • z))) (Sum.inr (Sum.inr θ')) = 0 := by
      by_cases h0 : z = 0
      · simp [h0]
      · rw [Finsupp.smul_apply, hF0 θ hθ _ ⟨_, hnorm z h0, rfl⟩, smul_zero]
    rw [Finsupp.add_apply, h1, add_zero, Finsupp.single_apply]
    simp
  intro p p' hW
  obtain ⟨θ, hθ, z, hz, rfl⟩ := H.cov p
  obtain ⟨θ', hθ', z', hz', rfl⟩ := H.cov p'
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hz1' : ‖z'‖ ≤ 1 := mem_closedBall_zero_iff.1 hz'
  have e1 := DFunLike.congr_fun hW (Sum.inr (Sum.inr θ))
  have e2 := DFunLike.congr_fun hW (Sum.inr (Sum.inr θ'))
  rw [hval θ hθ z hz, hval θ' hθ' z' hz'] at e1 e2
  rw [if_pos rfl] at e1 e2
  by_cases hee : θ = θ'
  · subst hee
    rw [if_pos rfl] at e1
    have hzz : ‖z‖ = ‖z'‖ := by linarith
    by_cases h0 : z = 0
    · have : z' = 0 := norm_eq_zero.1 (by rw [← hzz, h0, norm_zero])
      rw [h0, this]
    have h0' : z' ≠ 0 := fun h' => h0 (norm_eq_zero.1 (by rw [hzz, h', norm_zero]))
    rw [H.W2_f hθ hz, H.W2_f hθ hz', hzz] at hW
    have h2 := add_left_cancel hW
    have h3 := smul_right_injective _ (norm_ne_zero_iff.2 h0') h2
    have h4 := hS θ hθ θ hθ _ ⟨_, by rw [← hzz]; exact hnorm z h0, rfl⟩ _ ⟨_, hnorm z' h0', rfl⟩ h3
    have h5 := (H.face θ hθ).inj (sphere_subset_closedBall (by rw [← hzz]; exact hnorm z h0))
      (sphere_subset_closedBall (hnorm z' h0')) h4
    have h6 := smul_right_injective Q2 (inv_ne_zero (norm_ne_zero_iff.2 h0')) h5
    rw [h6]
  · rw [if_neg (Ne.symm hee)] at e1
    rw [if_neg hee] at e2
    have h1 : z ∈ sphere (0:Q2) 1 := mem_sphere_zero_iff_norm.2 (by linarith)
    have h1' : z' ∈ sphere (0:Q2) 1 := mem_sphere_zero_iff_norm.2 (by linarith)
    rw [H.W2_b hθ ⟨z, h1, rfl⟩, H.W2_b hθ' ⟨z', h1', rfl⟩] at hW
    exact hS θ hθ θ' hθ' _ ⟨z, h1, rfl⟩ _ ⟨z', h1', rfl⟩ hW

end Rado

end RadoPart12

section RadoPart13
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado
open Moise

section gen
variable {X : Type*} {S : Set X} {n : ℕ}

noncomputable abbrev Lc {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (i : X → Y) : (X →₀ ℝ) →ₗ[ℝ] Y := Finsupp.linearCombination ℝ i

lemma Lc_eq {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (i : X → Y) (w : X →₀ ℝ) (s : Finset S)
    (hw : ∀ x, w x ≠ 0 → ∃ u ∈ s, u.1 = x) : Lc i w = ∑ u ∈ s, w u.1 • i u.1 := by
  classical
  have h1 : w.support ⊆ s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hw x (Finsupp.mem_support_iff.1 hx)
    exact Finset.mem_map.2 ⟨u, hu, rfl⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset w h1 _ (by simp), Finset.sum_map]
  rfl

lemma aff_uniq (i : X → EuclideanSpace ℝ (Fin n)) (hi : Function.Injective fun u : S => i u.1) {s : Finset S}
    {σ : Simplex n} (hσ : ∀ u ∈ s, i u.1 ∈ σ.vertices) (w w' : X →₀ ℝ)
    (hw : ∀ x, w x ≠ 0 → ∃ u ∈ s, u.1 = x) (hw' : ∀ x, w' x ≠ 0 → ∃ u ∈ s, u.1 = x)
    (hL : Lc i w = Lc i w') (hT : Lc (fun _ => (1:ℝ)) w = Lc (fun _ => (1:ℝ)) w') : w = w' := by
  classical
  let em : s ↪ σ.vertices := ⟨fun u => ⟨i u.1.1, hσ u.1 u.2⟩, fun a b hab => by
    have : i a.1.1 = i b.1.1 := congrArg Subtype.val hab
    exact Subtype.ext (hi this)⟩
  have hA := σ.affineIndep.comp_embedding em
  rw [affineIndependent_iff] at hA
  rw [Lc_eq i w s hw, Lc_eq i w' s hw'] at hL
  rw [Lc_eq _ w s hw, Lc_eq _ w' s hw'] at hT
  have h1 := hA Finset.univ (fun u => w u.1.1 - w' u.1.1) (by
    rw [Finset.sum_sub_distrib, Finset.sum_coe_sort s (fun u => w u.1), Finset.sum_coe_sort s (fun u => w' u.1)]
    simpa [sub_eq_zero] using hT) (by
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib]
    have e1 := Finset.sum_coe_sort s (fun u => w u.1 • i u.1)
    have e2 := Finset.sum_coe_sort s (fun u => w' u.1 • i u.1)
    rw [← e1, ← e2] at hL
    exact sub_eq_zero.2 hL)
  ext x
  by_cases hx : ∃ u ∈ s, u.1 = x
  · obtain ⟨u, hu, rfl⟩ := hx
    exact sub_eq_zero.1 (h1 ⟨u, hu⟩ (Finset.mem_univ _))
  · have e1 : w x = 0 := by by_contra hh; exact hx (hw x hh)
    have e2 : w' x = 0 := by by_contra hh; exact hx (hw' x hh)
    rw [e1, e2]

lemma mem_car (i : X → EuclideanSpace ℝ (Fin n)) {s : Finset S} {σ : Simplex n} (hσ : ∀ u ∈ s, i u.1 ∈ σ.vertices)
    (w : X →₀ ℝ) (hw : ∀ x, w x ≠ 0 → ∃ u ∈ s, u.1 = x) (h0 : ∀ x, 0 ≤ w x) (hT : Lc (fun _ => (1:ℝ)) w = 1) :
    Lc i w ∈ σ.carrier := by
  rw [Lc_eq i w s hw]
  rw [Lc_eq _ w s hw] at hT
  refine (convex_convexHull ℝ _).sum_mem (fun u _ => h0 _) (by simpa using hT) fun u hu => ?_
  exact subset_convexHull ℝ _ (hσ u hu)

lemma real_inj [DecidableEq (EuclideanSpace ℝ (Fin n))] (K : EuclideanComplex n) (i : X → EuclideanSpace ℝ (Fin n))
    (hi : Function.Injective fun u : S => i u.1) {s s' : Finset S}
    {σ σ' : Simplex n} (hσK : σ ∈ K.simplices) (hσK' : σ' ∈ K.simplices)
    (hσ : σ.vertices = s.image fun u => i u.1) (hσ' : σ'.vertices = s'.image fun u => i u.1) (w w' : X →₀ ℝ)
    (hw : ∀ x, w x ≠ 0 → ∃ u ∈ s, u.1 = x) (hw' : ∀ x, w' x ≠ 0 → ∃ u ∈ s', u.1 = x)
    (h0 : ∀ x, 0 ≤ w x) (h0' : ∀ x, 0 ≤ w' x) (hT : Lc (fun _ => (1:ℝ)) w = 1) (hT' : Lc (fun _ => (1:ℝ)) w' = 1)
    (hL : Lc i w = Lc i w') : w = w' := by
  classical
  have m1 : ∀ u ∈ s, i u.1 ∈ σ.vertices := fun u hu => by rw [hσ]; exact Finset.mem_image_of_mem _ hu
  have m1' : ∀ u ∈ s', i u.1 ∈ σ'.vertices := fun u hu => by rw [hσ']; exact Finset.mem_image_of_mem _ hu
  have c1 := mem_car i m1 w hw h0 hT
  have c2 := mem_car i m1' w' hw' h0' hT'
  rw [← hL] at c2
  obtain ⟨τ, hτK, hτ1, hτ2, hτ⟩ := K.inter_face hσK hσK' ⟨_, c1, c2⟩
  have c3 : Lc i w ∈ τ.carrier := by rw [hτ]; exact ⟨c1, c2⟩
  rw [Simplex.carrier, Finset.mem_convexHull'] at c3
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := c3
  have hg : ∀ y ∈ τ.vertices, ∃ u : S, u ∈ s ∧ u ∈ s' ∧ i u.1 = y := by
    intro y hy
    have a1 := hτ1 hy
    have a2 := hτ2 hy
    rw [hσ, Finset.mem_image] at a1
    rw [hσ', Finset.mem_image] at a2
    obtain ⟨u, hu, e1⟩ := a1
    obtain ⟨u', hu', e2⟩ := a2
    have : u = u' := hi (e1.trans e2.symm)
    exact ⟨u, hu, this ▸ hu', e1⟩
  obtain ⟨y0, hy0⟩ := τ.nonempty
  have : Nonempty S := ⟨(hg y0 hy0).choose⟩
  choose! g hg1 hg2 hg3 using hg
  let w'' : X →₀ ℝ := ∑ y ∈ τ.vertices, Finsupp.single (g y).1 (μ y)
  have hs : ∀ x, w'' x ≠ 0 → ∃ y ∈ τ.vertices, (g y).1 = x := by
    intro x hx
    simp only [w''] at hx
    rw [Finsupp.finsetSum_apply] at hx
    obtain ⟨y, hy, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine ⟨y, hy, ?_⟩
    by_contra hne
    exact hy' (Finsupp.single_eq_of_ne (Ne.symm hne))
  have hL'' : Lc i w'' = Lc i w := by
    rw [← hμ]; simp only [w'', map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finsupp.linearCombination_single, hg3 y hy]
  have hT'' : Lc (fun _ => (1:ℝ)) w'' = 1 := by
    refine Eq.trans ?_ hμ1
    simp only [w'', map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have e1 := aff_uniq i hi m1 w w'' hw (fun x hx => by
    obtain ⟨y, hy, h⟩ := hs x hx; exact ⟨g y, hg1 y hy, h⟩) hL''.symm (hT.trans hT''.symm)
  have e2 := aff_uniq i hi m1' w' w'' hw' (fun x hx => by
    obtain ⟨y, hy, h⟩ := hs x hx; exact ⟨g y, hg2 y hy, h⟩) (hL.symm.trans hL''.symm) (hT'.trans hT''.symm)
  exact e1.trans e2.symm

lemma three_hull {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (x y z : Y) {q : Y} (hq : q ∈ convexHull ℝ {x, y, z}) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ q = a • x + b • y + c • z := by
  have hC : Convex ℝ {q : Y | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ q = a • x + b • y + c • z} := by
    rintro _ ⟨a, b, c, ha, hb, hc, hs, rfl⟩ _ ⟨a', b', c', ha', hb', hc', hs', rfl⟩ s t h0 h1 hst
    refine ⟨s * a + t * a', s * b + t * b', s * c + t * c', by positivity, by positivity, by positivity, ?_, by module⟩
    calc _ = s * (a + b + c) + t * (a' + b' + c') := by ring
      _ = 1 := by rw [hs, hs', mul_one, mul_one, hst]
  refine convexHull_min ?_ hC hq
  rintro _ (rfl | rfl | rfl)
  · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
  · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
  · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩

lemma cone_cont {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Q2 → Y} (hG : ContinuousOn G (sphere 0 1)) :
    Continuous fun z : Q2 => ‖z‖ • G (‖z‖⁻¹ • z) := by
  have hm : ∀ z : Q2, z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere (0:Q2) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨C, hC⟩ := (isCompact_sphere (0:Q2) 1).exists_bound_of_continuousOn hG
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    unfold ContinuousAt
    beta_reduce
    rw [norm_zero, zero_smul]
    refine squeeze_zero_norm (a := fun z : Q2 => ‖z‖ * |C|) ?_ ?_
    · intro z
      by_cases hz : z = 0
      · simp [hz]
      · rw [norm_smul, norm_norm]
        exact mul_le_mul_of_nonneg_left ((hC _ (hm z hz)).trans (le_abs_self C)) (norm_nonneg _)
    · have : Tendsto (fun z : Q2 => ‖z‖ * |C|) (𝓝 0) (𝓝 (‖(0:Q2)‖ * |C|)) := (by fun_prop : Continuous _).tendsto _
      simpa using this
  · have h1 : ContinuousOn (fun z : Q2 => ‖z‖ • G (‖z‖⁻¹ • z)) {0}ᶜ := by
      refine continuous_norm.continuousOn.smul (hG.comp ?_ fun z hz => hm z hz)
      exact (continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul continuousOn_id
    exact h1.continuousAt (isOpen_compl_singleton.mem_nhds hz)

end gen

variable {M : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
variable {V : Set M} {E : Set (Set M)} {F : Set (Q2 → M)} {h : Set M → ℝ → M}

/-- continuity of the induced map -/
lemma Cell.cont (H : Cell V E F h) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : (M ⊕ Set M ⊕ (Q2 → M)) → Y) : ∀ θ ∈ F, ContinuousOn (fun p => Lc i (W2 V E F h p)) (θ '' closedBall 0 1) := by
  intro θ hθ
  have h1 : ∀ e ∈ E, ContinuousOn (fun p => Lc i (W1 V E h p)) (closure e) := by
    intro e he
    have h2 : ContinuousOn (fun t => Lc i (W1 V E h (h e t))) (Icc 0 1) := by
      refine ContinuousOn.congr (f := fun t : ℝ => (1 - |2 * t - 1|) • i (Sum.inr (Sum.inl e)) +
        (max 0 (1 - 2 * t)) • i (Sum.inl (h e 0)) + (max 0 (2 * t - 1)) • i (Sum.inl (h e 1))) ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · intro t ht
        simp only [H.W1_e he ht, map_add, Finsupp.linearCombination_single]
    have h3 := inv_cont isCompact_Icc (H.hc e he) (H.hi e he)
    have h4 : closure e = h e '' Icc 0 1 := by
      rw [← closure_arc (H.hc e he), H.he e he]
    rw [h4]
    refine (h2.comp h3 fun x hx => Function.invFunOn_mem hx).congr fun x hx => ?_
    show _ = Lc i (W1 V E h (h e (Function.invFunOn (h e) (Icc 0 1) x)))
    rw [Function.invFunOn_eq hx]
  have h2 : ContinuousOn (fun p => Lc i (W1 V E h p)) (θ '' sphere 0 1) := by
    have := (H.Fe θ hθ).to_subtype
    have h3 : θ '' sphere 0 1 = ⋃ e : {e ∈ E | e ⊆ θ '' sphere 0 1}, closure e.1 := by
      ext x; constructor
      · intro hx
        obtain ⟨e, he, h1, h2⟩ := H.bd θ hθ x hx
        exact mem_iUnion.2 ⟨⟨e, he, h1⟩, h2⟩
      · intro hx
        obtain ⟨e, h1⟩ := mem_iUnion.1 hx
        exact closure_minimal e.2.2 (H.face θ hθ).compactS.isClosed h1
    rw [h3]
    exact (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_closure) fun e => h1 e.1 e.2.1
  have h3 : ContinuousOn (fun z => Lc i (W1 V E h (θ z))) (sphere 0 1) :=
    h2.comp ((H.face θ hθ).cont.mono sphere_subset_closedBall) fun z hz => ⟨z, hz, rfl⟩
  have h4 : ContinuousOn (fun z => Lc i (W2 V E F h (θ z))) (closedBall 0 1) := by
    refine ContinuousOn.congr (f := fun z : Q2 => (1 - ‖z‖) • i (Sum.inr (Sum.inr θ)) +
      ‖z‖ • Lc i (W1 V E h (θ (‖z‖⁻¹ • z)))) ?_ ?_
    · refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) (cone_cont h3).continuousOn
    · intro z hz
      simp only [H.W2_f hθ hz, map_add, map_smul, Finsupp.linearCombination_single]
  refine (h4.comp (inv_cont (isCompact_closedBall _ _) (H.face θ hθ).cont (H.face θ hθ).inj)
    fun x hx => Function.invFunOn_mem hx).congr fun x hx => ?_
  show _ = Lc i (W2 V E F h (θ (Function.invFunOn θ (closedBall 0 1) x)))
  rw [Function.invFunOn_eq hx]

end Rado

end RadoPart13

section RadoPart14
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado
open Moise

variable {M : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
variable {V : Set M} {E : Set (Set M)} {F : Set (Q2 → M)} {h : Set M → ℝ → M}

def IsV (v : M) (e : Set M) (θ : Q2 → M) (x : M ⊕ Set M ⊕ (Q2 → M)) : Prop :=
  x = Sum.inl v ∨ x = Sum.inr (Sum.inl e) ∨ x = Sum.inr (Sum.inr θ)

def Vx (E : Set (Set M)) (F : Set (Q2 → M)) (h : Set M → ℝ → M) : Set (M ⊕ Set M ⊕ (Q2 → M)) :=
  {x | ∃ v e θ, Flag E F h v e θ ∧ IsV v e θ x}

lemma isV_fin (v : M) (e : Set M) (θ : Q2 → M) : {x | IsV v e θ x}.Finite := by
  have : {x | IsV v e θ x} = {Sum.inl v, Sum.inr (Sum.inl e), Sum.inr (Sum.inr θ)} := by
    ext x; simp [IsV]
  rw [this]; exact Set.toFinite _

/-- all vertices on flags with a given face -/
lemma Cell.star_fin (H : Cell V E F h) {θ : Q2 → M} (hθ : θ ∈ F) :
    {x | ∃ v e, Flag E F h v e θ ∧ IsV v e θ x}.Finite := by
  have h1 : (⋃ e ∈ {e ∈ E | e ⊆ θ '' sphere 0 1}, ({x | IsV (h e 0) e θ x} ∪ {x | IsV (h e 1) e θ x})).Finite :=
    (H.Fe θ hθ).biUnion fun e _ => (isV_fin _ _ _).union (isV_fin _ _ _)
  refine h1.subset ?_
  rintro x ⟨v, e, ⟨he, -, heθ, hv⟩, hx⟩
  refine mem_iUnion₂.2 ⟨e, ⟨he, heθ⟩, ?_⟩
  rcases hv with rfl | rfl
  · exact Or.inl hx
  · exact Or.inr hx

lemma Cell.costar_fin (H : Cell V E F h) {x : M ⊕ Set M ⊕ (Q2 → M)} (hx : x ∈ Vx E F h) :
    {y | ∃ v e θ, Flag E F h v e θ ∧ IsV v e θ x ∧ IsV v e θ y}.Finite := by
  obtain ⟨v0, e0, θ0, hf0, hx0⟩ := hx
  -- a point lying in every face of a flag containing `x`
  obtain ⟨p, hp⟩ : ∃ p : M, ∀ v e θ, Flag E F h v e θ → IsV v e θ x → p ∈ θ '' closedBall 0 1 := by
    rcases hx0 with rfl | rfl | rfl
    · refine ⟨v0, ?_⟩
      rintro v e θ ⟨he, hθ, heθ, hv⟩ (h1 | h1 | h1)
      · rw [Sum.inl_injective h1]
        refine image_mono sphere_subset_closedBall ?_
        rcases hv with rfl | rfl
        · exact H.edge_bd he hθ heθ (by simp)
        · exact H.edge_bd he hθ heθ (by simp)
      · cases h1
      · cases h1
    · refine ⟨h e0 (1/2), ?_⟩
      rintro v e θ ⟨he, hθ, heθ, hv⟩ (h1 | h1 | h1)
      · cases h1
      · have := Sum.inl_injective (Sum.inr_injective h1)
        subst this
        exact image_mono sphere_subset_closedBall (H.edge_bd he hθ heθ (by constructor <;> norm_num))
      · cases h1
    · refine ⟨θ0 0, ?_⟩
      rintro v e θ ⟨he, hθ, heθ, hv⟩ (h1 | h1 | h1)
      · cases h1
      · cases h1
      · have := Sum.inr_injective (Sum.inr_injective h1)
        subst this
        exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨U, hU, hfin⟩ := H.lf p
  refine (hfin.biUnion (t := fun θ => {y | ∃ v e, Flag E F h v e θ ∧ IsV v e θ y}) fun θ hθ => H.star_fin hθ.1).subset ?_
  rintro y ⟨v, e, θ, hf, h1, h2⟩
  exact mem_iUnion₂.2 ⟨θ, ⟨hf.2.1, p, hp v e θ hf h1, mem_of_mem_nhds hU⟩, v, e, hf, h2⟩

/-- the abstract complex of flags -/
def Cell.cx (H : Cell V E F h) : AbstractComplex (Vx E F h) where
  simplices := {s | s.Nonempty ∧ ∃ v e θ, Flag E F h v e θ ∧ ∀ x ∈ s, IsV v e θ x.1}
  nonempty := fun s hs => hs.1
  face_closed := by
    rintro s t ⟨-, v, e, θ, hf, hs⟩ ht hts
    exact ⟨ht, v, e, θ, hf, fun x hx => hs x (hts hx)⟩
  locallyFinite := by
    intro u
    have h1 : {y : Vx E F h | ∃ v e θ, Flag E F h v e θ ∧ IsV v e θ u.1 ∧ IsV v e θ y.1}.Finite :=
      (H.costar_fin u.2).preimage (f := Subtype.val) Subtype.val_injective.injOn
    refine (h1.toFinset.powerset.finite_toSet).subset ?_
    rintro s ⟨⟨-, v, e, θ, hf, hs⟩, hu⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro y hy
    rw [h1.mem_toFinset]
    exact ⟨v, e, θ, hf, hs u hu, hs y hy⟩

lemma Cell.cx_dim (H : Cell V E F h) : H.cx.dimLe 2 := by
  classical
  rintro s ⟨-, v, e, θ, hf, hs⟩
  have : s.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ {Sum.inl v, Sum.inr (Sum.inl e), Sum.inr (Sum.inr θ)} := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
    have := hs u hu
    simpa [IsV] using this
  have h2 := Finset.card_le_card this
  rw [Finset.card_map] at h2
  exact h2.trans Finset.card_le_three

lemma Cell.cx_count [SecondCountableTopology M] (H : Cell V E F h) : Countable (Vx E F h) := by
  have hF : F.Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun θ : Q2 → M => θ '' ball 0 1) ?_ ?_ ?_
    · intro θ hθ θ' hθ' hne
      exact (H.dis θ hθ θ' hθ' hne).mono_right (image_mono ball_subset_closedBall)
    · exact fun θ hθ => (H.face θ hθ).op
    · exact fun θ hθ => ⟨θ 0, 0, mem_ball_self one_pos, rfl⟩
  have h1 : (⋃ θ ∈ F, {x | ∃ v e, Flag E F h v e θ ∧ IsV v e θ x}).Countable :=
    hF.biUnion fun θ hθ => (H.star_fin hθ).countable
  refine (h1.mono ?_).to_subtype
  rintro x ⟨v, e, θ, hf, hx⟩
  exact mem_iUnion₂.2 ⟨θ, hf.2.1, v, e, hf, hx⟩

theorem Cell.realize [SecondCountableTopology M] (H : Cell V E F h) :
    ∃ K : EuclideanComplex 5, Nonempty (K.polyhedron ≃ₜ M) := by
  classical
  have := H.cx_count
  obtain ⟨K, ι₀, hι, hK1, hK2⟩ := abstractComplex_realization 2 H.cx H.cx_dim
  change EuclideanComplex 5 at K
  change Vx E F h → EuclideanSpace ℝ (Fin 5) at ι₀
  let i : (M ⊕ Set M ⊕ (Q2 → M)) → EuclideanSpace ℝ (Fin 5) := fun x => if hx : x ∈ Vx E F h then ι₀ ⟨x, hx⟩ else 0
  have hi : ∀ u : Vx E F h, i u.1 = ι₀ u := fun u => by simp only [i, dif_pos u.2]
  have hi' : (fun u : Vx E F h => i u.1) = ι₀ := funext hi
  have hinj : Function.Injective fun u : Vx E F h => i u.1 := by rw [hi']; exact hι
  -- the full flag simplex
  have hflag : ∀ v e θ, Flag E F h v e θ → ∃ s : Finset (Vx E F h), (∀ x, x ∈ s ↔ IsV v e θ x.1) ∧
      ∃ σ ∈ K.simplices, σ.vertices = s.image fun u => i u.1 := by
    intro v e θ hf
    have h1 : {u : Vx E F h | IsV v e θ u.1}.Finite := (isV_fin v e θ).preimage Subtype.val_injective.injOn
    refine ⟨h1.toFinset, fun x => by rw [h1.mem_toFinset]; rfl, ?_⟩
    have h2 : h1.toFinset ∈ H.cx.simplices := by
      refine ⟨⟨⟨Sum.inl v, v, e, θ, hf, Or.inl rfl⟩, h1.mem_toFinset.2 (Or.inl rfl)⟩, v, e, θ, hf, fun x hx => h1.mem_toFinset.1 hx⟩
    obtain ⟨σ, h3, h4⟩ := hK2 _ h2
    refine ⟨σ, h3, ?_⟩
    rw [h4]
    ext y; simp [hi]
  let Ψ : M → EuclideanSpace ℝ (Fin 5) := fun p => Lc i (W2 V E F h p)
  -- data attached to a point of a face
  have hrep : ∀ θ ∈ F, ∀ p ∈ θ '' closedBall 0 1, ∃ s : Finset (Vx E F h), ∃ σ ∈ K.simplices,
      σ.vertices = (s.image fun u => i u.1) ∧ (∃ u ∈ s, u.1 = Sum.inr (Sum.inr θ)) ∧
      (∀ x, W2 V E F h p x ≠ 0 → ∃ u ∈ s, u.1 = x) ∧ (∀ x, 0 ≤ W2 V E F h p x) ∧
      Lc (fun _ => (1:ℝ)) (W2 V E F h p) = 1 := by
    intro θ hθ p hp
    obtain ⟨v, e, hf, a, b, c, ha, hb, hc, hs, hW⟩ := H.rep hθ hp
    obtain ⟨s, hs1, σ, hσ, hσs⟩ := hflag v e θ hf
    refine ⟨s, σ, hσ, hσs, ⟨⟨_, v, e, θ, hf, Or.inr (Or.inr rfl)⟩, (hs1 _).2 (Or.inr (Or.inr rfl)), rfl⟩, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : IsV v e θ x := by
        by_contra hh
        simp only [IsV, not_or] at hh
        rw [hW] at hx
        simp [Ne.symm hh.1, Ne.symm hh.2.1, Ne.symm hh.2.2] at hx
      exact ⟨⟨x, v, e, θ, hf, hx'⟩, (hs1 _).2 hx', rfl⟩
    · intro x
      rw [hW]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> positivity
    · rw [hW]; simp [hs]
  have hΨi : Function.Injective Ψ := by
    intro p p' hpp
    obtain ⟨θ, hθ, hp⟩ := H.cov p
    obtain ⟨θ', hθ', hp'⟩ := H.cov p'
    obtain ⟨s, σ, a1, a2, -, a3, a4, a5⟩ := hrep θ hθ p hp
    obtain ⟨s', σ', b1, b2, -, b3, b4, b5⟩ := hrep θ' hθ' p' hp'
    exact H.W2_inj (real_inj K i hinj a1 b1 a2 b2 _ _ a3 b3 a4 b4 a5 b5 hpp)
  have hmem : ∀ θ ∈ F, ∀ p ∈ θ '' closedBall 0 1, ∃ σ ∈ K.simplices, i (Sum.inr (Sum.inr θ)) ∈ σ.vertices ∧ Ψ p ∈ σ.carrier := by
    intro θ hθ p hp
    obtain ⟨s, σ, a1, a2, ⟨u, hu, hu'⟩, a3, a4, a5⟩ := hrep θ hθ p hp
    refine ⟨σ, a1, ?_, mem_car i (fun u hu => ?_) _ a3 a4 a5⟩
    · rw [a2, ← hu']; exact Finset.mem_image_of_mem _ hu
    · rw [a2]; exact Finset.mem_image_of_mem _ hu
  have hrange : range Ψ = K.polyhedron := by
    ext q; constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨θ, hθ, hp⟩ := H.cov p
      obtain ⟨σ, h1, -, h2⟩ := hmem θ hθ p hp
      exact mem_iUnion₂.2 ⟨σ, h1, h2⟩
    · intro hq
      obtain ⟨σ, hσ, hq⟩ := mem_iUnion₂.1 hq
      rw [hK1] at hσ
      obtain ⟨s, ⟨-, v, e, θ, hf, hs⟩, hσs⟩ := hσ
      have h1 : q ∈ convexHull ℝ {i (Sum.inl v), i (Sum.inr (Sum.inl e)), i (Sum.inr (Sum.inr θ))} := by
        refine convexHull_mono ?_ hq
        intro y hy
        rw [Finset.mem_coe, hσs, Finset.mem_image] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        rw [← hi u]
        rcases hs u hu with h2 | h2 | h2 <;> rw [h2] <;> simp
      obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := three_hull _ _ _ h1
      obtain ⟨p, hp⟩ := H.surj hf ha hb hc hs
      refine ⟨p, ?_⟩
      simp only [Ψ]
      rw [hp, map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single]
  have hlfM : LocallyFinite fun θ : F => θ.1 '' closedBall 0 1 := by
    intro x
    obtain ⟨U, hU, hf⟩ := H.lf x
    refine ⟨U, hU, ?_⟩
    refine (hf.preimage (f := ((↑) : F → Q2 → M)) Subtype.val_injective.injOn).subset ?_
    intro θ hθ
    exact ⟨θ.2, hθ⟩
  have hcovM : (⋃ θ : F, θ.1 '' closedBall 0 1) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨θ, hθ, hx⟩ := H.cov x
    exact mem_iUnion.2 ⟨⟨θ, hθ⟩, hx⟩
  have hcont : ∀ θ : F, ContinuousOn Ψ (θ.1 '' closedBall 0 1) := fun θ => H.cont i θ.1 θ.2
  have hΨc : Continuous Ψ :=
    hlfM.continuous hcovM (fun θ => (H.face θ.1 θ.2).compact.isClosed) hcont
  have hlfK : LocallyFinite fun θ : F => Ψ '' (θ.1 '' closedBall 0 1) := by
    intro q
    obtain ⟨O, hO, hf⟩ := K.locallyFinite q
    refine ⟨O, hO, ?_⟩
    have h1 : (⋃ σ ∈ {σ : K.simplices | (σ.1.carrier ∩ O).Nonempty}, (σ.1.vertices : Set (EuclideanSpace ℝ (Fin 5)))).Finite :=
      hf.biUnion fun σ _ => σ.1.vertices.finite_toSet
    have hFV : ∀ θ : F, ∃ v e, Flag E F h v e θ.1 := by
      intro θ
      obtain ⟨v, e, hf, -⟩ := H.rep θ.2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      exact ⟨v, e, hf⟩
    have hj : Function.Injective fun θ : F => i (Sum.inr (Sum.inr θ.1)) := by
      intro θ θ' hh
      obtain ⟨v, e, hf⟩ := hFV θ
      obtain ⟨v', e', hf'⟩ := hFV θ'
      have := @hinj ⟨Sum.inr (Sum.inr θ.1), v, e, θ.1, hf, Or.inr (Or.inr rfl)⟩
        ⟨Sum.inr (Sum.inr θ'.1), v', e', θ'.1, hf', Or.inr (Or.inr rfl)⟩ hh
      exact Subtype.ext (Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val this)))
    refine (h1.preimage hj.injOn).subset ?_
    rintro θ ⟨_, ⟨p, hp, rfl⟩, hpO⟩
    obtain ⟨σ, a1, a2, a3⟩ := hmem θ.1 θ.2 p hp
    exact mem_iUnion₂.2 ⟨⟨σ, a1⟩, ⟨_, a3, hpO⟩, a2⟩
  have hclosed : IsClosedMap Ψ := by
    intro A hA
    have h1 : Ψ '' A = ⋃ θ : F, Ψ '' (A ∩ θ.1 '' closedBall 0 1) := by
      rw [← image_iUnion, ← inter_iUnion, hcovM, inter_univ]
    rw [h1]
    refine LocallyFinite.isClosed_iUnion (hlfK.subset fun θ => image_mono inter_subset_right) fun θ => ?_
    exact (((H.face θ.1 θ.2).compact.inter_left hA).image hΨc).isClosed
  have hemb : IsClosedEmbedding Ψ := .of_continuous_injective_isClosedMap hΨc hΨi hclosed
  exact ⟨K, ⟨(hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm⟩⟩

end Rado

end RadoPart14

section RadoPart15
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado
open Moise

/-- coordinates -/
noncomputable def coo (y0 y1 ε : ℝ) (hε : 0 < ε) : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![y0 + ε * z.im, y1 + ε * z.re]
  invFun p := ⟨(p 1 - y1) / ε, (p 0 - y0) / ε⟩
  left_inv z := by
    apply Complex.ext
    · simp [hε.ne']
    · simp [hε.ne']
  right_inv p := by
    ext j; fin_cases j
    · simp [mul_div_cancel₀ _ hε.ne']
    · simp [mul_div_cancel₀ _ hε.ne']
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    · simp; fun_prop
    · simp; fun_prop
  continuous_invFun := by
    have : (fun p : EuclideanSpace ℝ (Fin 2) => (⟨(p 1 - y1) / ε, (p 0 - y0) / ε⟩ : ℂ)) =
      fun p => (((p 1 - y1) / ε : ℝ) : ℂ) + (((p 0 - y0) / ε : ℝ) : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp
    rw [this]; fun_prop

lemma coo0 {y0 y1 ε : ℝ} {hε : 0 < ε} (z : ℂ) : coo y0 y1 ε hε z 0 = y0 + ε * z.im := rfl
lemma coo1 {y0 y1 ε : ℝ} {hε : 0 < ε} (z : ℂ) : coo y0 y1 ε hε z 1 = y1 + ε * z.re := rfl

variable {M : Type*} [TopologicalSpace M]

lemma mk_chart (hM : IsTopologicalManifoldWithBoundary 2 M) {U : Set M} {V : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hV : IsOpen V) {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : T = {y ∈ V | (0 : ℝ) ≤ y 0}) (φ : U ≃ₜ T) {x : M} (hx : x ∈ U) :
    ∃ S κ, Chart (manifoldBoundary 2 M) S κ ∧ κ '' (S ∩ ball 0 3) ⊆ U ∧ x ∈ κ '' (S ∩ ball 0 1) := by
  classical
  set y := (φ ⟨x, hx⟩).1 with hy
  have hTm : ∀ p, p ∈ T ↔ p ∈ V ∧ (0:ℝ) ≤ p 0 := fun p => by rw [hT]; exact Iff.rfl
  have hyT : y ∈ V ∧ (0:ℝ) ≤ y 0 := (hTm y).1 (φ ⟨x, hx⟩).2
  -- invariance of the boundary
  have hset : T = {y ∈ V | ∀ h : 0 < 2, (0:ℝ) ≤ y ⟨0, h⟩} := by
    ext p; rw [hTm]; exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 (by norm_num)⟩⟩
  have hinv : ∀ (p : M) (hp : p ∈ U), p ∈ manifoldBoundary 2 M ↔ (φ ⟨p, hp⟩).1 0 = 0 := by
    intro p hp
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := manifoldBoundary_chart_invariant 2 M hM h U V hU hp hV (φ.trans (Homeomorph.setCongr hset))
      exact h2
    · intro h
      exact ⟨U, V, hU, hp, hV, φ.trans (Homeomorph.setCongr hset), by norm_num, h⟩
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > 0, ∀ p : EuclideanSpace ℝ (Fin 2), |p 0 - y 0| < δ → |p 1 - y 1| < δ → p ∈ V := by
    have h1 : IsOpen ((WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' V) := hV.preimage (PiLp.continuous_toLp 2 _)
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 h1 (WithLp.ofLp y) hyT.1
    refine ⟨δ, hδ, fun p h0 h1 => ?_⟩
    have : WithLp.ofLp p ∈ ball (WithLp.ofLp y) δ := by
      rw [mem_ball, dist_pi_lt_iff hδ]
      intro j; fin_cases j
      · exact h0
      · exact h1
    exact h2 this
  -- general construction
  have key : ∀ (S : Set ℂ) (ε : ℝ) (hε : 0 < ε), (∀ z ∈ ball (0:ℂ) 3, (coo (y 0) (y 1) ε hε z ∈ T ↔ z ∈ S)) →
      ((S = univ ∧ ∀ z ∈ S ∩ ball 0 3, y 0 + ε * z.im ≠ 0) ∨
        (S = {z | 0 ≤ z.im} ∧ ∀ z ∈ S ∩ ball 0 3, y 0 + ε * z.im = 0 ↔ z.im = 0)) → (0:ℂ) ∈ S →
      ∃ S κ, Chart (manifoldBoundary 2 M) S κ ∧ κ '' (S ∩ ball 0 3) ⊆ U ∧ x ∈ κ '' (S ∩ ball 0 1) := by
    intro S ε hε hS hSB h0S
    set c := coo (y 0) (y 1) ε hε with hc
    let κ : ℂ → M := fun z => if h : c z ∈ T then (φ.symm ⟨c z, h⟩).1 else x
    have hκ : ∀ z (hz : c z ∈ T), κ z = (φ.symm ⟨c z, hz⟩).1 := fun z hz => by simp only [κ, dif_pos hz]
    have hdom : ∀ z ∈ S ∩ ball 0 3, c z ∈ T := fun z hz => (hS z hz.2).2 hz.1
    have hφκ : ∀ z ∈ S ∩ ball 0 3, ∃ hp : κ z ∈ U, (φ ⟨κ z, hp⟩).1 = c z := by
      intro z hz
      have h1 := hκ z (hdom z hz)
      refine ⟨h1 ▸ (φ.symm _).2, ?_⟩
      have h2 : (⟨κ z, h1 ▸ (φ.symm ⟨c z, hdom z hz⟩).2⟩ : U) = φ.symm ⟨c z, hdom z hz⟩ := Subtype.ext h1
      rw [h2, φ.apply_symm_apply]
    have hB : ∀ z ∈ S ∩ ball 0 3, κ z ∈ manifoldBoundary 2 M ↔ y 0 + ε * z.im = 0 := by
      intro z hz
      obtain ⟨hp, h1⟩ := hφκ z hz
      rw [hinv _ hp, h1]; exact Iff.rfl
    refine ⟨S, κ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun z : (S ∩ ball 0 3 : Set ℂ) => (φ.symm ⟨c z.1, hdom z.1 z.2⟩).1 :=
        continuous_subtype_val.comp (φ.symm.continuous.comp
          ((c.continuous.comp continuous_subtype_val).subtype_mk _))
      convert h1 using 1
      ext1 z
      exact hκ z.1 (hdom z.1 z.2)
    · intro z hz z' hz' hzz
      obtain ⟨hp, h1⟩ := hφκ z hz
      obtain ⟨hp', h1'⟩ := hφκ z' hz'
      apply c.injective
      rw [← h1, ← h1']
      congr 2; exact Subtype.ext hzz
    · intro O hO
      have h1 : IsOpen (φ.symm '' (Subtype.val ⁻¹' (c '' (ball 0 3 ∩ O)))) :=
        φ.symm.isOpenMap _ ((c.isOpenMap _ (isOpen_ball.inter hO)).preimage continuous_subtype_val)
      convert hU.isOpenMap_subtype_val _ h1 using 1
      ext p; constructor
      · rintro ⟨z, ⟨hz, hzO⟩, rfl⟩
        exact ⟨_, ⟨⟨c z, hdom z hz⟩, ⟨z, ⟨hz.2, hzO⟩, rfl⟩, rfl⟩, (hκ z (hdom z hz)).symm⟩
      · rintro ⟨_, ⟨⟨q, hq⟩, ⟨z, ⟨hz, hzO⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨z, ⟨⟨(hS z hz).1 hq, hz⟩, hzO⟩, hκ z hq⟩
    · refine hSB.imp (fun h => ⟨h.1, fun z hz => ?_⟩) (fun h => ⟨h.1, fun z hz => ?_⟩)
      · rw [hB z hz]; exact h.2 z hz
      · rw [hB z hz]; exact h.2 z hz
    · rintro _ ⟨z, hz, rfl⟩; exact (hφκ z hz).1
    · have h0 : (0:ℂ) ∈ S ∩ ball 0 3 := ⟨h0S, mem_ball_self (by norm_num)⟩
      refine ⟨0, ⟨h0S, mem_ball_self one_pos⟩, ?_⟩
      have h1 : c 0 = y := by
        ext j; fin_cases j
        · show y 0 + ε * (0:ℂ).im = y 0; simp
        · show y 1 + ε * (0:ℂ).re = y 1; simp
      rw [hκ 0 (hdom 0 h0)]
      have h2 : (⟨c 0, hdom 0 h0⟩ : T) = φ ⟨x, hx⟩ := Subtype.ext h1
      rw [h2, φ.symm_apply_apply]
  have hVin : ∀ ε (hε : 0 < ε), 3 * ε ≤ δ → ∀ z ∈ ball (0:ℂ) 3, coo (y 0) (y 1) ε hε z ∈ V := by
    intro ε hε h3 z hz
    rw [mem_ball_zero_iff] at hz
    have hb : ∀ t : ℝ, |t| ≤ ‖z‖ → |ε * t| < δ := by
      intro t ht
      rw [abs_mul, abs_of_pos hε]
      have : ε * |t| ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_left ht hε.le
      nlinarith
    refine hδV _ ?_ ?_
    · rw [coo0, add_sub_cancel_left]; exact hb _ (Complex.abs_im_le_norm z)
    · rw [coo1, add_sub_cancel_left]; exact hb _ (Complex.abs_re_le_norm z)
  rcases hyT.2.eq_or_lt with h0 | h0
  · -- boundary point
    have hε : 0 < δ / 3 := by positivity
    refine key {z | 0 ≤ z.im} (δ/3) hε ?_ (Or.inr ⟨rfl, ?_⟩) (by simp)
    · intro z hz
      have h1 := hVin (δ/3) hε (by linarith) z hz
      have h5 : y 0 + δ / 3 * z.im = δ / 3 * z.im := by rw [← h0, zero_add]
      rw [hTm, coo0, h5]
      show _ ↔ 0 ≤ z.im
      exact ⟨fun h => nonneg_of_mul_nonneg_right h.2 hε, fun h => ⟨h1, by positivity⟩⟩
    · intro z hz
      rw [← h0, zero_add]
      exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hε.ne', fun h => by rw [h, mul_zero]⟩
  · -- interior point
    have hε : 0 < min (δ / 3) (y 0 / 3) := by positivity
    set ε := min (δ / 3) (y 0 / 3)
    have h1 : ε ≤ δ / 3 := min_le_left _ _
    have h2 : ε ≤ y 0 / 3 := min_le_right _ _
    have h3 : ∀ z ∈ ball (0:ℂ) 3, 0 < y 0 + ε * z.im := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      have h4 := (abs_le.1 (Complex.abs_im_le_norm z)).1
      nlinarith
    refine key univ ε hε ?_ (Or.inl ⟨rfl, ?_⟩) (mem_univ _)
    · intro z hz
      rw [hTm, coo0]
      exact ⟨fun _ => mem_univ _, fun _ => ⟨hVin ε hε (by linarith) z hz, (h3 z hz).le⟩⟩
    · intro z hz; exact (h3 z hz.2).ne'

theorem main (hM : IsTopologicalManifoldWithBoundary 2 M) : ∃ K : EuclideanComplex 5, Nonempty (K.polyhedron ≃ₜ M) := by
  classical
  have h2 : T2Space M := hM.1
  have hsc : SecondCountableTopology M := hM.2.1
  rcases isEmpty_or_nonempty M with hE | hE
  · let K : EuclideanComplex 5 := ⟨∅, fun x => ⟨univ, univ_mem, Set.toFinite _⟩, by simp, by simp⟩
    have hK : IsEmpty K.polyhedron := by
      constructor
      rintro ⟨x, hx⟩
      obtain ⟨σ, hσ, -⟩ := mem_iUnion₂.1 hx
      exact hσ
    exact ⟨K, ⟨⟨Equiv.equivOfIsEmpty _ _, continuous_of_const fun x => (hK.false x).elim,
      continuous_of_const fun x => (hE.false x).elim⟩⟩⟩
  obtain ⟨U, C, V, hU, hC, hCU, hlf, hcov, hV, hφ⟩ := manifold2_locally_finite_chart_cover M hM
  set B := manifoldBoundary 2 M
  -- finitely many model charts over each `C i`
  have hfin : ∀ i, ∃ 𝒞 : Finset (Set ℂ × (ℂ → M)), (∀ p ∈ 𝒞, Chart B p.1 p.2 ∧ p.2 '' (p.1 ∩ ball 0 3) ⊆ U i) ∧
      ∀ x ∈ C i, ∃ p ∈ 𝒞, x ∈ p.2 '' (p.1 ∩ ball 0 1) := by
    intro i
    obtain ⟨φ⟩ := hφ i
    have h1 : ∀ x ∈ C i, ∃ p : Set ℂ × (ℂ → M), Chart B p.1 p.2 ∧ p.2 '' (p.1 ∩ ball 0 3) ⊆ U i ∧
        x ∈ p.2 '' (p.1 ∩ ball 0 1) := by
      intro x hx
      obtain ⟨S, κ, h⟩ := mk_chart hM (hU i) (hV i) rfl φ (hCU i hx)
      exact ⟨(S, κ), h⟩
    choose! p hp1 hp2 hp3 using h1
    have hop : ∀ x ∈ C i, (p x).2 '' ((p x).1 ∩ ball 0 1) ∈ 𝓝 x := by
      intro x hx
      have := (hp1 x hx).op (ball 0 1) isOpen_ball
      rw [inter_assoc, inter_eq_self_of_subset_right (ball_subset_ball (by norm_num) : ball (0:ℂ) 1 ⊆ ball 0 3)] at this
      exact this.mem_nhds (hp3 x hx)
    obtain ⟨t, ht, ht2⟩ := (hC i).elim_nhds_subcover _ hop
    refine ⟨t.image p, ?_, ?_⟩
    · intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨hp1 x (ht x hx), hp2 x (ht x hx)⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht2 hx)
      exact ⟨p y, Finset.mem_image_of_mem _ hy, hxy⟩
  choose 𝒞 h𝒞1 h𝒞2 using hfin
  let ι := Σ i : ℕ, {p // p ∈ 𝒞 i}
  let _ : Encodable ι := Encodable.ofCountable ι
  let RR : ι → Set M := fun j => j.2.1.2 '' (j.2.1.1 ∩ closedBall 0 (14/5))
  let DD : ι → Set M := fun j => j.2.1.2 '' (j.2.1.1 ∩ closedBall 0 1)
  let R : ℕ → Set M := fun n => match (Encodable.decode₂ ι n) with
    | some j => RR j
    | none => ∅
  let D : ℕ → Set M := fun n => match (Encodable.decode₂ ι n) with
    | some j => DD j
    | none => ∅
  have hch : ∀ j : ι, Chart B j.2.1.1 j.2.1.2 := fun j => (h𝒞1 j.1 j.2.1 j.2.2).1
  have hRU : ∀ j : ι, RR j ⊆ U j.1 := fun j =>
    (image_mono ((hch j).sub (by norm_num))).trans (h𝒞1 j.1 j.2.1 j.2.2).2
  have hlfR : LocallyFinite RR := by
    intro x
    obtain ⟨W, hW, hWf⟩ := hlf x
    refine ⟨W, hW, (hWf.biUnion fun i _ => Set.finite_range (fun p : {p // p ∈ 𝒞 i} => (⟨i, p⟩ : ι))).subset ?_⟩
    rintro ⟨i, p⟩ ⟨y, hy, hyW⟩
    exact mem_iUnion₂.2 ⟨i, ⟨y, hRU ⟨i, p⟩ hy, hyW⟩, p, rfl⟩
  suffices hL : ∃ (V : Set M) (F : Set (Q2 → M)), Fam B V F ∧ (∀ x, ∃ θ ∈ F, x ∈ θ '' closedBall 0 1) ∧
      ∀ x, ∃ U ∈ 𝓝 x, {θ ∈ F | (θ '' closedBall 0 1 ∩ U).Nonempty}.Finite ∧ (V ∩ U).Finite by
    obtain ⟨V0, F, hF, hFc, hFl⟩ := hL
    obtain ⟨V', E, h, H⟩ := cells hF hFc hFl
    exact H.realize
  refine limit (B := B) R D ?_ ?_ ?_ ?_ ?_
  · intro n
    show IsCompact (match (Encodable.decode₂ ι n) with | some j => RR j | none => ∅)
    cases (Encodable.decode₂ ι n) with
    | none => exact isCompact_empty
    | some j => exact (hch j).cpt (by norm_num)
  · intro n
    show IsCompact (match (Encodable.decode₂ ι n) with | some j => DD j | none => ∅)
    cases (Encodable.decode₂ ι n) with
    | none => exact isCompact_empty
    | some j => exact (hch j).cpt (by norm_num)
  · intro x
    obtain ⟨W, hW, hWf⟩ := hlfR x
    refine ⟨W, hW, (hWf.image Encodable.encode).subset ?_⟩
    intro n hn
    have hn' : ((match (Encodable.decode₂ ι n) with | some j => RR j | none => ∅) ∩ W).Nonempty := hn
    cases hd : (Encodable.decode₂ ι n) with
    | none => rw [hd] at hn'; simp at hn'
    | some j =>
      rw [hd] at hn'
      refine ⟨j, hn', ?_⟩
      exact Encodable.mem_decode₂.1 hd
  · intro x
    have hx : x ∈ ⋃ i, interior (C i) := hcov ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, hxp⟩ := h𝒞2 i x (interior_subset hi)
    refine ⟨Encodable.encode (⟨i, p, hp⟩ : ι), ?_⟩
    show x ∈ (match (Encodable.decode₂ ι (Encodable.encode (⟨i, p, hp⟩ : ι))) with | some j => DD j | none => ∅)
    rw [Encodable.encodek₂]
    exact image_mono (inter_subset_inter_right _ ball_subset_closedBall) hxp
  · intro n
    show StepP B (match (Encodable.decode₂ ι n) with | some j => RR j | none => ∅)
      (match (Encodable.decode₂ ι n) with | some j => DD j | none => ∅)
    cases (Encodable.decode₂ ι n) with
    | none =>
      intro F V X h1 h2 h3 h4 h5
      exact ⟨V, F, h1, h2, h3, subset_rfl, by rwa [union_empty], fun θ hθ _ => hθ, fun θ hθ => Or.inl hθ,
        fun x hx => Or.inl hx⟩
    | some j =>
      intro F V X h1 h2 h3 h4 h5
      exact step (hch j) h1 h2 h3 h4 h5

end Rado

end RadoPart15

open Moise in
theorem solution (M : Type*) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M) :
    ∃ K : EuclideanComplex 5, Nonempty (K.polyhedron ≃ₜ M) :=
  Rado.main hM
