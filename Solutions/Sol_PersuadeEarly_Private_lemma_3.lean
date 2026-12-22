import Mathlib
import Definitions.Def_PersuadeEarly_Private_Valuation
import Definitions.Def_PersuadeEarly_Private_Mechanism
import Definitions.Def_PersuadeEarly_Private_AppendixA

open MeasureTheory Set
namespace PersuadeEarly.Private

section base
variable {M : Model}

lemma mu_eq (M : Model) : M.mu = (volume.restrict (Icc 0 M.b)).withDensity (fun v => ENNReal.ofReal (M.f v)) := rfl

lemma f_nonneg (hM : M.Standing) {v : ℝ} (hv : v ∈ Icc 0 M.b) : 0 ≤ M.f v := by
  have hc : IsClosed {v ∈ Icc 0 M.b | 0 ≤ M.f v} := by
    have := hM.f_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ)))
    exact this
  have h1 : Ico 0 M.b ⊆ {v ∈ Icc 0 M.b | 0 ≤ M.f v} := fun x hx => ⟨⟨hx.1, hx.2.le⟩, (hM.f_pos x hx).le⟩
  have h2 := hc.closure_subset_iff.2 h1
  rw [closure_Ico hM.b_pos.ne] at h2
  exact (h2 hv).2

lemma f_intOn (hM : M.Standing) : IntegrableOn M.f (Icc 0 M.b) := hM.f_cont.integrableOn_Icc

lemma f_aem (hM : M.Standing) : AEMeasurable M.f (volume.restrict (Icc 0 M.b)) :=
  (f_intOn hM).aestronglyMeasurable.aemeasurable

/-- set masses -/
lemma mu_set (hM : M.Standing) {s : Set ℝ} (hs : MeasurableSet s) :
    M.mu s = ENNReal.ofReal (∫ v in Icc 0 M.b ∩ s, M.f v) := by
  rw [mu_eq, withDensity_apply _ hs, Measure.restrict_restrict hs, inter_comm]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (f_intOn hM).mono_set inter_subset_left
  · exact (ae_restrict_iff' (measurableSet_Icc.inter hs)).2 (ae_of_all _ fun v hv => f_nonneg hM hv.1)

lemma intIcc (hM : M.Standing) : ∫ v in Icc 0 M.b, M.f v = 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hM.b_pos.le, hM.f_int]

lemma mu_univ (hM : M.Standing) : M.mu univ = 1 := by
  rw [mu_set hM MeasurableSet.univ, inter_univ, intIcc hM, ENNReal.ofReal_one]

lemma mu_prob (hM : M.Standing) : IsProbabilityMeasure M.mu := ⟨mu_univ hM⟩

lemma mu_ac (M : Model) : M.mu ≪ volume := by
  rw [mu_eq]; exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

lemma mu_ae_ne (M : Model) (c : ℝ) : ∀ᵐ v ∂M.mu, v ≠ c := by
  apply (mu_ac M).ae_le
  exact Measure.ae_ne volume c

lemma mu_ae_Icc (M : Model) : ∀ᵐ v ∂M.mu, v ∈ Icc 0 M.b := by
  rw [mu_eq]; apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Icc

lemma mu_ae_Ioo (M : Model) : ∀ᵐ v ∂M.mu, v ∈ Ioo 0 M.b := by
  filter_upwards [mu_ae_Icc M, mu_ae_ne M 0, mu_ae_ne M M.b] with v h1 h2 h3
  exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h2), lt_of_le_of_ne h1.2 h3⟩

lemma Fbar_nonneg (M : Model) (y : ℝ) : 0 ≤ M.Fbar y := ENNReal.toReal_nonneg

lemma Fbar_le_one (hM : M.Standing) (y : ℝ) : M.Fbar y ≤ 1 := by
  have := mu_prob hM
  exact measureReal_le_one (μ := M.mu) (s := Ioi y)

lemma Fbar_anti (hM : M.Standing) : Antitone M.Fbar := by
  have := mu_prob hM
  intro x y h
  exact measureReal_mono (μ := M.mu) (Ioi_subset_Ioi h)

lemma Fbar_int (hM : M.Standing) {y : ℝ} (hy : y ∈ Icc 0 M.b) : M.Fbar y = ∫ v in y..M.b, M.f v := by
  have : Icc 0 M.b ∩ Ioi y = Ioc y M.b := by
    ext v; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hy.1.trans h.1.le, h.2⟩, h.1⟩⟩
  rw [Model.Fbar, mu_set hM measurableSet_Ioi, this, intervalIntegral.integral_of_le hy.2,
    ENNReal.toReal_ofReal]
  apply setIntegral_nonneg measurableSet_Ioc
  intro v hv; exact f_nonneg hM ⟨hy.1.trans hv.1.le, hv.2⟩

lemma Fbar_zero (hM : M.Standing) : M.Fbar 0 = 1 := by
  rw [Fbar_int hM ⟨le_rfl, hM.b_pos.le⟩, hM.f_int]

lemma Fbar_b (hM : M.Standing) : M.Fbar M.b = 0 := by
  rw [Fbar_int hM ⟨hM.b_pos.le, le_rfl⟩, intervalIntegral.integral_same]

lemma Fbar_of_le (hM : M.Standing) {y : ℝ} (hy : y ≤ 0) : M.Fbar y = 1 :=
  le_antisymm (Fbar_le_one hM y) (Fbar_zero hM ▸ Fbar_anti hM hy)

lemma Fbar_of_ge (hM : M.Standing) {y : ℝ} (hy : M.b ≤ y) : M.Fbar y = 0 :=
  le_antisymm (Fbar_b hM ▸ Fbar_anti hM hy) (Fbar_nonneg M y)

lemma f_ii (hM : M.Standing) {x y : ℝ} (hx : x ∈ Icc 0 M.b) (hy : y ∈ Icc 0 M.b) :
    IntervalIntegrable M.f volume x y := by
  apply ContinuousOn.intervalIntegrable
  exact hM.f_cont.mono (uIcc_subset_Icc hx hy)

lemma Fbar_contOn (hM : M.Standing) : ContinuousOn M.Fbar (Icc 0 M.b) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (f := M.f) (a := M.b)
    (b₁ := 0) (b₂ := M.b) (f_ii hM ⟨le_rfl, hM.b_pos.le⟩ ⟨hM.b_pos.le, le_rfl⟩) right_mem_uIcc
  rw [uIcc_of_le hM.b_pos.le] at h
  apply h.neg.congr
  intro y hy
  rw [Fbar_int hM hy, intervalIntegral.integral_symm]; rfl

lemma Fbar_cont (hM : M.Standing) : Continuous M.Fbar := by
  have h : M.Fbar = fun y => M.Fbar (max 0 (min y M.b)) := by
    funext y
    rcases le_total y 0 with h | h
    · rw [min_eq_left (h.trans hM.b_pos.le), max_eq_left h, Fbar_of_le hM h, Fbar_zero hM]
    · rcases le_total y M.b with h' | h'
      · rw [min_eq_left h', max_eq_right h]
      · rw [min_eq_right h', max_eq_right hM.b_pos.le, Fbar_of_ge hM h', Fbar_b hM]
  rw [h]
  exact (Fbar_contOn hM).comp_continuous (by fun_prop)
    (fun y => ⟨le_max_left _ _, max_le hM.b_pos.le (min_le_right _ _)⟩)

lemma Fbar_deriv (hM : M.Standing) {y : ℝ} (hy : y ∈ Ioo 0 M.b) : HasDerivAt M.Fbar (-M.f y) y := by
  have hy' : y ∈ Icc 0 M.b := ⟨hy.1.le, hy.2.le⟩
  have hn : Icc 0 M.b ∈ nhds y := Icc_mem_nhds hy.1 hy.2
  have h1 := intervalIntegral.integral_hasDerivAt_left (f := M.f) (a := y) (b := M.b)
    (f_ii hM hy' ⟨hM.b_pos.le, le_rfl⟩)
    ((hM.f_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy) (hM.f_cont.continuousAt hn)
  apply h1.congr_of_eventuallyEq
  filter_upwards [hn] with z hz using Fbar_int hM hz

lemma Fbar_strict (hM : M.Standing) : StrictAntiOn M.Fbar (Icc 0 M.b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (Fbar_contOn hM)
  intro x hx
  rw [interior_Icc] at hx
  rw [(Fbar_deriv hM hx).deriv]
  linarith [hM.f_pos x ⟨hx.1.le, hx.2⟩]

lemma Fbar_pos (hM : M.Standing) {y : ℝ} (hy : y < M.b) : 0 < M.Fbar y := by
  rcases le_total y 0 with h | h
  · rw [Fbar_of_le hM h]; exact one_pos
  · rw [← Fbar_b hM]; exact Fbar_strict hM ⟨h, hy.le⟩ ⟨hM.b_pos.le, le_rfl⟩ hy

lemma lt_b_of_Fbar_pos (hM : M.Standing) {y : ℝ} (hy : 0 < M.Fbar y) : y < M.b := by
  by_contra h; rw [Fbar_of_ge hM (not_lt.1 h)] at hy; exact lt_irrefl _ hy

lemma Fbar_lt_one (hM : M.Standing) {y : ℝ} (hy : 0 < y) : M.Fbar y < 1 := by
  rcases lt_or_ge y M.b with h | h
  · rw [← Fbar_zero hM]; exact Fbar_strict hM ⟨le_rfl, hM.b_pos.le⟩ ⟨hy.le, h.le⟩ hy
  · rw [Fbar_of_ge hM h]; exact one_pos

/-- strict decrease -/
lemma Fbar_lt (hM : M.Standing) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hxb : x < M.b) : M.Fbar y < M.Fbar x := by
  rcases lt_or_ge y M.b with h | h
  · exact Fbar_strict hM ⟨hx, hxb.le⟩ ⟨hx.trans hxy.le, h.le⟩ hxy
  · rw [Fbar_of_ge hM h]; exact Fbar_pos hM hxb

/-- masses of upper sets -/
lemma mass_Ici (M : Model) (t : ℝ) : (∫ v, (if t ≤ v then (1:ℝ) else 0) ∂M.mu) = M.Fbar t := by
  have h : (∫ v, (if t ≤ v then (1:ℝ) else 0) ∂M.mu) = ∫ v, (Ioi t).indicator 1 v ∂M.mu := by
    apply integral_congr_ae
    filter_upwards [mu_ae_ne M t] with v hv
    by_cases h : t ≤ v
    · simp [h, lt_of_le_of_ne h (Ne.symm hv)]
    · simp [h, le_of_not_ge h]
  rw [h, integral_indicator_one measurableSet_Ioi]; rfl

lemma FbarInv_spec (hM : M.Standing) {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    M.FbarInv q ∈ Ico 0 M.b ∧ M.Fbar (M.FbarInv q) = q := by
  have : q ∈ M.Fbar '' Icc 0 M.b := by
    apply intermediate_value_Icc' hM.b_pos.le (Fbar_contOn hM)
    rw [Fbar_b hM, Fbar_zero hM]; exact ⟨h0.le, h1⟩
  obtain ⟨v, hv, hvq⟩ := this
  have hl : IsLeast {v ∈ Icc 0 M.b | M.Fbar v ≤ q} v := by
    refine ⟨⟨hv, hvq.le⟩, fun w hw => ?_⟩
    by_contra hc
    have := Fbar_strict hM hw.1 hv (not_le.1 hc)
    linarith [hw.2]
  rw [Model.FbarInv, hl.csInf_eq]
  exact ⟨⟨hv.1, lt_b_of_Fbar_pos hM (by rw [hvq]; exact h0)⟩, hvq⟩

/-- hazard comparison without division -/
lemma hz (hM : M.Standing) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < M.b) :
    M.f u * M.Fbar v ≤ M.f v * M.Fbar u := by
  have := hM.hazard_mono ⟨hu, huv.trans_lt hv⟩ ⟨hu.trans huv, hv⟩ huv
  simp only at this
  rwa [div_le_div_iff₀ (Fbar_pos hM (huv.trans_lt hv)) (Fbar_pos hM hv)] at this

lemma pm_spec (hM : M.Standing) : M.pm ∈ Ioo 0 M.b ∧ M.Fbar M.pm = M.pm * M.f M.pm := by
  set R : ℝ → ℝ := fun p => p * M.Fbar p
  have hRc : ContinuousOn R (Icc 0 M.b) := continuousOn_id.mul (Fbar_contOn hM)
  have hne : (Icc 0 M.b).Nonempty := nonempty_Icc.2 hM.b_pos.le
  set A := {p ∈ Icc 0 M.b | ∀ q ∈ Icc 0 M.b, q * M.Fbar q ≤ p * M.Fbar p}
  have hAne : A.Nonempty := by
    obtain ⟨p, hp, h⟩ := isCompact_Icc.exists_isMaxOn hne hRc
    exact ⟨p, hp, fun q hq => h hq⟩
  have hAc : IsClosed A := by
    obtain ⟨p, hp⟩ := hAne
    have h1 := hRc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := R p))
    convert h1 using 1
    ext x; constructor
    · intro hx; exact ⟨hx.1, hx.2 p hp.1⟩
    · intro hx; exact ⟨hx.1, fun q hq => (hp.2 q hq).trans hx.2⟩
  have hAb : BddAbove A := ⟨M.b, fun p hp => hp.1.2⟩
  have hm : M.pm ∈ A := hAc.csSup_mem hAne hAb
  have hpos : 0 < R M.pm := by
    have h2 : M.b / 2 ∈ Icc 0 M.b := ⟨by linarith [hM.b_pos], by linarith [hM.b_pos]⟩
    refine lt_of_lt_of_le ?_ (hm.2 _ h2)
    exact mul_pos (by linarith [hM.b_pos]) (Fbar_pos hM (by linarith [hM.b_pos]))
  have h0 : M.pm ≠ 0 := by intro h; simp [R, h] at hpos
  have hb : M.pm ≠ M.b := by intro h; simp [R, h, Fbar_b hM] at hpos
  have hI : M.pm ∈ Ioo 0 M.b := ⟨lt_of_le_of_ne hm.1.1 (Ne.symm h0), lt_of_le_of_ne hm.1.2 hb⟩
  refine ⟨hI, ?_⟩
  have hl : IsLocalMax R M.pm := by
    filter_upwards [Icc_mem_nhds hI.1 hI.2] with q hq using hm.2 q hq
  have hd := (hasDerivAt_id M.pm).mul (Fbar_deriv hM hI)
  have := hl.hasDerivAt_eq_zero hd
  simp only [id] at this
  linarith

lemma below_pm (hM : M.Standing) {t : ℝ} (h0 : 0 ≤ t) (ht : t < M.pm) : t * M.f t < M.Fbar t := by
  obtain ⟨hI, he⟩ := pm_spec hM
  have h := hz hM h0 ht.le hI.2
  have hf := hM.f_pos _ ⟨hI.1.le, hI.2⟩
  have hF := Fbar_pos hM (ht.trans hI.2)
  rw [he] at h
  have h3 : M.pm * M.f t ≤ M.Fbar t := by
    by_contra hc; push Not at hc; nlinarith
  have := hM.f_pos t ⟨h0, ht.trans hI.2⟩
  nlinarith

lemma above_pm (hM : M.Standing) {t : ℝ} (ht : M.pm < t) (hb : t < M.b) : M.Fbar t < t * M.f t := by
  obtain ⟨hI, he⟩ := pm_spec hM
  have h := hz hM hI.1.le ht.le hb
  have hf := hM.f_pos _ ⟨hI.1.le, hI.2⟩
  have hft := hM.f_pos t ⟨hI.1.le.trans ht.le, hb⟩
  rw [he] at h
  have h3 : M.Fbar t ≤ M.pm * M.f t := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith

/-- supporting line of the revenue curve -/
lemma support_line (hM : M.Standing) {p : ℝ} (hp : M.pm ≤ p) (hb : p < M.b) :
    ∃ l, 0 ≤ l ∧ l ≤ p ∧ (p = M.pm → l = 0) ∧
      ∀ t, 0 ≤ t → t * M.Fbar t ≤ p * M.Fbar p + l * (M.Fbar t - M.Fbar p) := by
  obtain ⟨hI, he⟩ := pm_spec hM
  have hp0 : 0 < p := hI.1.trans_le hp
  have hfp := hM.f_pos p ⟨hp0.le, hb⟩
  have hFp := Fbar_pos hM hb
  have hpf : M.Fbar p ≤ p * M.f p := by
    rcases hp.eq_or_lt with h | h
    · rw [← h, he]
    · exact (above_pm hM h hb).le
  refine ⟨p - M.Fbar p / M.f p, ?_, ?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hfp]; exact hpf
  · have := div_pos hFp hfp; linarith
  · rintro rfl; rw [he, mul_div_cancel_right₀ _ hfp.ne', sub_self]
  set l := p - M.Fbar p / M.f p with hl
  have hlf : (p - l) * M.f p = M.Fbar p := by rw [hl]; field_simp; ring
  have hcont : ContinuousOn (fun t => (t - l) * M.Fbar t) (Icc 0 M.b) :=
    (continuousOn_id.sub continuousOn_const).mul (Fbar_contOn hM)
  have hd : ∀ t ∈ Ioo 0 M.b, deriv (fun t => (t - l) * M.Fbar t) t = M.Fbar t - (t - l) * M.f t := by
    intro t ht
    have := ((hasDerivAt_id t).sub_const l).mul (Fbar_deriv hM ht)
    have e : deriv (fun t => (t - l) * M.Fbar t) t = 1 * M.Fbar t + (id t - l) * -M.f t := this.deriv
    rw [e]; simp only [id]; ring
  have hup : MonotoneOn (fun t => (t - l) * M.Fbar t) (Icc 0 p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont.mono (Icc_subset_Icc_right hb.le))
    · intro t ht; rw [interior_Icc] at ht
      exact (((hasDerivAt_id t).sub_const l).mul (Fbar_deriv hM ⟨ht.1, ht.2.trans hb⟩)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [hd t ⟨ht.1, ht.2.trans hb⟩]
      have h1 := hz hM ht.1.le ht.2.le hb
      have hft := hM.f_pos t ⟨ht.1.le, ht.2.trans hb⟩
      have h2 : (p - l) * M.f t ≤ M.Fbar t := by
        have : M.f p * ((p - l) * M.f t) ≤ M.f p * M.Fbar t := by
          calc _ = M.f t * M.Fbar p := by rw [← hlf]; ring
            _ ≤ _ := h1
        exact le_of_mul_le_mul_left this hfp
      nlinarith [ht.2]
  have hdn : AntitoneOn (fun t => (t - l) * M.Fbar t) (Icc p M.b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont.mono (Icc_subset_Icc_left hp0.le))
    · intro t ht; rw [interior_Icc] at ht
      exact (((hasDerivAt_id t).sub_const l).mul (Fbar_deriv hM ⟨hp0.trans ht.1, ht.2⟩)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [hd t ⟨hp0.trans ht.1, ht.2⟩]
      have h1 := hz hM hp0.le ht.1.le ht.2
      have hft := hM.f_pos t ⟨(hp0.trans ht.1).le, ht.2⟩
      have h2 : M.Fbar t ≤ (p - l) * M.f t := by
        have : M.f p * M.Fbar t ≤ M.f p * ((p - l) * M.f t) := by
          calc _ ≤ M.f t * M.Fbar p := h1
            _ = _ := by rw [← hlf]; ring
        exact le_of_mul_le_mul_left this hfp
      nlinarith [ht.1]
  have hkey : ∀ t, 0 ≤ t → (t - l) * M.Fbar t ≤ (p - l) * M.Fbar p := by
    intro t ht
    rcases le_total t p with h | h
    · exact hup ⟨ht, h⟩ ⟨hp0.le, le_rfl⟩ h
    · rcases le_total t M.b with h' | h'
      · exact hdn ⟨le_rfl, hb.le⟩ ⟨h, h'⟩ h
      · rw [Fbar_of_ge hM h', mul_zero]
        apply mul_nonneg _ hFp.le
        have := div_pos hFp hfp; rw [hl]; linarith
  intro t ht
  nlinarith [hkey t ht]

end base
end PersuadeEarly.Private
namespace PersuadeEarly.Private

section av
variable {M : Model}

lemma avail_nonneg {s D : ℝ} (_hD : 0 ≤ D) : 0 ≤ avail s D := by
  unfold avail; split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · push Not at h1; positivity

lemma avail_pos {s D : ℝ} (hs : 0 < s) (hD : 0 ≤ D) : 0 < avail s D := by
  unfold avail; split_ifs with h1 h2
  · linarith
  · exact zero_lt_one
  · have : 0 < D := by push Not at h2; linarith
    positivity

lemma avail_le_one {s D : ℝ} : avail s D ≤ 1 := by
  unfold avail; split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · push Not at h1 h2; rw [div_le_one (h1.trans h2)]; exact h2.le

lemma avail_mul {s D : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) : D * avail s D = min D s := by
  unfold avail; split_ifs with h1 h2
  · have : s = 0 := le_antisymm h1 hs
    rw [this, min_eq_right hD, mul_zero]
  · rw [min_eq_left h2, mul_one]
  · push Not at h1 h2; rw [min_eq_right h2.le]; field_simp [(h1.trans h2).ne']

lemma alpha21 {q D1 D2 : ℝ} (hq : 0 < q) (h1 : 0 ≤ D1) (_h2 : 0 ≤ D2) :
    alpha2 q D1 D2 ≤ alpha1 q D1 := by
  unfold alpha1 alpha2
  rcases le_or_gt D1 q with h | h
  · have : avail q D1 = 1 := by unfold avail; rw [if_neg (not_le.2 hq), if_pos h]
    rw [this]; exact avail_le_one
  · rw [max_eq_right (by linarith)]
    have : avail 0 D2 = 0 := by unfold avail; rw [if_pos le_rfl]
    rw [this]; exact avail_nonneg h1

lemma sales_eq {p1 p2 q D1 D2 : ℝ} (hq : 0 < q) (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) :
    sales p1 p2 q D1 D2 = p1 * (D1 * alpha1 q D1) + p2 * (D2 * alpha2 q D1 D2) := by
  unfold sales alpha1 alpha2
  rw [avail_mul hq.le h1, avail_mul (le_max_right _ _) h2]

lemma sold_le {q D1 D2 : ℝ} (hq : 0 < q) (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) :
    D1 * alpha1 q D1 + D2 * alpha2 q D1 D2 ≤ q := by
  unfold alpha1 alpha2
  rw [avail_mul hq.le h1, avail_mul (le_max_right _ _) h2]
  rcases le_total D1 q with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; linarith [min_le_right D2 (q - D1)]
  · rw [min_eq_right h, max_eq_right (by linarith)]; linarith [min_le_right D2 0]

lemma bdd_int (hM : M.Standing) {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1) :
    Integrable g M.mu := by
  have := mu_prob hM
  apply Integrable.of_bound hg.aestronglyMeasurable 1
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]; exact h1 v

lemma ind_int (hM : M.Standing) (t : ℝ) : Integrable (fun v => if t ≤ v then (1:ℝ) else 0) M.mu := by
  apply bdd_int hM
  · exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  · intro v; split_ifs <;> norm_num
  · intro v; split_ifs <;> norm_num

lemma pointwise (p1 p2 B1 B2 C1 C2 : ℝ) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (hB : B2 ≤ B1) (hB0 : 0 ≤ B2)
    (hC : C2 ≤ C1) (hC0 : 0 ≤ C2) :
    ∃ s1 s2 : ℝ, 0 ≤ s1 ∧ 0 ≤ s2 ∧ ∀ v b w : ℝ, v ≠ s1 → v ≠ s2 → 0 ≤ b → 0 ≤ w → b + w ≤ 1 →
      0 ≤ b * ((v - p1) * (C1 + B1) - (v - p2) * (C2 + B2)) → 0 ≤ b * ((v - p1) * (C1 + B1)) →
      0 ≤ w * ((v - p2) * (C2 + B2) - (v - p1) * (C1 + B1)) → 0 ≤ w * ((v - p2) * (C2 + B2)) →
      (1 - b - w) * ((v - p1) * (C1 + B1)) ≤ 0 → (1 - b - w) * ((v - p2) * (C2 + B2)) ≤ 0 →
      p1 * (C1 + B1) * b + p2 * (C2 + B2) * w =
        s1 * (C2 + B2) * (if s1 ≤ v then 1 else 0) + s2 * ((C1 + B1) - (C2 + B2)) * (if s2 ≤ v then 1 else 0) ∧
      B1 * b + B2 * w = B2 * (if s1 ≤ v then 1 else 0) + (B1 - B2) * (if s2 ≤ v then 1 else 0) := by
  -- zero lemma
  have Z : ∀ X Y c : ℝ, 0 ≤ X → 0 ≤ Y → c < 0 → 0 ≤ X * (c * Y) → X * Y = 0 := by
    intro X Y c hX hY hc h
    have := mul_nonneg hX hY
    by_contra hne
    have : 0 < X * Y := lt_of_le_of_ne this (Ne.symm hne)
    nlinarith
  rcases eq_or_lt_of_le (show 0 ≤ C1 + B1 by linarith) with hA0 | hA0
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro v b w _ _ _ _ _ _ _ _ _ _ _
    have e1 : C1 = 0 := by linarith
    have e2 : B1 = 0 := by linarith
    have e3 : C2 = 0 := by linarith
    have e4 : B2 = 0 := by linarith
    subst e1 e2 e3 e4; simp
  rcases le_or_gt p1 p2 with hp | hp
  · refine ⟨p1, p1, h1, h1, ?_⟩
    intro v b w hv _ hb hw hbw c1 c2 c3 c4 c5 c6
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · rw [if_neg (not_le.2 hlt)]
      have z1 := Z b (C1 + B1) (v - p1) hb hA0.le (by linarith) c2
      have z2 := Z w (C2 + B2) (v - p2) hw (by linarith) (by linarith) c4
      have b0 : b = 0 := by rcases mul_eq_zero.1 z1 with h | h; exact h; linarith
      have w0 : B2 * w = 0 := by
        rcases mul_eq_zero.1 z2 with h | h
        · rw [h, mul_zero]
        · rw [show B2 = 0 by linarith, zero_mul]
      subst b0
      constructor
      · linear_combination p2 * z2
      · linear_combination w0
    · rw [if_pos hgt.le]
      have hs : b + w = 1 := by
        have : 0 < (v - p1) * (C1 + B1) := mul_pos (by linarith) hA0
        by_contra hne
        have : 0 < 1 - b - w := by
          rcases lt_or_eq_of_le hbw with h | h
          · linarith
          · exact absurd h hne
        nlinarith
      rcases eq_or_lt_of_le hw with h0 | h0
      · subst h0; have : b = 1 := by linarith
        subst this; constructor <;> ring
      · have k1 : (v - p1) * (C1 + B1) ≤ (v - p2) * (C2 + B2) := by
          by_contra hc; push Not at hc
          nlinarith
        have k2 : (v - p2) * (C2 + B2) ≤ (v - p1) * (C2 + B2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have k3 : C1 + B1 ≤ C2 + B2 := le_of_mul_le_mul_left (k1.trans k2) (by linarith)
        have e1 : B1 = B2 := by linarith
        have e2 : C1 = C2 := by linarith
        subst e1 e2
        have k4 : p2 ≤ p1 := by
          have := le_of_mul_le_mul_right k1 hA0; linarith
        have e3 : p1 = p2 := le_antisymm hp k4
        subst e3
        have : b = 1 - w := by linarith
        subst this
        constructor <;> ring
  · rcases eq_or_lt_of_le (show C2 + B2 ≤ C1 + B1 by linarith) with hAA | hAA
    · have e1 : B1 = B2 := by linarith
      have e2 : C1 = C2 := by linarith
      subst e1 e2
      refine ⟨p2, p2, h2, h2, ?_⟩
      intro v b w hv _ hb hw hbw c1 c2 c3 c4 c5 c6
      have b0 : b = 0 := by
        have := Z b (C1 + B1) (p2 - p1) hb hA0.le (by linarith) (by linarith)
        rcases mul_eq_zero.1 this with h | h; exact h; linarith
      subst b0
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · rw [if_neg (not_le.2 hlt)]
        have := Z w (C1 + B1) (v - p2) hw hA0.le (by linarith) c4
        have w0 : w = 0 := by rcases mul_eq_zero.1 this with h | h; exact h; linarith
        subst w0; constructor <;> ring
      · rw [if_pos hgt.le]
        have : 0 < (v - p2) * (C1 + B1) := mul_pos (by linarith) hA0
        have w1 : w = 1 := by
          by_contra hne
          have : 0 < 1 - 0 - w := by
            rcases lt_or_eq_of_le hbw with h | h
            · linarith
            · exact absurd (by linarith) hne
          nlinarith
        subst w1; constructor <;> ring
    · have hd : 0 < (C1 + B1) - (C2 + B2) := by linarith
      set s2 := (p1 * (C1 + B1) - p2 * (C2 + B2)) / ((C1 + B1) - (C2 + B2)) with hs2
      have hs : s2 * ((C1 + B1) - (C2 + B2)) = p1 * (C1 + B1) - p2 * (C2 + B2) := by
        rw [hs2]; field_simp
      have hsp : p1 ≤ s2 := by
        rw [hs2, le_div_iff₀ hd]; nlinarith
      refine ⟨p2, s2, h2, h1.trans hsp, ?_⟩
      intro v b w hv hv2 hb hw hbw c1 c2 c3 c4 c5 c6
      have key : (v - p1) * (C1 + B1) - (v - p2) * (C2 + B2) = (v - s2) * ((C1 + B1) - (C2 + B2)) := by
        linear_combination hs
      rcases lt_or_gt_of_ne hv2 with hlt | hgt
      · rw [if_neg (not_le.2 hlt)]
        rw [key] at c1
        have z1 := Z b _ (v - s2) hb hd.le (by linarith) c1
        have b0 : b = 0 := by rcases mul_eq_zero.1 z1 with h | h; exact h; linarith
        subst b0
        rcases lt_or_gt_of_ne hv with h | h
        · rw [if_neg (not_le.2 h)]
          have z2 := Z w (C2 + B2) (v - p2) hw (by linarith) (by linarith) c4
          have w0 : B2 * w = 0 := by
            rcases mul_eq_zero.1 z2 with h | h
            · rw [h, mul_zero]
            · rw [show B2 = 0 by linarith, zero_mul]
          constructor
          · linear_combination p2 * z2
          · linear_combination w0
        · rw [if_pos h.le]
          rcases eq_or_lt_of_le (show 0 ≤ C2 + B2 by linarith) with h0 | h0
          · have e3 : C2 = 0 := by linarith
            have e4 : B2 = 0 := by linarith
            subst e3 e4; constructor <;> ring
          · have : 0 < (v - p2) * (C2 + B2) := mul_pos (by linarith) h0
            have w1 : w = 1 := by
              by_contra hne
              have : 0 < 1 - 0 - w := by
                rcases lt_or_eq_of_le hbw with h | h
                · linarith
                · exact absurd (by linarith) hne
              nlinarith
            subst w1; constructor <;> ring
      · rw [if_pos hgt.le, if_pos (by linarith : p2 ≤ v)]
        have g1 : 0 < (v - s2) * ((C1 + B1) - (C2 + B2)) := mul_pos (by linarith) hd
        have g2 : 0 < (v - p1) * (C1 + B1) := mul_pos (by linarith) hA0
        have w0 : w = 0 := by
          by_contra hne
          have : 0 < w := lt_of_le_of_ne hw (Ne.symm hne)
          nlinarith
        subst w0
        have b1 : b = 1 := by
          by_contra hne
          have : 0 < 1 - b - 0 := by
            rcases lt_or_eq_of_le hbw with h | h
            · linarith
            · exact absurd (by linarith) hne
          nlinarith
        subst b1
        constructor
        · linear_combination -hs
        · ring

/-- revenue of the two-step allocation is bounded -/
lemma phat_spec (hM : M.Standing) : ∃ l, 0 ≤ l ∧ l ≤ max (M.FbarInv M.qL) M.pm ∧
    l * M.Fbar (max (M.FbarInv M.qL) M.pm) = l * M.qL ∧
    M.Fbar (max (M.FbarInv M.qL) M.pm) ≤ M.qL ∧
    ∀ t, 0 ≤ t → t * M.Fbar t ≤ max (M.FbarInv M.qL) M.pm * M.Fbar (max (M.FbarInv M.qL) M.pm)
      + l * (M.Fbar t - M.Fbar (max (M.FbarInv M.qL) M.pm)) := by
  obtain ⟨hq, hqe⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  obtain ⟨hI, -⟩ := pm_spec hM
  obtain ⟨l, h0, h1, h2, h3⟩ := support_line hM (le_max_right (M.FbarInv M.qL) M.pm) (max_lt hq.2 hI.2)
  refine ⟨l, h0, h1, ?_, ?_, h3⟩
  · rcases le_total M.pm (M.FbarInv M.qL) with h | h
    · rw [max_eq_left h, hqe]
    · rw [h2 (max_eq_right h)]; simp
  · rw [← hqe]; exact Fbar_anti hM (by rw [hqe]; exact le_max_left _ _)

lemma pm_max (hM : M.Standing) {t : ℝ} (ht : 0 ≤ t) : t * M.Fbar t ≤ M.pm * M.Fbar M.pm := by
  obtain ⟨l, h0, h1, h2, h3⟩ := support_line hM le_rfl (pm_spec hM).1.2
  have := h3 t ht
  rw [h2 rfl] at this; linarith

end av

section pub
variable {M : Model}

set_option maxHeartbeats 2000000 in
lemma public_le (hM : M.Standing) {n : ℕ} (N : Mech M n) (hV : N.Valid) (hP : N.IsPublic) :
    N.revenue ≤ Rphi M := by
  obtain ⟨hb, hw, hO⟩ := hP
  obtain ⟨l, hl0, hl1, hl2, hl3, hl4⟩ := phat_spec hM
  set ph := max (M.FbarInv M.qL) M.pm with hph
  have hpL : 0 < M.pL := by unfold Model.pL; linarith [hM.pH_lt_one]
  have hq := hM.qL_pos
  have key : ∀ k, M.pH * (N.piH k * sales N.p1 N.p2 1 (N.D1H k) (N.D2H k)) +
      M.pL * (N.piL k * sales N.p1 N.p2 M.qL (N.D1L k) (N.D2L k)) ≤
      M.pH * N.piH k * (M.pm * M.Fbar M.pm) + M.pL * N.piL k * (ph * M.Fbar ph) := by
    intro k
    have e1 : N.D1H k = N.D1L k := by unfold Mech.D1H Mech.D1L; rw [hb k]
    have e2 : N.D2H k = N.D2L k := by unfold Mech.D2H Mech.D2L; rw [hw k]
    have b0 := hV.buyL_nonneg k
    have w0 := hV.waitL_nonneg k
    have bw := hV.sumL_le_one k
    have ib : Integrable (N.buyL k) M.mu := bdd_int hM (hV.buyL_meas k) b0 (fun v => by linarith [bw v, w0 v])
    have iw : Integrable (N.waitL k) M.mu := bdd_int hM (hV.waitL_meas k) w0 (fun v => by linarith [bw v, b0 v])
    have d1 : 0 ≤ N.D1L k := integral_nonneg b0
    have d2 : 0 ≤ N.D2L k := integral_nonneg w0
    have hh : 0 ≤ M.pH * N.piH k := mul_nonneg hM.pH_pos.le (hV.piH_nonneg k)
    have hll : 0 ≤ M.pL * N.piL k := mul_nonneg hpL.le (hV.piL_nonneg k)
    have ob := hO k
    unfold Mech.ObedientOn at ob
    simp only [Mech.wsum, Finset.sum_singleton, Mech.a1H, Mech.a2H, Mech.a1L, Mech.a2L, Mech.noH, Mech.noL,
      e1, e2, hb k, hw k] at ob
    rw [e1, e2, sales_eq one_pos d1 d2, sales_eq hq d1 d2]
    have H1 : alpha1 1 (N.D1L k) ≤ 1 := avail_le_one
    have H2 : 0 ≤ alpha2 1 (N.D1L k) (N.D2L k) := avail_nonneg d2
    have H3 := alpha21 one_pos d1 d2
    have L1 : alpha1 M.qL (N.D1L k) ≤ 1 := avail_le_one
    have L2 : 0 ≤ alpha2 M.qL (N.D1L k) (N.D2L k) := avail_nonneg d2
    have L3 := alpha21 hq d1 d2
    have L4 := sold_le hq d1 d2
    set a1 := alpha1 1 (N.D1L k)
    set a2 := alpha2 1 (N.D1L k) (N.D2L k)
    set c1 := alpha1 M.qL (N.D1L k)
    set c2 := alpha2 M.qL (N.D1L k) (N.D2L k)
    set h := M.pH * N.piH k with hhdef
    set g := M.pL * N.piL k with hgdef
    obtain ⟨s1, s2, hs1, hs2, H⟩ := pointwise N.p1 N.p2 (g * c1) (g * c2) (h * a1) (h * a2)
      hV.p1_nonneg hV.p2_nonneg (by gcongr) (by positivity) (by gcongr) (by positivity)
    have ae : ∀ᵐ v ∂M.mu, (N.p1 * (h * a1 + g * c1) * N.buyL k v + N.p2 * (h * a2 + g * c2) * N.waitL k v =
        s1 * (h * a2 + g * c2) * (if s1 ≤ v then 1 else 0) + s2 * ((h * a1 + g * c1) - (h * a2 + g * c2)) * (if s2 ≤ v then 1 else 0) ∧
      g * c1 * N.buyL k v + g * c2 * N.waitL k v = g * c2 * (if s1 ≤ v then 1 else 0) + (g * c1 - g * c2) * (if s2 ≤ v then 1 else 0)) := by
      filter_upwards [ob, mu_ae_ne M s1, mu_ae_ne M s2] with v hv n1 n2
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv
      exact H v (N.buyL k v) (N.waitL k v) n1 n2 (b0 v) (w0 v) (bw v) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
    have E1 : N.p1 * (h * a1 + g * c1) * N.D1L k + N.p2 * (h * a2 + g * c2) * N.D2L k =
        s1 * (h * a2 + g * c2) * M.Fbar s1 + s2 * ((h * a1 + g * c1) - (h * a2 + g * c2)) * M.Fbar s2 := by
      rw [← mass_Ici, ← mass_Ici, Mech.D1L, Mech.D2L, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul, ← integral_add (ib.const_mul _) (iw.const_mul _),
        ← integral_add ((ind_int hM _).const_mul _) ((ind_int hM _).const_mul _)]
      apply integral_congr_ae
      filter_upwards [ae] with v hv using hv.1
    have E2 : g * c1 * N.D1L k + g * c2 * N.D2L k = g * c2 * M.Fbar s1 + (g * c1 - g * c2) * M.Fbar s2 := by
      rw [← mass_Ici, ← mass_Ici, Mech.D1L, Mech.D2L, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul, ← integral_add (ib.const_mul _) (iw.const_mul _),
        ← integral_add ((ind_int hM _).const_mul _) ((ind_int hM _).const_mul _)]
      apply integral_congr_ae
      filter_upwards [ae] with v hv using hv.2
    have R1 := pm_max hM hs1
    have R2 := pm_max hM hs2
    have T1 := hl4 s1 hs1
    have T2 := hl4 s2 hs2
    have F0 := Fbar_nonneg M ph
    have P0 : 0 ≤ M.pm * M.Fbar M.pm := mul_nonneg (pm_spec hM).1.1.le (Fbar_nonneg M _)
    set Rm := M.pm * M.Fbar M.pm
    -- H part
    have Hp : h * a2 * (s1 * M.Fbar s1) + (h * a1 - h * a2) * (s2 * M.Fbar s2) ≤ h * Rm := by
      have x1 : h * a2 * (s1 * M.Fbar s1) ≤ h * a2 * Rm := mul_le_mul_of_nonneg_left R1 (by positivity)
      have x2 : (h * a1 - h * a2) * (s2 * M.Fbar s2) ≤ (h * a1 - h * a2) * Rm :=
        mul_le_mul_of_nonneg_left R2 (by nlinarith)
      have x3 : h * a1 * Rm ≤ h * 1 * Rm := by gcongr
      linarith
    have K0 : 0 ≤ ph * M.Fbar ph - l * M.Fbar ph := by nlinarith
    have Lp : g * c2 * (s1 * M.Fbar s1) + (g * c1 - g * c2) * (s2 * M.Fbar s2) ≤ g * (ph * M.Fbar ph) := by
      have x1 := mul_le_mul_of_nonneg_left T1 (show 0 ≤ g * c2 by positivity)
      have x2 := mul_le_mul_of_nonneg_left T2 (show 0 ≤ g * c1 - g * c2 by nlinarith)
      have x3 : g * c1 * (ph * M.Fbar ph - l * M.Fbar ph) ≤ g * 1 * (ph * M.Fbar ph - l * M.Fbar ph) := by gcongr
      have x4 : g * l * (N.D1L k * c1 + N.D2L k * c2) ≤ g * l * M.qL := by gcongr
      have x5 : l * (g * c2 * M.Fbar s1 + (g * c1 - g * c2) * M.Fbar s2) =
          g * l * (N.D1L k * c1 + N.D2L k * c2) := by rw [← E2]; ring
      have x6 : g * l * M.qL = g * (l * M.Fbar ph) := by rw [hl2]; ring
      linarith
    calc _ = N.p1 * (h * a1 + g * c1) * N.D1L k + N.p2 * (h * a2 + g * c2) * N.D2L k := by
            rw [hhdef, hgdef]; ring
      _ ≤ _ := by rw [E1]; linarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => key k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hV.piH_sum, hV.piL_sum] at hsum
  unfold Mech.revenue Rphi
  rw [← hph]
  linarith

/-- fully revealing public mechanism -/
noncomputable def fullMech (M : Model) (p1 p2 : ℝ) : Mech M 2 where
  p1 := p1
  p2 := p2
  piH := ![1, 0]
  piL := ![0, 1]
  buyH := ![fun _ => 0, fun v => if p1 ≤ v then 1 else 0]
  buyL := ![fun _ => 0, fun v => if p1 ≤ v then 1 else 0]
  waitH := ![fun v => if p2 ≤ v then 1 else 0, fun _ => 0]
  waitL := ![fun v => if p2 ≤ v then 1 else 0, fun _ => 0]

lemma ind_meas (t : ℝ) : Measurable (fun v : ℝ => if t ≤ v then (1:ℝ) else 0) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma full_aux (hM : M.Standing) (ph : ℝ) (hm : M.pm ≤ ph) (hl3 : M.Fbar ph ≤ M.qL)
    (hor : ph = M.pm ∨ M.Fbar ph = M.qL) :
    let N := fullMech M ph M.pm
    N.Valid ∧ N.IsPublic ∧ N.revenue = M.pL * ph * M.Fbar ph + M.pH * M.pm * M.Fbar M.pm := by
  intro N
  obtain ⟨hI, -⟩ := pm_spec hM
  have hq := hM.qL_pos
  have hpL : 0 < M.pL := by unfold Model.pL; linarith [hM.pH_lt_one]
  have F0 := Fbar_nonneg M ph
  have G0 := Fbar_nonneg M M.pm
  have G1 : M.Fbar M.pm ≤ 1 := Fbar_le_one hM _
  have D1H0 : N.D1H 0 = 0 := by simp [Mech.D1H, N, fullMech]
  have D1H1 : N.D1H 1 = M.Fbar ph := mass_Ici M ph
  have D2H0 : N.D2H 0 = M.Fbar M.pm := by simp [Mech.D2H, N, fullMech, mass_Ici]
  have D2H1 : N.D2H 1 = 0 := by simp [Mech.D2H, N, fullMech]
  have D1L0 : N.D1L 0 = 0 := by simp [Mech.D1L, N, fullMech]
  have D1L1 : N.D1L 1 = M.Fbar ph := mass_Ici M ph
  have D2L0 : N.D2L 0 = M.Fbar M.pm := by simp [Mech.D2L, N, fullMech, mass_Ici]
  have D2L1 : N.D2L 1 = 0 := by simp [Mech.D2L, N, fullMech]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · exact hI.1.le.trans hm
    · exact hI.1.le
    · intro k; fin_cases k <;> simp [N, fullMech]
    · intro k; fin_cases k <;> simp [N, fullMech]
    · simp [N, fullMech]
    · simp [N, fullMech]
    · intro k; fin_cases k
      · exact measurable_const
      · exact ind_meas _
    · intro k; fin_cases k
      · exact measurable_const
      · exact ind_meas _
    · intro k; fin_cases k
      · exact ind_meas _
      · exact measurable_const
    · intro k; fin_cases k
      · exact ind_meas _
      · exact measurable_const
    all_goals
      intro k v; fin_cases k <;> simp [N, fullMech] <;> split_ifs <;> norm_num
  · refine ⟨fun k => rfl, fun k => rfl, ?_⟩
    intro k
    unfold Mech.ObedientOn
    simp only [Mech.wsum, Finset.sum_singleton, Mech.a1H, Mech.a2H, Mech.a1L, Mech.a2L, Mech.noH, Mech.noL]
    refine ae_of_all _ fun v => ?_
    fin_cases k
    · simp only [Fin.zero_eta, D1H0, D2H0, D1L0, D2L0]
      have e1 : alpha1 1 0 = 1 := by simp [alpha1, avail]
      have e2 : alpha2 1 0 (M.Fbar M.pm) = 1 := by simp [alpha2, avail, G1]
      rw [e1, e2]
      simp only [N, fullMech, Matrix.cons_val_zero]
      have := hM.pH_pos
      by_cases hv : M.pm ≤ v
      · simp only [if_pos hv]
        refine ⟨by simp, by simp, ?_, ?_, by simp, by simp⟩
        · nlinarith
        · nlinarith
      · simp only [if_neg hv]
        push Not at hv
        refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩
        · nlinarith
        · nlinarith
    · simp only [Fin.mk_one, D1H1, D2H1, D1L1, D2L1]
      have e1 : alpha1 M.qL (M.Fbar ph) = 1 := by simp [alpha1, avail, hl3, hq]
      have e2 : 0 ≤ alpha2 M.qL (M.Fbar ph) 0 := avail_nonneg le_rfl
      have e2' : alpha2 M.qL (M.Fbar ph) 0 ≤ 1 := avail_le_one
      have e3 : ph = M.pm ∨ alpha2 M.qL (M.Fbar ph) 0 = 0 := by
        rcases hor with h | h
        · left; exact h
        · right; rw [h]; simp [alpha2, avail]
      rw [e1]
      set a := alpha2 M.qL (M.Fbar ph) 0
      simp only [N, fullMech, Matrix.cons_val_one, Matrix.cons_val_zero]
      by_cases hv : ph ≤ v
      · simp only [if_pos hv]
        refine ⟨?_, ?_, by simp, by simp, by simp, by simp⟩
        · rcases e3 with h | h
          · rw [h] at hv ⊢
            have : 0 ≤ M.pL * ((v - M.pm) * (1 - a)) := by
              apply mul_nonneg hpL.le (mul_nonneg _ _) <;> linarith
            linarith
          · rw [h]
            have : 0 ≤ M.pL * (v - ph) := mul_nonneg hpL.le (by linarith)
            linarith
        · have : 0 ≤ M.pL * (v - ph) := mul_nonneg hpL.le (by linarith)
          linarith
      · simp only [if_neg hv]
        push Not at hv
        refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩
        · have : 0 ≤ M.pL * (ph - v) := mul_nonneg hpL.le (by linarith)
          linarith
        · rcases e3 with h | h
          · rw [h] at hv
            have : 0 ≤ M.pL * ((M.pm - v) * a) := by
              apply mul_nonneg hpL.le (mul_nonneg _ e2); linarith
            linarith
          · rw [h]; simp
  · unfold Mech.revenue
    rw [Fin.sum_univ_two, Fin.sum_univ_two, D1H0, D1H1, D2H0, D2H1, D1L0, D1L1, D2L0, D2L1]
    simp only [N, fullMech, Matrix.cons_val_one, Matrix.cons_val_zero, sales]
    rw [min_eq_left hl3, min_eq_left (by simpa using G1 : M.Fbar M.pm ≤ max (1 - 0) 0)]
    rw [min_eq_left (le_max_right (M.qL - M.Fbar ph) 0), min_eq_left (zero_le_one' ℝ)]
    ring

lemma full_spec (hM : M.Standing) :
    let N := fullMech M (max (M.FbarInv M.qL) M.pm) M.pm
    N.Valid ∧ N.IsPublic ∧ N.revenue = Rphi M := by
  obtain ⟨l, hl0, hl1, hl2, hl3, hl4⟩ := phat_spec hM
  obtain ⟨hqI, hqe⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  apply full_aux hM _ (le_max_right _ _) hl3
  rcases le_total M.pm (M.FbarInv M.qL) with h | h
  · right; rw [max_eq_left h, hqe]
  · left; exact max_eq_right h

theorem thm1c (hM : M.Standing) :
    IsGreatest {r | ∃ (n : ℕ) (N : Mech M n), N.Valid ∧ N.IsPublic ∧ N.revenue = r} (Rphi M) := by
  constructor
  · exact ⟨2, _, full_spec hM⟩
  · rintro r ⟨n, N, hV, hP, rfl⟩
    exact public_le hM N hV hP

end pub
end PersuadeEarly.Private
namespace PersuadeEarly.Private

section red
variable {M : Model}

noncomputable def yy (M : Model) (p1 p2 v x : ℝ) : ℝ := -delta M p1 p2 v x

lemma yy_aff (p1 p2 v x : ℝ) : yy M p1 p2 v x =
    (avail M.qL x - avail (max (M.qL - x) 0) (M.Fbar p2 - x)) * v +
      (p2 * avail (max (M.qL - x) 0) (M.Fbar p2 - x) - p1 * avail M.qL x) := by
  unfold yy delta; ring

lemma pL_pos (hM : M.Standing) : 0 < M.pL := by unfold Model.pL; linarith [hM.pH_lt_one]

/-- integrability of weight times affine -/
lemma wv_int (hM : M.Standing) {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1) :
    Integrable (fun v => g v * v) M.mu := by
  have := mu_prob hM
  apply Integrable.of_bound (hg.mul measurable_id).aestronglyMeasurable M.b
  filter_upwards [mu_ae_Icc M] with v hv
  change ‖g v * v‖ ≤ M.b
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 v) hv.1)]
  have := mul_le_mul_of_nonneg_right (h1 v) hv.1
  linarith [hv.2]

lemma aff_int (hM : M.Standing) {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1)
    (α β : ℝ) : Integrable (fun v => g v * (α * v + β)) M.mu := by
  have := ((wv_int hM hg h0 h1).const_mul α).add ((bdd_int hM hg h0 h1).const_mul β)
  refine this.congr (ae_of_all _ fun v => ?_)
  simp only [Pi.add_apply]; ring

lemma aff_eq (hM : M.Standing) {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1)
    (α β : ℝ) : ∫ v, g v * (α * v + β) ∂M.mu = α * (∫ v, g v * v ∂M.mu) + β * ∫ v, g v ∂M.mu := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((wv_int hM hg h0 h1).const_mul α)
    ((bdd_int hM hg h0 h1).const_mul β)]
  congr 1; funext v; ring

lemma W0 {n : ℕ} (hM : M.Standing) (N : Mech M n) (hV : N.Valid) (rH rL : Fin n → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (v : ℝ)
    (h1 : ∀ k, 0 ≤ rH k v) (h2 : ∀ k, 0 ≤ rL k v) (h3 : ∀ k, 0 ≤ g (N.a1H k) (N.a2H k))
    (h4 : ∀ k, 0 ≤ g (N.a1L k) (N.a2L k)) (h : N.wsum Finset.univ rH rL g v ≤ 0) (k : Fin n) :
    N.piH k * rH k v * g (N.a1H k) (N.a2H k) = 0 ∧ N.piL k * rL k v * g (N.a1L k) (N.a2L k) = 0 := by
  have t1 : ∀ k, 0 ≤ M.pH * (N.piH k * rH k v * g (N.a1H k) (N.a2H k)) := fun k =>
    mul_nonneg hM.pH_pos.le (mul_nonneg (mul_nonneg (hV.piH_nonneg k) (h1 k)) (h3 k))
  have t2 : ∀ k, 0 ≤ M.pL * (N.piL k * rL k v * g (N.a1L k) (N.a2L k)) := fun k =>
    mul_nonneg (pL_pos hM).le (mul_nonneg (mul_nonneg (hV.piL_nonneg k) (h2 k)) (h4 k))
  have hs : ∑ k, (M.pH * (N.piH k * rH k v * g (N.a1H k) (N.a2H k)) +
      M.pL * (N.piL k * rL k v * g (N.a1L k) (N.a2L k))) ≤ 0 := by
    refine le_trans (le_of_eq ?_) h
    unfold Mech.wsum; exact Finset.sum_congr rfl fun k _ => by ring
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => add_nonneg (t1 k) (t2 k))).1
    (le_antisymm hs (Finset.sum_nonneg fun k _ => add_nonneg (t1 k) (t2 k))) k (Finset.mem_univ k)
  constructor
  · have : M.pH * (N.piH k * rH k v * g (N.a1H k) (N.a2H k)) = 0 := by linarith [t1 k, t2 k]
    exact (mul_eq_zero.1 this).resolve_left hM.pH_pos.ne'
  · have : M.pL * (N.piL k * rL k v * g (N.a1L k) (N.a2L k)) = 0 := by linarith [t1 k, t2 k]
    exact (mul_eq_zero.1 this).resolve_left (pL_pos hM).ne'

lemma wsum_neg {n : ℕ} (N : Mech M n) (S) (rH rL : Fin n → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (v : ℝ) :
    N.wsum S rH rL (fun a b => -g a b) v = -N.wsum S rH rL g v := by
  unfold Mech.wsum; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring

lemma D_nonneg {n : ℕ} (N : Mech M n) (hV : N.Valid) (k : Fin n) :
    0 ≤ N.D1H k ∧ 0 ≤ N.D2H k ∧ 0 ≤ N.D1L k ∧ 0 ≤ N.D2L k :=
  ⟨integral_nonneg (hV.buyH_nonneg k), integral_nonneg (hV.waitH_nonneg k),
    integral_nonneg (hV.buyL_nonneg k), integral_nonneg (hV.waitL_nonneg k)⟩

lemma ints {n : ℕ} (hM : M.Standing) (N : Mech M n) (hV : N.Valid) (k : Fin n) :
    Integrable (N.buyH k) M.mu ∧ Integrable (N.waitH k) M.mu ∧ Integrable (N.buyL k) M.mu ∧
      Integrable (N.waitL k) M.mu :=
  ⟨bdd_int hM (hV.buyH_meas k) (hV.buyH_nonneg k) (fun v => by linarith [hV.sumH_le_one k v, hV.waitH_nonneg k v]),
   bdd_int hM (hV.waitH_meas k) (hV.waitH_nonneg k) (fun v => by linarith [hV.sumH_le_one k v, hV.buyH_nonneg k v]),
   bdd_int hM (hV.buyL_meas k) (hV.buyL_nonneg k) (fun v => by linarith [hV.sumL_le_one k v, hV.waitL_nonneg k v]),
   bdd_int hM (hV.waitL_meas k) (hV.waitL_nonneg k) (fun v => by linarith [hV.sumL_le_one k v, hV.buyL_nonneg k v])⟩

lemma a_pos {n : ℕ} (hM : M.Standing) (N : Mech M n) (hV : N.Valid) (k : Fin n) :
    0 < N.a1H k ∧ 0 ≤ N.a2H k ∧ 0 < N.a1L k ∧ 0 ≤ N.a2L k := by
  obtain ⟨d1, d2, d3, d4⟩ := D_nonneg N hV k
  exact ⟨avail_pos one_pos d1, avail_nonneg d2, avail_pos hM.qL_pos d3, avail_nonneg d4⟩

/-- pointwise support facts -/
lemma supp {n : ℕ} (hM : M.Standing) (N : Mech M n) (hV : N.Valid) (hO : N.Obedient) :
    ∀ᵐ v ∂M.mu, ∀ k,
      (v < N.p1 → N.piH k * N.buyH k v = 0 ∧ N.piL k * N.buyL k v = 0) ∧
      (N.p1 < v → N.piH k * N.noH k v = 0 ∧ N.piL k * N.noL k v = 0) ∧
      (v < N.p2 → N.piH k * N.waitH k v * N.a2H k = 0 ∧ N.piL k * N.waitL k v * N.a2L k = 0) ∧
      (N.p2 < v → N.piH k * N.noH k v * N.a2H k = 0 ∧ N.piL k * N.noL k v * N.a2L k = 0) := by
  filter_upwards [hO] with v hv k
  obtain ⟨-, o2, -, o4, o5, o6⟩ := hv
  have ap := a_pos hM N hV
  have nH : ∀ k, 0 ≤ N.noH k v := fun k => by unfold Mech.noH; linarith [hV.sumH_le_one k v]
  have nL : ∀ k, 0 ≤ N.noL k v := fun k => by unfold Mech.noL; linarith [hV.sumL_le_one k v]
  obtain ⟨q1, q2, q3, q4⟩ := ap k
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := W0 hM N hV N.buyH N.buyL (fun a1 _ => -((v - N.p1) * a1)) v (fun k => hV.buyH_nonneg k v)
      (fun k => hV.buyL_nonneg k v) (fun k => by nlinarith [(ap k).1]) (fun k => by nlinarith [(ap k).2.2.1])
      (by rw [wsum_neg N _ _ _ (fun a1 _ => (v - N.p1) * a1)]; linarith) k
    have h' : v - N.p1 ≠ 0 := by linarith
    simpa [h', q1.ne', q3.ne'] using this
  · have := W0 hM N hV N.noH N.noL (fun a1 _ => ((v - N.p1) * a1)) v nH nL
      (fun k => by nlinarith [(ap k).1]) (fun k => by nlinarith [(ap k).2.2.1]) o5 k
    have h' : v - N.p1 ≠ 0 := by linarith
    simpa [h', q1.ne', q3.ne'] using this
  · have := W0 hM N hV N.waitH N.waitL (fun _ a2 => -((v - N.p2) * a2)) v (fun k => hV.waitH_nonneg k v)
      (fun k => hV.waitL_nonneg k v) (fun k => by nlinarith [(ap k).2.1]) (fun k => by nlinarith [(ap k).2.2.2])
      (by rw [wsum_neg N _ _ _ (fun _ a2 => (v - N.p2) * a2)]; linarith) k
    have h' : v - N.p2 ≠ 0 := by linarith
    simpa [h', or_assoc] using this
  · have := W0 hM N hV N.noH N.noL (fun _ a2 => ((v - N.p2) * a2)) v nH nL
      (fun k => by nlinarith [(ap k).2.1]) (fun k => by nlinarith [(ap k).2.2.2]) o6 k
    have h' : v - N.p2 ≠ 0 := by linarith
    simpa [h', or_assoc] using this

/-- H-state facts for one index -/
lemma Hfacts {n : ℕ} (hM : M.Standing) (N : Mech M n) (hV : N.Valid) (hO : N.Obedient) (hp : N.p2 < N.p1)
    (k : Fin n) (hk : 0 < N.piH k) : N.a1H k = 1 ∧ N.a2H k = 1 ∧ N.D1H k ≤ M.Fbar N.p1 ∧
      N.D1H k + N.D2H k ≤ M.Fbar N.p2 := by
  obtain ⟨i1, i2, -, -⟩ := ints hM N hV k
  obtain ⟨d1, d2, -, -⟩ := D_nonneg N hV k
  have hS := supp hM N hV hO
  have p1pos : 0 < N.p1 := hV.p2_nonneg.trans_lt hp
  have x1 : N.D1H k ≤ M.Fbar N.p1 := by
    rw [← mass_Ici]
    apply integral_mono_ae i1 (ind_int hM _)
    filter_upwards [hS] with v hv
    by_cases h : N.p1 ≤ v
    · simp only [if_pos h]; linarith [hV.sumH_le_one k v, hV.waitH_nonneg k v]
    · simp only [if_neg h]
      have := ((hv k).1 (not_le.1 h)).1
      rw [(mul_eq_zero.1 this).resolve_left hk.ne']
  have x2 : N.D1H k + N.D2H k ≤ 1 := by
    unfold Mech.D1H Mech.D2H
    have := mu_prob hM
    rw [← integral_add i1 i2]
    calc _ ≤ ∫ v, (1:ℝ) ∂M.mu := integral_mono (i1.add i2) (integrable_const _) (fun v => hV.sumH_le_one k v)
      _ = 1 := by simp
  have x3 : N.D1H k < 1 := x1.trans_lt (Fbar_lt_one hM p1pos)
  have x4 : N.a2H k = 1 := by
    unfold Mech.a2H alpha2 avail
    rw [max_eq_left (by linarith), if_neg (by linarith), if_pos (by linarith)]
  refine ⟨?_, x4, x1, ?_⟩
  · unfold Mech.a1H alpha1 avail
    rw [if_neg (by norm_num), if_pos x3.le]
  · unfold Mech.D1H Mech.D2H
    rw [← mass_Ici, ← integral_add i1 i2]
    apply integral_mono_ae (i1.add i2) (ind_int hM _)
    filter_upwards [hS] with v hv
    by_cases h : N.p2 ≤ v
    · simp only [if_pos h, Pi.add_apply]; linarith [hV.sumH_le_one k v]
    · simp only [if_neg h, Pi.add_apply]
      have h1 := ((hv k).1 ((not_le.1 h).trans hp)).1
      have h2 := ((hv k).2.2.1 (not_le.1 h)).1
      rw [x4, mul_one] at h2
      rw [(mul_eq_zero.1 h1).resolve_left hk.ne', (mul_eq_zero.1 h2).resolve_left hk.ne', add_zero]

/-- L-state facts for one index -/
lemma Lfacts {n : ℕ} (hM : M.Standing) (N : Mech M n) (hV : N.Valid) (hO : N.Obedient) (hp : N.p2 < N.p1)
    (k : Fin n) (hk : 0 < N.piL k) : N.D1L k ≤ M.Fbar N.p1 ∧
      N.a2L k = avail (max (M.qL - N.D1L k) 0) (M.Fbar N.p2 - N.D1L k) ∧
      sales N.p1 N.p2 M.qL (N.D1L k) (N.D2L k) = beta M N.p1 N.p2 (N.D1L k) := by
  obtain ⟨-, -, i1, i2⟩ := ints hM N hV k
  obtain ⟨-, -, d1, d2⟩ := D_nonneg N hV k
  have hS := supp hM N hV hO
  have x1 : N.D1L k ≤ M.Fbar N.p1 := by
    rw [← mass_Ici]
    apply integral_mono_ae i1 (ind_int hM _)
    filter_upwards [hS] with v hv
    by_cases h : N.p1 ≤ v
    · simp only [if_pos h]; linarith [hV.sumL_le_one k v, hV.waitL_nonneg k v]
    · simp only [if_neg h]
      have := ((hv k).1 (not_le.1 h)).2
      rw [(mul_eq_zero.1 this).resolve_left hk.ne']
  have x5 : M.Fbar N.p1 ≤ M.Fbar N.p2 := Fbar_anti hM hp.le
  refine ⟨x1, ?_⟩
  rcases le_or_gt M.qL (N.D1L k) with h | h
  · have e : max (M.qL - N.D1L k) 0 = 0 := max_eq_right (by linarith)
    constructor
    · unfold Mech.a2L alpha2; rw [e]; unfold avail; simp
    · unfold sales beta; rw [e, min_eq_right d2, min_eq_right (show 0 ≤ M.Fbar N.p2 - N.D1L k by linarith)]
  · have a2p : 0 < N.a2L k := by
      apply avail_pos _ d2; rw [max_eq_left (by linarith)]; linarith
    have e : N.D2L k = M.Fbar N.p2 - N.D1L k := by
      rw [eq_sub_iff_add_eq, ← mass_Ici, Mech.D2L, Mech.D1L, ← integral_add i2 i1]
      apply integral_congr_ae
      filter_upwards [hS, mu_ae_ne M N.p2] with v hv hne
      rcases lt_or_gt_of_ne hne with h | h
      · rw [if_neg (not_le.2 h)]
        have h1 := ((hv k).1 (h.trans hp)).2
        have h2 := ((hv k).2.2.1 h).2
        have h2 := (mul_eq_zero.1 h2).resolve_right a2p.ne'
        rw [(mul_eq_zero.1 h1).resolve_left hk.ne', (mul_eq_zero.1 h2).resolve_left hk.ne', add_zero]
      · rw [if_pos h.le]
        have h2 := ((hv k).2.2.2 h).2
        have h2 := (mul_eq_zero.1 h2).resolve_right a2p.ne'
        have h2 := (mul_eq_zero.1 h2).resolve_left hk.ne'
        unfold Mech.noL at h2; linarith
    constructor
    · unfold Mech.a2L alpha2; rw [e]
    · unfold sales beta; rw [e]

/-- reduction of an arbitrary obedient mechanism to aggregate data -/
lemma reduce {n : ℕ} (hM : M.Standing) (N : Mech M n) (hV : N.Valid) (hO : N.Obedient) (hp : N.p2 < N.p1) :
    ∃ B : ℝ → ℝ, Measurable B ∧ (∀ v, 0 ≤ B v) ∧ (∀ v, B v ≤ 1) ∧
      N.revenue ≤ M.pH * (N.p1 - N.p2) * (∫ v, B v ∂M.mu) + M.pL * (∑ k, N.piL k * beta M N.p1 N.p2 (N.D1L k)) +
        M.pH * N.p2 * M.Fbar N.p2 ∧
      (∀ᵐ v ∂M.mu, v < N.p1 → B v = 0 ∧ ∀ k, N.piL k * N.buyL k v = 0) ∧
      (∀ᵐ v ∂M.mu, M.pH * (N.p1 - N.p2) * B v ≤
        M.pL * ∑ k, N.piL k * (N.buyL k v * yy M N.p1 N.p2 v (N.D1L k))) ∧
      (∀ᵐ v ∂M.mu, N.p1 ≤ v → M.pL * ∑ k, N.piL k * ((1 - N.buyL k v) * yy M N.p1 N.p2 v (N.D1L k)) ≤
        M.pH * (N.p1 - N.p2) * (1 - B v)) := by
  have hS := supp hM N hV hO
  have HF := Hfacts hM N hV hO hp
  have LF := Lfacts hM N hV hO hp
  have y_eq : ∀ k v, 0 < N.piL k → yy M N.p1 N.p2 v (N.D1L k) = (v - N.p1) * N.a1L k - (v - N.p2) * N.a2L k := by
    intro k v hk
    rw [(LF k hk).2.1]; unfold yy delta Mech.a1L alpha1; ring
  refine ⟨fun v => ∑ k, N.piH k * N.buyH k v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun k _ => (hV.buyH_meas k).const_mul _
  · intro v; exact Finset.sum_nonneg fun k _ => mul_nonneg (hV.piH_nonneg k) (hV.buyH_nonneg k v)
  · intro v; rw [← hV.piH_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hV.piH_nonneg k)
      (by linarith [hV.sumH_le_one k v, hV.waitH_nonneg k v])
  · have e : ∫ v, ∑ k, N.piH k * N.buyH k v ∂M.mu = ∑ k, N.piH k * N.D1H k := by
      rw [integral_finsetSum _ fun k _ => ((ints hM N hV k).1.const_mul _)]
      exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; rfl
    rw [e]
    have k1 : ∑ k, N.piH k * sales N.p1 N.p2 1 (N.D1H k) (N.D2H k) ≤
        ∑ k, (N.piH k * ((N.p1 - N.p2) * N.D1H k) + N.piH k * (N.p2 * M.Fbar N.p2)) := by
      apply Finset.sum_le_sum; intro k _
      rcases eq_or_lt_of_le (hV.piH_nonneg k) with h | h
      · rw [← h]; simp
      · obtain ⟨-, -, h3, h4⟩ := HF k h
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ h.le
        have := Fbar_le_one hM N.p2
        unfold sales
        have z1 : min (N.D1H k) 1 ≤ N.D1H k := min_le_left _ _
        have z2 : min (N.D2H k) (max (1 - N.D1H k) 0) ≤ N.D2H k := min_le_left _ _
        have z3 := mul_le_mul_of_nonneg_left z1 hV.p1_nonneg
        have z4 := mul_le_mul_of_nonneg_left z2 hV.p2_nonneg
        have z5 := mul_le_mul_of_nonneg_left h4 hV.p2_nonneg
        linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hV.piH_sum, one_mul] at k1
    have k2 : ∑ k, N.piL k * sales N.p1 N.p2 M.qL (N.D1L k) (N.D2L k) =
        ∑ k, N.piL k * beta M N.p1 N.p2 (N.D1L k) := by
      apply Finset.sum_congr rfl; intro k _
      rcases eq_or_lt_of_le (hV.piL_nonneg k) with h | h
      · rw [← h]; simp
      · rw [(LF k h).2.2]
    have k3 : ∑ k, N.piH k * ((N.p1 - N.p2) * N.D1H k) = (N.p1 - N.p2) * ∑ k, N.piH k * N.D1H k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [k3] at k1
    unfold Mech.revenue
    rw [k2]
    have := mul_le_mul_of_nonneg_left k1 hM.pH_pos.le
    linarith
  · filter_upwards [hS] with v hv h
    exact ⟨Finset.sum_eq_zero fun k _ => ((hv k).1 h).1, fun k => ((hv k).1 h).2⟩
  · filter_upwards [hO] with v hv
    have o1 := hv.1
    unfold Mech.wsum at o1
    rw [Finset.mul_sum, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
    refine o1.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro k _
    have t1 : N.piH k * ((v - N.p1) * N.a1H k - (v - N.p2) * N.a2H k) = N.piH k * (-(N.p1 - N.p2)) := by
      rcases eq_or_lt_of_le (hV.piH_nonneg k) with h | h
      · rw [← h]; simp
      · obtain ⟨h1, h2, -, -⟩ := HF k h
        rw [h1, h2]; ring
    have t2 : N.piL k * ((v - N.p1) * N.a1L k - (v - N.p2) * N.a2L k) = N.piL k * yy M N.p1 N.p2 v (N.D1L k) := by
      rcases eq_or_lt_of_le (hV.piL_nonneg k) with h | h
      · rw [← h]; simp
      · rw [y_eq k v h]
    linear_combination M.pH * N.buyH k v * t1 + M.pL * N.buyL k v * t2
  · filter_upwards [hO, hS, mu_ae_ne M N.p1] with v hv hs hne h
    have h' : N.p1 < v := lt_of_le_of_ne h (Ne.symm hne)
    have o1 := hv.2.2.1
    unfold Mech.wsum at o1
    have e : 1 - ∑ k, N.piH k * N.buyH k v = ∑ k, N.piH k * N.waitH k v := by
      rw [← hV.piH_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _
      have := ((hs k).2.1 h').1
      unfold Mech.noH at this; linarith
    rw [e, Finset.mul_sum, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
    refine o1.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro k _
    have t1 : N.piH k * ((v - N.p2) * N.a2H k - (v - N.p1) * N.a1H k) = N.piH k * ((N.p1 - N.p2)) := by
      rcases eq_or_lt_of_le (hV.piH_nonneg k) with h | h
      · rw [← h]; simp
      · obtain ⟨h1, h2, -, -⟩ := HF k h
        rw [h1, h2]; ring
    have t2 : N.piL k * ((v - N.p2) * N.a2L k - (v - N.p1) * N.a1L k) = -(N.piL k * yy M N.p1 N.p2 v (N.D1L k)) := by
      rcases eq_or_lt_of_le (hV.piL_nonneg k) with h | h
      · rw [← h]; simp
      · rw [y_eq k v h]; ring
    have t3 := ((hs k).2.1 h').2
    unfold Mech.noL at t3
    linear_combination M.pH * N.waitH k v * t1 + M.pL * N.waitL k v * t2 + M.pL * yy M N.p1 N.p2 v (N.D1L k) * t3

end red
end PersuadeEarly.Private
namespace PersuadeEarly.Private

section pure
variable {M : Model}

noncomputable def ind (t v : ℝ) : ℝ := if t ≤ v then 1 else 0

lemma ind0 (t v : ℝ) : 0 ≤ ind t v := by unfold ind; split_ifs <;> norm_num
lemma ind1 (t v : ℝ) : ind t v ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma indm (t : ℝ) : Measurable (ind t) := ind_meas t
lemma ind_of_le {t v : ℝ} (h : t ≤ v) : ind t v = 1 := if_pos h
lemma ind_of_lt {t v : ℝ} (h : v < t) : ind t v = 0 := if_neg (not_le.2 h)
lemma indi (hM : M.Standing) (t : ℝ) : Integrable (ind t) M.mu := bdd_int hM (indm t) (ind0 t) (ind1 t)
lemma ind_mass (M : Model) (t : ℝ) : ∫ v, ind t v ∂M.mu = M.Fbar t := mass_Ici M t

noncomputable def mm (M : Model) (u : ℝ) : ℝ := ∫ v, ind u v * v ∂M.mu

lemma mm_cont (hM : M.Standing) : Continuous (mm M) := by
  have := mu_prob hM
  rw [continuous_iff_continuousAt]
  intro u
  unfold mm
  apply continuousAt_of_dominated (bound := fun _ => M.b)
  · exact Filter.Eventually.of_forall fun t => ((indm t).mul measurable_id).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    filter_upwards [mu_ae_Icc M] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind0 t v) hv.1)]
    have := mul_le_mul_of_nonneg_right (ind1 t v) hv.1
    linarith [hv.2]
  · exact integrable_const _
  · filter_upwards [mu_ae_ne M u] with v hv
    rcases lt_or_gt_of_ne hv with h | h
    · apply ContinuousAt.congr (f := fun _ => (0:ℝ)) continuousAt_const
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [ind_of_lt ht, zero_mul]
    · apply ContinuousAt.congr (f := fun _ => v) continuousAt_const
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [ind_of_le (le_of_lt ht), one_mul]

/-- bathtub inequality -/
lemma top_le (hM : M.Standing) {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1)
    (t : ℝ) : (∫ v, g v * v ∂M.mu) - t * (∫ v, g v ∂M.mu) ≤ mm M t - t * M.Fbar t := by
  have e1 := aff_eq hM hg h0 h1 1 (-t)
  have e2 := aff_eq hM (indm t) (ind0 t) (ind1 t) 1 (-t)
  rw [ind_mass] at e2
  have : ∫ v, g v * (1 * v + -t) ∂M.mu ≤ ∫ v, ind t v * (1 * v + -t) ∂M.mu := by
    apply integral_mono (aff_int hM hg h0 h1 _ _) (aff_int hM (indm t) (ind0 t) (ind1 t) _ _)
    intro v
    rcases le_or_gt t v with h | h
    · simp only [ind_of_le h]; nlinarith [h1 v]
    · simp only [ind_of_lt h]; nlinarith [h0 v]
  unfold mm; linarith

noncomputable def GG (M : Model) (p1 p2 v x : ℝ) : ℝ :=
  max (min (M.pL * yy M p1 p2 v x) (M.pH * (p1 - p2))) 0

lemma gH_mul (hM : M.Standing) {p1 p2 : ℝ} (hp : p2 < p1) (t v : ℝ) :
    M.pH * (p1 - p2) * gH M p1 p2 t v = GG M p1 p2 v (M.Fbar t) := by
  have h : 0 < M.pH * (p1 - p2) := mul_pos hM.pH_pos (by linarith)
  unfold gH GG
  rw [mul_max_of_nonneg _ _ h.le, mul_min_of_nonneg _ _ h.le, mul_zero, mul_one]
  congr 2
  have h1 := hM.pH_pos.ne'
  have h2 : p1 - p2 ≠ 0 := by linarith
  unfold yy
  field_simp

lemma GG_nonneg (p1 p2 v x : ℝ) : 0 ≤ GG M p1 p2 v x := le_max_right _ _
lemma GG_le (hM : M.Standing) {p1 p2 : ℝ} (hp : p2 < p1) (v x : ℝ) : GG M p1 p2 v x ≤ M.pH * (p1 - p2) :=
  max_le (min_le_right _ _) (mul_pos hM.pH_pos (by linarith)).le

lemma yy_meas (p1 p2 x : ℝ) : Measurable (fun v => yy M p1 p2 v x) := by
  simp only [yy_aff]; fun_prop

lemma GG_meas (p1 p2 x : ℝ) : Measurable (fun v => GG M p1 p2 v x) := by
  have := yy_meas (M := M) p1 p2 x
  unfold GG; fun_prop

lemma iG_int (hM : M.Standing) {p1 p2 : ℝ} (hp : p2 < p1) (t x : ℝ) :
    Integrable (fun v => ind t v * GG M p1 p2 v x) M.mu := by
  have := mu_prob hM
  apply Integrable.of_bound ((indm t).mul (GG_meas p1 p2 x)).aestronglyMeasurable (M.pH * (p1 - p2))
  refine ae_of_all _ fun v => ?_
  change ‖ind t v * GG M p1 p2 v x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind0 t v) (GG_nonneg _ _ _ _))]
  calc _ ≤ 1 * GG M p1 p2 v x := mul_le_mul_of_nonneg_right (ind1 t v) (GG_nonneg _ _ _ _)
    _ ≤ _ := by rw [one_mul]; exact GG_le hM hp _ _

lemma J_eq (hM : M.Standing) {p1 p2 : ℝ} (hp : p2 < p1) (t : ℝ) :
    J M p1 p2 t = (∫ v, ind t v * GG M p1 p2 v (M.Fbar t) ∂M.mu) + M.pL * beta M p1 p2 (M.Fbar t) +
      M.pH * p2 * M.Fbar p2 := by
  unfold J
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ici]
  congr 3; funext v
  simp only [gH_mul hM hp]
  by_cases h : t ≤ v
  · rw [indicator_of_mem (mem_Ici.2 h), ind_of_le h, one_mul]
  · rw [indicator_of_notMem (by simpa using h), ind_of_lt (not_le.1 h), zero_mul]

lemma yy_low {p1 p2 v x : ℝ} (hq : 0 < M.qL) (_hx : 0 ≤ x) (hxq : x ≤ M.qL) (hQ : M.qL < M.Fbar p2) :
    yy M p1 p2 v x = (v - p1) - (v - p2) * ((M.qL - x) / (M.Fbar p2 - x)) := by
  have e1 : avail M.qL x = 1 := by unfold avail; rw [if_neg (not_le.2 hq), if_pos hxq]
  have e2 : avail (max (M.qL - x) 0) (M.Fbar p2 - x) = (M.qL - x) / (M.Fbar p2 - x) := by
    rw [max_eq_left (by linarith)]
    unfold avail
    split_ifs with h1 h2
    · have : M.qL - x = 0 := by linarith
      rw [this, zero_div]
    · linarith
    · rfl
  unfold yy delta; rw [e1, e2]; ring

lemma yy_high {p1 p2 v x : ℝ} (hq : 0 < M.qL) (hxq : M.qL ≤ x) :
    yy M p1 p2 v x = (v - p1) * (M.qL / x) := by
  have e1 : avail M.qL x = M.qL / x := by
    unfold avail; rw [if_neg (not_le.2 hq)]
    split_ifs with h
    · have : x = M.qL := le_antisymm h hxq
      rw [this, div_self hq.ne']
    · rfl
  have e2 : avail (max (M.qL - x) 0) (M.Fbar p2 - x) = 0 := by
    rw [max_eq_right (by linarith)]; unfold avail; simp
  unfold yy delta; rw [e1, e2]; ring

lemma beta_low {p1 p2 x : ℝ} (hxq : x ≤ M.qL) (hQ : M.qL ≤ M.Fbar p2) :
    beta M p1 p2 x = p1 * x + p2 * (M.qL - x) := by
  unfold beta; rw [min_eq_left hxq, max_eq_left (by linarith), min_eq_right (by linarith)]

lemma beta_high {p1 p2 x : ℝ} (hxq : M.qL ≤ x) (hQ : x ≤ M.Fbar p2) :
    beta M p1 p2 x = p1 * M.qL := by
  unfold beta
  rw [min_eq_right hxq, max_eq_right (by linarith), min_eq_right (show 0 ≤ M.Fbar p2 - x by linarith)]; ring

lemma aa_bounds {q Q x : ℝ} (hxq : x ≤ q) (hQ : q < Q) :
    0 ≤ (q - x) / (Q - x) ∧ (q - x) / (Q - x) < 1 := by
  constructor
  · apply div_nonneg <;> linarith
  · rw [div_lt_one (by linarith)]; linarith

lemma aa_anti {q Q x x' : ℝ} (hxx : x ≤ x') (hxq : x' ≤ q) (hQ : q < Q) :
    (q - x') / (Q - x') ≤ (q - x) / (Q - x) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma yy_mono_x {p1 p2 v x x' : ℝ} (hq : 0 < M.qL) (hx : 0 ≤ x) (hxx : x ≤ x') (hxq : x' ≤ M.qL)
    (hQ : M.qL < M.Fbar p2) (hv : p2 ≤ v) : yy M p1 p2 v x ≤ yy M p1 p2 v x' := by
  rw [yy_low hq hx (hxx.trans hxq) hQ, yy_low hq (hx.trans hxx) hxq hQ]
  have := mul_le_mul_of_nonneg_left (aa_anti hxx hxq hQ) (show 0 ≤ v - p2 by linarith)
  linarith

/-- no early sales when `F̄(p2) ≤ qL` -/
lemma yy_scarce (hM : M.Standing) {p1 p2 v x : ℝ} (h2 : 0 ≤ p2) (hp : p2 < p1) (hQ : M.Fbar p2 ≤ M.qL)
    (hx : x ≤ M.Fbar p1) : yy M p1 p2 v x = -(p1 - p2) := by
  have hq := hM.qL_pos
  have h12 := Fbar_anti hM hp.le
  have hxq : x < M.qL := by
    rcases lt_or_ge x M.qL with h | h
    · exact h
    · have e : M.Fbar p2 = M.qL := by linarith
      have := Fbar_lt hM h2 hp (lt_b_of_Fbar_pos hM (by rw [e]; exact hq))
      linarith
  have e1 : avail M.qL x = 1 := by unfold avail; rw [if_neg (not_le.2 hq), if_pos hxq.le]
  have e2 : avail (max (M.qL - x) 0) (M.Fbar p2 - x) = 1 := by
    rw [max_eq_left (by linarith)]
    unfold avail; rw [if_neg (by linarith), if_pos (by linarith)]
  unfold yy delta; rw [e1, e2]; ring

/-- comparison data -/
structure Agg (M : Model) (p1 p2 : ℝ) {n : ℕ} (π : Fin n → ℝ) (b : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (B : ℝ → ℝ) : Prop where
  h2 : 0 ≤ p2
  hp : p2 < p1
  π0 : ∀ k, 0 ≤ π k
  π1 : ∑ k, π k = 1
  bm : ∀ k, Measurable (b k)
  b0 : ∀ k v, 0 ≤ b k v
  b1 : ∀ k v, b k v ≤ 1
  hx : ∀ k, x k = ∫ v, b k v ∂M.mu
  Bm : Measurable B
  B0 : ∀ v, 0 ≤ B v
  B1 : ∀ v, B v ≤ 1
  S1 : ∀ᵐ v ∂M.mu, v < p1 → B v = 0 ∧ ∀ k, π k * b k v = 0
  S2 : ∀ᵐ v ∂M.mu, M.pH * (p1 - p2) * B v ≤ M.pL * ∑ k, π k * (b k v * yy M p1 p2 v (x k))
  S3 : ∀ᵐ v ∂M.mu, p1 ≤ v → M.pL * ∑ k, π k * ((1 - b k v) * yy M p1 p2 v (x k)) ≤
        M.pH * (p1 - p2) * (1 - B v)

variable {p1 p2 : ℝ} {n : ℕ} {π : Fin n → ℝ} {b : Fin n → ℝ → ℝ} {x : Fin n → ℝ} {B : ℝ → ℝ}

lemma Agg.x0 (A : Agg M p1 p2 π b x B) (k) : 0 ≤ x k := by
  rw [A.hx]; exact integral_nonneg (A.b0 k)

lemma Agg.bi (hM : M.Standing) (A : Agg M p1 p2 π b x B) (k) : Integrable (b k) M.mu :=
  bdd_int hM (A.bm k) (A.b0 k) (A.b1 k)

lemma Agg.xle (hM : M.Standing) (A : Agg M p1 p2 π b x B) (k) (hk : 0 < π k) : x k ≤ M.Fbar p1 := by
  rw [← ind_mass, A.hx]
  apply integral_mono_ae (A.bi hM k) (indi hM _)
  filter_upwards [A.S1] with v hv
  rcases le_or_gt p1 v with h | h
  · rw [ind_of_le h]; exact A.b1 k v
  · rw [ind_of_lt h, (mul_eq_zero.1 ((hv h).2 k)).resolve_left hk.ne']

lemma feasible_top (hM : M.Standing) : feasible M p1 p2 (max p1 M.b) := by
  refine ⟨le_max_left _ _, fun h => ?_⟩
  rw [Fbar_of_ge hM (le_max_right _ _)] at h; exact absurd h (lt_irrefl _)

lemma caseA (hM : M.Standing) (A : Agg M p1 p2 π b x B) (hQ : M.Fbar p2 ≤ M.qL) :
    ∃ t, feasible M p1 p2 t ∧ M.pH * (p1 - p2) * (∫ v, B v ∂M.mu) + M.pL * (∑ k, π k * beta M p1 p2 (x k)) +
        M.pH * p2 * M.Fbar p2 ≤ J M p1 p2 t := by
  have hL := pL_pos hM
  have hP := hM.pH_pos
  have hd : 0 < p1 - p2 := by linarith [A.hp]
  refine ⟨max p1 M.b, feasible_top hM, ?_⟩
  rw [J_eq hM A.hp, Fbar_of_ge hM (le_max_right _ _)]
  have yk : ∀ k v, π k * yy M p1 p2 v (x k) = π k * -(p1 - p2) := by
    intro k v
    rcases eq_or_lt_of_le (A.π0 k) with h | h
    · rw [← h]; simp
    · rw [yy_scarce hM A.h2 A.hp hQ (A.xle hM k h)]
  have hz : ∀ᵐ v ∂M.mu, B v = 0 ∧ ∀ k, π k * b k v = 0 := by
    filter_upwards [A.S2] with v hv
    have e : ∑ k, π k * (b k v * yy M p1 p2 v (x k)) = -((p1 - p2) * ∑ k, π k * b k v) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by linear_combination b k v * yk k v
    rw [e] at hv
    have s0 : 0 ≤ ∑ k, π k * b k v := Finset.sum_nonneg fun k _ => mul_nonneg (A.π0 k) (A.b0 k v)
    have t1 : 0 ≤ M.pH * (p1 - p2) * B v := by have := A.B0 v; positivity
    have t2 : 0 ≤ M.pL * ((p1 - p2) * ∑ k, π k * b k v) := by positivity
    have z1 : M.pH * (p1 - p2) * B v = 0 := by linarith
    have z2 : M.pL * ((p1 - p2) * ∑ k, π k * b k v) = 0 := by linarith
    have z3 : ∑ k, π k * b k v = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 z2).resolve_left hL.ne')).resolve_left hd.ne'
    refine ⟨(mul_eq_zero.1 z1).resolve_left (by positivity), fun k => ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (A.π0 k) (A.b0 k v)).1 z3 k (Finset.mem_univ k)
  have iB : ∫ v, B v ∂M.mu = 0 := integral_eq_zero_of_ae (by filter_upwards [hz] with v hv using hv.1)
  have xk : ∀ k, π k * beta M p1 p2 (x k) = π k * beta M p1 p2 0 := by
    intro k
    rcases eq_or_lt_of_le (A.π0 k) with h | h
    · rw [← h]; simp
    · have : x k = 0 := by
        rw [A.hx]
        exact integral_eq_zero_of_ae (by
          filter_upwards [hz] with v hv using (mul_eq_zero.1 (hv.2 k)).resolve_left h.ne')
      rw [this]
  rw [iB, Finset.sum_congr rfl fun k _ => xk k, ← Finset.sum_mul, A.π1]
  have : 0 ≤ ∫ v, ind (max p1 M.b) v * GG M p1 p2 v 0 ∂M.mu :=
    integral_nonneg fun v => mul_nonneg (ind0 _ v) (GG_nonneg _ _ _ _)
  linarith

lemma beta_mono_low (hp : p2 < p1) {y z : ℝ} (hyz : y ≤ z) (hz : z ≤ M.qL) (hQ : M.qL ≤ M.Fbar p2) :
    beta M p1 p2 y ≤ beta M p1 p2 z := by
  rw [beta_low (hyz.trans hz) hQ, beta_low hz hQ]; nlinarith

lemma case2 (hM : M.Standing) (A : Agg M p1 p2 π b x B) (hQ : M.qL < M.Fbar p2) (hq1 : M.Fbar p1 < M.qL) :
    ∃ t, feasible M p1 p2 t ∧ M.pH * (p1 - p2) * (∫ v, B v ∂M.mu) + M.pL * (∑ k, π k * beta M p1 p2 (x k)) +
        M.pH * p2 * M.Fbar p2 ≤ J M p1 p2 t := by
  have hL := pL_pos hM
  have hP := hM.pH_pos
  have hq := hM.qL_pos
  have hd : 0 < p1 - p2 := by linarith [A.hp]
  have hne : (Finset.univ.filter fun k => 0 < π k).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ k, π k = 0 := Finset.sum_eq_zero fun k _ => by
      by_contra hk
      have : k ∈ (Finset.univ.filter fun k => 0 < π k) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ k, lt_of_le_of_ne (A.π0 k) (Ne.symm hk)⟩
      rw [h] at this; simp at this
    rw [A.π1] at this; exact one_ne_zero this
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ x hne
  have hm0 : 0 < π m := (Finset.mem_filter.1 hm).2
  have hmax' : ∀ k, 0 < π k → x k ≤ x m := fun k hk => hmax k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
  have xmq : x m < M.qL := (A.xle hM m hm0).trans_lt hq1
  have xm0 := A.x0 m
  set a := (M.qL - x m) / (M.Fbar p2 - x m) with ha
  obtain ⟨-, a1⟩ := aa_bounds xmq.le hQ
  have a0 : 0 < a := div_pos (by linarith) (by linarith)
  rw [← ha] at a1
  set v0 := (p1 - a * p2) / (1 - a) with hv0
  have hv0e : (1 - a) * v0 = p1 - a * p2 := by rw [hv0]; field_simp [show (1 - a) ≠ 0 by linarith]
  have yv : ∀ v, yy M p1 p2 v (x m) = (1 - a) * (v - v0) := by
    intro v; rw [yy_low hq xm0 xmq.le hQ, ← ha]; linear_combination hv0e
  have hv01 : p1 < v0 := by
    rw [hv0, lt_div_iff₀ (by linarith)]; nlinarith [A.hp]
  have ylek : ∀ k, 0 < π k → ∀ v, p2 ≤ v → yy M p1 p2 v (x k) ≤ yy M p1 p2 v (x m) := fun k hk v hv =>
    yy_mono_x hq (A.x0 k) (hmax' k hk) xmq.le hQ hv
  have hz : ∀ᵐ v ∂M.mu, v < v0 → B v = 0 ∧ ∀ k, π k * b k v = 0 := by
    filter_upwards [A.S1, A.S2] with v h1 h2 hv
    rcases lt_or_ge v p1 with h | h
    · exact h1 h
    have hyn : yy M p1 p2 v (x m) < 0 := by rw [yv]; nlinarith
    have tn : ∀ k, π k * (b k v * yy M p1 p2 v (x k)) ≤ 0 := by
      intro k
      rcases eq_or_lt_of_le (A.π0 k) with h' | h'
      · rw [← h']; simp
      · have := ylek k h' v (by linarith [A.hp])
        have := A.b0 k v
        exact mul_nonpos_of_nonneg_of_nonpos h'.le (mul_nonpos_of_nonneg_of_nonpos this (by linarith))
    have t1 : 0 ≤ M.pH * (p1 - p2) * B v := by have := A.B0 v; positivity
    have sn := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => tn k
    have sm := mul_nonpos_of_nonneg_of_nonpos hL.le sn
    have z1 : M.pH * (p1 - p2) * B v = 0 := by linarith
    have z2 := (mul_eq_zero.1 (show M.pL * ∑ k, π k * (b k v * yy M p1 p2 v (x k)) = 0 by linarith)).resolve_left hL.ne'
    refine ⟨(mul_eq_zero.1 z1).resolve_left (by positivity), fun k => ?_⟩
    have := (Finset.sum_eq_zero_iff_of_nonpos fun k _ => tn k).1 z2 k (Finset.mem_univ k)
    rcases eq_or_lt_of_le (A.π0 k) with h' | h'
    · rw [← h']; simp
    · have y0 := ylek k h' v (by linarith [A.hp])
      have : π k * b k v * yy M p1 p2 v (x k) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have xmF : x m ≤ M.Fbar v0 := by
    rw [← ind_mass, A.hx]
    apply integral_mono_ae (A.bi hM m) (indi hM _)
    filter_upwards [hz] with v hv
    rcases le_or_gt v0 v with h | h
    · rw [ind_of_le h]; exact A.b1 m v
    · rw [ind_of_lt h, (mul_eq_zero.1 ((hv h).2 m)).resolve_left hm0.ne']
  have xq : M.Fbar v0 < M.qL := (Fbar_anti hM hv01.le).trans_lt hq1
  have ymm : ∀ v, p2 ≤ v → yy M p1 p2 v (x m) ≤ yy M p1 p2 v (M.Fbar v0) := fun v hv =>
    yy_mono_x hq xm0 xmF xq.le hQ hv
  refine ⟨v0, ⟨hv01.le, fun _ => ?_⟩, ?_⟩
  · have := ymm v0 (by linarith [A.hp])
    rw [yv, sub_self, mul_zero] at this
    unfold yy at this; linarith
  · rw [J_eq hM A.hp, ← integral_const_mul]
    have I1 : ∫ v, M.pH * (p1 - p2) * B v ∂M.mu ≤ ∫ v, ind v0 v * GG M p1 p2 v (M.Fbar v0) ∂M.mu := by
      apply integral_mono_ae ((bdd_int hM A.Bm A.B0 A.B1).const_mul _) (iG_int hM A.hp _ _)
      filter_upwards [hz, A.S2] with v h1 h2
      rcases lt_or_ge v v0 with h | h
      · simp only [ind_of_lt h, (h1 h).1, mul_zero, zero_mul]; exact le_rfl
      · simp only [ind_of_le h, one_mul]
        refine le_max_of_le_left (le_min ?_ ?_)
        · refine h2.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
          have hvp : p2 ≤ v := by linarith [A.hp]
          have y0 : 0 ≤ yy M p1 p2 v (x m) := by
            rw [yv]; exact mul_nonneg (by linarith) (by linarith)
          have y1 := ymm v hvp
          calc _ ≤ ∑ k, π k * yy M p1 p2 v (M.Fbar v0) := by
                apply Finset.sum_le_sum; intro k _
                rcases eq_or_lt_of_le (A.π0 k) with h' | h'
                · rw [← h']; simp
                · apply mul_le_mul_of_nonneg_left _ h'.le
                  have := ylek k h' v hvp
                  calc _ ≤ b k v * yy M p1 p2 v (M.Fbar v0) :=
                        mul_le_mul_of_nonneg_left (this.trans y1) (A.b0 k v)
                    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (A.b1 k v) (y0.trans y1)
                    _ = _ := one_mul _
            _ = _ := by rw [← Finset.sum_mul, A.π1, one_mul]
        · exact mul_le_of_le_one_right (by positivity) (A.B1 v)
    have I2 : ∑ k, π k * beta M p1 p2 (x k) ≤ beta M p1 p2 (M.Fbar v0) := by
      calc _ ≤ ∑ k, π k * beta M p1 p2 (M.Fbar v0) := by
            apply Finset.sum_le_sum; intro k _
            rcases eq_or_lt_of_le (A.π0 k) with h' | h'
            · rw [← h']; simp
            · exact mul_le_mul_of_nonneg_left (beta_mono_low A.hp ((hmax' k h').trans xmF) xq.le hQ.le) h'.le
        _ = _ := by rw [← Finset.sum_mul, A.π1, one_mul]
    have := mul_le_mul_of_nonneg_left I2 hL.le
    linarith

end pure
end PersuadeEarly.Private
namespace PersuadeEarly.Private

section case1
variable {M : Model}
variable {p1 p2 : ℝ} {n : ℕ} {π : Fin n → ℝ} {b : Fin n → ℝ → ℝ} {x : Fin n → ℝ} {B : ℝ → ℝ}

/-- the dual threshold -/
noncomputable def vb (M : Model) (p1 p2 t : ℝ) : ℝ := p1 + M.pH * (p1 - p2) * M.Fbar t / (M.pL * M.qL)

noncomputable def WW (M : Model) (p1 u : ℝ) : ℝ := mm M u - p1 * M.Fbar u

lemma WW_le (hM : M.Standing) (p1 u : ℝ) : WW M p1 u ≤ WW M p1 p1 := by
  have := top_le hM (indm u) (ind0 u) (ind1 u) p1
  rw [ind_mass] at this
  exact this

lemma exists_t (hM : M.Standing) (_h2 : 0 ≤ p2) (hp : p2 < p1) (hq1 : M.qL ≤ M.Fbar p1) :
    ∃ t, p1 ≤ t ∧ t ≤ M.FbarInv M.qL ∧ t ≤ vb M p1 p2 t ∧
      M.Fbar t * (t - p1) ≤ WW M p1 t - WW M p1 (vb M p1 p2 t) ∧
      (M.Fbar t * (t - p1) = WW M p1 t - WW M p1 (vb M p1 p2 t) ∨ M.Fbar t = M.qL) := by
  have hL := pL_pos hM
  have hP := hM.pH_pos
  have hq := hM.qL_pos
  have hd : 0 < p1 - p2 := by linarith
  obtain ⟨hI, he⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  set pq := M.FbarInv M.qL with hpq
  have hpp : p1 ≤ pq := by
    by_contra h; push Not at h
    have := Fbar_lt hM hI.1 h hI.2
    linarith
  have Fc := Fbar_cont hM
  have Wc : Continuous (WW M p1) := (mm_cont hM).sub (continuous_const.mul Fc)
  have vc : Continuous (vb M p1 p2) := by unfold vb; fun_prop
  set S : ℝ → ℝ := fun t => M.Fbar t * (t - p1) - WW M p1 t + WW M p1 (max t (vb M p1 p2 t)) with hS
  have Sc : Continuous S := by
    apply Continuous.add
    · exact (Fc.mul (continuous_id.sub continuous_const)).sub Wc
    · exact Wc.comp (continuous_id.max vc)
  have main : ∃ t ∈ Icc p1 pq, S t ≤ 0 ∧ (S t = 0 ∨ t = pq) := by
    by_cases h : S pq ≤ 0
    · exact ⟨pq, ⟨hpp, le_rfl⟩, h, Or.inr rfl⟩
    · have h1 : S p1 ≤ 0 := by
        simp only [hS, sub_self, mul_zero]; linarith [WW_le hM p1 (max p1 (vb M p1 p2 p1))]
      obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hpp Sc.continuousOn ⟨h1, (not_le.1 h).le⟩
      exact ⟨t, ht, hz.le, Or.inl hz⟩
  obtain ⟨t, ht, h1, h3⟩ := main
  have Fq : M.qL ≤ M.Fbar t := by rw [← he]; exact Fbar_anti hM ht.2
  have hv : p1 < vb M p1 p2 t := by
    unfold vb; have : 0 < M.Fbar t := by linarith
    have : 0 < M.pH * (p1 - p2) * M.Fbar t / (M.pL * M.qL) := by positivity
    linarith
  have htv : t ≤ vb M p1 p2 t := by
    by_contra h; push Not at h
    simp only [hS] at h1
    rw [max_eq_left h.le] at h1
    have : 0 < M.Fbar t * (t - p1) := mul_pos (by linarith) (by linarith)
    linarith
  simp only [hS] at h1 h3
  rw [max_eq_right htv] at h1 h3
  refine ⟨t, ht.1, ht.2, htv, by linarith, ?_⟩
  rcases h3 with h | h
  · left; linarith
  · right; rw [h, he]

lemma J_dual (hM : M.Standing) (hp : p2 < p1) {t : ℝ} (ht : p1 ≤ t) (hF : M.qL ≤ M.Fbar t)
    (htv : t ≤ vb M p1 p2 t) (hx2 : M.Fbar t ≤ M.Fbar p2) :
    J M p1 p2 t = M.pL * (M.qL / M.Fbar t * (WW M p1 t - WW M p1 (vb M p1 p2 t)) + p1 * M.qL) +
      M.pH * (p1 - p2) * M.Fbar (vb M p1 p2 t) + M.pH * p2 * M.Fbar p2 := by
  have hL := pL_pos hM
  have hP := hM.pH_pos
  have hq := hM.qL_pos
  have hd : 0 < p1 - p2 := by linarith
  have hF0 : 0 < M.Fbar t := by linarith
  set r := M.qL / M.Fbar t with hr
  have hr0 : 0 < r := by positivity
  rw [J_eq hM hp, beta_high hF hx2]
  set w := vb M p1 p2 t with hw
  have hwe : M.pL * r * (w - p1) = M.pH * (p1 - p2) := by
    rw [hw, hr]; unfold vb; field_simp; ring
  have e : ∫ v, ind t v * GG M p1 p2 v (M.Fbar t) ∂M.mu =
      ∫ v, ((ind t v * (M.pL * r * v + -(M.pL * r * p1)) - ind w v * (M.pL * r * v + -(M.pL * r * p1))) +
        M.pH * (p1 - p2) * ind w v) ∂M.mu := by
    congr 1; funext v
    unfold GG
    rw [yy_high hq hF, ← hr]
    have hy : M.pL * ((v - p1) * r) - M.pH * (p1 - p2) = M.pL * r * (v - w) := by
      rw [← hwe]; ring
    have hLr : 0 < M.pL * r := by positivity
    rcases lt_or_ge v t with h | h
    · rw [ind_of_lt h, ind_of_lt (h.trans_le htv)]; ring
    · have h0 : 0 ≤ M.pL * ((v - p1) * r) := by
        have : 0 ≤ v - p1 := by linarith
        positivity
      rw [ind_of_le h]
      rcases lt_or_ge v w with h' | h'
      · have : M.pL * r * (v - w) < 0 := mul_neg_of_pos_of_neg hLr (by linarith)
        rw [ind_of_lt h', min_eq_left (by linarith), max_eq_left h0]; ring
      · have : 0 ≤ M.pL * r * (v - w) := mul_nonneg hLr.le (by linarith)
        rw [ind_of_le h', min_eq_right (by linarith), max_eq_left (by positivity)]; ring
  have a1 := aff_int hM (indm t) (ind0 t) (ind1 t) (M.pL * r) (-(M.pL * r * p1))
  have a2 := aff_int hM (indm w) (ind0 w) (ind1 w) (M.pL * r) (-(M.pL * r * p1))
  have a3 : Integrable (fun v => ind t v * (M.pL * r * v + -(M.pL * r * p1)) - ind w v * (M.pL * r * v + -(M.pL * r * p1))) M.mu :=
    a1.sub a2
  rw [e, integral_add a3 ((indi hM w).const_mul _), integral_sub a1 a2, integral_const_mul,
    aff_eq hM (indm t) (ind0 t) (ind1 t), aff_eq hM (indm w) (ind0 w) (ind1 w), ind_mass, ind_mass]
  unfold WW mm; ring

lemma case1 (hM : M.Standing) (A : Agg M p1 p2 π b x B) (hQ : M.qL < M.Fbar p2) (hq1 : M.qL ≤ M.Fbar p1) :
    ∃ t, feasible M p1 p2 t ∧ M.pH * (p1 - p2) * (∫ v, B v ∂M.mu) + M.pL * (∑ k, π k * beta M p1 p2 (x k)) +
        M.pH * p2 * M.Fbar p2 ≤ J M p1 p2 t := by
  have hL := pL_pos hM
  have hP := hM.pH_pos
  have hq := hM.qL_pos
  have hd : 0 < p1 - p2 := by linarith [A.hp]
  obtain ⟨hI, he⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := exists_t hM A.h2 A.hp hq1
  have hF : M.qL ≤ M.Fbar t := by rw [← he]; exact Fbar_anti hM h2
  have hF0 : 0 < M.Fbar t := by linarith
  have hx2 : M.Fbar t ≤ M.Fbar p2 := Fbar_anti hM (by linarith [A.hp])
  refine ⟨t, ⟨h1, fun _ => ?_⟩, ?_⟩
  · have := yy_high (M := M) (p1 := p1) (p2 := p2) (v := t) hq hF
    have h : 0 ≤ (t - p1) * (M.qL / M.Fbar t) := mul_nonneg (by linarith) (by positivity)
    rw [← this] at h; unfold yy at h; linarith
  rw [J_dual hM A.hp h1 hF h3 hx2]
  set w := vb M p1 p2 t with hw
  have hw1 : p1 ≤ w := h1.trans h3
  set E := WW M p1 t - WW M p1 w with hE
  -- high case
  have hi : ∀ g : ℝ → ℝ, Measurable g → (∀ v, 0 ≤ g v) → (∀ v, g v ≤ 1) → M.qL ≤ ∫ v, g v ∂M.mu →
      M.qL / (∫ v, g v ∂M.mu) * ((∫ v, g v * v ∂M.mu) - p1 * (∫ v, g v ∂M.mu) - WW M p1 w) ≤
        M.qL / M.Fbar t * E := by
    intro g gm g0 g1 hg
    have T := top_le hM gm g0 g1 t
    set X := ∫ v, g v ∂M.mu
    set m := ∫ v, g v * v ∂M.mu
    have hX : 0 < X := by linarith
    have hN : m - p1 * X - WW M p1 w ≤ E + (t - p1) * (X - M.Fbar t) := by
      rw [hE]; unfold WW; linarith
    have key : M.Fbar t * (m - p1 * X - WW M p1 w) ≤ X * E := by
      have := mul_le_mul_of_nonneg_left hN hF0.le
      have k2 : M.Fbar t * ((t - p1) * (X - M.Fbar t)) ≤ E * (X - M.Fbar t) := by
        rcases h5 with h | h
        · rw [← h]; exact le_of_eq (by ring)
        · have : 0 ≤ X - M.Fbar t := by linarith
          have := mul_le_mul_of_nonneg_right h4 this
          linarith
      linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hX hF0]
    have := mul_le_mul_of_nonneg_left key hq.le
    linarith
  -- per index bound
  have per : ∀ k, 0 < π k → (∫ v, b k v * yy M p1 p2 v (x k) ∂M.mu) -
      (∫ v, ind w v * yy M p1 p2 v (x k) ∂M.mu) + beta M p1 p2 (x k) ≤ M.qL / M.Fbar t * E + p1 * M.qL := by
    intro k hk
    have xF := (A.xle hM k hk).trans (Fbar_anti hM A.hp.le)
    have ex := A.hx k
    rcases le_or_gt M.qL (x k) with h | h
    · have := hi (b k) (A.bm k) (A.b0 k) (A.b1 k) (by rw [← ex]; exact h)
      rw [← ex] at this
      have e1 : ∀ v, yy M p1 p2 v (x k) = (M.qL / x k) * v + -(M.qL / x k * p1) := by
        intro v; rw [yy_high hq h]; ring
      simp only [e1]
      rw [aff_eq hM (A.bm k) (A.b0 k) (A.b1 k), aff_eq hM (indm w) (ind0 w) (ind1 w), ind_mass, ← ex,
        beta_high h xF]
      unfold WW mm at this
      linarith
    · have x0 := A.x0 k
      obtain ⟨a0, a1⟩ := aa_bounds h.le hQ
      set a := (M.qL - x k) / (M.Fbar p2 - x k) with ha
      have hae : a * (M.Fbar p2 - x k) = M.qL - x k := by
        rw [ha]; field_simp [show M.Fbar p2 - x k ≠ 0 by linarith]
      have e1 : ∀ v, yy M p1 p2 v (x k) = (1 - a) * v + (a * p2 - p1) := by
        intro v; rw [yy_low hq x0 h.le hQ, ← ha]; ring
      simp only [e1]
      rw [aff_eq hM (A.bm k) (A.b0 k) (A.b1 k), aff_eq hM (indm w) (ind0 w) (ind1 w), ind_mass, ← ex,
        beta_low h.le hQ.le]
      have H := hi (ind (M.FbarInv M.qL)) (indm _) (ind0 _) (ind1 _) (by rw [ind_mass, he])
      rw [ind_mass, he, div_self hq.ne', one_mul] at H
      -- weight (1-a) b + a ind p2
      have gm : Measurable (fun v => (1 - a) * b k v + a * ind p2 v) :=
        ((A.bm k).const_mul _).add ((indm p2).const_mul _)
      have T := top_le hM gm
        (fun v => add_nonneg (mul_nonneg (by linarith) (A.b0 k v)) (mul_nonneg a0 (ind0 _ v)))
        (fun v => by nlinarith [A.b1 k v, ind1 p2 v]) (M.FbarInv M.qL)
      have T1 : ∫ v, ((1 - a) * b k v + a * ind p2 v) ∂M.mu = M.qL := by
        rw [integral_add ((A.bi hM k).const_mul _) ((indi hM p2).const_mul _), integral_const_mul,
          integral_const_mul, ind_mass, ← ex]; linarith
      have T2 : ∫ v, ((1 - a) * b k v + a * ind p2 v) * v ∂M.mu = (1 - a) * (∫ v, b k v * v ∂M.mu) + a * mm M p2 := by
        unfold mm
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add
          ((wv_int hM (A.bm k) (A.b0 k) (A.b1 k)).const_mul _) ((wv_int hM (indm p2) (ind0 p2) (ind1 p2)).const_mul _)]
        congr 1; funext v; ring
      rw [T1, T2, he] at T
      have T3 := top_le hM (indm w) (ind0 w) (ind1 w) p2
      rw [ind_mass] at T3
      have T4 := mul_le_mul_of_nonneg_left T3 a0
      unfold WW at H
      change mm M _ - _ - _ ≤ _ at H
      change _ * (mm M w - _) ≤ _ at T4
      change _ - ((1 - a) * mm M w + _) + _ ≤ _
      linear_combination T + H + T4 - p2 * hae
  -- pointwise dual bound
  have pw : ∀ᵐ v ∂M.mu, M.pH * (p1 - p2) * B v ≤ M.pL * (∑ k, π k * (b k v * yy M p1 p2 v (x k) - ind w v * yy M p1 p2 v (x k)))
      + M.pH * (p1 - p2) * ind w v := by
    filter_upwards [A.S2, A.S3] with v s2 s3
    rcases lt_or_ge v w with h | h
    · simpa [ind_of_lt h] using s2
    · have s3 := s3 (hw1.trans h)
      rw [ind_of_le h]
      have : ∑ k, π k * (b k v * yy M p1 p2 v (x k) - 1 * yy M p1 p2 v (x k)) =
          -∑ k, π k * ((1 - b k v) * yy M p1 p2 v (x k)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; linarith
  have ib : ∀ k, Integrable (fun v => b k v * yy M p1 p2 v (x k)) M.mu := fun k => by
    simp only [yy_aff]; exact aff_int hM (A.bm k) (A.b0 k) (A.b1 k) _ _
  have iw : ∀ k, Integrable (fun v => ind w v * yy M p1 p2 v (x k)) M.mu := fun k => by
    simp only [yy_aff]; exact aff_int hM (indm w) (ind0 w) (ind1 w) _ _
  have ibw : ∀ k, Integrable (fun v => π k * (b k v * yy M p1 p2 v (x k) - ind w v * yy M p1 p2 v (x k))) M.mu :=
    fun k => ((ib k).sub (iw k)).const_mul _
  have is : Integrable (fun v => ∑ k, π k * (b k v * yy M p1 p2 v (x k) - ind w v * yy M p1 p2 v (x k))) M.mu :=
    integrable_finsetSum _ fun k _ => ((ib k).sub (iw k)).const_mul _
  have I := integral_mono_ae ((bdd_int hM A.Bm A.B0 A.B1).const_mul _)
    ((is.const_mul M.pL).add ((indi hM w).const_mul _)) pw
  simp only [Pi.add_apply] at I
  rw [integral_add (is.const_mul _) ((indi hM w).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, ind_mass, integral_finsetSum _ (fun k _ => ibw k)] at I
  have s : (∑ k, ∫ v, π k * (b k v * yy M p1 p2 v (x k) - ind w v * yy M p1 p2 v (x k)) ∂M.mu) +
      ∑ k, π k * beta M p1 p2 (x k) ≤ M.qL / M.Fbar t * E + p1 * M.qL := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ k, π k * (M.qL / M.Fbar t * E + p1 * M.qL) := by
          apply Finset.sum_le_sum; intro k _
          rw [integral_const_mul, integral_sub (ib k) (iw k), ← mul_add]
          rcases eq_or_lt_of_le (A.π0 k) with h' | h'
          · rw [← h']; simp
          · exact mul_le_mul_of_nonneg_left (per k h') h'.le
      _ = _ := by rw [← Finset.sum_mul, A.π1, one_mul]
  have := mul_le_mul_of_nonneg_left s hL.le
  linarith

/-- every obedient mechanism is dominated by a threshold -/
theorem dominated {n : ℕ} (hM : M.Standing) (N : Mech M n) (hV : N.Valid) (hO : N.Obedient) (hp : N.p2 < N.p1) :
    ∃ t, feasible M N.p1 N.p2 t ∧ N.revenue ≤ J M N.p1 N.p2 t := by
  obtain ⟨B, Bm, B0, B1, hR, S1, S2, S3⟩ := reduce hM N hV hO hp
  have A : Agg M N.p1 N.p2 N.piL N.buyL N.D1L B := {
    h2 := hV.p2_nonneg
    hp := hp
    π0 := hV.piL_nonneg
    π1 := hV.piL_sum
    bm := hV.buyL_meas
    b0 := hV.buyL_nonneg
    b1 := fun k v => by linarith [hV.sumL_le_one k v, hV.waitL_nonneg k v]
    hx := fun k => rfl
    Bm := Bm
    B0 := B0
    B1 := B1
    S1 := S1
    S2 := S2
    S3 := S3 }
  rcases le_or_gt (M.Fbar N.p2) M.qL with hQ | hQ
  · obtain ⟨t, h1, h2⟩ := caseA hM A hQ; exact ⟨t, h1, hR.trans h2⟩
  · rcases lt_or_ge (M.Fbar N.p1) M.qL with h | h
    · obtain ⟨t, h1, h2⟩ := case2 hM A hQ h; exact ⟨t, h1, hR.trans h2⟩
    · obtain ⟨t, h1, h2⟩ := case1 hM A hQ h; exact ⟨t, h1, hR.trans h2⟩

end case1
end PersuadeEarly.Private
namespace PersuadeEarly.Private

section tm
variable {M : Model} {p1 p2 : ℝ}

lemma yy_mono_v (hM : M.Standing) {x v v' : ℝ} (hx : 0 ≤ x) (hxQ : x ≤ M.Fbar p2) (h : v ≤ v') :
    yy M p1 p2 v x ≤ yy M p1 p2 v' x := by
  rw [yy_aff, yy_aff]
  have := alpha21 hM.qL_pos hx (show 0 ≤ M.Fbar p2 - x by linarith)
  unfold alpha1 alpha2 at this
  have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 this)
  linarith

lemma beta_mono (hp : p2 < p1) {y z : ℝ} (hyz : y ≤ z) (hz : z ≤ M.Fbar p2) (hQ : M.qL ≤ M.Fbar p2) :
    beta M p1 p2 y ≤ beta M p1 p2 z := by
  rcases le_total z M.qL with h | h
  · exact beta_mono_low hp hyz h hQ
  · rcases le_total y M.qL with h' | h'
    · rw [beta_low h' hQ, beta_high h hz]; nlinarith
    · rw [beta_high h' (hyz.trans hz), beta_high h hz]

lemma cap (hM : M.Standing) (h2 : 0 ≤ p2) (hp : p2 < p1) {ts : ℝ} (hf : feasible M p1 p2 ts)
    (hopt : ∀ t, feasible M p1 p2 t → J M p1 p2 t ≤ J M p1 p2 ts) {v : ℝ} (hv2 : p2 ≤ v) (hvt : v < ts)
    (hvb : v < M.b) : M.pL * yy M p1 p2 v (M.Fbar ts) ≤ M.pH * (p1 - p2) := by
  by_contra hc; push Not at hc
  have hL := pL_pos hM
  have hP := hM.pH_pos
  have hq := hM.qL_pos
  have hd : 0 < p1 - p2 := by linarith
  have hPd : 0 < M.pH * (p1 - p2) := by positivity
  have x1 : M.Fbar ts ≤ M.Fbar p1 := Fbar_anti hM hf.1
  have x0 := Fbar_nonneg M ts
  have hQ : M.qL < M.Fbar p2 := by
    by_contra h
    rw [yy_scarce hM h2 hp (not_lt.1 h) x1] at hc
    nlinarith
  have hv1 : p1 < v := by
    by_contra h; push Not at h
    have a1 : 0 ≤ avail M.qL (M.Fbar ts) := avail_nonneg x0
    have a2 : 0 ≤ avail (max (M.qL - M.Fbar ts) 0) (M.Fbar p2 - M.Fbar ts) :=
      avail_nonneg (by linarith [Fbar_anti hM hp.le])
    have : yy M p1 p2 v (M.Fbar ts) ≤ 0 := by unfold yy delta; nlinarith
    nlinarith
  have hFp : M.Fbar p1 < M.Fbar p2 := Fbar_lt hM h2 hp (lt_b_of_Fbar_pos hM (hq.trans hQ))
  set s := min ts M.b with hs
  have hvs : v < s := lt_min hvt hvb
  have hFs : M.Fbar s = M.Fbar ts := by
    rcases le_total ts M.b with h | h
    · rw [hs, min_eq_left h]
    · rw [hs, min_eq_right h, Fbar_b hM, Fbar_of_ge hM h]
  have form : ∀ x, x < M.Fbar p2 → yy M p1 p2 v x =
      (v - p1) * (M.qL / max x M.qL) - (v - p2) * (max (M.qL - x) 0 / (M.Fbar p2 - x)) := by
    intro x hx
    rcases le_total x M.qL with h | h
    · have e1 : avail M.qL x = 1 := by unfold avail; rw [if_neg (not_le.2 hq), if_pos h]
      have e2 : avail (max (M.qL - x) 0) (M.Fbar p2 - x) = (M.qL - x) / (M.Fbar p2 - x) := by
        rw [max_eq_left (by linarith)]
        unfold avail
        split_ifs with h1 h2
        · have : M.qL - x = 0 := by linarith
          rw [this, zero_div]
        · linarith
        · rfl
      unfold yy delta
      rw [e1, e2, max_eq_right h, div_self hq.ne', max_eq_left (show 0 ≤ M.qL - x by linarith)]; ring
    · rw [yy_high hq h, max_eq_left h, max_eq_right (by linarith)]; ring
  have Fc := Fbar_cont hM
  have cont : ContinuousAt (fun t => M.pL * ((v - p1) * (M.qL / max (M.Fbar t) M.qL) -
      (v - p2) * (max (M.qL - M.Fbar t) 0 / (M.Fbar p2 - M.Fbar t)))) s := by
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.sub
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.div continuousAt_const (Fc.max continuous_const).continuousAt
      exact (lt_max_of_lt_right hq).ne'
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.div ((continuous_const.sub Fc).max continuous_const).continuousAt
        (continuous_const.sub Fc).continuousAt
      show M.Fbar p2 - M.Fbar s ≠ 0
      rw [hFs]; linarith
  have ev := cont.eventually (lt_mem_nhds (a := M.pH * (p1 - p2)) (by
    beta_reduce
    rw [hFs, ← form _ (by linarith)]; exact hc))
  have ev2 := (ev.filter_mono (nhdsWithin_le_nhds (s := Iio s))).and (Ioo_mem_nhdsLT hvs)
  obtain ⟨t, ht1, ht2⟩ := ev2.exists
  have htb : t < M.b := ht2.2.trans_le (min_le_right _ _)
  have hp1t : p1 ≤ t := (hv1.trans ht2.1).le
  have xt : M.Fbar t < M.Fbar p2 := (Fbar_anti hM hp1t).trans_lt hFp
  rw [← form _ xt] at ht1
  have hb : ∀ w, t ≤ w → M.pH * (p1 - p2) < M.pL * yy M p1 p2 w (M.Fbar t) := fun w hw =>
    ht1.trans_le (mul_le_mul_of_nonneg_left (yy_mono_v hM (Fbar_nonneg M t) xt.le (ht2.1.le.trans hw)) hL.le)
  have hft : feasible M p1 p2 t := by
    refine ⟨hp1t, fun _ => ?_⟩
    have := hb t le_rfl
    have : 0 < yy M p1 p2 t (M.Fbar t) := by
      by_contra h; push Not at h; nlinarith
    unfold yy at this; linarith
  have hJ := hopt t hft
  have Fst : M.Fbar ts < M.Fbar t := by
    rw [← hFs]; exact Fbar_lt hM (h2.trans (hp.le.trans hp1t)) ht2.2 htb
  have i1 : ∫ w, ind t w * GG M p1 p2 w (M.Fbar t) ∂M.mu = M.pH * (p1 - p2) * M.Fbar t := by
    refine Eq.trans (b := ∫ w, M.pH * (p1 - p2) * ind t w ∂M.mu) ?_ (by rw [integral_const_mul, ind_mass])
    congr 1; funext w
    rcases le_or_gt t w with h | h
    · unfold GG; rw [min_eq_right (hb w h).le, max_eq_left hPd.le]; ring
    · rw [ind_of_lt h]; ring
  have i2 : ∫ w, ind ts w * GG M p1 p2 w (M.Fbar ts) ∂M.mu ≤ M.pH * (p1 - p2) * M.Fbar ts := by
    rw [← ind_mass, ← integral_const_mul]
    apply integral_mono (iG_int hM hp _ _) ((indi hM ts).const_mul _)
    intro w
    show ind ts w * _ ≤ _ * ind ts w
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (GG_le hM hp _ _) (ind0 _ _)
  rw [J_eq hM hp, J_eq hM hp, i1] at hJ
  have b1 := mul_le_mul_of_nonneg_left (beta_mono hp Fst.le xt.le hQ.le) hL.le
  have := mul_lt_mul_of_pos_left Fst hPd
  linarith

lemma gH_meas (t : ℝ) : Measurable (gH M p1 p2 t) := by
  have := yy_meas (M := M) p1 p2 (M.Fbar t)
  change Measurable (fun v => max (min (M.pL / M.pH * (yy M p1 p2 v (M.Fbar t)) / (p1 - p2)) 1) 0)
  fun_prop

lemma gH0 (t v : ℝ) : 0 ≤ gH M p1 p2 t v := le_max_right _ _
lemma gH1 (t v : ℝ) : gH M p1 p2 t v ≤ 1 := max_le (min_le_right _ _) zero_le_one

lemma tMech_valid (h2 : 0 ≤ p2) (hp : p2 < p1) (t : ℝ) : (tMech M p1 p2 t).Valid := by
  constructor
  · exact h2.trans hp.le
  · exact h2
  · intro k; exact zero_le_one
  · intro k; exact zero_le_one
  · simp [tMech]
  · simp [tMech]
  · intro k; exact Measurable.ite measurableSet_Ici (gH_meas t) measurable_const
  · intro k; exact ind_meas t
  · intro k; exact Measurable.ite measurableSet_Ici (measurable_const.sub (gH_meas t)) (ind_meas p2)
  · intro k; exact Measurable.ite measurableSet_Ici measurable_const (ind_meas p2)
  all_goals
    intro k v
    have g0 := gH0 (M := M) (p1 := p1) (p2 := p2) t v
    have g1 := gH1 (M := M) (p1 := p1) (p2 := p2) t v
    simp only [tMech]
    split_ifs <;> linarith

lemma tMech_D (hM : M.Standing) (hp : p2 < p1) {t : ℝ} (ht : p1 ≤ t) (k : Fin 1) :
    (tMech M p1 p2 t).D1L k = M.Fbar t ∧ (tMech M p1 p2 t).D2L k = M.Fbar p2 - M.Fbar t ∧
    (tMech M p1 p2 t).D1H k = (∫ v in Ici t, gH M p1 p2 t v ∂M.mu) ∧
    (tMech M p1 p2 t).D2H k = M.Fbar p2 - (∫ v in Ici t, gH M p1 p2 t v ∂M.mu) ∧
    0 ≤ (∫ v in Ici t, gH M p1 p2 t v ∂M.mu) ∧ (∫ v in Ici t, gH M p1 p2 t v ∂M.mu) ≤ M.Fbar t := by
  have e1 : (∫ v in Ici t, gH M p1 p2 t v ∂M.mu) = ∫ v, ind t v * gH M p1 p2 t v ∂M.mu := by
    rw [← integral_indicator measurableSet_Ici]
    congr 1; funext v
    by_cases h : t ≤ v
    · rw [indicator_of_mem (mem_Ici.2 h), ind_of_le h, one_mul]
    · rw [indicator_of_notMem (by simpa using h), ind_of_lt (not_le.1 h), zero_mul]
  have i1 : Integrable (fun v => ind t v * gH M p1 p2 t v) M.mu :=
    bdd_int hM ((indm t).mul (gH_meas t)) (fun v => mul_nonneg (ind0 _ _) (gH0 _ _))
      (fun v => mul_le_one₀ (ind1 _ _) (gH0 _ _) (gH1 _ _))
  refine ⟨mass_Ici M t, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ind_mass, ← ind_mass, ← integral_sub (indi hM _) (indi hM _)]
    unfold Mech.D2L; congr 1; funext v
    simp only [tMech, ind]
    split_ifs <;> linarith
  · rw [e1]; unfold Mech.D1H; congr 1; funext v
    simp only [tMech, ind]
    split_ifs <;> ring
  · rw [e1, ← ind_mass, ← integral_sub (indi hM _) i1]
    unfold Mech.D2H; congr 1; funext v
    simp only [tMech, ind]
    split_ifs <;> linarith
  · rw [e1]; exact integral_nonneg fun v => mul_nonneg (ind0 _ _) (gH0 _ _)
  · rw [e1, ← ind_mass]
    exact integral_mono i1 (indi hM _) fun v => mul_le_of_le_one_right (ind0 _ _) (gH1 _ _)

lemma tMech_rev (hM : M.Standing) (hp : p2 < p1) {t : ℝ} (ht : p1 ≤ t) :
    (tMech M p1 p2 t).revenue = J M p1 p2 t := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := tMech_D hM hp ht 0
  unfold Mech.revenue
  rw [Fin.sum_univ_one, Fin.sum_univ_one, d1, d2, d3, d4]
  have q1 := Fbar_le_one hM t
  have q2 := Fbar_le_one hM p2
  unfold J beta sales
  simp only [tMech]
  set BB := ∫ v in Ici t, gH M p1 p2 t v ∂M.mu
  rw [min_eq_left (show BB ≤ 1 by linarith), max_eq_left (show 0 ≤ 1 - BB by linarith),
    min_eq_left (show M.Fbar p2 - BB ≤ 1 - BB by linarith)]
  ring

set_option maxHeartbeats 1000000 in
lemma tMech_ob (hM : M.Standing) (h2 : 0 ≤ p2) (hp : p2 < p1) {ts : ℝ} (hf : feasible M p1 p2 ts)
    (hopt : ∀ t, feasible M p1 p2 t → J M p1 p2 t ≤ J M p1 p2 ts) : (tMech M p1 p2 ts).Obedient := by
  have hL := pL_pos hM
  have hP := hM.pH_pos
  have hq := hM.qL_pos
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := tMech_D hM hp hf.1 0
  have x1 : M.Fbar ts ≤ M.Fbar p1 := Fbar_anti hM hf.1
  have x0 := Fbar_nonneg M ts
  have x2 : M.Fbar p1 ≤ M.Fbar p2 := Fbar_anti hM hp.le
  have F1 : M.Fbar p1 < 1 := Fbar_lt_one hM (h2.trans_lt hp)
  have q2 := Fbar_le_one hM p2
  set BB := ∫ v in Ici ts, gH M p1 p2 ts v ∂M.mu
  have a1 : (tMech M p1 p2 ts).a1H 0 = 1 := by
    unfold Mech.a1H alpha1 avail; rw [d3, if_neg (by norm_num), if_pos (by linarith)]
  have a2 : (tMech M p1 p2 ts).a2H 0 = 1 := by
    unfold Mech.a2H alpha2 avail
    rw [d3, d4, max_eq_left (by linarith), if_neg (by linarith), if_pos (by linarith)]
  have a3 : (tMech M p1 p2 ts).a1L 0 = avail M.qL (M.Fbar ts) := by unfold Mech.a1L alpha1; rw [d1]
  have a4 : (tMech M p1 p2 ts).a2L 0 = avail (max (M.qL - M.Fbar ts) 0) (M.Fbar p2 - M.Fbar ts) := by
    unfold Mech.a2L alpha2; rw [d1, d2]
  have c1 : 0 ≤ avail M.qL (M.Fbar ts) := avail_nonneg x0
  have c2 : 0 ≤ avail (max (M.qL - M.Fbar ts) 0) (M.Fbar p2 - M.Fbar ts) := avail_nonneg (by linarith)
  unfold Mech.Obedient Mech.ObedientOn
  filter_upwards [mu_ae_Ioo M] with v hv
  simp only [Mech.wsum, Fin.sum_univ_one, a1, a2, a3, a4, Mech.noH, Mech.noL]
  have hy : yy M p1 p2 v (M.Fbar ts) = (v - p1) * avail M.qL (M.Fbar ts) -
      (v - p2) * avail (max (M.qL - M.Fbar ts) 0) (M.Fbar p2 - M.Fbar ts) := by unfold yy delta; ring
  simp only [tMech]
  have gm := gH_mul hM hp ts v
  have g0 := gH0 (M := M) (p1 := p1) (p2 := p2) ts v
  have g1 := gH1 (M := M) (p1 := p1) (p2 := p2) ts v
  set A1 := avail M.qL (M.Fbar ts)
  set A2 := avail (max (M.qL - M.Fbar ts) 0) (M.Fbar p2 - M.Fbar ts)
  set g := gH M p1 p2 ts v
  by_cases h : ts ≤ v
  · simp only [if_pos h]
    have xp : 0 < M.Fbar ts := Fbar_pos hM (h.trans_lt hv.2)
    have y0 : 0 ≤ yy M p1 p2 v (M.Fbar ts) := by
      have k1 := hf.2 xp
      have k2 := yy_mono_v (p1 := p1) hM x0 (x1.trans x2) h
      have : 0 ≤ yy M p1 p2 ts (M.Fbar ts) := by unfold yy; linarith
      linarith
    have hvp : 0 ≤ v - p1 := by linarith [hf.1]
    have hvp2 : 0 ≤ v - p2 := by linarith
    have k3 : GG M p1 p2 v (M.Fbar ts) ≤ M.pL * yy M p1 p2 v (M.Fbar ts) :=
      max_le (min_le_left _ _) (by positivity)
    rw [← gm, hy] at k3
    have t1 : 0 ≤ M.pH * (g * (v - p1)) := by positivity
    have t2 : 0 ≤ M.pL * ((v - p1) * A1) := by positivity
    have t3 : 0 ≤ M.pH * ((1 - g) * (p1 - p2)) := by
      have : 0 ≤ 1 - g := by linarith
      have : 0 ≤ p1 - p2 := by linarith
      positivity
    have t4 : 0 ≤ M.pH * ((1 - g) * (v - p2)) := by
      have : 0 ≤ 1 - g := by linarith
      positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · have h' : v < ts := not_le.1 h
    simp only [if_neg h]
    by_cases h3 : p2 ≤ v
    · simp only [if_pos h3]
      have k := cap hM h2 hp hf hopt h3 h' hv.2
      rw [hy] at k
      have hvp2 : 0 ≤ v - p2 := by linarith
      have t1 : 0 ≤ M.pH * (v - p2) := by positivity
      have t2 : 0 ≤ M.pL * ((v - p2) * A2) := by positivity
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · simp only [if_neg h3]
      push Not at h3
      have t1 : 0 ≤ M.pH * (p1 - v) := mul_nonneg hP.le (by linarith)
      have t2 : 0 ≤ M.pL * ((p1 - v) * A1) := mul_nonneg hL.le (mul_nonneg (by linarith) c1)
      have t3 : 0 ≤ M.pH * (p2 - v) := mul_nonneg hP.le (by linarith)
      have t4 : 0 ≤ M.pL * ((p2 - v) * A2) := mul_nonneg hL.le (mul_nonneg (by linarith) c2)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem lem3 (hM : M.Standing) (h2 : 0 ≤ p2) (hp : p2 < p1) (ts : ℝ) (hf : feasible M p1 p2 ts)
    (hopt : ∀ t, feasible M p1 p2 t → J M p1 p2 t ≤ J M p1 p2 ts) :
      (tMech M p1 p2 ts).Valid ∧ (tMech M p1 p2 ts).Obedient ∧
        (tMech M p1 p2 ts).revenue = Dbar M p1 p2 ∧
        ∀ (n : ℕ) (N : Mech M n), N.Valid → N.Obedient → N.p1 = p1 → N.p2 = p2 →
          N.revenue ≤ (tMech M p1 p2 ts).revenue := by
  refine ⟨tMech_valid h2 hp ts, tMech_ob hM h2 hp hf hopt, ?_, ?_⟩
  · rw [tMech_rev hM hp hf.1]
    have : IsGreatest (J M p1 p2 '' {t | feasible M p1 p2 t}) (J M p1 p2 ts) :=
      ⟨⟨ts, hf, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact hopt t ht⟩
    exact this.csSup_eq.symm
  · intro n N hV hO e1 e2
    subst e1 e2
    rw [tMech_rev hM hp hf.1]
    obtain ⟨t, h1, h3⟩ := dominated hM N hV hO hp
    exact h3.trans (hopt t h1)

end tm
end PersuadeEarly.Private

open PersuadeEarly.Private

theorem solution (M : Model) (hM : M.Standing) :
    ∀ p1 p2 : ℝ, 0 ≤ p2 → p2 < p1 → ∀ tstar, feasible M p1 p2 tstar →
      (∀ t, feasible M p1 p2 t → J M p1 p2 t ≤ J M p1 p2 tstar) →
      (tMech M p1 p2 tstar).Valid ∧ (tMech M p1 p2 tstar).Obedient ∧
        (tMech M p1 p2 tstar).revenue = Dbar M p1 p2 ∧
        ∀ (n : ℕ) (N : Mech M n), N.Valid → N.Obedient → N.p1 = p1 → N.p2 = p2 →
          N.revenue ≤ (tMech M p1 p2 tstar).revenue :=
  fun _ _ h2 hp ts hf ho => lem3 hM h2 hp ts hf ho
