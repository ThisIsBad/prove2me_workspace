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

section l4
variable {M : Model} {p1 p2 : ℝ}

lemma cake (hM : M.Standing) {u c : ℝ} (h2 : p2 ≤ u) (hc : u ≤ c) :
    ∫ v, ind u v * min (v - p2) (c - p2) ∂M.mu = (u - p2) * M.Fbar u + ∫ s in u..c, M.Fbar s := by
  have := mu_prob hM
  have hm : Measurable (Function.uncurry fun (v s : ℝ) => ind u v * ind s v) := by
    apply Measurable.mul
    · exact (indm u).comp measurable_fst
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const
  have hi : Integrable (Function.uncurry fun (v s : ℝ) => ind u v * ind s v)
      (M.mu.prod (volume.restrict (Ioc u c))) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    refine ae_of_all _ fun p => ?_
    show ‖ind u p.1 * ind p.2 p.1‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind0 _ _) (ind0 _ _))]
    exact mul_le_one₀ (ind1 _ _) (ind0 _ _) (ind1 _ _)
  have sw := integral_integral_swap hi
  have e1 : ∀ v, ∫ s in Ioc u c, ind u v * ind s v = ind u v * min (v - p2) (c - p2) - (u - p2) * ind u v := by
    intro v
    rcases lt_or_ge v u with h | h
    · simp [ind_of_lt h]
    · have : ∀ s, ind s v = (Iic v).indicator (fun _ => (1:ℝ)) s := fun s => by
        by_cases hs : s ≤ v
        · rw [ind_of_le hs, indicator_of_mem (mem_Iic.2 hs)]
        · rw [ind_of_lt (not_le.1 hs), indicator_of_notMem (by simpa using hs)]
      simp only [ind_of_le h, one_mul, this]
      rw [setIntegral_indicator measurableSet_Iic, setIntegral_const, Ioc_inter_Iic, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by
          rw [sub_nonneg]; exact le_min hc h)]
      rcases le_total c v with h' | h'
      · rw [min_eq_left h', min_eq_right (by linarith)]; ring
      · rw [min_eq_right h', min_eq_left (by linarith)]; ring
  have e2 : ∫ s in Ioc u c, ∫ v, ind u v * ind s v ∂M.mu = ∫ s in u..c, M.Fbar s := by
    rw [intervalIntegral.integral_of_le hc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    show ∫ v, ind u v * ind s v ∂M.mu = M.Fbar s
    rw [← ind_mass]
    congr 1; funext v
    rcases lt_or_ge v s with h | h
    · rw [ind_of_lt h, mul_zero]
    · rw [ind_of_le h, ind_of_le (hs.1.le.trans h), one_mul]
  rw [e2] at sw
  simp only [e1] at sw
  have imin : Integrable (fun v => ind u v * min (v - p2) (c - p2)) M.mu := by
    apply Integrable.of_bound (by
      apply Measurable.aestronglyMeasurable
      exact (indm u).mul ((measurable_id.sub_const p2).min measurable_const)) (c - p2)
    refine ae_of_all _ fun v => ?_
    show ‖ind u v * min (v - p2) (c - p2)‖ ≤ _
    rcases lt_or_ge v u with h | h
    · rw [ind_of_lt h, zero_mul, norm_zero]; linarith
    · rw [ind_of_le h, one_mul, Real.norm_eq_abs, abs_of_nonneg (le_min (by linarith) (by linarith))]
      exact min_le_right _ _
  rw [integral_sub imin ((indi hM u).const_mul _), integral_const_mul, ind_mass] at sw
  linarith

/-- the two hazard-rate bounds -/
lemma hz_low (hM : M.Standing) {u : ℝ} (h2 : 0 ≤ p2) (hu : p2 < u) (hub : u < M.b) :
    M.Fbar p2 * (M.Fbar u - (u - p2) * M.f u) ≤ M.Fbar u * M.Fbar u := by
  have hF := Fbar_pos hM hub
  have hf := hM.f_pos u ⟨h2.trans hu.le, hub⟩
  have mono : MonotoneOn (fun s => M.Fbar u * M.Fbar s + (M.f u * M.Fbar p2) * s) (Icc p2 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · have := Fbar_cont hM; fun_prop
    · intro s hs; rw [interior_Icc] at hs
      exact (((Fbar_deriv hM ⟨h2.trans_lt hs.1, hs.2.trans hub⟩).const_mul _).add
        ((hasDerivAt_id s).const_mul _)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have e : deriv (fun s => M.Fbar u * M.Fbar s + (M.f u * M.Fbar p2) * s) s =
          M.Fbar u * -M.f s + (M.f u * M.Fbar p2) * 1 :=
        (((Fbar_deriv hM ⟨h2.trans_lt hs.1, hs.2.trans hub⟩).const_mul _).add
        ((hasDerivAt_id s).const_mul _)).deriv
      rw [e]
      have k1 := hz hM (h2.trans hs.1.le) hs.2.le hub
      have k2 := mul_le_mul_of_nonneg_left (Fbar_anti hM hs.1.le) hf.le
      linarith
  have := mono ⟨le_rfl, hu.le⟩ ⟨hu.le, le_rfl⟩ hu.le
  simp only at this
  linarith

lemma hz_high (hM : M.Standing) {u c : ℝ} (h0 : 0 < u) (hub : u < M.b) (hc : u ≤ c) :
    M.Fbar c * (M.Fbar u + (c - u) * M.f u) ≤ M.Fbar u * M.Fbar u := by
  have hF := Fbar_pos hM hub
  have hf := hM.f_pos u ⟨h0.le, hub⟩
  rcases le_or_gt M.b c with h | h
  · rw [Fbar_of_ge hM h, zero_mul]; positivity
  have mono : AntitoneOn (fun s => M.Fbar u * M.Fbar s + (M.f u * M.Fbar c) * s) (Icc u c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · have := Fbar_cont hM; fun_prop
    · intro s hs; rw [interior_Icc] at hs
      exact (((Fbar_deriv hM ⟨h0.trans hs.1, hs.2.trans h⟩).const_mul _).add
        ((hasDerivAt_id s).const_mul _)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have e : deriv (fun s => M.Fbar u * M.Fbar s + (M.f u * M.Fbar c) * s) s =
          M.Fbar u * -M.f s + (M.f u * M.Fbar c) * 1 :=
        (((Fbar_deriv hM ⟨h0.trans hs.1, hs.2.trans h⟩).const_mul _).add
        ((hasDerivAt_id s).const_mul _)).deriv
      rw [e]
      have k1 := hz hM h0.le hs.1.le (hs.2.trans h)
      have k2 := mul_le_mul_of_nonneg_left (Fbar_anti hM hs.2.le) hf.le
      linarith
  have := mono ⟨le_rfl, hc⟩ ⟨hc, le_rfl⟩ hc
  simp only at this
  linarith

/-- algebraic key inequality -/
lemma key_alg {k z Q a f τ : ℝ} (hk : 1 ≤ k) (hz : 0 ≤ z) (ha : 0 < a) (hQ : a ≤ Q) (hf : 0 < f) (hτ : 0 < τ)
    (h1 : Q * (a - τ * f) ≤ a * a) (h2 : z * (a + (k - 1) * τ * f) ≤ a * a) :
    k * z * (Q - a) ≤ f * (τ * Q + (k - 1) * τ * z) := by
  set c := (k - 1) * τ * f with hc
  have hc0 : 0 ≤ c := by have : 0 ≤ k - 1 := by linarith
                         positivity
  set X := k * (Q - a) - (k - 1) * τ * f with hX
  have goal' : z * X ≤ f * τ * Q := by
    rcases le_or_gt X 0 with h | h
    · have : z * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz h
      have : 0 ≤ f * τ * Q := by have : 0 < Q := by linarith
                                 positivity
      linarith
    · -- a X ≤ τ f Q (a + c)/a
      have k1 : a * a * X ≤ f * τ * Q * (a + c) := by
        have e : a * X = k * (Q * a - a * a) - c * a := by rw [hX, hc]; ring
        have b1 : Q * a - a * a ≤ Q * (τ * f) := by linarith
        have b2 : a * (a * X) ≤ a * (k * (Q * (τ * f)) - c * a) := by
          rw [e]; apply mul_le_mul_of_nonneg_left _ ha.le
          have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ k by linarith); linarith
        have b3 : c * (Q * a - Q * (τ * f)) ≤ c * (a * a) := mul_le_mul_of_nonneg_left (by linarith) hc0
        have b4 : k * (τ * f) = c + τ * f := by rw [hc]; ring
        have b5 : a * (k * (Q * (τ * f))) = a * Q * (c + τ * f) := by rw [← b4]; ring
        linarith
      have k2 : z * (a + c) * X ≤ a * a * X := mul_le_mul_of_nonneg_right h2 h.le
      have hac : 0 < a + c := by linarith
      have k3 : (a + c) * (z * X) ≤ (a + c) * (f * τ * Q) := by linarith
      exact le_of_mul_le_mul_left k3 hac
  rw [hX] at goal'
  linarith

noncomputable def ZZ (M : Model) (p2 u : ℝ) : ℝ :=
  (u - p2) * M.Fbar u + ∫ s in u..(p2 + (u - p2) / M.pL), M.Fbar s

lemma ZZ_anti (hM : M.Standing) (h2 : 0 ≤ p2) {q t : ℝ} (hq : p2 < q) (hqt : q ≤ t) (ht : t < M.b) :
    ZZ M p2 t * (M.Fbar p2 - M.Fbar q) ≤ ZZ M p2 q * (M.Fbar p2 - M.Fbar t) := by
  have hL := pL_pos hM
  have hL1 : M.pL ≤ 1 := by unfold Model.pL; linarith [hM.pH_pos]
  have Fc := Fbar_cont hM
  have hD : ∀ u, q ≤ u → 0 < M.Fbar p2 - M.Fbar u := fun u hu => by
    have := Fbar_lt hM h2 (hq.trans_le hu) (hq.trans_le (hqt.trans ht.le)); linarith
  have hZd : ∀ u ∈ Ioo q t, HasDerivAt (ZZ M p2) (-(u - p2) * M.f u + M.Fbar (p2 + (u - p2) / M.pL) / M.pL) u := by
    intro u hu
    have hu0 : u ∈ Ioo 0 M.b := ⟨h2.trans_lt (hq.trans hu.1), hu.2.trans ht⟩
    have P : ∀ x, HasDerivAt (fun y => ∫ s in (0:ℝ)..y, M.Fbar s) (M.Fbar x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (Fc.intervalIntegrable _ _)
        (Fc.stronglyMeasurableAtFilter _ _) Fc.continuousAt
    have hg : HasDerivAt (fun u => p2 + (u - p2) / M.pL) (1 / M.pL) u := by
      have := (((hasDerivAt_id u).sub_const p2).div_const M.pL).const_add p2
      exact this
    have h3 := (P (p2 + (u - p2) / M.pL)).comp u hg
    have h4 := (((hasDerivAt_id u).sub_const p2).mul (Fbar_deriv hM hu0)).add (h3.sub (P u))
    have e : ZZ M p2 = ((fun x => id x - p2) * M.Fbar + (((fun y => ∫ s in (0:ℝ)..y, M.Fbar s) ∘ fun u => p2 + (u - p2) / M.pL) -
        fun y => ∫ s in (0:ℝ)..y, M.Fbar s)) := by
      funext y
      simp only [ZZ, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp, id]
      rw [intervalIntegral.integral_interval_sub_left (Fc.intervalIntegrable _ _) (Fc.intervalIntegrable _ _)]
    rw [e]
    refine h4.congr_deriv ?_
    show 1 * M.Fbar u + (u - p2) * -M.f u + (M.Fbar (p2 + (u - p2) / M.pL) * (1 / M.pL) - M.Fbar u) = _
    ring
  have hZc : ContinuousOn (ZZ M p2) (Icc q t) := by
    have P : Continuous (fun y => ∫ s in (0:ℝ)..y, M.Fbar s) := intervalIntegral.continuous_primitive
      (fun a b => Fc.intervalIntegrable a b) 0
    have e : ZZ M p2 = fun y => (y - p2) * M.Fbar y + ((∫ s in (0:ℝ)..(p2 + (y - p2) / M.pL), M.Fbar s) -
        ∫ s in (0:ℝ)..y, M.Fbar s) := by
      funext y
      simp only [ZZ]
      rw [intervalIntegral.integral_interval_sub_left (Fc.intervalIntegrable _ _) (Fc.intervalIntegrable _ _)]
    rw [e]
    apply Continuous.continuousOn
    apply Continuous.add
    · fun_prop
    · exact (P.comp (by fun_prop : Continuous fun y : ℝ => p2 + (y - p2) / M.pL)).sub P
  have anti : AntitoneOn (fun u => ZZ M p2 u / (M.Fbar p2 - M.Fbar u)) (Icc q t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · apply hZc.div (by fun_prop)
      intro u hu; exact (hD u hu.1).ne'
    · intro u hu; rw [interior_Icc] at hu
      have hu0 : u ∈ Ioo 0 M.b := ⟨h2.trans_lt (hq.trans hu.1), hu.2.trans ht⟩
      exact ((hZd u hu).div ((Fbar_deriv hM hu0).const_sub (M.Fbar p2)) (hD u hu.1.le).ne').differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      have hu0 : u ∈ Ioo 0 M.b := ⟨h2.trans_lt (hq.trans hu.1), hu.2.trans ht⟩
      have e : deriv (fun u => ZZ M p2 u / (M.Fbar p2 - M.Fbar u)) u = _ :=
        ((hZd u hu).div ((Fbar_deriv hM hu0).const_sub (M.Fbar p2)) (hD u hu.1.le).ne').deriv
      rw [e]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hτ : 0 < u - p2 := by linarith [hu.1]
      set σ := p2 + (u - p2) / M.pL with hσ
      have hk : 1 ≤ 1 / M.pL := by rw [le_div_iff₀ hL]; linarith
      have hσu : σ - u = (1 / M.pL - 1) * (u - p2) := by rw [hσ]; ring
      have hus : u ≤ σ := by
        have : 0 ≤ (1 / M.pL - 1) * (u - p2) := mul_nonneg (by linarith) hτ.le
        linarith
      have h1 := hz_low hM h2 (hq.trans hu.1) hu0.2
      have h3 := hz_high hM hu0.1 hu0.2 hus
      rw [hσu] at h3
      have K := key_alg (k := 1 / M.pL) hk (Fbar_nonneg M σ) (Fbar_pos hM hu0.2)
        (Fbar_anti hM (hq.trans hu.1).le) (hM.f_pos u ⟨hu0.1.le, hu0.2⟩) hτ h1 h3
      have I : (σ - u) * M.Fbar σ ≤ ∫ s in u..σ, M.Fbar s := by
        have : ∫ s in u..σ, M.Fbar σ ≤ ∫ s in u..σ, M.Fbar s := by
          apply intervalIntegral.integral_mono_on hus (by simp) (Fc.intervalIntegrable _ _)
          intro s hs; exact Fbar_anti hM hs.2
        simpa using this
      rw [hσu] at I
      have I2 := mul_le_mul_of_nonneg_left I (hM.f_pos u ⟨hu0.1.le, hu0.2⟩).le
      unfold ZZ
      rw [← hσ]
      have : M.Fbar σ / M.pL = 1 / M.pL * M.Fbar σ := by ring
      rw [this]
      linarith
  have := anti ⟨le_rfl, hqt⟩ ⟨hqt, le_rfl⟩ hqt
  simp only at this
  rwa [div_le_div_iff₀ (hD t hqt) (hD q le_rfl)] at this

/-- the value of the target threshold -/
noncomputable def Dst (M : Model) (p2 : ℝ) : ℝ := J M (M.FbarInv M.qL) p2 (M.FbarInv M.qL)

lemma pq_gt (hM : M.Standing) (hQ : M.qL < M.Fbar p2) : p2 < M.FbarInv M.qL := by
  obtain ⟨hI, he⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  by_contra h
  have := Fbar_anti hM (not_lt.1 h); linarith

lemma Dst_eq (hM : M.Standing) (hQ : M.qL < M.Fbar p2) : Dst M p2 =
    (∫ v, ind (M.FbarInv M.qL) v * GG M (M.FbarInv M.qL) p2 v M.qL ∂M.mu) + M.pL * (M.FbarInv M.qL * M.qL) +
      M.pH * p2 * M.Fbar p2 := by
  obtain ⟨hI, he⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  unfold Dst
  rw [J_eq hM (pq_gt hM hQ), he, beta_high le_rfl hQ.le]

lemma GGst (hM : M.Standing) (hQ : M.qL < M.Fbar p2) {v : ℝ} (hv : M.FbarInv M.qL ≤ v) :
    GG M (M.FbarInv M.qL) p2 v M.qL = min (M.pL * (v - M.FbarInv M.qL)) (M.pH * (M.FbarInv M.qL - p2)) := by
  have hq := hM.qL_pos
  unfold GG
  rw [yy_high hq le_rfl, div_self hq.ne', mul_one, max_eq_left]
  apply le_min
  · exact mul_nonneg (pL_pos hM).le (by linarith)
  · exact mul_nonneg hM.pH_pos.le (by linarith [pq_gt hM hQ])

lemma l4_Ia (hM : M.Standing) (hp : p2 < p1) (hQ : M.qL < M.Fbar p2) {t : ℝ} (ht1 : p1 ≤ t)
    (htq : t ≤ M.FbarInv M.qL) : J M p1 p2 t ≤ Dst M p2 := by
  obtain ⟨hI, he⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  have hL := pL_pos hM
  have hP := hM.pH_pos
  have hq := hM.qL_pos
  have hF : M.qL ≤ M.Fbar t := by rw [← he]; exact Fbar_anti hM htq
  have hF0 : 0 < M.Fbar t := by linarith
  have hx2 : M.Fbar t ≤ M.Fbar p2 := Fbar_anti hM (by linarith)
  have hgst := fun v => GGst (v := v) hM hQ
  rw [J_eq hM hp, Dst_eq hM hQ, beta_high hF hx2]
  have hpq := pq_gt hM hQ
  set pq := M.FbarInv M.qL
  set r := M.qL / M.Fbar t with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 := by rw [hr, div_le_one hF0]; exact hF
  have rx : r * M.Fbar t = M.qL := by rw [hr]; field_simp
  have I : ∫ v, (ind t v * GG M p1 p2 v (M.Fbar t) + (M.pL * r * (p1 - pq)) * ind t v) ∂M.mu ≤
      ∫ v, ind pq v * GG M pq p2 v M.qL ∂M.mu := by
    apply integral_mono ((iG_int hM hp _ _).add ((indi hM t).const_mul _)) (iG_int hM hpq _ _)
    intro v
    show ind t v * GG M p1 p2 v (M.Fbar t) + (M.pL * r * (p1 - pq)) * ind t v ≤ ind pq v * GG M pq p2 v M.qL
    rcases lt_or_ge v t with h | h
    · rw [ind_of_lt h, ind_of_lt (h.trans_le htq)]; simp
    · rw [ind_of_le h, one_mul, mul_one]
      have y0 : 0 ≤ M.pL * ((v - p1) * r) := mul_nonneg hL.le (mul_nonneg (by linarith) r0.le)
      have e : GG M p1 p2 v (M.Fbar t) = min (M.pL * ((v - p1) * r)) (M.pH * (p1 - p2)) := by
        unfold GG; rw [yy_high hq hF, ← hr, max_eq_left (le_min y0 (mul_nonneg hP.le (by linarith)))]
      have m1 := min_le_left (M.pL * ((v - p1) * r)) (M.pH * (p1 - p2))
      have m2 := min_le_right (M.pL * ((v - p1) * r)) (M.pH * (p1 - p2))
      rw [e]
      have hLr : 0 < M.pL * r := by positivity
      rcases lt_or_ge v pq with h' | h'
      · rw [ind_of_lt h', zero_mul]
        have : M.pL * r * (v - pq) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hLr.le (by linarith)
        linarith
      · rw [ind_of_le h', one_mul, hgst v h']
        apply le_min
        · have : M.pL * r * (v - pq) ≤ M.pL * 1 * (v - pq) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_left r1 hL.le
          linarith
        · have : M.pL * r * (p1 - pq) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hLr.le (by linarith)
          have : M.pH * (p1 - p2) ≤ M.pH * (pq - p2) := mul_le_mul_of_nonneg_left (by linarith) hP.le
          linarith
  rw [integral_add (iG_int hM hp _ _) ((indi hM t).const_mul _), integral_const_mul, ind_mass] at I
  have : M.pL * r * (p1 - pq) * M.Fbar t = M.pL * (p1 - pq) * M.qL := by rw [← rx]; ring
  rw [this] at I
  linarith

lemma l4_Ib (hM : M.Standing) (hp : p2 < p1) (hQ : M.qL < M.Fbar p2) {t : ℝ} (h1 : p1 ≤ M.FbarInv M.qL)
    (htq : M.FbarInv M.qL ≤ t) : J M p1 p2 t ≤ Dst M p2 := by
  refine le_trans ?_ (l4_Ia hM hp hQ h1 le_rfl)
  obtain ⟨hI, he⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  have hL := pL_pos hM
  have hq := hM.qL_pos
  have hF : M.Fbar t ≤ M.qL := by rw [← he]; exact Fbar_anti hM htq
  have hpq := pq_gt hM hQ
  rw [J_eq hM hp, J_eq hM hp, he]
  have b1 := mul_le_mul_of_nonneg_left (beta_mono_low (M := M) hp hF le_rfl hQ.le) hL.le
  have I : ∫ v, ind t v * GG M p1 p2 v (M.Fbar t) ∂M.mu ≤ ∫ v, ind (M.FbarInv M.qL) v * GG M p1 p2 v M.qL ∂M.mu := by
    apply integral_mono (iG_int hM hp _ _) (iG_int hM hp _ _)
    intro v
    simp only
    rcases lt_or_ge v t with h | h
    · rw [ind_of_lt h, zero_mul]; exact mul_nonneg (ind0 _ _) (GG_nonneg _ _ _ _)
    · rw [ind_of_le h, ind_of_le (htq.trans h), one_mul, one_mul]
      unfold GG
      apply max_le_max _ le_rfl
      apply min_le_min _ le_rfl
      exact mul_le_mul_of_nonneg_left (yy_mono_x hq (Fbar_nonneg M t) hF le_rfl hQ (by linarith)) hL.le
  linarith

lemma l4_II (hM : M.Standing) (h2 : 0 ≤ p2) (hp : p2 < p1) (hQ : M.qL < M.Fbar p2) {t : ℝ}
    (h1 : M.FbarInv M.qL < p1) (hf : feasible M p1 p2 t) : J M p1 p2 t ≤ Dst M p2 := by
  obtain ⟨hI, he⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  have hL := pL_pos hM
  have hP := hM.pH_pos
  have hPL : M.pH + M.pL = 1 := by unfold Model.pL; ring
  have hq := hM.qL_pos
  have hpq := pq_gt hM hQ
  have x0 := Fbar_nonneg M t
  have hgst := fun v => GGst (v := v) hM hQ
  have hF : M.Fbar t ≤ M.qL := by rw [← he]; exact Fbar_anti hM (h1.le.trans hf.1)
  rw [J_eq hM hp, Dst_eq hM hQ, beta_low hF hQ.le]
  set pq := M.FbarInv M.qL
  rcases eq_or_lt_of_le x0 with hx | hx
  · have i1 : ∫ v, ind t v * GG M p1 p2 v (M.Fbar t) ∂M.mu ≤ M.pH * (p1 - p2) * M.Fbar t := by
      refine le_trans (b := ∫ v, M.pH * (p1 - p2) * ind t v ∂M.mu) ?_ (by rw [integral_const_mul, ind_mass])
      apply integral_mono (iG_int hM hp _ _) ((indi hM t).const_mul _)
      intro w
      show ind t w * _ ≤ _ * ind t w
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (GG_le hM hp _ _) (ind0 _ _)
    have i2 : 0 ≤ ∫ v, ind pq v * GG M pq p2 v M.qL ∂M.mu :=
      integral_nonneg fun v => mul_nonneg (ind0 _ v) (GG_nonneg _ _ _ _)
    rw [← hx] at i1 ⊢
    have : M.pL * (p2 * M.qL) ≤ M.pL * (pq * M.qL) := by gcongr
    linarith
  have htb := lt_b_of_Fbar_pos hM hx
  have hyt := hf.2 hx
  obtain ⟨a0, a1⟩ := aa_bounds hF hQ
  have hy : ∀ v, yy M p1 p2 v (M.Fbar t) = (v - p1) - (v - p2) * ((M.qL - M.Fbar t) / (M.Fbar p2 - M.Fbar t)) :=
    fun v => yy_low hq x0 hF hQ
  set a := (M.qL - M.Fbar t) / (M.Fbar p2 - M.Fbar t) with ha
  have hDx : 0 < M.Fbar p2 - M.Fbar t := by linarith
  have ha' : (1 - a) * (M.Fbar p2 - M.Fbar t) = M.Fbar p2 - M.qL := by
    rw [ha]; field_simp; ring
  have hΔ : p1 - p2 ≤ (1 - a) * (t - p2) := by
    have := hy t; unfold yy at this; linarith
  have htp : p2 < t := hp.trans_le hf.1
  have hu : ∀ u, p2 ≤ u → u ≤ p2 + (u - p2) / M.pL := fun u hu => by
    have : (u - p2) ≤ (u - p2) / M.pL := by
      rw [le_div_iff₀ hL]; nlinarith
    linarith
  have ck1 := cake hM htp.le (hu t htp.le)
  have ck2 := cake hM hpq.le (hu pq hpq.le)
  have zz := ZZ_anti hM h2 hpq (h1.le.trans hf.1) htb
  unfold ZZ at zz
  rw [← ck1, ← ck2, he] at zz
  have imin : ∀ u, p2 ≤ u → Integrable (fun v => ind u v * min (v - p2) (p2 + (u - p2) / M.pL - p2)) M.mu := by
    intro u hu'
    have := mu_prob hM
    apply Integrable.of_bound (by
      apply Measurable.aestronglyMeasurable
      exact (indm u).mul ((measurable_id.sub_const p2).min measurable_const)) (p2 + (u - p2) / M.pL - p2)
    refine ae_of_all _ fun v => ?_
    show ‖ind u v * min (v - p2) _‖ ≤ _
    have := hu u hu'
    rcases lt_or_ge v u with h | h
    · rw [ind_of_lt h, zero_mul, norm_zero]; linarith
    · rw [ind_of_le h, one_mul, Real.norm_eq_abs, abs_of_nonneg (le_min (by linarith) (by linarith))]
      exact min_le_right _ _
  set S1 := ∫ v, ind t v * min (v - p2) (p2 + (t - p2) / M.pL - p2) ∂M.mu
  set S2 := ∫ v, ind pq v * min (v - p2) (p2 + (pq - p2) / M.pL - p2) ∂M.mu
  have zz' : (1 - a) * S1 ≤ S2 := by
    have : (M.Fbar p2 - M.Fbar t) * ((1 - a) * S1) ≤ (M.Fbar p2 - M.Fbar t) * S2 := by
      calc _ = S1 * ((1 - a) * (M.Fbar p2 - M.Fbar t)) := by ring
        _ ≤ _ := by rw [ha']; linarith
    exact le_of_mul_le_mul_left this hDx
  -- left integral
  have I1 : ∫ v, ind t v * GG M p1 p2 v (M.Fbar t) ∂M.mu ≤
      ∫ v, (M.pL * (1 - a) * (ind t v * min (v - p2) (p2 + (t - p2) / M.pL - p2)) + (-(M.pL * (p1 - p2))) * ind t v) ∂M.mu := by
    apply integral_mono (iG_int hM hp _ _) (((imin t htp.le).const_mul _).add ((indi hM t).const_mul _))
    intro v
    show ind t v * GG M p1 p2 v (M.Fbar t) ≤ M.pL * (1 - a) * (ind t v * min (v - p2) (p2 + (t - p2) / M.pL - p2)) +
      (-(M.pL * (p1 - p2))) * ind t v
    rcases lt_or_ge v t with h | h
    · rw [ind_of_lt h]; simp
    · rw [ind_of_le h, one_mul, one_mul, mul_one]
      have hd : 0 < 1 - a := by linarith
      have hLa : 0 < M.pL * (1 - a) := by positivity
      have y0 : 0 ≤ yy M p1 p2 v (M.Fbar t) := by
        rw [hy]
        have : (1 - a) * (t - p2) ≤ (1 - a) * (v - p2) := mul_le_mul_of_nonneg_left (by linarith) hd.le
        linarith
      unfold GG
      rw [max_eq_left (le_min (by positivity) (mul_nonneg hP.le (by linarith))), mul_min_of_nonneg _ _ hLa.le,
        ← min_add_add_right]
      apply min_le_min
      · rw [hy]; linarith
      · have e : M.pL * (1 - a) * (p2 + (t - p2) / M.pL - p2) = (1 - a) * (t - p2) := by
          field_simp; ring
        rw [e]
        have : M.pH * (p1 - p2) + M.pL * (p1 - p2) = p1 - p2 := by rw [← add_mul, hPL, one_mul]
        linarith
  have I2 : ∫ v, ind pq v * GG M pq p2 v M.qL ∂M.mu =
      ∫ v, (M.pL * (ind pq v * min (v - p2) (p2 + (pq - p2) / M.pL - p2)) + (-(M.pL * (pq - p2))) * ind pq v) ∂M.mu := by
    congr 1; funext v
    rcases lt_or_ge v pq with h | h
    · rw [ind_of_lt h]; simp
    · rw [ind_of_le h, one_mul, one_mul, mul_one, hgst v h, mul_min_of_nonneg _ _ hL.le, ← min_add_add_right]
      congr 1
      · ring
      · have e : M.pL * (p2 + (pq - p2) / M.pL - p2) = pq - p2 := by field_simp; ring
        rw [e]
        have : M.pH * (pq - p2) + M.pL * (pq - p2) = pq - p2 := by rw [← add_mul, hPL, one_mul]
        linarith
  rw [integral_add ((imin t htp.le).const_mul _) ((indi hM t).const_mul _), integral_const_mul, integral_const_mul,
    ind_mass] at I1
  rw [I2, integral_add ((imin pq hpq.le).const_mul _) ((indi hM pq).const_mul _), integral_const_mul,
    integral_const_mul, ind_mass, he]
  have := mul_le_mul_of_nonneg_left zz' hL.le
  linarith

theorem J_le_Dst (hM : M.Standing) (h2 : 0 ≤ p2) (hp : p2 < p1) (hQ : M.qL < M.Fbar p2) {t : ℝ}
    (hf : feasible M p1 p2 t) : J M p1 p2 t ≤ Dst M p2 := by
  rcases le_or_gt p1 (M.FbarInv M.qL) with h | h
  · rcases le_total t (M.FbarInv M.qL) with h' | h'
    · exact l4_Ia hM hp hQ hf.1 h'
    · exact l4_Ib hM hp hQ h h'
  · exact l4_II hM h2 hp hQ h hf

theorem lem4 (hM : M.Standing) (h2 : 0 ≤ p2) (hp : p2 < p1) (hQ : M.qL < M.Fbar p2) :
    Dbar M p1 p2 ≤ Dbar M (M.FbarInv M.qL) p2 := by
  obtain ⟨hI, he⟩ := FbarInv_spec hM hM.qL_pos hM.qL_le_one
  have hpq := pq_gt hM hQ
  have fq : feasible M (M.FbarInv M.qL) p2 (M.FbarInv M.qL) := by
    refine ⟨le_rfl, fun _ => ?_⟩
    have := yy_high (M := M) (p1 := M.FbarInv M.qL) (p2 := p2) (v := M.FbarInv M.qL) hM.qL_pos (le_refl M.qL)
    rw [sub_self, zero_mul] at this
    rw [he]; unfold yy at this; linarith
  have g : IsGreatest (J M (M.FbarInv M.qL) p2 '' {t | feasible M (M.FbarInv M.qL) p2 t}) (Dst M p2) :=
    ⟨⟨_, fq, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact J_le_Dst hM h2 hpq hQ ht⟩
  unfold Dbar
  rw [g.csSup_eq]
  apply csSup_le
  · exact ⟨_, _, feasible_top hM, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩; exact J_le_Dst hM h2 hp hQ ht

end l4
end PersuadeEarly.Private

open PersuadeEarly.Private

theorem solution (M : Model) (hM : M.Standing) :
    ∀ p1 p2 : ℝ, 0 ≤ p2 → p2 < p1 → M.qL < M.Fbar p2 →
      Dbar M p1 p2 ≤ Dbar M (M.FbarInv M.qL) p2 :=
  fun _ _ h2 hp hQ => lem4 hM h2 hp hQ
