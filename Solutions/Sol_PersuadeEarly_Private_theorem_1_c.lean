import Mathlib
import Definitions.Def_PersuadeEarly_Private_Valuation
import Definitions.Def_PersuadeEarly_Private_Mechanism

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

open PersuadeEarly.Private

theorem solution (M : Model) (hM : M.Standing) :
    IsGreatest {r | ∃ (n : ℕ) (N : Mech M n), N.Valid ∧ N.IsPublic ∧ N.revenue = r} (Rphi M) :=
  thm1c hM
