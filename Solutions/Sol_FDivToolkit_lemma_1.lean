import Mathlib
import Definitions.Def_FDivToolkit_IsAdmissibleH
import Definitions.Def_FDivToolkit_Fh
import Definitions.Def_FDivToolkit_Fstar
import Definitions.Def_FDivToolkit_IsRefModel
import Definitions.Def_FDivToolkit_Cond5
import Definitions.Def_FDivToolkit_Cond7
import Definitions.Def_FDivToolkit_gwc
import Definitions.Def_FDivToolkit_weibullH
import Definitions.Def_FDivToolkit_WeibullTail

namespace Mf4
open FDivToolkit Filter Set MeasureTheory
open scoped Topology ENNReal

variable {H : ℝ → ℝ}

lemma contOn (hH : IsAdmissibleH H) : ContinuousOn (fun z => H (Real.log z)) (Ioi 0) :=
  hH.continuous.comp_continuousOn (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)

lemma uIcc_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi 0 := by
  intro x hx
  exact lt_of_lt_of_le (lt_min ha hb) hx.1

lemma intble (hH : IsAdmissibleH H) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun z => H (Real.log z)) volume a b :=
  ((contOn hH).mono (uIcc_sub ha hb)).intervalIntegrable

lemma Fh_one : Fh H 1 = 0 := by simp [Fh]

lemma hasDerivAt_Fh (hH : IsAdmissibleH H) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Fh H) (H (Real.log y)) y := by
  have hc : ContinuousAt (fun z => H (Real.log z)) y := (contOn hH).continuousAt (Ioi_mem_nhds hy)
  exact intervalIntegral.integral_hasDerivAt_right (intble hH one_pos hy)
    ((contOn hH).stronglyMeasurableAtFilter isOpen_Ioi y hy) hc

lemma Fh_contOn (hH : IsAdmissibleH H) : ContinuousOn (Fh H) (Ioi 0) :=
  fun _ hy => (hasDerivAt_Fh hH hy).continuousAt.continuousWithinAt

/-- tilted function is strictly increasing on `(a, ∞)` pieces where `H ∘ log > s`. -/
lemma tilt_mono (hH : IsAdmissibleH H) {s : ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hD0 : D ⊆ Ioi 0)
    (hs : ∀ y ∈ interior D, s < H (Real.log y)) :
    StrictMonoOn (fun y => Fh H y - s * y) D := by
  apply strictMonoOn_of_deriv_pos hD
  · exact ((Fh_contOn hH).mono hD0).sub (by fun_prop)
  · intro y hy
    have h := (hasDerivAt_Fh hH (hD0 (interior_subset hy))).sub ((hasDerivAt_id y).const_mul s)
    have h2 := h.deriv
    simp only [id, mul_one] at h2
    have : deriv (fun y => Fh H y - s * y) y = H (Real.log y) - s := h2
    rw [this]; linarith [hs y hy]

lemma tilt_anti (hH : IsAdmissibleH H) {s : ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hD0 : D ⊆ Ioi 0)
    (hs : ∀ y ∈ interior D, H (Real.log y) < s) :
    StrictAntiOn (fun y => Fh H y - s * y) D := by
  apply strictAntiOn_of_deriv_neg hD
  · exact ((Fh_contOn hH).mono hD0).sub (by fun_prop)
  · intro y hy
    have h := (hasDerivAt_Fh hH (hD0 (interior_subset hy))).sub ((hasDerivAt_id y).const_mul s)
    have h2 := h.deriv
    simp only [id, mul_one] at h2
    have : deriv (fun y => Fh H y - s * y) y = H (Real.log y) - s := h2
    rw [this]; linarith [hs y hy]

lemma anti_left (hH : IsAdmissibleH H) (u : ℝ) :
    StrictAntiOn (fun y => Fh H y - H u * y) (Ioc 0 (Real.exp u)) := by
  apply tilt_anti hH (convex_Ioc _ _) (fun _ hx => hx.1)
  intro y hy
  rw [interior_Ioc] at hy
  exact hH.strictMono ((Real.log_lt_iff_lt_exp hy.1).2 hy.2)

lemma mono_right (hH : IsAdmissibleH H) (u : ℝ) :
    StrictMonoOn (fun y => Fh H y - H u * y) (Ici (Real.exp u)) := by
  apply tilt_mono hH (convex_Ici _) (fun x hx => lt_of_lt_of_le (Real.exp_pos u) hx)
  intro y hy
  rw [interior_Ici] at hy
  exact hH.strictMono ((Real.lt_log_iff_exp_lt ((Real.exp_pos u).trans hy)).2 hy)

lemma tangent (hH : IsAdmissibleH H) (u : ℝ) {y : ℝ} (hy : 0 < y) (hne : y ≠ Real.exp u) :
    Fh H (Real.exp u) - H u * Real.exp u < Fh H y - H u * y := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact anti_left hH u ⟨hy, h.le⟩ ⟨Real.exp_pos u, le_rfl⟩ h
  · exact mono_right hH u (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h

lemma Fh_pos (hH : IsAdmissibleH H) {y : ℝ} (hy : 0 < y) (hne : y ≠ 1) : 0 < Fh H y := by
  have := tangent hH 0 hy (by simpa using hne)
  simpa [hH.map_zero, Fh_one] using this

lemma Fh_nonneg (hH : IsAdmissibleH H) {y : ℝ} (hy : 0 < y) : 0 ≤ Fh H y := by
  by_cases h : y = 1
  · simp [h, Fh_one]
  · exact (Fh_pos hH hy h).le

lemma Fh_anti (hH : IsAdmissibleH H) : StrictAntiOn (Fh H) (Ioc 0 1) := by
  have := anti_left hH 0
  simpa [hH.map_zero] using this

lemma F0_tendsto (hH : IsAdmissibleH H) :
    Tendsto (fun y => ENNReal.ofReal (Fh H y)) (𝓝[>] 0) (𝓝 (F0 H)) := by
  have hanti : AntitoneOn (fun y => ENNReal.ofReal (Fh H y)) (Ioo 0 1) := by
    intro a ha b hb hab
    exact ENNReal.ofReal_le_ofReal
      ((Fh_anti hH).antitoneOn ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ hab)
  rw [tendsto_order]
  constructor
  · intro a ha
    unfold F0 at ha
    simp only [lt_iSup_iff] at ha
    obtain ⟨y, hy, hay⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
    exact lt_of_lt_of_le hay (hanti ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2.le)
  · intro a ha
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with z hz
    refine lt_of_le_of_lt ?_ ha
    exact le_iSup₂ (f := fun y (_ : y ∈ Ioo (0:ℝ) 1) => ENNReal.ofReal (Fh H y)) z hz

lemma F0_pos (hH : IsAdmissibleH H) : 0 < F0 H := by
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Fh_pos hH (y := 1/2) (by norm_num) (by norm_num))) ?_
  exact le_iSup₂ (f := fun y (_ : y ∈ Ioo (0:ℝ) 1) => ENNReal.ofReal (Fh H y)) (1/2)
    ⟨by norm_num, by norm_num⟩

lemma F0r_tendsto (hH : IsAdmissibleH H) (h0 : F0 H ≠ ⊤) :
    Tendsto (Fh H) (𝓝[>] 0) (𝓝 (F0 H).toReal) := by
  have := (ENNReal.tendsto_toReal h0).comp (F0_tendsto hH)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [Function.comp, ENNReal.toReal_ofReal (Fh_nonneg hH hy)]

lemma Fbar_pos {y : ℝ} (hy : 0 < y) : Fbar H y = ENNReal.ofReal (Fh H y) := by
  simp [Fbar, hy.ne']

lemma Fbar_zero : Fbar H 0 = F0 H := by simp [Fbar]

lemma Fbar_pos_ne {y : ℝ} (hy : 0 < y) : Fbar H y ≠ ⊤ := by simp [Fbar_pos hy]

lemma Fbar_pos_toReal (hH : IsAdmissibleH H) {y : ℝ} (hy : 0 < y) :
    (Fbar H y).toReal = Fh H y := by
  rw [Fbar_pos hy, ENNReal.toReal_ofReal (Fh_nonneg hH hy)]

lemma Hinv_H (hH : IsAdmissibleH H) (u : ℝ) : Hinv H (H u) = u :=
  Function.leftInverse_invFun hH.strictMono.injective u

lemma H_Hinv {s : ℝ} (hs : s ∈ range H) : H (Hinv H s) = s :=
  Function.invFun_eq hs

open Classical in
/-- the maximiser in the conjugate -/
noncomputable def E (H : ℝ → ℝ) (s : ℝ) : ℝ := if s ∈ range H then Real.exp (Hinv H s) else 0

lemma E_H (hH : IsAdmissibleH H) (u : ℝ) : E H (H u) = Real.exp u := by
  simp [E, Hinv_H hH]

lemma E_not {s : ℝ} (hs : s ∉ range H) : E H s = 0 := by simp [E, hs]

lemma E_nonneg (s : ℝ) : 0 ≤ E H s := by
  unfold E; split_ifs <;> positivity

lemma lt_H (hH : IsAdmissibleH H) {s : ℝ} (hs : s ∉ range H) (u : ℝ) : s < H u := by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := (hH.tendsto_atTop.eventually_ge_atTop s).exists
  exact hs (mem_range_of_exists_le_of_exists_ge hH.continuous ⟨u, h⟩ ⟨v, hv⟩)

/-- Fenchel inequality on the range -/
lemma fen_in (hH : IsAdmissibleH H) (u : ℝ) {y : ℝ} (hy : 0 ≤ y) (hF : Fbar H y ≠ ⊤)
    (hne : y ≠ Real.exp u) :
    H u * y - (Fbar H y).toReal < H u * Real.exp u - Fh H (Real.exp u) := by
  rcases hy.eq_or_lt with h | h
  · subst h
    rw [Fbar_zero] at hF ⊢
    have h1 : Tendsto (fun y => Fh H y - H u * y) (𝓝[>] 0) (𝓝 ((F0 H).toReal - H u * 0)) :=
      (F0r_tendsto hH hF).sub (((continuous_const.mul continuous_id).tendsto 0).mono_left
        nhdsWithin_le_nhds)
    have hp := Real.exp_pos u
    have h2 : Fh H (Real.exp u / 2) - H u * (Real.exp u / 2) ≤ (F0 H).toReal - H u * 0 := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hp)] with z hz
      exact (anti_left hH u ⟨hz.1, by linarith [hz.2]⟩ ⟨by linarith, by linarith⟩ hz.2).le
    have h3 := tangent hH u (half_pos hp) (by linarith)
    linarith
  · rw [Fbar_pos_toReal hH h]
    linarith [tangent hH u h hne]

lemma F0_fin (hH : IsAdmissibleH H) {s : ℝ} (hs : s ∉ range H) : F0 H ≠ ⊤ := by
  have hm : StrictMonoOn (fun y => Fh H y - s * y) (Ioi 0) :=
    tilt_mono hH (convex_Ioi _) (fun x hx => hx) (fun y _ => lt_H hH hs _)
  have : F0 H ≤ ENNReal.ofReal |s| := by
    unfold F0
    refine iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
    have := hm (mem_Ioi.2 hy.1) (mem_Ioi.2 one_pos) hy.2
    simp only [Fh_one] at this
    have h0 : s < 0 := by simpa [hH.map_zero] using lt_H hH hs 0
    rw [abs_of_neg h0]
    nlinarith [hy.1, hy.2]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

lemma fen_out (hH : IsAdmissibleH H) {s : ℝ} (hs : s ∉ range H) {y : ℝ} (hy : 0 < y) :
    s * y - (Fbar H y).toReal < -(F0 H).toReal := by
  have hm : StrictMonoOn (fun y => Fh H y - s * y) (Ioi 0) :=
    tilt_mono hH (convex_Ioi _) (fun x hx => hx) (fun y _ => lt_H hH hs _)
  have h1 : Tendsto (fun y => Fh H y - s * y) (𝓝[>] 0) (𝓝 ((F0 H).toReal - s * 0)) :=
    (F0r_tendsto hH (F0_fin hH hs)).sub (((continuous_const.mul continuous_id).tendsto 0).mono_left
      nhdsWithin_le_nhds)
  have h2 : (F0 H).toReal - s * 0 ≤ Fh H (y / 2) - s * (y / 2) := by
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hy)] with z hz
    exact (hm (mem_Ioi.2 hz.1) (mem_Ioi.2 (half_pos hy)) hz.2).le
  have h3 := hm (mem_Ioi.2 (half_pos hy)) (mem_Ioi.2 hy) (half_lt_self hy)
  simp only at h3
  rw [Fbar_pos_toReal hH hy]
  linarith

/-- the conjugate value -/
noncomputable def Fs (H : ℝ → ℝ) (s : ℝ) : ℝ := s * E H s - (Fbar H (E H s)).toReal

lemma Fbar_E_ne (hH : IsAdmissibleH H) (s : ℝ) : Fbar H (E H s) ≠ ⊤ := by
  by_cases hs : s ∈ range H
  · obtain ⟨u, rfl⟩ := hs
    rw [E_H hH]; exact Fbar_pos_ne (Real.exp_pos u)
  · rw [E_not hs, Fbar_zero]; exact F0_fin hH hs

lemma fenchel_lt (hH : IsAdmissibleH H) (s : ℝ) {y : ℝ} (hy : 0 ≤ y) (hF : Fbar H y ≠ ⊤)
    (hne : y ≠ E H s) : s * y - (Fbar H y).toReal < Fs H s := by
  unfold Fs
  by_cases hs : s ∈ range H
  · obtain ⟨u, rfl⟩ := hs
    rw [E_H hH] at hne ⊢
    rw [Fbar_pos_toReal hH (Real.exp_pos u)]
    exact fen_in hH u hy hF hne
  · rw [E_not hs] at hne ⊢
    rw [Fbar_zero]
    have := fen_out hH hs (lt_of_le_of_ne hy (Ne.symm hne))
    linarith

lemma fenchel_le (hH : IsAdmissibleH H) (s : ℝ) {y : ℝ} (hy : 0 ≤ y) (hF : Fbar H y ≠ ⊤) :
    s * y - (Fbar H y).toReal ≤ Fs H s := by
  by_cases hne : y = E H s
  · rw [hne]; exact le_rfl
  · exact (fenchel_lt hH s hy hF hne).le

lemma ereal_eq {a : ℝ} {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    ((a : EReal) - ((b : ℝ≥0∞) : EReal)) = ((a - b.toReal : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal hb]

lemma FstarE_eq (hH : IsAdmissibleH H) (s : ℝ) : FstarE H s = ((Fs H s : ℝ) : EReal) := by
  unfold FstarE
  apply le_antisymm
  · refine iSup₂_le fun y hy => ?_
    by_cases hF : Fbar H y = ⊤
    · rw [hF]; simp
    · rw [ereal_eq hF]
      exact EReal.coe_le_coe_iff.2 (fenchel_le hH s hy hF)
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun y (_ : y ∈ Ici (0:ℝ)) =>
      (((s * y : ℝ) : EReal) - ((Fbar H y : ℝ≥0∞) : EReal))) (E H s) (E_nonneg s))
    rw [ereal_eq (Fbar_E_ne hH s)]; rfl

lemma Fstar_eq (hH : IsAdmissibleH H) (s : ℝ) : Fstar H s = Fs H s := by
  rw [Fstar, FstarE_eq hH, EReal.toReal_coe]

lemma E_lt_iff (hH : IsAdmissibleH H) {s r : ℝ} (hr : 0 < r) :
    E H s < r ↔ s < H (Real.log r) := by
  by_cases hs : s ∈ range H
  · obtain ⟨u, rfl⟩ := hs
    rw [E_H hH, hH.strictMono.lt_iff_lt, Real.lt_log_iff_exp_lt hr]
  · rw [E_not hs]; simp [hr, lt_H hH hs]

lemma lt_E_iff (hH : IsAdmissibleH H) {s r : ℝ} (hr : 0 < r) :
    r < E H s ↔ H (Real.log r) < s := by
  by_cases hs : s ∈ range H
  · obtain ⟨u, rfl⟩ := hs
    rw [E_H hH, hH.strictMono.lt_iff_lt, Real.log_lt_iff_lt_exp hr]
  · rw [E_not hs]
    exact ⟨fun h => absurd h (not_lt.2 hr.le), fun h => absurd h (not_lt.2 (lt_H hH hs _).le)⟩

lemma E_continuous (hH : IsAdmissibleH H) : Continuous (E H) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with h | h
    · exact Eventually.of_forall fun t => lt_of_lt_of_le h (E_nonneg t)
    · obtain ⟨r, hr, hr2⟩ := exists_between ha
      have hr0 : 0 < r := lt_of_le_of_lt h hr
      filter_upwards [Ioi_mem_nhds ((lt_E_iff hH hr0).1 hr2)] with t ht
      exact hr.trans ((lt_E_iff hH hr0).2 ht)
  · intro b hb
    have hb0 : 0 < b := lt_of_le_of_lt (E_nonneg s) hb
    filter_upwards [Iio_mem_nhds ((E_lt_iff hH hb0).1 hb)] with t ht
    exact (E_lt_iff hH hb0).2 ht

lemma E_mono (hH : IsAdmissibleH H) : Monotone (E H) := by
  intro s t hst
  by_contra h
  push Not at h
  have h0 : 0 < E H s := lt_of_le_of_lt (E_nonneg t) h
  have h1 := (E_lt_iff hH h0).1 h
  exact absurd ((E_lt_iff hH h0).2 (lt_of_le_of_lt hst h1)) (lt_irrefl _)

lemma Fs_sub (hH : IsAdmissibleH H) (s t : ℝ) : (t - s) * E H s ≤ Fs H t - Fs H s := by
  have := fenchel_le hH t (E_nonneg s) (Fbar_E_ne hH s)
  have h2 : Fs H s = s * E H s - (Fbar H (E H s)).toReal := rfl
  linarith

lemma Fs_hasDerivAt (hH : IsAdmissibleH H) (s : ℝ) : HasDerivAt (Fs H) (E H s) s := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hE : ∀ᶠ t in 𝓝 s, |E H t - E H s| < c := by
    have := (E_continuous hH).tendsto s
    have := this.eventually (Metric.ball_mem_nhds _ hc)
    simpa [Metric.mem_ball, Real.dist_eq] using this
  filter_upwards [hE] with t ht
  have h1 := Fs_sub hH s t
  have h2 := Fs_sub hH t s
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 : 0 ≤ Fs H t - Fs H s - (t - s) * E H s := by linarith
  rw [abs_of_nonneg h3]
  have h4 : Fs H t - Fs H s - (t - s) * E H s ≤ (t - s) * (E H t - E H s) := by linarith
  refine h4.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)

lemma Fs_continuous (hH : IsAdmissibleH H) : Continuous (Fs H) :=
  continuous_iff_continuousAt.2 fun s => (Fs_hasDerivAt hH s).continuousAt

lemma E_zero (hH : IsAdmissibleH H) : E H 0 = 1 := by
  have := E_H hH 0
  simpa [hH.map_zero] using this

lemma E_of_nonneg (hH : IsAdmissibleH H) {s : ℝ} (hs : 0 ≤ s) : E H s = Real.exp (Hinv H s) := by
  unfold E
  rw [if_pos]
  by_contra h
  have := lt_H hH h 0
  rw [hH.map_zero] at this
  linarith

lemma E_pos_iff {s : ℝ} : 0 < E H s ↔ s ∈ range H := by
  unfold E; split_ifs with h <;> simp [h, Real.exp_pos]

lemma Fs_bound (hH : IsAdmissibleH H) (s : ℝ) : |Fs H s| ≤ |s| * E H |s| := by
  have h1 : s ≤ Fs H s := by
    have := fenchel_le hH s (zero_le_one' ℝ) (Fbar_pos_ne one_pos)
    rwa [Fbar_pos_toReal hH one_pos, Fh_one, mul_one, sub_zero] at this
  have h2 : Fs H s ≤ s * E H s := by
    unfold Fs; linarith [ENNReal.toReal_nonneg (a := Fbar H (E H s))]
  have h3 : 1 ≤ E H |s| := by
    rw [← E_zero hH]; exact E_mono hH (abs_nonneg s)
  have h4 : E H s ≤ E H |s| := E_mono hH (le_abs_self s)
  have h5 : s * E H s ≤ |s| * E H |s| :=
    mul_le_mul (le_abs_self s) h4 (E_nonneg _) (abs_nonneg s)
  rw [abs_le]
  refine ⟨?_, h2.trans h5⟩
  nlinarith [neg_abs_le s, abs_nonneg s]

end Mf4

namespace Mf4
open FDivToolkit Filter Set MeasureTheory
open scoped Topology ENNReal

variable {H : ℝ → ℝ}

lemma Fh_deriv (hH : IsAdmissibleH H) {y : ℝ} (hy : 0 < y) :
    deriv (Fh H) y = H (Real.log y) := (hasDerivAt_Fh hH hy).deriv

lemma lemma1 (hH : IsAdmissibleH H) :
    StrictConvexOn ℝ (Ioi 0) (Fh H) ∧
    ContDiffOn ℝ 1 (Fh H) (Ioi 0) ∧
    Fh H 1 = 0 ∧
    deriv (Fh H) 1 = 0 ∧
    Tendsto (fun y => Fh H y / y) atTop atTop ∧
    (∀ y : ℝ, 0 < y → 0 ≤ Fh H y) ∧
    Tendsto (fun y => ENNReal.ofReal (Fh H y)) (𝓝[>] 0) (𝓝 (F0 H)) ∧
    0 < F0 H ∧
    (F0 H ≠ ⊤ → StrictConvexOn ℝ (Ici 0) fun y => if y = 0 then (F0 H).toReal else Fh H y) ∧
    (ContDiff ℝ 1 H → deriv H 0 = 1 →
      ContDiffOn ℝ 2 (Fh H) (Ioi 0) ∧ deriv (deriv (Fh H)) 1 = 1) := by
  have hmono : StrictMonoOn (deriv (Fh H)) (Ioi 0) := by
    intro a ha b hb hab
    rw [Fh_deriv hH ha, Fh_deriv hH hb]
    exact hH.strictMono (Real.log_lt_log ha hab)
  have hdiff : DifferentiableOn ℝ (Fh H) (Ioi 0) := fun y hy =>
    (hasDerivAt_Fh hH hy).differentiableAt.differentiableWithinAt
  refine ⟨?_, ?_, Fh_one, ?_, ?_, fun y hy => Fh_nonneg hH hy, F0_tendsto hH, F0_pos hH, ?_, ?_⟩
  · refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) (Fh_contOn hH) ?_
    rwa [interior_Ioi]
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hdiff, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (contOn hH).congr fun y hy => Fh_deriv hH hy
  · rw [Fh_deriv hH one_pos, Real.log_one, hH.map_zero]
  · rw [tendsto_atTop]
    intro b
    obtain ⟨u, hu⟩ := (hH.tendsto_atTop.eventually_ge_atTop (b + 1)).exists
    have hp := Real.exp_pos u
    filter_upwards [eventually_ge_atTop (|Fh H (Real.exp u) - H u * Real.exp u|),
      eventually_gt_atTop 0] with y hy hy0
    rw [le_div_iff₀ hy0]
    have h1 : Fh H (Real.exp u) - H u * Real.exp u ≤ Fh H y - H u * y := by
      by_cases h : y = Real.exp u
      · rw [h]
      · exact (tangent hH u hy0 h).le
    have h2 := neg_abs_le (Fh H (Real.exp u) - H u * Real.exp u)
    have h3 := mul_le_mul_of_nonneg_right hu hy0.le
    linarith
  · intro hF
    have hev : ∀ y ∈ Ioi (0:ℝ),
        (fun y => if y = 0 then (F0 H).toReal else Fh H y) =ᶠ[𝓝 y] Fh H := by
      intro y hy
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [(mem_Ioi.1 hz).ne']
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) ?_ ?_
    · intro y hy
      rcases (mem_Ici.1 hy).eq_or_lt with h | h
      · subst h
        rw [← Ioi_insert, continuousWithinAt_insert_self, ContinuousWithinAt, if_pos rfl]
        refine (F0r_tendsto hH hF).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp [(mem_Ioi.1 hz).ne']
      · exact ((hasDerivAt_Fh hH h).continuousAt.congr (hev y h).symm).continuousWithinAt
    · rw [interior_Ici]
      intro a ha b hb hab
      rw [(hev a ha).deriv_eq, (hev b hb).deriv_eq]
      exact hmono ha hb hab
  · intro hC h1
    constructor
    · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨hdiff, by simp, ?_⟩
      refine ContDiffOn.congr (f := fun y => H (Real.log y)) ?_ fun y hy => Fh_deriv hH hy
      exact hC.comp_contDiffOn (Real.contDiffOn_log.mono fun y hy => (mem_Ioi.1 hy).ne')
    · have e : deriv (Fh H) =ᶠ[𝓝 1] fun y => H (Real.log y) := by
        filter_upwards [Ioi_mem_nhds one_pos] with y hy using Fh_deriv hH hy
      rw [e.deriv_eq]
      have hd : HasDerivAt H 1 (Real.log 1) := by
        rw [Real.log_one, ← h1]
        exact (hC.differentiable one_ne_zero 0).hasDerivAt
      have := (hd.comp 1 (Real.hasDerivAt_log one_ne_zero)).deriv
      rw [show (fun y => H (Real.log y)) = H ∘ Real.log from rfl, this]
      simp

end Mf4

open Filter Set
open scoped Topology ENNReal

open FDivToolkit

theorem solution {H : ℝ → ℝ} (hH : IsAdmissibleH H) :
    StrictConvexOn ℝ (Ioi 0) (Fh H) ∧
    ContDiffOn ℝ 1 (Fh H) (Ioi 0) ∧
    Fh H 1 = 0 ∧
    deriv (Fh H) 1 = 0 ∧
    Tendsto (fun y => Fh H y / y) atTop atTop ∧
    (∀ y : ℝ, 0 < y → 0 ≤ Fh H y) ∧
    Tendsto (fun y => ENNReal.ofReal (Fh H y)) (𝓝[>] 0) (𝓝 (F0 H)) ∧
    0 < F0 H ∧
    (F0 H ≠ ⊤ → StrictConvexOn ℝ (Ici 0) fun y => if y = 0 then (F0 H).toReal else Fh H y) ∧
    (ContDiff ℝ 1 H → deriv H 0 = 1 →
      ContDiffOn ℝ 2 (Fh H) (Ioi 0) ∧ deriv (deriv (Fh H)) 1 = 1) := Mf4.lemma1 hH
