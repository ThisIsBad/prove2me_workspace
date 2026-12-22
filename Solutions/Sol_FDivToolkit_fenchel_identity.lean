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

variable {H f : ℝ → ℝ}

lemma coc {P : ℝ → Prop} : (∀ᶠ x in cocompact ℝ, P x) ↔ ∃ R : ℝ, ∀ x, R ≤ |x| → P x := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R, fun x hx => hR _ hx x rfl⟩
  · rintro ⟨R, hR⟩
    exact ⟨R, fun b hb a hab => hR a (by rw [← Real.norm_eq_abs, hab]; exact hb)⟩

lemma f_int (hf : IsDensity f) : Integrable f := by
  by_contra h
  have := hf.integral_eq_one
  rw [integral_undef h] at this
  exact zero_ne_one this

lemma cond5E (hH : IsAdmissibleH H) (h5 : Cond5 H f) {α : ℝ} (hα : 0 ≤ α) :
    Integrable fun x => |x| * E H (α * |x|) * f x := by
  refine (h5 α hα).congr (Eventually.of_forall fun x => ?_)
  simp only [E_of_nonneg hH (mul_nonneg hα (abs_nonneg x))]

lemma dom (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) {M A : ℝ} (hM : 0 ≤ M)
    (hA : 0 ≤ A) : Integrable fun x => (1 + |x|) * E H (M + A * |x|) * f x := by
  have h1 := ((f_int hf.toIsDensity).const_mul (2 * E H (M + A))).add
    ((cond5E hH h5 (add_nonneg hM hA)).const_mul 2)
  refine h1.mono' ?_ (Eventually.of_forall fun x => ?_)
  · have : Continuous fun x : ℝ => (1 + |x|) * E H (M + A * |x|) :=
      (by fun_prop : Continuous fun x : ℝ => 1 + |x|).mul ((E_continuous hH).comp (by fun_prop))
    exact (this.measurable.mul hf.measurable).aestronglyMeasurable
  · have hf0 := hf.nonneg x
    have hx := abs_nonneg x
    have e1 := E_nonneg (H := H) (M + A * |x|)
    have e2 := E_nonneg (H := H) (M + A)
    have e3 := E_nonneg (H := H) ((M + A) * |x|)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    rcases le_total |x| 1 with h | h
    · have : E H (M + A * |x|) ≤ E H (M + A) := E_mono hH (by nlinarith)
      have h2 : (1 + |x|) * E H (M + A * |x|) ≤ 2 * E H (M + A) :=
        mul_le_mul (by linarith) this e1 (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right h2 hf0
      have h4 : 0 ≤ 2 * (|x| * E H ((M + A) * |x|) * f x) := by positivity
      linarith
    · have : E H (M + A * |x|) ≤ E H ((M + A) * |x|) := E_mono hH (by nlinarith)
      have h2 : (1 + |x|) * E H (M + A * |x|) ≤ (2 * |x|) * E H ((M + A) * |x|) :=
        mul_le_mul (by linarith) this e1 (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 hf0
      have h4 : 0 ≤ 2 * E H (M + A) * f x := by positivity
      linarith

lemma cond7_5 (hH : IsAdmissibleH H) (hf : IsRefModel f) (h7 : Cond7 H f) : Cond5 H f := by
  intro α hα
  rcases hα.eq_or_lt with h0 | h0
  · subst h0
    have : Hinv H 0 = 0 := by have := Hinv_H hH 0; rwa [hH.map_zero] at this
    simpa [this] using hf.integrable_abs_mul
  obtain ⟨ε, hε, C, hC⟩ := h7 α h0
  obtain ⟨R0, hR0⟩ := coc.1 hC
  set R := max R0 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hC0 : 0 ≤ C := by
    have h := hR0 R (by rw [abs_of_nonneg (by linarith)]; exact le_max_left _ _)
    refine le_trans ?_ h
    have := hf.nonneg R
    positivity
  have hmain : Integrable fun x => |x| * E H (α * |x|) * f x := by
    have h1 := ((f_int hf.toIsDensity).const_mul (R * E H (α * R))).add
      ((integrable_one_add_norm (μ := (volume : Measure ℝ)) (E := ℝ) (r := 1 + ε)
        (by simp; exact hε)).const_mul (C * 2 ^ (1 + ε)))
    refine h1.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have : Continuous fun x : ℝ => |x| * E H (α * |x|) :=
        (by fun_prop : Continuous fun x : ℝ => |x|).mul ((E_continuous hH).comp (by fun_prop))
      exact (this.measurable.mul hf.measurable).aestronglyMeasurable
    · have hf0 := hf.nonneg x
      have hx := abs_nonneg x
      have e1 := E_nonneg (H := H) (α * |x|)
      have e2 := E_nonneg (H := H) (α * R)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have h4 : 0 ≤ R * E H (α * R) * f x := by positivity
      have h5 : 0 ≤ C * 2 ^ (1 + ε) * (1 + |x|) ^ (-(1 + ε)) := by positivity
      rcases le_total |x| R with h | h
      · have : E H (α * |x|) ≤ E H (α * R) := E_mono hH (mul_le_mul_of_nonneg_left h hα)
        have h2 : |x| * E H (α * |x|) ≤ R * E H (α * R) :=
          mul_le_mul h this e1 (by linarith)
        have h3 := mul_le_mul_of_nonneg_right h2 hf0
        linarith
      · have hx1 : 1 ≤ |x| := hR1.trans h
        have hx0 : 0 < |x| := by linarith
        have h2 := hR0 x ((le_max_left _ _).trans h)
        rw [← E_of_nonneg hH (mul_nonneg hα hx)] at h2
        have h3 : |x| ^ (2 + ε) = |x| * |x| ^ (1 + ε) := by
          rw [show (2 + ε) = 1 + (1 + ε) by ring, Real.rpow_add hx0, Real.rpow_one]
        rw [h3] at h2
        have hp : 0 < |x| ^ (1 + ε) := Real.rpow_pos_of_pos hx0 _
        have h6 : |x| * E H (α * |x|) * f x ≤ C * |x| ^ (-(1 + ε)) := by
          rw [Real.rpow_neg hx, ← div_eq_mul_inv, le_div_iff₀ hp]
          linarith
        have h7 : |x| ^ (-(1 + ε)) ≤ 2 ^ (1 + ε) * (1 + |x|) ^ (-(1 + ε)) := by
          rw [Real.rpow_neg hx, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
            le_div_iff₀ (by positivity), inv_mul_le_iff₀ hp, ← Real.mul_rpow hx (by norm_num)]
          exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        have h8 := mul_le_mul_of_nonneg_left h7 hC0
        linarith
  refine hmain.congr (Eventually.of_forall fun x => ?_)
  simp only [E_of_nonneg hH (mul_nonneg hα (abs_nonneg x))]

lemma cond7_mono (hf : IsRefModel f) {fhat : ℝ → ℝ} 
    (h7 : Cond7 H f) (h : ∃ C : ℝ, ∀ᶠ x in cocompact ℝ, fhat x ≤ C * f x) : Cond7 H fhat := by
  intro α hα
  obtain ⟨ε, hε, C, hC⟩ := h7 α hα
  obtain ⟨D, hD⟩ := h
  refine ⟨ε, hε, |D| * C, ?_⟩
  filter_upwards [hC, hD] with x h1 h2
  have hf0 := hf.nonneg x
  have h3 : fhat x ≤ |D| * f x := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hf0)
  have h4 : 0 ≤ |x| ^ (2 + ε) * Real.exp (Hinv H (α * |x|)) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have h6 := mul_le_mul_of_nonneg_left h1 (abs_nonneg D)
  linarith

lemma abs_arg (c a x : ℝ) : |c + a * x| ≤ |c| + |a| * |x| := by
  calc _ ≤ |c| + |a * x| := abs_add_le _ _
    _ = _ := by rw [abs_mul]

lemma meas_comp {φ : ℝ → ℝ} (hφ : Continuous φ) (hf : IsRefModel f) (c a : ℝ) :
    AEStronglyMeasurable (fun x => φ (c + a * x) * f x) volume :=
  ((hφ.comp (by fun_prop : Continuous fun x : ℝ => c + a * x)).measurable.mul
    hf.measurable).aestronglyMeasurable

lemma Fs_bd (hH : IsAdmissibleH H) (hf : IsRefModel f) {c a M A : ℝ} (hc : |c| ≤ M) (ha : |a| ≤ A)
    (x : ℝ) : |Fs H (c + a * x) * f x| ≤ (M + A) * ((1 + |x|) * E H (M + A * |x|) * f x) := by
  have hf0 := hf.nonneg x
  have hx := abs_nonneg x
  have h0 : |c + a * x| ≤ M + A * |x| :=
    (abs_arg c a x).trans (add_le_add hc (mul_le_mul_of_nonneg_right ha hx))
  have hM := (abs_nonneg c).trans hc
  have hA := (abs_nonneg a).trans ha
  have h1 := Fs_bound hH (c + a * x)
  have h2 : |c + a * x| * E H |c + a * x| ≤ ((M + A) * (1 + |x|)) * E H (M + A * |x|) :=
    mul_le_mul (h0.trans (by nlinarith)) (E_mono hH h0) (E_nonneg _) (by positivity)
  rw [abs_mul, abs_of_nonneg hf0]
  have := mul_le_mul_of_nonneg_right (h1.trans h2) hf0
  linarith

lemma sE_bd (hH : IsAdmissibleH H) (hf : IsRefModel f) {c a M A : ℝ} (hc : |c| ≤ M) (ha : |a| ≤ A)
    (x : ℝ) : |((c + a * x) * E H (c + a * x)) * f x| ≤
      (M + A) * ((1 + |x|) * E H (M + A * |x|) * f x) := by
  have hf0 := hf.nonneg x
  have hx := abs_nonneg x
  have h0 : |c + a * x| ≤ M + A * |x| :=
    (abs_arg c a x).trans (add_le_add hc (mul_le_mul_of_nonneg_right ha hx))
  have hM := (abs_nonneg c).trans hc
  have hA := (abs_nonneg a).trans ha
  have h2 : |c + a * x| * E H (c + a * x) ≤ ((M + A) * (1 + |x|)) * E H (M + A * |x|) :=
    mul_le_mul (h0.trans (by nlinarith)) (E_mono hH ((le_abs_self _).trans h0)) (E_nonneg _)
      (by positivity)
  rw [abs_mul, abs_of_nonneg hf0, abs_mul, abs_of_nonneg (E_nonneg (H := H) (c + a * x))]
  have := mul_le_mul_of_nonneg_right h2 hf0
  linarith

lemma E_bd (hH : IsAdmissibleH H) (hf : IsRefModel f) {c a M A : ℝ} (hc : |c| ≤ M) (ha : |a| ≤ A)
    (x : ℝ) : (1 + |x|) * |E H (c + a * x) * f x| ≤ (1 + |x|) * E H (M + A * |x|) * f x := by
  have hf0 := hf.nonneg x
  have hx := abs_nonneg x
  have h0 : |c + a * x| ≤ M + A * |x| :=
    (abs_arg c a x).trans (add_le_add hc (mul_le_mul_of_nonneg_right ha hx))
  rw [abs_mul, abs_of_nonneg hf0, abs_of_nonneg (E_nonneg (H := H) (c + a * x)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (E_mono hH ((le_abs_self _).trans h0)) hf0) (by positivity)

lemma Fs_int (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (c a : ℝ) :
    Integrable fun x => Fs H (c + a * x) * f x :=
  ((dom hH hf h5 (abs_nonneg c) (abs_nonneg a)).const_mul (|c| + |a|)).mono'
    (meas_comp (Fs_continuous hH) hf c a)
    (Eventually.of_forall fun x => Fs_bd hH hf le_rfl le_rfl x)

lemma E_int (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (c a : ℝ) :
    Integrable fun x => E H (c + a * x) * f x :=
  (dom hH hf h5 (abs_nonneg c) (abs_nonneg a)).mono' (meas_comp (E_continuous hH) hf c a)
    (Eventually.of_forall fun x => by
      refine le_trans ?_ (E_bd hH hf le_rfl le_rfl x)
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg x, abs_nonneg (E H (c + a * x) * f x)])

lemma xE_int (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (c a : ℝ) :
    Integrable fun x => x * (E H (c + a * x) * f x) :=
  (dom hH hf h5 (abs_nonneg c) (abs_nonneg a)).mono'
    (aestronglyMeasurable_id.mul (meas_comp (E_continuous hH) hf c a))
    (Eventually.of_forall fun x => by
      refine le_trans ?_ (E_bd hH hf le_rfl le_rfl x)
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg x, abs_nonneg (E H (c + a * x) * f x)])

lemma gwc_eq (α : ℝ × ℝ) : gwc H f α = fun x => E H (α.1 + α.2 * x) * f x := by
  funext x
  unfold gwc E
  split_ifs <;> simp

lemma ac_of {g : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Measurable f) (hg : Measurable g) (h : ∀ x, f x = 0 → g x = 0) :
    densityMeasure g ≪ densityMeasure f := by
  intro s hs
  unfold densityMeasure at *
  rw [withDensity_apply_eq_zero hf.ennreal_ofReal] at hs
  rw [withDensity_apply_eq_zero hg.ennreal_ofReal]
  refine measure_mono_null (fun x hx => ?_) hs
  refine ⟨fun h0 => hx.1 ?_, hx.2⟩
  rw [h x (le_antisymm (ENNReal.ofReal_eq_zero.1 h0) (hf0 x)), ENNReal.ofReal_zero]

lemma ae_z {g : ℝ → ℝ} (hf : Measurable f) (hg : IsDensity g)
    (hac : densityMeasure g ≪ densityMeasure f) : ∀ᵐ x, f x = 0 → g x = 0 := by
  have h0 : densityMeasure f {x | f x = 0} = 0 := by
    unfold densityMeasure
    rw [withDensity_apply_eq_zero hf.ennreal_ofReal]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact h1 (by simp [h2])
  have h1 := hac h0
  unfold densityMeasure at h1
  rw [withDensity_apply_eq_zero hg.measurable.ennreal_ofReal] at h1
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h1
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  refine ⟨?_, hx.1⟩
  have : 0 < g x := lt_of_le_of_ne (hg.nonneg x) (Ne.symm hx.2)
  simpa using this

/-- the value of the divergence of the exponential-type density -/
noncomputable def Dv (H f : ℝ → ℝ) (c a : ℝ) : ℝ :=
  ∫ x, ((c + a * x) * E H (c + a * x) - Fs H (c + a * x)) * f x

lemma sE_Fs (s : ℝ) : s * E H s - Fs H s = (Fbar H (E H s)).toReal := by unfold Fs; ring

lemma sE_int (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (c a : ℝ) :
    Integrable fun x => ((c + a * x) * E H (c + a * x)) * f x :=
  ((dom hH hf h5 (abs_nonneg c) (abs_nonneg a)).const_mul (|c| + |a|)).mono'
    (meas_comp (φ := fun s => s * E H s) (continuous_id.mul (E_continuous hH)) hf c a)
    (Eventually.of_forall fun x => sE_bd hH hf le_rfl le_rfl x)

lemma Dv_int (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (c a : ℝ) :
    Integrable fun x => ((c + a * x) * E H (c + a * x) - Fs H (c + a * x)) * f x := by
  have := (sE_int hH hf h5 c a).sub (Fs_int hH hf h5 c a)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]; ring

lemma Dv_nn (hf : IsRefModel f) (c a x : ℝ) :
    0 ≤ ((c + a * x) * E H (c + a * x) - Fs H (c + a * x)) * f x := by
  rw [sE_Fs]; exact mul_nonneg ENNReal.toReal_nonneg (hf.nonneg x)

lemma Dv_nonneg (hf : IsRefModel f) (c a : ℝ) : 0 ≤ Dv H f c a :=
  integral_nonneg fun x => Dv_nn hf c a x

lemma Dv_eq (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (c a : ℝ) :
    Dv H f c a = c * (∫ x, E H (c + a * x) * f x) + a * (∫ x, x * (E H (c + a * x) * f x))
      - ∫ x, Fs H (c + a * x) * f x := by
  have i1 := (E_int hH hf h5 c a).const_mul c
  have i2 := (xE_int hH hf h5 c a).const_mul a
  have i3 := Fs_int hH hf h5 c a
  have e : ∀ x, ((c + a * x) * E H (c + a * x) - Fs H (c + a * x)) * f x =
      (c * (E H (c + a * x) * f x) + a * (x * (E H (c + a * x) * f x))) -
        Fs H (c + a * x) * f x := fun x => by ring
  unfold Dv
  simp only [e]
  rw [integral_sub (by exact i1.add i2) i3, integral_add i1 i2, integral_const_mul,
    integral_const_mul]

lemma gwc_meas (hH : IsAdmissibleH H) (hf : IsRefModel f) (α : ℝ × ℝ) :
    Measurable (gwc H f α) := by
  rw [gwc_eq]
  exact (((E_continuous hH).comp (by fun_prop : Continuous fun x : ℝ => α.1 + α.2 * x)).measurable.mul
    hf.measurable)

lemma gwc_ac (hH : IsAdmissibleH H) (hf : IsRefModel f) (α : ℝ × ℝ) :
    densityMeasure (gwc H f α) ≪ densityMeasure f :=
  ac_of hf.nonneg hf.measurable (gwc_meas hH hf α) (fun x hx => by rw [gwc_eq]; simp [hx])

lemma gwc_fdiv (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (α : ℝ × ℝ) :
    fDiv (Fbar H) f (gwc H f α) = ENNReal.ofReal (Dv H f α.1 α.2) := by
  unfold fDiv Dv
  rw [if_pos (gwc_ac hH hf α), ofReal_integral_eq_lintegral_ofReal (Dv_int hH hf h5 _ _)
    (Eventually.of_forall fun x => Dv_nn hf _ _ x)]
  congr 1
  funext x
  unfold divIntegrand
  split_ifs with h
  · simp [h]
  · rw [gwc_eq, mul_div_assoc, div_self h, mul_one, sE_Fs,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Fbar_E_ne hH _)]

end Mf4

open FDivToolkit

theorem solution {H f : ℝ → ℝ} (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f)
    (α : ℝ × ℝ) (hα : 0 < α.2) (h1 : ∫ x, gwc H f α x = 1) :
    fDiv (Fbar H) f (gwc H f α) =
      ENNReal.ofReal (α.1 + α.2 * (∫ x, x * gwc H f α x) - K H f α) := by
  rw [Mf4.gwc_fdiv hH hf h5, Mf4.Dv_eq hH hf h5]
  unfold K
  simp only [Mf4.Fstar_eq hH]
  rw [Mf4.gwc_eq] at h1 ⊢
  rw [h1, mul_one]
