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

namespace Mf4
open FDivToolkit Filter Set MeasureTheory
open scoped Topology ENNReal

/-- derivative of `weibullH` -/
noncomputable def dW (k θ y : ℝ) : ℝ := (max y 0 + 1) ^ (θ / k - 1)

variable {k θ : ℝ}

lemma p_gt (hk : 0 < k) (hθ : max k 1 < θ) : 1 < θ / k := by
  rw [one_lt_div hk]; exact lt_of_le_of_lt (le_max_left _ _) hθ

lemma wH_nonneg {y : ℝ} (hy : 0 ≤ y) :
    weibullH k θ y = k / θ * ((y + 1) ^ (θ / k) - 1) := by simp [weibullH, hy]

lemma wH_nonpos {y : ℝ} (hy : y ≤ 0) : weibullH k θ y = y := by
  rcases hy.eq_or_lt with h | h
  · subst h; simp [weibullH]
  · simp [weibullH, not_le.2 h]

lemma wH_deriv (hk : 0 < k) (hθ : max k 1 < θ) (y : ℝ) :
    HasDerivAt (weibullH k θ) (dW k θ y) y := by
  have hp := p_gt hk hθ
  have hθ0 : 0 < θ := hk.trans (lt_of_le_of_lt (le_max_left _ _) hθ)
  have hR : ∀ y : ℝ, 0 ≤ y → HasDerivWithinAt (weibullH k θ) (dW k θ y) (Ici 0) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => k / θ * ((y + 1) ^ (θ / k) - 1)) (dW k θ y) y := by
      have h2 := ((((hasDerivAt_id y).add_const 1).rpow_const (p := θ / k)
        (Or.inl (by show y + 1 ≠ 0; positivity))).sub_const 1).const_mul (k / θ)
      refine h2.congr_deriv ?_
      simp only [dW, max_eq_left hy, id]
      field_simp
    exact h1.hasDerivWithinAt.congr (fun z hz => wH_nonneg hz) (wH_nonneg hy)
  have hL : ∀ y : ℝ, y ≤ 0 → HasDerivWithinAt (weibullH k θ) (dW k θ y) (Iic 0) y := by
    intro y hy
    have : dW k θ y = 1 := by simp [dW, max_eq_right hy]
    rw [this]
    exact (hasDerivAt_id y).hasDerivWithinAt.congr (fun z hz => wH_nonpos hz) (wH_nonpos hy)
  rcases lt_trichotomy y 0 with h | h | h
  · exact (hL y h.le).hasDerivAt (Iic_mem_nhds h)
  · subst h
    have := (hL 0 le_rfl).union (hR 0 le_rfl)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · exact (hR y h.le).hasDerivAt (Ici_mem_nhds h)

lemma dW_cont (hk : 0 < k) (hθ : max k 1 < θ) : Continuous (dW k θ) := by
  have hp := p_gt hk hθ
  unfold dW
  exact (by fun_prop : Continuous fun y : ℝ => max y 0 + 1).rpow_const
    (fun y => Or.inr (by linarith))

lemma dW_ge (hk : 0 < k) (hθ : max k 1 < θ) (y : ℝ) : 1 ≤ dW k θ y := by
  have hp := p_gt hk hθ
  exact Real.one_le_rpow (by linarith [le_max_right y 0]) (by linarith)

lemma dW_mono (hk : 0 < k) (hθ : max k 1 < θ) : Monotone (dW k θ) := by
  have hp := p_gt hk hθ
  intro a b hab
  exact Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)

lemma wH_deriv_eq (hk : 0 < k) (hθ : max k 1 < θ) : deriv (weibullH k θ) = dW k θ :=
  funext fun y => (wH_deriv hk hθ y).deriv

lemma wH_ge (hk : 0 < k) (hθ : max k 1 < θ) {y : ℝ} (hy : 0 ≤ y) : y ≤ weibullH k θ y := by
  have hm : Monotone fun y => weibullH k θ y - y := by
    apply monotone_of_deriv_nonneg
    · exact fun y => ((wH_deriv hk hθ y).sub (hasDerivAt_id y)).differentiableAt
    · intro y
      have : deriv (fun y => weibullH k θ y - y) y = dW k θ y - 1 :=
        ((wH_deriv hk hθ y).sub (hasDerivAt_id y)).deriv
      rw [this]; linarith [dW_ge hk hθ y]
  have := hm hy
  simp only [wH_nonpos le_rfl] at this
  linarith

lemma wH_adm (hk : 0 < k) (hθ : max k 1 < θ) : IsAdmissibleH (weibullH k θ) where
  continuous := continuous_iff_continuousAt.2 fun y => (wH_deriv hk hθ y).continuousAt
  strictMono := strictMono_of_deriv_pos fun y => by
    rw [wH_deriv_eq hk hθ]; linarith [dW_ge hk hθ y]
  tendsto_atTop := tendsto_atTop_mono' _ (by
    filter_upwards [eventually_ge_atTop 0] with y hy using wH_ge hk hθ hy) tendsto_id
  map_zero := wH_nonpos le_rfl

lemma lemma3 (hk : 0 < k) (hθ : max k 1 < θ) :
    IsAdmissibleH (weibullH k θ) ∧
    Tendsto (weibullH k θ) atBot atBot ∧
    ConvexOn ℝ Set.univ (weibullH k θ) ∧
    ContDiff ℝ 1 (weibullH k θ) ∧
    deriv (weibullH k θ) 0 = 1 ∧
    ∀ θ' : ℝ, θ ≤ θ' → ∀ y : ℝ, weibullH k θ y ≤ weibullH k θ' y := by
  have hd : Differentiable ℝ (weibullH k θ) := fun y => (wH_deriv hk hθ y).differentiableAt
  refine ⟨wH_adm hk hθ, ?_, ?_, ?_, ?_, ?_⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot 0] with y hy using (wH_nonpos hy).symm
  · refine Monotone.convexOn_univ_of_deriv hd ?_
    rw [wH_deriv_eq hk hθ]; exact dW_mono hk hθ
  · rw [contDiff_one_iff_deriv, wH_deriv_eq hk hθ]
    exact ⟨hd, dW_cont hk hθ⟩
  · rw [wH_deriv_eq hk hθ]; simp [dW]
  · intro θ' hθ' y
    have hθ2 : max k 1 < θ' := lt_of_lt_of_le hθ hθ'
    rcases le_total y 0 with hy | hy
    · rw [wH_nonpos hy, wH_nonpos hy]
    have hm : Monotone fun y => weibullH k θ' y - weibullH k θ y := by
      apply monotone_of_deriv_nonneg
      · exact fun y => ((wH_deriv hk hθ2 y).sub (wH_deriv hk hθ y)).differentiableAt
      · intro y
        have : deriv (fun y => weibullH k θ' y - weibullH k θ y) y = dW k θ' y - dW k θ y :=
          ((wH_deriv hk hθ2 y).sub (wH_deriv hk hθ y)).deriv
        rw [this, sub_nonneg]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [le_max_right y 0]) (by gcongr)
    have := hm hy
    simp only [wH_nonpos le_rfl] at this
    linarith

end Mf4

namespace Mf4
open FDivToolkit Filter Set MeasureTheory
open scoped Topology ENNReal

variable {H f g : ℝ → ℝ}

lemma liminf_c {ytilde : ℝ} (hH : IsAdmissibleH H) (hy : 1 < ytilde)
    (hC1 : ContDiffOn ℝ 1 H (Ioi ytilde))
    (hC : ∃ C : ℝ, ∀ᶠ y in atTop, deriv H y ≤ C * H y) :
    ∃ ybar : ℝ, 0 < ybar ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ y : ℝ, ybar < y → ε₁ * y * H (Real.log y) ≤ Fh H y := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨u1, hu1⟩ := eventually_atTop.1 hC
  set u0 := max u1 (ytilde + 1) with hu0
  have hu01 : ytilde < u0 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set D := max C 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  have hH1 : 0 < H 1 := by rw [← hH.map_zero]; exact hH.strictMono one_pos
  have hdiff : ∀ u, u0 ≤ u → HasDerivAt H (deriv H u) u := fun u hu =>
    ((hC1.differentiableOn one_ne_zero).differentiableAt
      (Ioi_mem_nhds (lt_of_lt_of_le hu01 hu))).hasDerivAt
  have hder : ∀ u, u0 ≤ u → deriv H u ≤ D * H u := by
    intro u hu
    have hpos : 0 < H u := by
      rw [← hH.map_zero]; exact hH.strictMono (by linarith)
    exact (hu1 u ((le_max_left _ _).trans hu)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  have hlog : ∀ y, Real.exp u0 ≤ y → u0 ≤ Real.log y := fun y h =>
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).2 h
  have hG : ∀ y, Real.exp u0 ≤ y →
      HasDerivAt (fun y => (1 + D) * Fh H y - y * H (Real.log y))
        ((1 + D) * H (Real.log y) - (1 * H (Real.log y) + y * (deriv H (Real.log y) * y⁻¹))) y := by
    intro y h
    have hy0 : 0 < y := (Real.exp_pos _).trans_le h
    exact ((hasDerivAt_Fh hH hy0).const_mul _).sub ((hasDerivAt_id y).mul
      ((hdiff _ (hlog y h)).comp y (Real.hasDerivAt_log hy0.ne')))
  have hmono : MonotoneOn (fun y => (1 + D) * Fh H y - y * H (Real.log y))
      (Ici (Real.exp u0)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y h => (hG y h).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun y h => (hG y (le_of_lt h)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y h
      have hy0 : 0 < y := (Real.exp_pos _).trans h
      rw [(hG y (le_of_lt h)).deriv]
      have h1 := hder _ (hlog y (le_of_lt h))
      have h2 : y * (deriv H (Real.log y) * y⁻¹) = deriv H (Real.log y) := by field_simp
      rw [h2]; linarith
  set A := -((1 + D) * Fh H (Real.exp u0) - Real.exp u0 * H (Real.log (Real.exp u0))) with hA
  refine ⟨max (Real.exp u0) (2 * A / H 1), lt_max_of_lt_left (Real.exp_pos _),
    1 / (2 * (1 + D)), by positivity, fun y hy => ?_⟩
  have hye : Real.exp u0 ≤ y := ((le_max_left _ _).trans_lt hy).le
  have hy0 : 0 < y := (Real.exp_pos _).trans_le hye
  have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hye) hye
  simp only at h1
  have h2 : 2 * A < y * H 1 := by
    have := (le_max_right _ _).trans_lt hy
    rwa [div_lt_iff₀ hH1] at this
  have h3 : y * H 1 ≤ y * H (Real.log y) :=
    mul_le_mul_of_nonneg_left (hH.strictMono.monotone (by linarith [hlog y hye])) hy0.le
  have h4 : y * H (Real.log y) ≤ 2 * (1 + D) * Fh H y := by linarith
  rw [mul_assoc, one_div, inv_mul_le_iff₀ (by positivity)]
  exact h4

lemma Fh_le (hH : IsAdmissibleH H) {y : ℝ} (hy : 1 ≤ y) :
    Fh H y ≤ y * H (Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hn : 0 ≤ H (Real.log y) := by
    rw [← hH.map_zero]; exact hH.strictMono.monotone (Real.log_nonneg hy)
  by_cases h : y = 1
  · subst h; simp [Fh_one, hH.map_zero]
  · have := tangent hH (Real.log y) one_pos (by rw [Real.exp_log hy0]; exact fun h' => h h'.symm)
    rw [Real.exp_log hy0, Fh_one] at this
    linarith

lemma Fbar_le_F0 {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Fbar H y ≤ F0 H := by
  rcases hy.eq_or_lt with h | h
  · rw [← h, Fbar_zero]
  rw [Fbar_pos h]
  rcases hy1.eq_or_lt with h1 | h1
  · rw [h1, Fh_one]; simp
  · exact le_iSup₂ (f := fun y (_ : y ∈ Ioo (0:ℝ) 1) => ENNReal.ofReal (Fh H y)) y ⟨h, h1⟩

lemma prop2 {θ : ℝ} (hH : IsAdmissibleH H) (hf : IsRefModel f)
    (hF0 : F0 H < ⊤)
    (hϕ : ∃ C x₀ : ℝ, ∀ x ∈ refSupport f, x₀ ≤ |x| →
      0 < f x ∧ H (-Real.log (f x)) ≤ C * |x| ^ θ)
    (hg : IsDensity g) (hac : densityMeasure g ≪ densityMeasure f)
    (hloc : ∀ r : ℝ, 0 < r → ∫⁻ x in refSupport f ∩ Icc (-r) r, divIntegrand (Fbar H) f g x < ⊤)
    (hgtail : ∃ c : ℝ, c < 1 ∧ ∀ᶠ x in cocompact ℝ, g x ≤ c)
    (hmom : ∫⁻ x in refSupport f, ENNReal.ofReal (|x| ^ θ * g x) < ⊤) :
    fDiv (Fbar H) f g < ⊤ := by
  obtain ⟨C, x0, hϕ⟩ := hϕ
  obtain ⟨c, hc, hgt⟩ := hgtail
  obtain ⟨R, hR⟩ := coc.1 hgt
  set r := max (max x0 R) 1 with hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hSm : MeasurableSet (refSupport f) := Measure.isClosed_support.measurableSet
  have hgm := hg.measurable
  have hfm := hf.measurable
  unfold fDiv
  rw [if_pos hac]
  have hB : Measurable fun x => F0 H * ENNReal.ofReal (f x) := hfm.ennreal_ofReal.const_mul _
  have hCm : Measurable fun x => (refSupport f).indicator
      (fun x => ENNReal.ofReal |C| * ENNReal.ofReal (|x| ^ θ * g x)) x := by
    refine Measurable.indicator ?_ hSm
    exact ((by fun_prop : Measurable fun x : ℝ => |x| ^ θ * g x)).ennreal_ofReal.const_mul _
  have hpt : ∀ x, divIntegrand (Fbar H) f g x ≤
      (refSupport f ∩ Icc (-r) r).indicator (divIntegrand (Fbar H) f g) x +
      (F0 H * ENNReal.ofReal (f x) + (refSupport f).indicator
        (fun x => ENNReal.ofReal |C| * ENNReal.ofReal (|x| ^ θ * g x)) x) := by
    intro x
    by_cases hf0 : f x = 0
    · simp [divIntegrand, hf0]
    have hxS : x ∈ refSupport f := by
      by_contra h; exact hf0 (hf.eq_zero_of_notMem x h)
    by_cases hxr : x ∈ Icc (-r) r
    · rw [indicator_of_mem (mem_inter hxS hxr)]
      exact le_self_add
    refine le_trans ?_ le_add_self
    rw [indicator_of_mem hxS]
    have hxr' : r ≤ |x| := by
      by_contra h
      push Not at h
      exact hxr ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
    have hx0 : x0 ≤ |x| := ((le_max_left _ _).trans (le_max_left _ _)).trans hxr'
    have hxR : R ≤ |x| := ((le_max_right _ _).trans (le_max_left _ _)).trans hxr'
    obtain ⟨hfp, hHx⟩ := hϕ x hxS hx0
    have hgx := hR x hxR
    simp only [divIntegrand, if_neg hf0]
    rcases le_total (g x / f x) 1 with h | h
    · refine le_trans ?_ le_self_add
      gcongr
      exact Fbar_le_F0 (div_nonneg (hg.nonneg x) hfp.le) h
    · refine le_trans ?_ le_add_self
      have hq0 : 0 < g x / f x := by linarith
      have hgp : 0 < g x := by
        have := (one_le_div hfp).1 h; linarith
      rw [Fbar_pos hq0, ← ENNReal.ofReal_mul (Fh_nonneg hH hq0),
        ← ENNReal.ofReal_mul (abs_nonneg C)]
      apply ENNReal.ofReal_le_ofReal
      have h1 := mul_le_mul_of_nonneg_right (Fh_le hH h) hfp.le
      have h2 : Real.log (g x / f x) ≤ -Real.log (f x) := by
        rw [Real.log_div hgp.ne' hfp.ne']
        have := Real.log_nonpos hgp.le (by linarith)
        linarith
      have h3 : H (Real.log (g x / f x)) ≤ |C| * |x| ^ θ :=
        (hH.strictMono.monotone h2).trans (hHx.trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
      have h4 : g x / f x * H (Real.log (g x / f x)) * f x = g x * H (Real.log (g x / f x)) := by
        field_simp
      rw [h4] at h1
      have h5 := mul_le_mul_of_nonneg_left h3 hgp.le
      linarith
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  have hBC : Measurable fun x => F0 H * ENNReal.ofReal (f x) + (refSupport f).indicator
      (fun x => ENNReal.ofReal |C| * ENNReal.ofReal (|x| ^ θ * g x)) x := hB.add hCm
  rw [lintegral_add_right _ hBC, lintegral_add_left hB,
    lintegral_indicator (hSm.inter measurableSet_Icc), lintegral_indicator hSm,
    lintegral_const_mul _ hfm.ennreal_ofReal,
    lintegral_const_mul _ (by fun_prop : Measurable fun x : ℝ => |x| ^ θ * g x).ennreal_ofReal]
  refine ENNReal.add_lt_top.2 ⟨hloc r hr0, ENNReal.add_lt_top.2 ⟨?_, ?_⟩⟩
  · refine ENNReal.mul_lt_top hF0 ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (f_int hf.toIsDensity)
      (Eventually.of_forall hf.nonneg)]
    exact ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmom

lemma prop3 {t : ℝ} (hH : IsAdmissibleH H) (hf : IsRefModel f)
    (hC1 : ∃ ytilde : ℝ, 1 < ytilde ∧ ContDiffOn ℝ 1 H (Ioi ytilde))
    (hC : ∃ C : ℝ, ∀ᶠ y in atTop, deriv H y ≤ C * H y)
    (hϕ : ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in atTop,
      f x = 0 ∨ ε * x ^ t ≤ H (-Real.log (f x) - (t + 1) * Real.log x - c))
    (hg : IsDensity g) (hac : densityMeasure g ≪ densityMeasure f)
    (hgtail : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in atTop, δ ≤ x ^ (t + 1) * g x)
    (hratio : ∀ M : ℝ, ∀ᶠ x in atTop, M * f x < g x) :
    fDiv (Fbar H) f g = ⊤ := by
  obtain ⟨yt, hyt, hC1⟩ := hC1
  obtain ⟨ybar, hyb, ε1, hε1, hF⟩ := liminf_c hH hyt hC1 hC
  obtain ⟨δ, hδ, hgt⟩ := hgtail
  set c := max 1 (-Real.log δ) with hc
  obtain ⟨ε, hε, hϕ⟩ := hϕ c (lt_of_lt_of_le one_pos (le_max_left _ _))
  obtain ⟨X, hX⟩ := eventually_atTop.1
    ((hgt.and hϕ).and ((hratio ybar).and (eventually_ge_atTop (1:ℝ))))
  have hae : ∀ᵐ x, ¬ (f x = 0 ∧ 0 < g x) := by
    have h0 : densityMeasure f {x | f x = 0} = 0 := by
      unfold densityMeasure
      rw [withDensity_apply_eq_zero hf.measurable.ennreal_ofReal]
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
    simp only [not_not, mem_ofPred_eq] at hx
    exact ⟨by simpa using hx.2, hx.1⟩
  unfold fDiv
  rw [if_pos hac, eq_top_iff]
  have hcst : 0 < ε1 * ε * δ := by positivity
  have hdiv : ∫⁻ x in Ioi X, ENNReal.ofReal (ε1 * ε * δ * x⁻¹) = ⊤ := by
    by_contra hne
    have hpos : 0 ≤ᵐ[volume.restrict (Ioi X)] fun x => ε1 * ε * δ * x⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have : 1 ≤ x := (hX x (le_of_lt hx)).2.2
      simp only [Pi.zero_apply]
      positivity
    have := (lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop : Measurable fun x : ℝ => ε1 * ε * δ * x⁻¹).aestronglyMeasurable hpos).1 hne
    have h2 : IntegrableOn (fun x : ℝ => x⁻¹) (Ioi X) := by
      refine (this.const_mul (ε1 * ε * δ)⁻¹).congr (Eventually.of_forall fun x => ?_)
      simp only
      rw [← mul_assoc, inv_mul_cancel₀ hcst.ne', one_mul]
    exact not_integrableOn_Ioi_inv h2
  rw [← hdiv]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioi X) _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with x hx hxX
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hX x (le_of_lt hxX)
  have hx0 : 0 < x := by linarith
  have hgp : 0 < g x := by
    have : 0 ≤ ybar * f x := mul_nonneg hyb.le (hf.nonneg x)
    linarith
  have hf0 : f x ≠ 0 := fun h => hx ⟨h, hgp⟩
  have hfp : 0 < f x := lt_of_le_of_ne (hf.nonneg x) (Ne.symm hf0)
  have h2 := h2.resolve_left hf0
  have hq : ybar < g x / f x := by rwa [lt_div_iff₀ hfp]
  have hq0 : 0 < g x / f x := hyb.trans hq
  simp only [divIntegrand, if_neg hf0]
  rw [Fbar_pos hq0, ← ENNReal.ofReal_mul (Fh_nonneg hH hq0)]
  apply ENNReal.ofReal_le_ofReal
  have h5 := hF _ hq
  have hxp : 0 < x ^ (t + 1) := Real.rpow_pos_of_pos hx0 _
  have h6 : Real.log δ ≤ (t + 1) * Real.log x + Real.log (g x) := by
    have := Real.log_le_log hδ h1
    rwa [Real.log_mul hxp.ne' hgp.ne', Real.log_rpow hx0] at this
  have h7 : -Real.log (f x) - (t + 1) * Real.log x - c ≤ Real.log (g x / f x) := by
    rw [Real.log_div hgp.ne' hf0]
    have : -Real.log δ ≤ c := le_max_right _ _
    linarith
  have h8 : ε * x ^ t ≤ H (Real.log (g x / f x)) := h2.trans (hH.strictMono.monotone h7)
  have h9 : ε1 * (g x / f x) * H (Real.log (g x / f x)) * f x ≤ Fh H (g x / f x) * f x :=
    mul_le_mul_of_nonneg_right h5 hfp.le
  refine le_trans ?_ h9
  have h10 : ε1 * (g x / f x) * H (Real.log (g x / f x)) * f x =
      ε1 * (g x * H (Real.log (g x / f x))) := by field_simp
  rw [h10]
  have h11 : δ * x⁻¹ ≤ x ^ t * g x := by
    have : x ^ (t + 1) = x ^ t * x := by rw [Real.rpow_add hx0, Real.rpow_one]
    rw [this] at h1
    rw [← div_eq_mul_inv, div_le_iff₀ hx0]
    linarith
  have h12 := mul_le_mul_of_nonneg_left h8 hgp.le
  have h13 := mul_le_mul_of_nonneg_left h11 hε.le
  have h14 : ε * (δ * x⁻¹) ≤ g x * H (Real.log (g x / f x)) := by linarith
  have h15 := mul_le_mul_of_nonneg_left h14 hε1.le
  linarith

end Mf4

namespace Mf4
open FDivToolkit Filter Set MeasureTheory
open scoped Topology ENNReal

variable {H f g : ℝ → ℝ}

lemma Fbar_meas_comp (hH : IsAdmissibleH H) : ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
    ∀ y, 0 ≤ y → G y = Fbar H y := by
  classical
  refine ⟨(Ioi (0:ℝ)).piecewise (fun y => ENNReal.ofReal (Fh H y)) (fun _ => F0 H), ?_, ?_⟩
  · exact ContinuousOn.measurable_piecewise
      (ENNReal.continuous_ofReal.comp_continuousOn (Fh_contOn hH)) continuousOn_const
      measurableSet_Ioi
  · intro y hy
    rcases hy.eq_or_lt with h | h
    · subst h; simp [Fbar_zero]
    · rw [piecewise_eq_of_mem _ _ _ (mem_Ioi.2 h), Fbar_pos h]

lemma divI_meas (hH : IsAdmissibleH H) (hf : IsRefModel f) (hg : IsDensity g) :
    Measurable (divIntegrand (Fbar H) f g) := by
  classical
  obtain ⟨G, hG, hGe⟩ := Fbar_meas_comp hH
  have : divIntegrand (Fbar H) f g =
      fun x => if f x = 0 then 0 else G (g x / f x) * ENNReal.ofReal (f x) := by
    funext x
    unfold divIntegrand
    split_ifs with h
    · rfl
    · rw [hGe _ (div_nonneg (hg.nonneg x) (hf.nonneg x))]
  rw [this]
  exact Measurable.ite (hf.measurable (measurableSet_singleton 0)) measurable_const
    ((hG.comp (hg.measurable.div hf.measurable)).mul hf.measurable.ennreal_ofReal)

/-- real-valued divergence integrand -/
noncomputable def P (H f g : ℝ → ℝ) (x : ℝ) : ℝ := (divIntegrand (Fbar H) f g x).toReal

lemma fdiv_ac (h : fDiv (Fbar H) f g ≠ ⊤) : densityMeasure g ≪ densityMeasure f := by
  by_contra hc
  exact h (by simp [fDiv, hc])

lemma fdiv_lint (h : fDiv (Fbar H) f g ≠ ⊤) :
    fDiv (Fbar H) f g = ∫⁻ x, divIntegrand (Fbar H) f g x := by
  unfold fDiv; rw [if_pos (fdiv_ac h)]

lemma P_int (hH : IsAdmissibleH H) (hf : IsRefModel f) (hg : IsDensity g)
    (h : fDiv (Fbar H) f g ≠ ⊤) : Integrable (P H f g) :=
  integrable_toReal_of_lintegral_ne_top (divI_meas hH hf hg).aemeasurable (fdiv_lint h ▸ h)

lemma P_integral (hH : IsAdmissibleH H) (hf : IsRefModel f) (hg : IsDensity g)
    (h : fDiv (Fbar H) f g ≠ ⊤) : ∫ x, P H f g x = (fDiv (Fbar H) f g).toReal := by
  rw [fdiv_lint h]
  exact integral_toReal (divI_meas hH hf hg).aemeasurable
    (ae_lt_top (divI_meas hH hf hg) (fdiv_lint h ▸ h))

lemma pt (hH : IsAdmissibleH H) (hf : IsRefModel f) (hg : IsDensity g)
    (h : fDiv (Fbar H) f g ≠ ⊤) : ∀ᵐ x, ∀ s, s * g x ≤ P H f g x + Fs H s * f x ∧
      (s * g x = P H f g x + Fs H s * f x → g x = E H s * f x) := by
  filter_upwards [ae_z hf.measurable hg (fdiv_ac h),
    ae_lt_top (divI_meas hH hf hg) (fdiv_lint h ▸ h)] with x h0 hfin s
  by_cases hf0 : f x = 0
  · simp [h0 hf0, hf0, P, divIntegrand]
  have hfp : 0 < f x := lt_of_le_of_ne (hf.nonneg x) (Ne.symm hf0)
  have hq : 0 ≤ g x / f x := div_nonneg (hg.nonneg x) hfp.le
  have hP : P H f g x = (Fbar H (g x / f x)).toReal * f x := by
    simp [P, divIntegrand, hf0, ENNReal.toReal_mul, ENNReal.toReal_ofReal hfp.le]
  have hF : Fbar H (g x / f x) ≠ ⊤ := by
    intro ht
    simp [divIntegrand, hf0, ht, ENNReal.top_mul, hfp] at hfin
  have hgq : g x = g x / f x * f x := by field_simp
  constructor
  · have := mul_le_mul_of_nonneg_right (fenchel_le hH s hq hF) hfp.le
    rw [hP]
    have e : s * g x = s * (g x / f x) * f x := by rw [mul_assoc, ← hgq]
    linarith
  · intro heq
    by_contra hne
    have hne' : g x / f x ≠ E H s := fun h' => hne (by rw [← h', ← hgq])
    have := mul_lt_mul_of_pos_right (fenchel_lt hH s hq hF hne') hfp
    rw [hP] at heq
    have e : s * g x = s * (g x / f x) * f x := by rw [mul_assoc, ← hgq]
    linarith

lemma mean_int (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (hg : IsDensity g)
    (h : fDiv (Fbar H) f g ≠ ⊤) : Integrable fun x => x * g x := by
  have h1 : Integrable fun x => |x| * E H |x| * f x := by
    simpa using cond5E hH h5 zero_le_one
  refine ((P_int hH hf hg h).add h1).mono'
    (measurable_id.mul hg.measurable).aestronglyMeasurable ?_
  filter_upwards [pt hH hf hg h] with x hx
  have h2 := (hx |x|).1
  have h3 := Fs_bound hH |x|
  rw [abs_abs] at h3
  have h4 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) (hf.nonneg x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg x)]
  simp only [Pi.add_apply]
  linarith

/-- integrated Fenchel inequality -/
lemma fen_int (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (hg : IsDensity g)
    (h : fDiv (Fbar H) f g ≠ ⊤) (c a : ℝ) :
    c + a * (∫ x, x * g x) ≤ (fDiv (Fbar H) f g).toReal + ∫ x, Fs H (c + a * x) * f x ∧
    (c + a * (∫ x, x * g x) = (fDiv (Fbar H) f g).toReal + ∫ x, Fs H (c + a * x) * f x →
      g =ᵐ[volume] fun x => E H (c + a * x) * f x) := by
  have hm := mean_int hH hf h5 hg h
  have hL : Integrable fun x => (c + a * x) * g x := by
    refine (((f_int hg).const_mul c).add (hm.const_mul a)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have hR : Integrable fun x => P H f g x + Fs H (c + a * x) * f x :=
    (P_int hH hf hg h).add (Fs_int hH hf h5 c a)
  have eL : ∫ x, (c + a * x) * g x = c + a * ∫ x, x * g x := by
    have : (fun x => (c + a * x) * g x) = fun x => c * g x + a * (x * g x) := by
      funext x; ring
    rw [this, integral_add ((f_int hg).const_mul c) (hm.const_mul a), integral_const_mul,
      integral_const_mul, hg.integral_eq_one, mul_one]
  have eR : ∫ x, (P H f g x + Fs H (c + a * x) * f x) =
      (fDiv (Fbar H) f g).toReal + ∫ x, Fs H (c + a * x) * f x := by
    rw [integral_add (P_int hH hf hg h) (Fs_int hH hf h5 c a), P_integral hH hf hg h]
  have hle : (fun x => (c + a * x) * g x) ≤ᵐ[volume]
      fun x => P H f g x + Fs H (c + a * x) * f x := by
    filter_upwards [pt hH hf hg h] with x hx using (hx _).1
  rw [← eL, ← eR]
  refine ⟨integral_mono_ae hL hR hle, fun heq => ?_⟩
  have := (integral_eq_iff_of_ae_le hL hR hle).1 heq
  filter_upwards [this, pt hH hf hg h] with x h1 h2
  exact (h2 _).2 h1

lemma ball_fin {κ : ℝ} (hg : g ∈ ball H f κ) : fDiv (Fbar H) f g ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg.2

lemma ball_toReal {κ : ℝ} (hκ : 0 ≤ κ) (hg : g ∈ ball H f κ) :
    (fDiv (Fbar H) f g).toReal ≤ κ := ENNReal.toReal_le_of_le_ofReal hκ hg.2

lemma mean_bd (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) {κ : ℝ} (hκ : 0 ≤ κ)
    (hg : g ∈ ball H f κ) : ∫ x, x * g x ≤ κ + ∫ x, Fs H (0 + 1 * x) * f x := by
  have := (fen_int hH hf h5 hg.1 (ball_fin hg) 0 1).1
  have h2 := ball_toReal hκ hg
  linarith

lemma gwc_dens (hH : IsAdmissibleH H) (hf : IsRefModel f) {α : ℝ × ℝ}
    (h1 : ∫ x, gwc H f α x = 1) : IsDensity (gwc H f α) where
  nonneg := fun x => by rw [gwc_eq]; exact mul_nonneg (E_nonneg _) (hf.nonneg x)
  measurable := gwc_meas hH hf α
  integral_eq_one := h1

lemma gwc_ident (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) {α : ℝ × ℝ}
    (h1 : ∫ x, gwc H f α x = 1) :
    α.1 + α.2 * (∫ x, x * gwc H f α x) =
      Dv H f α.1 α.2 + ∫ x, Fs H (α.1 + α.2 * x) * f x := by
  rw [Dv_eq hH hf h5]
  rw [gwc_eq] at h1 ⊢
  rw [h1]; ring

lemma opt (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) {κ : ℝ} (hκ : 0 < κ)
    {α : ℝ × ℝ} (hα : IsWcParam H f κ α) (hg : g ∈ ball H f κ) :
    ∫ x, x * g x ≤ ∫ x, x * gwc H f α x ∧
    (∫ x, x * g x = ∫ x, x * gwc H f α x → g =ᵐ[volume] gwc H f α) := by
  obtain ⟨ha, h1, h2⟩ := hα
  rw [gwc_fdiv hH hf h5, ENNReal.ofReal_eq_ofReal_iff (Dv_nonneg hf _ _) hκ.le] at h2
  have h3 := gwc_ident hH hf h5 h1
  obtain ⟨h4, h5'⟩ := fen_int hH hf h5 hg.1 (ball_fin hg) α.1 α.2
  have h6 := ball_toReal hκ.le hg
  constructor
  · by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_left h ha
    linarith
  · intro heq
    rw [gwc_eq]
    apply h5'
    rw [heq] at h4 ⊢
    linarith

lemma E_inj_pos (hH : IsAdmissibleH H) {s t : ℝ} (hs : 0 < E H s) (h : E H s = E H t) : s = t := by
  obtain ⟨u, rfl⟩ := E_pos_iff.1 hs
  obtain ⟨v, rfl⟩ := E_pos_iff.1 (h ▸ hs)
  rw [E_H hH, E_H hH, Real.exp_eq_exp] at h
  rw [h]

lemma param_unique (hH : IsAdmissibleH H) {α β : ℝ × ℝ}
    (h1 : ∫ x, gwc H f α x = 1) (h : gwc H f β =ᵐ[volume] gwc H f α) (hf : IsRefModel f) :
    β = α := by
  set T : Set ℝ := {x | 0 < gwc H f α x ∧ gwc H f β x = gwc H f α x} with hT
  have hT0 : ¬ T.Subsingleton := by
    intro hs
    have h0 : volume T = 0 := hs.measure_zero _
    have h2 : gwc H f α =ᵐ[volume] fun _ => 0 := by
      have h3 : ∀ᵐ x, x ∉ T := measure_eq_zero_iff_ae_notMem.1 h0
      filter_upwards [h3, h] with x h4 h5
      by_contra h6
      refine h4 ⟨lt_of_le_of_ne ?_ (Ne.symm h6), h5⟩
      rw [gwc_eq]; exact mul_nonneg (E_nonneg _) (hf.nonneg x)
    rw [integral_congr_ae h2] at h1
    simp at h1
  have hlin : ∀ x ∈ T, α.1 + α.2 * x = β.1 + β.2 * x := by
    rintro x ⟨hx1, hx2⟩
    rw [gwc_eq] at hx1 hx2
    simp only [gwc_eq] at hx1 hx2
    have hfp : 0 < f x := lt_of_le_of_ne (hf.nonneg x) (by rintro h; simp [← h] at hx1)
    have hE : 0 < E H (α.1 + α.2 * x) := pos_of_mul_pos_left hx1 hfp.le
    exact E_inj_pos hH hE (mul_right_cancel₀ hfp.ne' hx2).symm
  obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.1 hT0
  have e1 := hlin x hx
  have e2 := hlin y hy
  have e3 : (α.2 - β.2) * (x - y) = 0 := by linarith
  have e4 : α.2 = β.2 := by
    rcases mul_eq_zero.1 e3 with h | h
    · linarith
    · exact absurd (sub_eq_zero.1 h) hxy
  rw [e4] at e1
  exact Prod.ext (by linarith) e4.symm

/-- normalisation integral -/
noncomputable def N (H f : ℝ → ℝ) (c a : ℝ) : ℝ := ∫ x, E H (c + a * x) * f x

lemma cont_param (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (K : ℝ → ℝ → ℝ)
    (hb : ∀ M A c a x : ℝ, |c| ≤ M → |a| ≤ A →
      |φ (c + a * x) * f x| ≤ K M A * ((1 + |x|) * E H (M + A * |x|) * f x)) :
    Continuous fun p : ℝ × ℝ => ∫ x, φ (p.1 + p.2 * x) * f x := by
  rw [continuous_iff_continuousAt]
  intro p
  refine continuousAt_of_dominated (bound := fun x => K (|p.1| + 1) (|p.2| + 1) *
    ((1 + |x|) * E H ((|p.1| + 1) + (|p.2| + 1) * |x|) * f x)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun q => meas_comp hφ hf _ _
  · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1| < |p.1| + 1 :=
      (by fun_prop : Continuous fun q : ℝ × ℝ => |q.1|).continuousAt.eventually
        (Iio_mem_nhds (by linarith))
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2| < |p.2| + 1 :=
      (by fun_prop : Continuous fun q : ℝ × ℝ => |q.2|).continuousAt.eventually
        (Iio_mem_nhds (by linarith))
    filter_upwards [h1, h2] with q h1 h2
    exact Eventually.of_forall fun x => hb _ _ _ _ x h1.le h2.le
  · exact (dom hH hf h5 (by positivity) (by positivity)).const_mul _
  · refine Eventually.of_forall fun x => ?_
    exact ((hφ.comp (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 + q.2 * x)).mul
      continuous_const).continuousAt

lemma N_cont (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) :
    Continuous fun p : ℝ × ℝ => N H f p.1 p.2 := by
  refine cont_param hH hf h5 (E_continuous hH) (fun _ _ => 1) ?_
  intro M A c a x hc ha
  rw [one_mul]
  refine le_trans ?_ (E_bd hH hf hc ha x)
  nlinarith [abs_nonneg x, abs_nonneg (E H (c + a * x) * f x)]

lemma Dv_cont (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) :
    Continuous fun p : ℝ × ℝ => Dv H f p.1 p.2 := by
  refine cont_param hH hf h5 (φ := fun s => s * E H s - Fs H s)
    ((continuous_id.mul (E_continuous hH)).sub (Fs_continuous hH)) (fun M A => 2 * (M + A)) ?_
  intro M A c a x hc ha
  have h1 := sE_bd hH hf hc ha x
  have h2 := Fs_bd hH hf hc ha x
  rw [sub_mul]
  refine (abs_sub _ _).trans ?_
  linarith

lemma E_strict (hH : IsAdmissibleH H) {s t : ℝ} (hs : 0 < E H s) (hst : s < t) :
    E H s < E H t := by
  obtain ⟨u, rfl⟩ := E_pos_iff.1 hs
  rw [E_H hH, lt_E_iff hH (Real.exp_pos u), Real.log_exp]
  exact hst

lemma N_mono (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (a : ℝ) {c d : ℝ}
    (h : c ≤ d) : N H f c a ≤ N H f d a :=
  integral_mono (E_int hH hf h5 c a) (E_int hH hf h5 d a) fun x =>
    mul_le_mul_of_nonneg_right (E_mono hH (by linarith)) (hf.nonneg x)

lemma N_lt (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (a : ℝ) {c d : ℝ}
    (h : c < d) (hc : 0 < N H f c a) : N H f c a < N H f d a := by
  refine lt_of_le_of_ne (N_mono hH hf h5 a h.le) fun heq => ?_
  have := (integral_eq_iff_of_ae_le (E_int hH hf h5 c a) (E_int hH hf h5 d a)
    (Eventually.of_forall fun x =>
      mul_le_mul_of_nonneg_right (E_mono hH (by linarith)) (hf.nonneg x))).1 heq
  have h0 : (fun x => E H (c + a * x) * f x) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [this] with x hx
    by_contra hne
    have hf0 : f x ≠ 0 := fun h => hne (by simp [h])
    have hE : 0 < E H (c + a * x) :=
      lt_of_le_of_ne (E_nonneg _) fun h => hne (by simp [← h])
    have h2 := E_strict hH hE (by linarith : c + a * x < d + a * x)
    exact h2.ne (mul_right_cancel₀ hf0 hx)
  unfold N at hc
  rw [integral_congr_ae h0] at hc
  simp at hc

lemma ex_c (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (a : ℝ) :
    ∃ c, N H f c a = 1 := by
  have hcont : Continuous fun c => N H f c a :=
    (N_cont hH hf h5).comp (by fun_prop : Continuous fun c : ℝ => (c, a))
  have hlo : Tendsto (fun c => N H f c a) atBot (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (1 + |x|) * E H (0 + |a| * |x|) * f x) ?_ ?_
      (dom hH hf h5 le_rfl (abs_nonneg a)) ?_
    · exact Eventually.of_forall fun c => meas_comp (E_continuous hH) hf c a
    · filter_upwards [eventually_le_atBot 0] with c hc
      refine Eventually.of_forall fun x => ?_
      have hf0 := hf.nonneg x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0, abs_of_nonneg (E_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ hf0
      have h1 : E H (c + a * x) ≤ E H (0 + |a| * |x|) := by
        refine E_mono hH (add_le_add hc ?_)
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg x, E_nonneg (H := H) (0 + |a| * |x|)]
    · refine Eventually.of_forall fun x => ?_
      have h1 : Tendsto (fun c => E H (c + a * x)) atBot (𝓝 0) := by
        rw [tendsto_order]
        refine ⟨fun b hb => Eventually.of_forall fun c => lt_of_lt_of_le hb (E_nonneg _),
          fun b hb => ?_⟩
        filter_upwards [eventually_lt_atBot (H (Real.log b) - a * x)] with c hc
        exact (E_lt_iff hH hb).2 (by linarith)
      simpa using h1.mul_const (f x)
  have hhi : Tendsto (fun c => ∫ x, min (E H (c + a * x)) 2 * f x) atTop
      (𝓝 (∫ x, 2 * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 2 * f x) ?_ ?_
      ((f_int hf.toIsDensity).const_mul 2) ?_
    · exact Eventually.of_forall fun c =>
        meas_comp (φ := fun s => min (E H s) 2) ((E_continuous hH).min continuous_const) hf c a
    · refine Eventually.of_forall fun c => Eventually.of_forall fun x => ?_
      have hf0 := hf.nonneg x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0,
        abs_of_nonneg (le_min (E_nonneg _) (by norm_num))]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hf0
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (H (Real.log 2) - a * x)] with c hc
      rw [min_eq_right ((lt_E_iff hH two_pos).2 (by linarith)).le]
  rw [integral_const_mul, hf.integral_eq_one] at hhi
  rw [integral_zero] at hlo
  obtain ⟨c1, hc1⟩ := (hlo.eventually (Iio_mem_nhds one_pos)).exists
  obtain ⟨c2, hc2⟩ := (hhi.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ) < 2 * 1))).exists
  have h2 : 1 ≤ N H f c2 a := by
    refine (le_of_lt hc2).trans (integral_mono_of_nonneg ?_ (E_int hH hf h5 c2 a) ?_)
    · exact Eventually.of_forall fun x =>
        mul_nonneg (le_min (E_nonneg _) (by norm_num)) (hf.nonneg x)
    · exact Eventually.of_forall fun x =>
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hf.nonneg x)
  exact mem_range_of_exists_le_of_exists_ge hcont ⟨c1, le_of_lt hc1⟩ ⟨c2, h2⟩

/-- the normalising constant -/
noncomputable def cc (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (a : ℝ) : ℝ :=
  (ex_c hH hf h5 a).choose

lemma cc_spec (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (a : ℝ) :
    N H f (cc hH hf h5 a) a = 1 := (ex_c hH hf h5 a).choose_spec

lemma cc_lt (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) {a l : ℝ} :
    l < cc hH hf h5 a ↔ N H f l a < 1 := by
  constructor
  · intro h
    by_contra h2
    push Not at h2
    have := N_lt hH hf h5 a h (by linarith)
    rw [cc_spec] at this
    linarith
  · intro h
    by_contra h2
    push Not at h2
    have := N_mono hH hf h5 a h2
    rw [cc_spec] at this
    linarith

lemma lt_cc (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) {a u : ℝ} :
    cc hH hf h5 a < u ↔ 1 < N H f u a := by
  constructor
  · intro h
    have := N_lt hH hf h5 a h (by rw [cc_spec]; exact one_pos)
    rwa [cc_spec] at this
  · intro h
    by_contra h2
    push Not at h2
    have := N_mono hH hf h5 a h2
    rw [cc_spec] at this
    linarith

lemma cc_cont (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) :
    Continuous (cc hH hf h5) := by
  have hN : ∀ c, Continuous fun a => N H f c a := fun c =>
    (N_cont hH hf h5).comp (by fun_prop : Continuous fun a : ℝ => (c, a))
  rw [continuous_iff_continuousAt]
  intro a0
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro l hl
    filter_upwards [(hN l).continuousAt.eventually (Iio_mem_nhds ((cc_lt hH hf h5).1 hl))] with a ha
    exact (cc_lt hH hf h5).2 ha
  · intro u hu
    filter_upwards [(hN u).continuousAt.eventually (Ioi_mem_nhds ((lt_cc hH hf h5).1 hu))] with a ha
    exact (lt_cc hH hf h5).2 ha

lemma cc_zero (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) :
    cc hH hf h5 0 = 0 := by
  have h0 : N H f 0 0 = 1 := by
    unfold N; simp [E_zero hH, hf.integral_eq_one]
  refine le_antisymm ?_ ?_
  · by_contra h
    push Not at h
    have := (cc_lt hH hf h5).1 h
    linarith
  · by_contra h
    push Not at h
    have := (lt_cc hH hf h5).1 h
    linarith

end Mf4

namespace Mf4
open FDivToolkit Filter Set MeasureTheory
open scoped Topology ENNReal

variable {H f g : ℝ → ℝ}

lemma Dv_zero (hH : IsAdmissibleH H) : Dv H f 0 0 = 0 := by
  have h : Fs H 0 = 0 := by
    unfold Fs; rw [E_zero hH, Fbar_pos_toReal hH one_pos, Fh_one]; ring
  unfold Dv; simp [h]

lemma Fbar_toReal_eq_zero (hH : IsAdmissibleH H) {s : ℝ}
    (h : (Fbar H (E H s)).toReal = 0) : s = 0 := by
  have hne := Fbar_E_ne hH s
  have h1 : E H s = 1 := by
    rcases (E_nonneg (H := H) s).eq_or_lt with h2 | h2
    · exfalso
      rw [← h2, Fbar_zero] at h hne
      rcases (ENNReal.toReal_eq_zero_iff _).1 h with h3 | h3
      · exact (F0_pos hH).ne' h3
      · exact hne h3
    · by_contra h3
      rw [Fbar_pos_toReal hH h2] at h
      exact (Fh_pos hH h2 h3).ne' h
  exact E_inj_pos hH (by rw [h1]; exact one_pos) (by rw [h1, E_zero hH])

lemma Dv_pos (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) (c : ℝ) {a : ℝ}
    (ha : 0 < a) : 0 < Dv H f c a := by
  refine lt_of_le_of_ne (Dv_nonneg hf c a) fun heq => ?_
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => Dv_nn hf c a x)
    (Dv_int hH hf h5 c a)).1 heq.symm
  have h1 : f =ᵐ[volume] fun _ => 0 := by
    have h2 : ∀ᵐ x : ℝ, x ≠ -c / a := by
      rw [ae_iff]; simp
    filter_upwards [h0, h2] with x hx hx2
    by_contra hf0
    simp only [Pi.zero_apply] at hx
    rcases mul_eq_zero.1 hx with h | h
    · rw [sE_Fs] at h
      have := Fbar_toReal_eq_zero hH h
      apply hx2
      field_simp
      linarith
    · exact hf0 h
  have := hf.integral_eq_one
  rw [integral_congr_ae h1] at this
  simp at this

/-- far-out mixture has large mean and finite divergence -/
lemma mix (hf : IsRefModel f) (hS : ¬ BddAbove (refSupport f)) (M : ℝ) :
    ∃ g, IsDensity g ∧ fDiv (Fbar H) f g ≠ ⊤ ∧
      (∫ x, x * f x) / 2 + M / 2 ≤ ∫ x, x * g x := by
  classical
  have hfi := f_int hf.toIsDensity
  have hxf : Integrable fun x => x * f x := by
    refine hf.integrable_abs_mul.mono' (measurable_id.mul hf.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
  set v := ∫ x in Ioi M, f x with hv
  have hv0 : 0 < v := by
    obtain ⟨s, hs, hsM⟩ := not_bddAbove_iff.1 hS M
    have h1 : 0 < densityMeasure f (Ioi M) :=
      (Measure.mem_support_iff_forall s).1 hs _ (Ioi_mem_nhds hsM)
    refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi fun x _ => hf.nonneg x) fun h => ?_
    unfold densityMeasure at h1
    rw [withDensity_apply _ measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
      hfi.integrableOn (Eventually.of_forall hf.nonneg), ← hv, ← h] at h1
    simp at h1
  set I := (Ioi M).indicator f with hI
  have hIi : Integrable I := hfi.indicator measurableSet_Ioi
  have hIint : ∫ x, I x = v := integral_indicator measurableSet_Ioi
  have hxI : Integrable fun x => x * I x := by
    refine (hxf.indicator (s := Ioi M) measurableSet_Ioi).congr (Eventually.of_forall fun x => ?_)
    simp only [hI, indicator]; split_ifs <;> simp
  have hxIge : M * v ≤ ∫ x, x * I x := by
    rw [← hIint, ← integral_const_mul]
    refine integral_mono (hIi.const_mul M) hxI fun x => ?_
    simp only [hI, indicator]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (le_of_lt h) (hf.nonneg x)
    · simp
  have hI0 : ∀ x, 0 ≤ I x := fun x => indicator_nonneg (fun x _ => hf.nonneg x) x
  refine ⟨fun x => 1 / 2 * f x + 1 / (2 * v) * I x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    have := hf.nonneg x; have := hI0 x
    positivity
  · exact (hf.measurable.const_mul _).add ((hf.measurable.indicator measurableSet_Ioi).const_mul _)
  · rw [integral_add (hfi.const_mul _) (hIi.const_mul _), integral_const_mul, integral_const_mul,
      hIint, hf.integral_eq_one]
    field_simp; norm_num
  · have hac : densityMeasure (fun x => 1 / 2 * f x + 1 / (2 * v) * I x) ≪ densityMeasure f := by
      refine ac_of hf.nonneg hf.measurable ((hf.measurable.const_mul _).add
        ((hf.measurable.indicator measurableSet_Ioi).const_mul _)) fun x hx => ?_
      simp [hI, indicator, hx]
    unfold fDiv
    rw [if_pos hac]
    set B := Fbar H (1 / 2) + Fbar H (1 / 2 + 1 / (2 * v)) with hB
    have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2
      ⟨Fbar_pos_ne (by norm_num), Fbar_pos_ne (by positivity)⟩
    have hle : ∀ x, divIntegrand (Fbar H) f (fun x => 1 / 2 * f x + 1 / (2 * v) * I x) x ≤
        B * ENNReal.ofReal (f x) := by
      intro x
      unfold divIntegrand
      split_ifs with h
      · exact zero_le
      · gcongr
        by_cases hx : x ∈ Ioi M
        · have : (1 / 2 * f x + 1 / (2 * v) * I x) / f x = 1 / 2 + 1 / (2 * v) := by
            rw [hI, indicator_of_mem hx]; field_simp
          rw [this]; exact le_add_self
        · have : (1 / 2 * f x + 1 / (2 * v) * I x) / f x = 1 / 2 := by
            rw [hI, indicator_of_notMem hx]; field_simp; ring
          rw [this]; exact le_self_add
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf.nonneg)]
    exact ENNReal.mul_ne_top hBt ENNReal.ofReal_ne_top
  · have e : ∀ x, x * (1 / 2 * f x + 1 / (2 * v) * I x) =
        1 / 2 * (x * f x) + 1 / (2 * v) * (x * I x) := fun x => by ring
    simp only [e]
    rw [integral_add (hxf.const_mul _) (hxI.const_mul _), integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hxIge (by positivity : 0 ≤ 1 / (2 * v))
    have h2 : 1 / (2 * v) * (M * v) = M / 2 := by field_simp
    linarith

lemma prop1 (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) :
    (∀ κ : ℝ, 0 < κ →
      (∀ g ∈ ball H f κ, Integrable fun x => x * g x) ∧ BddAbove (meanSet H f κ)) ∧
    ∃ κmax : ℝ≥0∞, 0 < κmax ∧ (¬ BddAbove (refSupport f) → κmax = ⊤) ∧
      ∀ κ : ℝ, 0 < κ → ENNReal.ofReal κ < κmax →
        ∃ α : ℝ × ℝ, IsWcParam H f κ α ∧
          gwc H f α ∈ ball H f κ ∧
          IsGreatest (meanSet H f κ) (∫ x, x * gwc H f α x) ∧
          (∀ g ∈ ball H f κ, ∫ x, x * g x = ∫ x, x * gwc H f α x → g =ᵐ[volume] gwc H f α) ∧
          ∀ β : ℝ × ℝ, IsWcParam H f κ β → β = α := by
  refine ⟨fun κ hκ => ⟨fun g hg => mean_int hH hf h5 hg.1 (ball_fin hg), ?_⟩, ?_⟩
  · refine ⟨κ + ∫ x, Fs H (0 + 1 * x) * f x, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact mean_bd hH hf h5 hκ.le hg
  set D : ℝ → ℝ := fun a => Dv H f (cc hH hf h5 a) a with hD
  have hDc : Continuous D := (Dv_cont hH hf h5).comp ((cc_cont hH hf h5).prodMk continuous_id)
  have hD0 : D 0 = 0 := by simp only [hD]; rw [cc_zero, Dv_zero hH]
  have hn : ∀ a, ∫ x, gwc H f (cc hH hf h5 a, a) x = 1 := fun a => by
    rw [gwc_eq]; exact cc_spec hH hf h5 a
  refine ⟨⨆ a ∈ Ioi (0:ℝ), ENNReal.ofReal (D a), ?_, ?_, ?_⟩
  · refine lt_of_lt_of_le 
      (ENNReal.ofReal_pos.2 (Dv_pos hH hf h5 (cc hH hf h5 1) one_pos)) ?_
    exact le_iSup₂ (f := fun a (_ : a ∈ Ioi (0:ℝ)) => ENNReal.ofReal (D a)) 1 (mem_Ioi.2 one_pos)
  · intro hS
    by_contra hne
    set K0 := (⨆ a ∈ Ioi (0:ℝ), ENNReal.ofReal (D a)).toReal with hK0
    have hDK : ∀ a, 0 < a → ENNReal.ofReal (D a) ≤ ENNReal.ofReal K0 := fun a ha => by
      rw [hK0, ENNReal.ofReal_toReal hne]
      exact le_iSup₂ (f := fun a (_ : a ∈ Ioi (0:ℝ)) => ENNReal.ofReal (D a)) a ha
    have hK00 : 0 ≤ K0 := ENNReal.toReal_nonneg
    set B := K0 + ∫ x, Fs H (0 + 1 * x) * f x with hB
    obtain ⟨g, hg, hgf, hgm⟩ := mix (H := H) hf hS (2 * (B + 2) - ∫ x, x * f x)
    set D' := (fDiv (Fbar H) f g).toReal with hD'
    have hD'0 : 0 ≤ D' := ENNReal.toReal_nonneg
    have ha : 0 < D' + 1 := by linarith
    have h1 := (fen_int hH hf h5 hg hgf (cc hH hf h5 (D' + 1)) (D' + 1)).1
    have h2 := gwc_ident hH hf h5 (hn (D' + 1))
    have h3 : gwc H f (cc hH hf h5 (D' + 1), D' + 1) ∈ ball H f K0 :=
      ⟨gwc_dens hH hf (hn _), by rw [gwc_fdiv hH hf h5]; exact hDK _ ha⟩
    have h4 := mean_bd hH hf h5 hK00 h3
    have h5' := Dv_nonneg (H := H) hf (cc hH hf h5 (D' + 1)) (D' + 1)
    simp only at h2
    have h6 : (D' + 1) * (∫ x, x * g x) - D' ≤
        (D' + 1) * ∫ x, x * gwc H f (cc hH hf h5 (D' + 1), D' + 1) x := by linarith
    have h7 := mul_le_mul_of_nonneg_left h4 ha.le
    have h8 : B + 2 ≤ ∫ x, x * g x := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 ha.le
    linarith
  · intro κ hκ hlt
    simp only [lt_iSup_iff] at hlt
    obtain ⟨a, ha, hκa⟩ := hlt
    have hκa' : κ < D a := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hκ.le).1 hκa
    obtain ⟨b, hb, hbκ⟩ := intermediate_value_Icc (le_of_lt ha) hDc.continuousOn
      (⟨by rw [hD0]; exact hκ.le, hκa'.le⟩ : κ ∈ Icc (D 0) (D a))
    have hb0 : 0 < b := by
      refine lt_of_le_of_ne hb.1 fun h => ?_
      rw [← h, hD0] at hbκ
      exact hκ.ne hbκ
    have hw : IsWcParam H f κ (cc hH hf h5 b, b) :=
      ⟨hb0, hn b, by rw [gwc_fdiv hH hf h5, ← hbκ]⟩
    have hmem : ∀ β, IsWcParam H f κ β → gwc H f β ∈ ball H f κ := fun β hβ =>
      ⟨gwc_dens hH hf hβ.2.1, hβ.2.2.le⟩
    refine ⟨(cc hH hf h5 b, b), hw, hmem _ hw, ⟨⟨_, hmem _ hw, rfl⟩, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact (opt hH hf h5 hκ hw hg).1
    · exact fun g hg => (opt hH hf h5 hκ hw hg).2
    · intro β hβ
      have h1 := opt hH hf h5 hκ hw (hmem β hβ)
      have h2 := (opt hH hf h5 hκ hβ (hmem _ hw)).1
      exact param_unique hH hw.2.1 (h1.2 (le_antisymm h1.1 h2)) hf

end Mf4

namespace Mf4
open FDivToolkit Filter Set MeasureTheory
open scoped Topology ENNReal

variable {k θ : ℝ} {f : ℝ → ℝ}

lemma wF0 (hk : 0 < k) (hθ : max k 1 < θ) : F0 (weibullH k θ) = 1 := by
  have hH := wH_adm hk hθ
  have h1 : ∀ y ∈ Ioo (0:ℝ) 1, Fh (weibullH k θ) y = y * Real.log y - y + 1 := by
    intro y hy
    unfold Fh
    have : ∫ z in (1:ℝ)..y, weibullH k θ (Real.log z) = ∫ z in (1:ℝ)..y, Real.log z := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_ge hy.2.le] at hz
      exact wH_nonpos (Real.log_nonpos (hy.1.le.trans hz.1) hz.2)
    rw [this, integral_log]; simp
  have h2 : Tendsto (fun y : ℝ => ENNReal.ofReal (y * Real.log y - y + 1)) (𝓝[>] 0) (𝓝 1) := by
    have h3 : Continuous fun y : ℝ => y * Real.log y - y + 1 :=
      (Real.continuous_mul_log.sub continuous_id).add continuous_const
    have h4 := (ENNReal.continuous_ofReal.comp h3).tendsto 0
    simp only [Function.comp, Real.log_zero, mul_zero, sub_zero, zero_add, ENNReal.ofReal_one] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (F0_tendsto hH) (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
  rw [h1 y hy]

lemma θpos (hk : 0 < k) (hθ : max k 1 < θ) : 0 < θ :=
  hk.trans (lt_of_le_of_lt (le_max_left _ _) hθ)

lemma pow_pow (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : (x ^ k) ^ (θ / k) = x ^ θ := by
  rw [← Real.rpow_mul hx]; congr 1; field_simp

lemma wUp (hk : 0 < k) (hθ : max k 1 < θ) (hΘ : WeibullTail f k) :
    ∃ C : ℝ, ∀ᶠ x in atTop, 0 < f x ∧ weibullH k θ (-Real.log (f x)) ≤ C * x ^ θ := by
  obtain ⟨c1, c2, hc1, h⟩ := hΘ
  have hp := p_gt hk hθ
  have hθ0 := θpos hk hθ
  refine ⟨k / θ * (c2 + 1) ^ (θ / k), ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with x ⟨h1, h2, h3⟩ hx
  refine ⟨h1, ?_⟩
  have hxk : 1 ≤ x ^ k := Real.one_le_rpow hx hk.le
  have h0 : 0 ≤ -Real.log (f x) := le_trans (by positivity) h2
  rw [wH_nonneg h0]
  have hc2 : 0 ≤ c2 := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_neg_of_pos hc (by linarith : 0 < x ^ k)
    linarith
  have h4 : (-Real.log (f x) + 1) ^ (θ / k) ≤ ((c2 + 1) * x ^ k) ^ (θ / k) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  rw [Real.mul_rpow (by linarith) (by positivity), pow_pow hk (by linarith)] at h4
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma wH_low (hk : 0 < k) (hθ : max k 1 < θ) {y : ℝ} (hy : 1 ≤ y) :
    k / (2 * θ) * (y + 1) ^ (θ / k) ≤ weibullH k θ y := by
  have hp := p_gt hk hθ
  have hθ0 := θpos hk hθ
  rw [wH_nonneg (by linarith)]
  have h1 : (2:ℝ) ≤ (y + 1) ^ (θ / k) := by
    calc (2:ℝ) ≤ y + 1 := by linarith
      _ = (y + 1) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hp.le
  have h2 : k / (2 * θ) = k / θ * (1 / 2) := by field_simp
  rw [h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma wDer (hk : 0 < k) (hθ : max k 1 < θ) :
    ∃ C : ℝ, ∀ᶠ y in atTop, deriv (weibullH k θ) y ≤ C * weibullH k θ y := by
  have hp := p_gt hk hθ
  have hθ0 := θpos hk hθ
  refine ⟨2 * θ / k, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [wH_deriv_eq hk hθ, dW, max_eq_left (by linarith)]
  have h1 := mul_le_mul_of_nonneg_left (wH_low hk hθ hy) (by positivity : 0 ≤ 2 * θ / k)
  have h2 : 2 * θ / k * (k / (2 * θ) * (y + 1) ^ (θ / k)) = (y + 1) ^ (θ / k) := by field_simp
  rw [h2] at h1
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans h1

lemma wLow (hk : 0 < k) (hθ : max k 1 < θ) (hΘ : WeibullTail f k) {t : ℝ} (ht : t ∈ Ioo 1 θ)
    (c : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in atTop,
      f x = 0 ∨ ε * x ^ t ≤ weibullH k θ (-Real.log (f x) - (t + 1) * Real.log x - c) := by
  obtain ⟨c1, c2, hc1, h⟩ := hΘ
  have hp := p_gt hk hθ
  have hθ0 := θpos hk hθ
  refine ⟨k / (2 * θ) * (c1 / 2) ^ (θ / k), by positivity, ?_⟩
  have hl : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c1 / (4 * (t + 1)) * x ^ k := by
    have ht1 : 0 < c1 / (4 * (t + 1)) := by have := ht.1; positivity
    filter_upwards [(isLittleO_log_rpow_atTop hk).bound ht1, eventually_ge_atTop 1] with x h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ k)] at h1
    exact (le_abs_self _).trans h1
  have hb : ∀ᶠ x : ℝ in atTop, 4 / c1 * (|c| + 1) + 4 / c1 ≤ x ^ k :=
    (tendsto_rpow_atTop hk).eventually_ge_atTop _
  filter_upwards [h, hl, hb, eventually_ge_atTop 1] with x ⟨h1, h2, h3⟩ hl hb hx
  right
  have hxk : 1 ≤ x ^ k := Real.one_le_rpow hx hk.le
  have ht0 : 0 < t + 1 := by have := ht.1; linarith
  have e1 : (t + 1) * Real.log x ≤ c1 / 4 * x ^ k := by
    have := mul_le_mul_of_nonneg_left hl ht0.le
    have e : (t + 1) * (c1 / (4 * (t + 1)) * x ^ k) = c1 / 4 * x ^ k := by field_simp
    linarith
  have e2 : |c| + 2 ≤ c1 / 4 * x ^ k := by
    have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ c1 / 4)
    have e : c1 / 4 * (4 / c1 * (|c| + 1) + 4 / c1) = |c| + 2 := by field_simp; ring
    linarith
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  set u := -Real.log (f x) - (t + 1) * Real.log x - c with hu
  have h5 : c1 / 2 * x ^ k ≤ u + 1 := by linarith
  have hu1 : 1 ≤ u := by linarith
  refine le_trans ?_ (wH_low hk hθ hu1)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h6 : (c1 / 2 * x ^ k) ^ (θ / k) ≤ (u + 1) ^ (θ / k) :=
    Real.rpow_le_rpow (by positivity) h5 (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity), pow_pow hk (by linarith)] at h6
  refine le_trans ?_ h6
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ht.2.le) (by positivity)

lemma wHinv_le (hk : 0 < k) (hθ : max k 1 < θ) {s : ℝ} (hs : 0 ≤ s) :
    Hinv (weibullH k θ) s ≤ (θ / k * s + 1) ^ (k / θ) := by
  have hH := wH_adm hk hθ
  have hθ0 := θpos hk hθ
  set u := (θ / k * s + 1) ^ (k / θ) - 1 with hu
  have h1 : 1 ≤ (θ / k * s + 1) ^ (k / θ) :=
    Real.one_le_rpow (by have : 0 ≤ θ / k * s := by positivity
                         linarith) (by positivity)
  have h2 : weibullH k θ u = s := by
    rw [wH_nonneg (by linarith), hu, sub_add_cancel, ← Real.rpow_mul (by positivity)]
    have : k / θ * (θ / k) = 1 := by field_simp
    rw [this, Real.rpow_one]; field_simp; ring
  have h3 := Hinv_H hH u
  rw [h2] at h3
  rw [h3]; linarith

lemma wC7 (hk : 0 < k) (hθ : max k 1 < θ) (hf : IsRefModel f) (hS : refSupport f = Ici 0)
    (hΘ : WeibullTail f k) : Cond7 (weibullH k θ) f := by
  intro α hα
  have hθ0 := θpos hk hθ
  have hθ1 : 1 < θ := lt_of_le_of_lt (le_max_right _ _) hθ
  obtain ⟨c1, c2, hc1, h⟩ := hΘ
  have hq : k / θ < k := by rw [div_lt_iff₀ hθ0]; nlinarith
  set A := (θ / k * α + 1) ^ (k / θ) with hA
  have hA0 : 0 < A := by positivity
  have hl : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c1 / 6 * x ^ k := by
    filter_upwards [(isLittleO_log_rpow_atTop hk).bound (by positivity : 0 < c1 / 6),
      eventually_ge_atTop 1] with x h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ k)] at h1
    exact (le_abs_self _).trans h1
  have hp : ∀ᶠ x : ℝ in atTop, A * x ^ (k / θ) ≤ c1 / 2 * x ^ k := by
    filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hq)).eventually_ge_atTop (2 * A / c1),
      eventually_ge_atTop 1] with x h1 h2
    have hx0 : 0 < x := by linarith
    have e : x ^ k = x ^ (k - k / θ) * x ^ (k / θ) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c1 / 2)
    have e2 : c1 / 2 * (2 * A / c1) = A := by field_simp
    linarith
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h.and ((hl.and hp).and (eventually_ge_atTop (1:ℝ))))
  refine ⟨1, one_pos, 1, coc.2 ⟨max X 1, fun x hx => ?_⟩⟩
  rcases lt_or_ge x 0 with hx0 | hx0
  · have : f x = 0 := hf.eq_zero_of_notMem x (by rw [hS]; exact not_le.2 hx0)
    rw [this, mul_zero]; exact zero_le_one
  rw [abs_of_nonneg hx0] at hx ⊢
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hX x ((le_max_left _ _).trans hx)
  have hxp : 0 < x := by linarith
  have e1 : x ^ (2 + 1 : ℝ) = Real.exp (3 * Real.log x) := by
    rw [Real.rpow_def_of_pos hxp]; congr 1; ring
  have e2 : f x = Real.exp (Real.log (f x)) := (Real.exp_log h1).symm
  have e3 : Hinv (weibullH k θ) (α * x) ≤ A * x ^ (k / θ) := by
    refine (wHinv_le hk hθ (by positivity)).trans ?_
    rw [hA, ← Real.mul_rpow (by positivity) hx0]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    nlinarith
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_one_iff.2
  linarith

end Mf4

open MeasureTheory Filter Set
open scoped ENNReal

open FDivToolkit

theorem solution {k θ : ℝ} (hk : 0 < k) (hθ : max k 1 < θ) {H f : ℝ → ℝ} (hHdef : H = weibullH k θ)
    (hf : IsRefModel f) (hS : refSupport f = Ici 0) (hΘ : WeibullTail f k) :
    F0 H = 1 ∧
    (∃ C : ℝ, ∀ᶠ x in atTop, 0 < f x ∧ H (-Real.log (f x)) ≤ C * x ^ θ) ∧
    (∃ C : ℝ, ∀ᶠ y in atTop, deriv H y ≤ C * H y) ∧
    (∀ t ∈ Ioo 1 θ, ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in atTop,
      f x = 0 ∨ ε * x ^ t ≤ H (-Real.log (f x) - (t + 1) * Real.log x - c)) ∧
    Cond7 H f ∧
    (∀ κ : ℝ, 0 < κ →
      (∀ g ∈ ball H f κ, Integrable fun x => x * g x) ∧ BddAbove (meanSet H f κ) ∧
      ∃ α : ℝ × ℝ, IsWcParam H f κ α ∧
        gwc H f α ∈ ball H f κ ∧
        IsGreatest (meanSet H f κ) (∫ x, x * gwc H f α x) ∧
        (∀ g ∈ ball H f κ, ∫ x, x * g x = ∫ x, x * gwc H f α x → g =ᵐ[volume] gwc H f α) ∧
        ∀ β : ℝ × ℝ, IsWcParam H f κ β → β = α) ∧
    (∀ g : ℝ → ℝ, IsDensity g → densityMeasure g ≪ densityMeasure f →
      (∀ r : ℝ, 0 < r → ∫⁻ x in refSupport f ∩ Icc (-r) r, divIntegrand (Fbar H) f g x < ⊤) →
      (∃ c : ℝ, c < 1 ∧ ∀ᶠ x in cocompact ℝ, g x ≤ c) →
      ∫⁻ x in refSupport f, ENNReal.ofReal (|x| ^ θ * g x) < ⊤ →
      fDiv (Fbar H) f g < ⊤) ∧
    (∀ t ∈ Ioo 1 θ, ∀ g : ℝ → ℝ, IsDensity g → densityMeasure g ≪ densityMeasure f →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in atTop, δ ≤ x ^ (t + 1) * g x) →
      (∀ M : ℝ, ∀ᶠ x in atTop, M * f x < g x) →
      fDiv (Fbar H) f g = ⊤) := by
  subst hHdef
  have hH := Mf4.wH_adm hk hθ
  have hF0 := Mf4.wF0 hk hθ
  have hup := Mf4.wUp hk hθ hΘ
  have hder := Mf4.wDer hk hθ
  have h7 := Mf4.wC7 hk hθ hf hS hΘ
  obtain ⟨h1, κmax, _, h2, h3⟩ := Mf4.prop1 hH hf (Mf4.cond7_5 hH hf h7)
  have hκ : κmax = ⊤ := h2 (by rw [hS]; exact not_bddAbove_Ici 0)
  refine ⟨hF0, hup, hder, fun t ht c _ => Mf4.wLow hk hθ hΘ ht c, h7, ?_, ?_, ?_⟩
  · intro κ hκ0
    exact ⟨(h1 κ hκ0).1, (h1 κ hκ0).2, h3 κ hκ0 (by rw [hκ]; exact ENNReal.ofReal_lt_top)⟩
  · intro g hg hac hloc htail hmom
    refine Mf4.prop2 hH hf (by rw [hF0]; exact ENNReal.one_lt_top) ?_ hg hac hloc htail hmom
    obtain ⟨C, hC⟩ := hup
    obtain ⟨X, hX⟩ := eventually_atTop.1 hC
    refine ⟨C, X, fun x hx hxX => ?_⟩
    rw [hS] at hx
    rw [abs_of_nonneg hx] at hxX ⊢
    exact hX x hxX
  · intro t ht g hg hac htail hratio
    exact Mf4.prop3 hH hf ⟨2, by norm_num, (Mf4.lemma3 hk hθ).2.2.2.1.contDiffOn⟩ hder
      (fun c _ => Mf4.wLow hk hθ hΘ ht c) hg hac htail hratio
