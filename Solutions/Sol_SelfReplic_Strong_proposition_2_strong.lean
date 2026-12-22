import Mathlib
import Definitions.Def_SelfReplic_Strong_Model

open MeasureTheory Set SelfReplic.Strong

namespace Ec3

/-- `F` is a primitive of the integrable function `f` on `[0,T]`. -/
def Prim (T : ℝ) (F f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 T ∧ ∀ t ∈ Icc 0 T, F t = F 0 + ∫ u in (0:ℝ)..t, f u

lemma prim_ac {T : ℝ} (_hT : 0 ≤ T) {F f : ℝ → ℝ} (h : Prim T F f) :
    ∃ G, AbsolutelyContinuousOnInterval G 0 T ∧ EqOn F G (Icc 0 T) ∧
      ∀ᵐ x, x ∈ uIcc 0 T → HasDerivAt G (f x) x := by
  refine ⟨(fun _ => F 0) + fun t => ∫ u in (0:ℝ)..t, f u, ?_, fun t ht => h.2 t ht, ?_⟩
  · have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => F 0) 0 T :=
      (LipschitzWith.const (F 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h1.add (h.1.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  · filter_upwards [h.1.ae_hasDerivAt_integral] with x hx hxT
    exact (hx hxT 0 (by simp)).const_add (F 0)

lemma prim_of_ac {T : ℝ} (hT : 0 ≤ T) {F G f : ℝ → ℝ} (hG : AbsolutelyContinuousOnInterval G 0 T)
    (hFG : EqOn F G (Icc 0 T)) (hd : ∀ᵐ x, x ∈ uIcc 0 T → HasDerivAt G (f x) x) : Prim T F f := by
  constructor
  · refine hG.intervalIntegrable_deriv.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hd] with x hx hxT
    exact (hx (uIoc_subset_uIcc hxT)).deriv
  · intro t ht
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have h1 := (hG.mono hsub).integral_deriv_eq_sub
    have h2 : ∫ x in (0:ℝ)..t, deriv G x = ∫ x in (0:ℝ)..t, f x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with x hx hxT
      exact (hx (hsub (uIoc_subset_uIcc hxT))).deriv
    rw [hFG ht, hFG h0, ← h2, h1]; ring

lemma Prim.mul {T : ℝ} (hT : 0 ≤ T) {F G f g : ℝ → ℝ} (hF : Prim T F f) (hG : Prim T G g) :
    Prim T (fun t => F t * G t) (fun t => f t * G t + F t * g t) := by
  obtain ⟨F1, a1, b1, c1⟩ := prim_ac hT hF
  obtain ⟨G1, a2, b2, c2⟩ := prim_ac hT hG
  refine prim_of_ac hT (a1.mul a2) (fun t ht => by simp [b1 ht, b2 ht]) ?_
  filter_upwards [c1, c2] with x h1 h2 hx
  have hx' : x ∈ Icc 0 T := by rwa [uIcc_of_le hT] at hx
  rw [b1 hx', b2 hx']
  exact (h1 hx).mul (h2 hx)

lemma Prim.add {T : ℝ} (hT : 0 ≤ T) {F G f g : ℝ → ℝ} (hF : Prim T F f) (hG : Prim T G g) :
    Prim T (fun t => F t + G t) (fun t => f t + g t) := by
  obtain ⟨F1, a1, b1, c1⟩ := prim_ac hT hF
  obtain ⟨G1, a2, b2, c2⟩ := prim_ac hT hG
  refine prim_of_ac hT (a1.add a2) (fun t ht => by simp [b1 ht, b2 ht]) ?_
  filter_upwards [c1, c2] with x h1 h2 hx
  exact (h1 hx).add (h2 hx)

lemma Prim.cmul {T : ℝ} (hT : 0 ≤ T) {F f : ℝ → ℝ} (hF : Prim T F f) (c : ℝ) :
    Prim T (fun t => c * F t) (fun t => c * f t) := by
  obtain ⟨F1, a1, b1, c1⟩ := prim_ac hT hF
  refine prim_of_ac hT (a1.const_mul c) (fun t ht => by simp [b1 ht]) ?_
  filter_upwards [c1] with x h1 hx
  exact (h1 hx).const_mul c

lemma Prim.sub {T : ℝ} (hT : 0 ≤ T) {F G f g : ℝ → ℝ} (hF : Prim T F f) (hG : Prim T G g) :
    Prim T (fun t => F t - G t) (fun t => f t - g t) := by
  obtain ⟨F1, a1, b1, c1⟩ := prim_ac hT hF
  obtain ⟨G1, a2, b2, c2⟩ := prim_ac hT hG
  refine prim_of_ac hT (a1.sub a2) (fun t ht => by simp [b1 ht, b2 ht]) ?_
  filter_upwards [c1, c2] with x h1 h2 hx
  exact (h1 hx).sub (h2 hx)

lemma Prim.congr {T : ℝ} (hT : 0 ≤ T) {F f g : ℝ → ℝ} (hF : Prim T F f)
    (h : ∀ t ∈ Icc 0 T, f t = g t) : Prim T F g := by
  constructor
  · refine hF.1.congr ?_
    intro x hx
    rw [uIoc_of_le hT] at hx
    exact h x (Ioc_subset_Icc_self hx)
  · intro t ht
    rw [hF.2 t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    exact h x ⟨hx.1, hx.2.trans ht.2⟩

lemma Prim.congrF {T : ℝ} (hT : 0 ≤ T) {F G f : ℝ → ℝ} (hF : Prim T F f)
    (h : ∀ t ∈ Icc 0 T, F t = G t) : Prim T G f :=
  ⟨hF.1, fun t ht => by rw [← h t ht, ← h 0 ⟨le_rfl, hT⟩, hF.2 t ht]⟩

lemma Prim.cont {T : ℝ} (hT : 0 ≤ T) {F f : ℝ → ℝ} (hF : Prim T F f) : ContinuousOn F (Icc 0 T) := by
  obtain ⟨F1, a1, b1, c1⟩ := prim_ac hT hF
  have := a1.continuousOn
  rw [uIcc_of_le hT] at this
  exact this.congr b1

lemma Prim.sub_int {T a b : ℝ} {F f : ℝ → ℝ} (hF : Prim T F f) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) : IntervalIntegrable f volume a b ∧ F b - F a = ∫ u in a..b, f u := by
  have i1 : IntervalIntegrable f volume 0 a := hF.1.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc_right (hab.trans hb))
  have i2 : IntervalIntegrable f volume a b := hF.1.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc ha hb)
  refine ⟨i2, ?_⟩
  rw [hF.2 b ⟨ha.trans hab, hb⟩, hF.2 a ⟨ha, hab.trans hb⟩,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]; ring

lemma Prim.mono {T a b : ℝ} {F f : ℝ → ℝ} (hF : Prim T F f) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) (h : ∀ t ∈ Icc a b, 0 ≤ f t) : F a ≤ F b := by
  have := (hF.sub_int ha hab hb).2
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hab h
  linarith

lemma prim_of_deriv {T : ℝ} (hT : 0 ≤ T) {F f : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable)
    (hc : ContinuousOn F (Icc 0 T)) (hd : ∀ x ∈ Ioo 0 T \ s, HasDerivAt F (f x) x)
    (hi : IntervalIntegrable f volume 0 T) : Prim T F f := by
  refine ⟨hi, fun t ht => ?_⟩
  have := integral_eq_of_hasDerivAt_off_countable_of_le F f ht.1 hs
    (hc.mono (Icc_subset_Icc_right ht.2)) (fun x hx => hd x ⟨⟨hx.1.1, hx.1.2.trans_le ht.2⟩, hx.2⟩)
    (hi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2))
  rw [this]; ring

lemma prim_C1 {T : ℝ} (hT : 0 ≤ T) {F f : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (f x) x)
    (hc : Continuous f) : Prim T F f :=
  prim_of_deriv hT countable_empty (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => hd x) (hc.intervalIntegrable _ _)

lemma prim_exp {T : ℝ} (hT : 0 ≤ T) (k : ℝ) :
    Prim T (fun t => Real.exp (-(k * t))) (fun t => -k * Real.exp (-(k * t))) := by
  refine prim_C1 hT (fun x => ?_) (by fun_prop)
  have : HasDerivAt (fun t : ℝ => -(k * t)) (-k) x := by
    have h := (hasDerivAt_id' x).const_mul (-k)
    simp only [neg_mul, mul_one] at h
    exact h
  simpa [mul_comm] using this.exp

/-- weighted integration by parts -/
lemma Prim.weighted {T : ℝ} (hT : 0 ≤ T) {F f : ℝ → ℝ} (hF : Prim T F f) (k : ℝ) :
    Prim T (fun t => Real.exp (-(k * t)) * F t)
      (fun t => Real.exp (-(k * t)) * (f t - k * F t)) :=
  ((prim_exp hT k).mul hT hF).congr hT (fun t _ => by ring)

lemma ii_of_cont {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 T)) :
    IntervalIntegrable f volume 0 T :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hT])

lemma expc (k T : ℝ) : ContinuousOn (fun t => Real.exp (-(k * t))) (uIcc 0 T) := by fun_prop

lemma ii_w {T : ℝ} {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 T) (k : ℝ) :
    IntervalIntegrable (fun t => Real.exp (-(k * t)) * f t) volume 0 T :=
  h.continuousOn_mul (expc k T)

lemma Prim.wint {T : ℝ} (hT : 0 ≤ T) {F f : ℝ → ℝ} (hF : Prim T F f) (k : ℝ) :
    ∫ t in (0:ℝ)..T, Real.exp (-(k * t)) * f t =
      Real.exp (-(k * T)) * F T - F 0 + k * ∫ t in (0:ℝ)..T, Real.exp (-(k * t)) * F t := by
  have h1 := (hF.weighted hT k).2 T ⟨hT, le_rfl⟩
  have h2 : ∫ t in (0:ℝ)..T, Real.exp (-(k * t)) * (f t - k * F t) =
      (∫ t in (0:ℝ)..T, Real.exp (-(k * t)) * f t) -
        k * ∫ t in (0:ℝ)..T, Real.exp (-(k * t)) * F t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (ii_w hF.1 k)
      ((ii_w (ii_of_cont hT (hF.cont hT)) k).const_mul k)]
    congr 1; ext t; ring
  rw [h2] at h1
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at h1
  linarith

/-- one-sided comparison: `f` stays nonnegative if `f' ≥ C f` wherever `f < 0`. -/
lemma nonneg_of_deriv {a b C : ℝ} {f f' : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (h0 : 0 ≤ f a)
    (hC : 0 ≤ C) (hd : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (h : ∀ x ∈ Ico a b, f x < 0 → C * f x ≤ f' x) : ∀ x ∈ Icc a b, 0 ≤ f x := by
  intro x hx
  have key : ∀ ε > 0, - f x ≤ ε * Real.exp ((C + 1) * (x - a)) := by
    intro ε hε
    refine image_le_of_deriv_right_lt_deriv_boundary (f := fun y => - f y) (f' := fun y => - f' y)
      (B := fun y => ε * Real.exp ((C + 1) * (y - a)))
      (B' := fun y => ε * (Real.exp ((C + 1) * (y - a)) * (C + 1))) hc.neg
      (fun y hy => (hd y hy).neg) ?_ ?_ ?_ hx
    · simp; linarith
    · intro y
      have : HasDerivAt (fun y => (C + 1) * (y - a)) (C + 1) y := by
        simpa using ((hasDerivAt_id y).sub_const a).const_mul (C + 1)
      exact this.exp.const_mul ε
    · intro y hy he
      have hp : 0 < ε * Real.exp ((C + 1) * (y - a)) := by positivity
      have := h y hy (by linarith)
      nlinarith
  by_contra hlt
  push Not at hlt
  have hE := Real.exp_pos ((C + 1) * (x - a))
  have := key (- f x / 2 / Real.exp ((C + 1) * (x - a))) (by apply div_pos <;> linarith)
  rw [div_mul_cancel₀ _ hE.ne'] at this
  linarith

end Ec3

namespace Ec3

lemma hd_int {T t : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => ∫ u in (0:ℝ)..t, g u) (g t) (Ici t) t := by
  have hT : 0 ≤ T := ht.1.trans ht.2.le
  set G : ℝ → ℝ := IccExtend hT (domRestrict (Icc 0 T) g) with hG
  have hGc : Continuous G := (continuousOn_iff_continuous_domRestrict.1 hg).Icc_extend'
  have hGe : ∀ y ∈ Icc 0 T, G y = g y := fun y hy => by
    rw [hG, IccExtend_of_mem hT _ hy]; rfl
  have h1 : HasDerivAt (fun t => ∫ u in (0:ℝ)..t, G u) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      hGc.aestronglyMeasurable.stronglyMeasurableAtFilter hGc.continuousAt
  have hI : ∀ y ∈ Icc 0 T, ∫ u in (0:ℝ)..y, g u = ∫ u in (0:ℝ)..y, G u := by
    intro y hy
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hy.1] at hz
    exact (hGe z ⟨hz.1, hz.2.trans hy.2⟩).symm
  rw [← hGe t ⟨ht.1, ht.2.le⟩]
  refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hI t ⟨ht.1, ht.2.le⟩)
  filter_upwards [Icc_mem_nhdsGE ht.2] with y hy
  exact hI y ⟨ht.1.trans hy.1, hy.2⟩

/-- The demand / word of mouth part of admissibility. -/
structure Sys (P : Params) (x : Traj) : Prop where
  is : IntegrableOn x.s (Icc 0 P.T)
  cD : ContinuousOn x.D (Icc 0 P.T)
  cS : ContinuousOn x.S (Icc 0 P.T)
  eD : ∀ t ∈ Icc 0 P.T, x.D t = ∫ u in (0:ℝ)..t, x.d P u
  eS : ∀ t ∈ Icc 0 P.T, x.S t = ∫ u in (0:ℝ)..t, (x.s u - P.w * x.S u)
  nn : ∀ t ∈ Icc 0 P.T, 0 ≤ x.s t
  le : ∀ t ∈ Icc 0 P.T, x.s t ≤ x.d P t

lemma adm_sys {P : Params} {x : Traj} (h : IsAdmissible P x) : Sys P x := by
  obtain ⟨_, h2, h3, h4, _, h6, h7, _⟩ := h
  exact ⟨h2, h3, h4, fun t ht => (h6 t ht).1, fun t ht => (h6 t ht).2.1,
    fun t ht => (h7 t ht).2.2.1, fun t ht => (h7 t ht).2.2.2⟩

/-- cumulative sales -/
noncomputable def sig (x : Traj) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, x.s u
/-- cumulative word of mouth -/
noncomputable def AA (x : Traj) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, x.S u

lemma ii_of_on {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (h : IntegrableOn f (Icc 0 T)) :
    IntervalIntegrable f volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 h

section
variable {P : Params} {x y : Traj} (hP : P.Standing)
include hP

lemma primSig (h : Sys P x) : Prim P.T (sig x) x.s :=
  ⟨ii_of_on hP.2.2.2.2.2.2.1.le h.is, fun t _ => by simp [sig]⟩

lemma primAA (h : Sys P x) : Prim P.T (AA x) x.S :=
  ⟨ii_of_cont hP.2.2.2.2.2.2.1.le h.cS, fun t _ => by simp [AA]⟩

lemma primS (h : Sys P x) : Prim P.T x.S (fun u => x.s u - P.w * x.S u) := by
  have hT := hP.2.2.2.2.2.2.1.le
  have h0 : x.S 0 = 0 := by rw [h.eS 0 ⟨le_rfl, hT⟩]; simp
  exact ⟨(ii_of_on hT h.is).sub ((ii_of_cont hT h.cS).const_mul _),
    fun t ht => by rw [h0, zero_add]; exact h.eS t ht⟩

lemma S_eq (h : Sys P x) {t : ℝ} (ht : t ∈ Icc 0 P.T) : x.S t = sig x t - P.w * AA x t := by
  have hT := hP.2.2.2.2.2.2.1.le
  have h1 := (((primSig hP h).sub hT ((primAA hP h).cmul hT P.w)).2 t ht)
  rw [h.eS t ht]
  simpa [sig, AA] using h1.symm

lemma S_nonneg (h : Sys P x) {t : ℝ} (ht : t ∈ Icc 0 P.T) : 0 ≤ x.S t := by
  have hT := hP.2.2.2.2.2.2.1.le
  have h0 : x.S 0 = 0 := by rw [h.eS 0 ⟨le_rfl, hT⟩]; simp
  have h1 := ((primS hP h).weighted hT (-P.w)).mono le_rfl ht.1 ht.2 (fun u hu => by
    have := h.nn u ⟨hu.1, hu.2.trans ht.2⟩
    have h2 : x.s u - P.w * x.S u - -P.w * x.S u = x.s u := by ring
    simp only [h2]; positivity)
  rw [h0, mul_zero] at h1
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 h1

lemma d_cont (h : Sys P x) : ContinuousOn (x.d P) (Icc 0 P.T) := by
  have h1 := h.cD; have h2 := h.cS
  unfold Traj.d demandRate
  fun_prop

lemma u_eq (h : Sys P x) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.m - x.D t = P.m * Real.exp (-(P.alpha * t + P.beta / P.m * AA x t)) := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hm : 0 < P.m := hP.2.2.2.2.2.1
  have hcA := (primAA hP h).cont hT
  have h0 : x.D 0 = 0 := by rw [h.eD 0 ⟨le_rfl, hT⟩]; simp
  have hA0 : AA x 0 = 0 := by simp [AA]
  have hcD := h.cD
  have key := constant_of_has_deriv_right_zero
    (f := fun t => (P.m - x.D t) * Real.exp (P.alpha * t + P.beta / P.m * AA x t)) (a := 0)
    (b := P.T) (by fun_prop) (fun s hs => by
      have hs' : s ∈ Icc 0 P.T := ⟨hs.1, hs.2.le⟩
      have e1 : HasDerivWithinAt x.D (x.d P s) (Ici s) s := by
        refine (hd_int (d_cont hP h) hs).congr_of_eventuallyEq ?_ (h.eD s hs')
        filter_upwards [Icc_mem_nhdsGE hs.2] with y hy
        exact h.eD y ⟨hs.1.trans hy.1, hy.2⟩
      have e2 : HasDerivWithinAt (AA x) (x.S s) (Ici s) s := hd_int h.cS hs
      have e3 := ((hasDerivWithinAt_id s (Ici s)).const_mul P.alpha).add
        (e2.const_mul (P.beta / P.m))
      have e4 := (e1.const_sub P.m).mul e3.exp
      refine e4.congr_deriv ?_
      simp only [Pi.add_apply, id, Traj.d, demandRate]
      field_simp
      ring) t ht
  simp only [h0, hA0, mul_zero, add_zero, Real.exp_zero, sub_zero, mul_one] at key
  rw [Real.exp_neg]
  calc P.m - x.D t = (P.m - x.D t) * Real.exp (P.alpha * t + P.beta / P.m * AA x t) *
        (Real.exp (P.alpha * t + P.beta / P.m * AA x t))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    _ = _ := by rw [key]

lemma AA_mono (h : Sys P x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ P.T) :
    AA x a ≤ AA x b :=
  (primAA hP h).mono ha hab hb (fun _ ht => S_nonneg hP h ⟨ha.trans ht.1, ht.2.trans hb⟩)

lemma d_pos (h : Sys P x) {t : ℝ} (ht : t ∈ Icc 0 P.T) : 0 < x.d P t := by
  have hm : 0 < P.m := hP.2.2.2.2.2.1
  have ha : 0 < P.alpha := hP.2.2.2.2.2.2.2.1
  have hb : 0 ≤ P.beta := hP.2.2.2.2.2.2.2.2.1
  have := S_nonneg hP h ht
  unfold Traj.d demandRate
  rw [u_eq hP h ht]; positivity

/-- if `x` sells less cumulatively, its cumulative word of mouth is lower. -/
lemma AA_le (hx : Sys P x) (hy : Sys P y) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 P.T)
    (h : ∀ t ∈ Icc 0 t₀, sig x t ≤ sig y t) : AA x t₀ ≤ AA y t₀ := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hw : 0 ≤ P.w := hP.2.2.2.2.1
  have hs : Icc 0 t₀ ⊆ Icc 0 P.T := Icc_subset_Icc_right ht.2
  have := nonneg_of_deriv (C := 0) (f := fun t => AA y t - AA x t) (f' := fun t => y.S t - x.S t)
    ((((primAA hP hy).cont hT).sub ((primAA hP hx).cont hT)).mono hs) (by simp [AA]) le_rfl
    (fun s hs' => by
      have hs2 : s ∈ Ico 0 P.T := ⟨hs'.1, hs'.2.trans_le ht.2⟩
      exact (hd_int hy.cS hs2).sub (hd_int hx.cS hs2))
    (fun s hs' hn => by
      have hs2 : s ∈ Icc 0 t₀ := ⟨hs'.1, hs'.2.le⟩
      rw [S_eq hP hx (hs hs2), S_eq hP hy (hs hs2)]
      have := h s hs2
      nlinarith) t₀ ⟨ht.1, le_rfl⟩
  linarith

omit hP in
lemma exp_aux {p q : ℝ} (hq : 0 ≤ q) (hpq : q ≤ p) :
    Real.exp (-q) - Real.exp (-p) ≤ p - q := by
  have h1 : Real.exp (-p) = Real.exp (-q) * Real.exp (-(p - q)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (-(p - q))
  have h3 : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 := Real.exp_pos (-q)
  rw [h1]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Comparison principle: from `t₀` on, full sales maximise cumulative sales. -/
lemma comp (hx : Sys P x) (hy : Sys P y) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 P.T)
    (hfull : ∀ t ∈ Icc t₀ P.T, x.s t = x.d P t) (h1 : sig y t₀ ≤ sig x t₀)
    (h2 : AA x t₀ ≤ AA y t₀) : ∀ t ∈ Icc t₀ P.T, sig y t ≤ sig x t := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hw : 0 ≤ P.w := hP.2.2.2.2.1
  have hm : 0 < P.m := hP.2.2.2.2.2.1
  have ha : 0 < P.alpha := hP.2.2.2.2.2.2.2.1
  have hb : 0 ≤ P.beta := hP.2.2.2.2.2.2.2.2.1
  have hs : Icc t₀ P.T ⊆ Icc 0 P.T := Icc_subset_Icc_left ht₀.1
  have primD : ∀ z : Traj, Sys P z → Prim P.T z.D (z.d P) := fun z hz => by
    have h0 : z.D 0 = 0 := by rw [hz.eD 0 ⟨le_rfl, hT⟩]; simp
    exact ⟨ii_of_cont hT (d_cont hP hz), fun t ht => by rw [h0, zero_add]; exact hz.eD t ht⟩
  -- increments of sales
  have hX : ∀ t ∈ Icc t₀ P.T, sig x t - sig x t₀ = x.D t - x.D t₀ := fun t ht => by
    rw [((primSig hP hx).sub_int ht₀.1 ht.1 ht.2).2, ((primD x hx).sub_int ht₀.1 ht.1 ht.2).2]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le ht.1] at hz
    exact hfull z ⟨hz.1, hz.2.trans ht.2⟩
  have hY : ∀ t ∈ Icc t₀ P.T, sig y t - sig y t₀ ≤ y.D t - y.D t₀ := fun t ht => by
    obtain ⟨i1, e1⟩ := (primSig hP hy).sub_int ht₀.1 ht.1 ht.2
    obtain ⟨i2, e2⟩ := (primD y hy).sub_int ht₀.1 ht.1 ht.2
    rw [e1, e2]
    exact intervalIntegral.integral_mono_on ht.1 i1 i2
      (fun z hz => hy.le z ⟨ht₀.1.trans hz.1, hz.2.trans ht.2⟩)
  -- main estimate
  have main : ∀ t ∈ Icc t₀ P.T, ∀ C, 0 ≤ C → 
      -C ≤ (AA x t - AA x t₀) - (AA y t - AA y t₀) → -(P.beta * C) ≤ sig x t - sig y t := by
    intro t ht C hC hv
    have a1 := AA_mono hP hx ht₀.1 ht.1 ht.2
    have a2 := AA_mono hP hy ht₀.1 ht.1 ht.2
    have ux0 := u_eq hP hx ht₀
    have uy0 := u_eq hP hy ht₀
    have ux := u_eq hP hx (hs ht)
    have uy := u_eq hP hy (hs ht)
    set b := P.beta / P.m with hbdef
    have hb' : 0 ≤ b := by positivity
    have hbm : b * P.m = P.beta := by rw [hbdef]; field_simp
    set X := AA x t - AA x t₀ with hXd
    set Y := AA y t - AA y t₀ with hYd
    set τ := t - t₀ with hτd
    have hτ : 0 ≤ τ := by linarith [ht.1]
    have ex : P.m - x.D t = (P.m - x.D t₀) * Real.exp (-(P.alpha * τ + b * X)) := by
      rw [ux, ux0, mul_assoc, ← Real.exp_add]; congr 2; rw [hXd, hτd]; ring
    have ey : P.m - y.D t = (P.m - y.D t₀) * Real.exp (-(P.alpha * τ + b * Y)) := by
      rw [uy, uy0, mul_assoc, ← Real.exp_add]; congr 2; rw [hYd, hτd]; ring
    have hle : P.m - y.D t₀ ≤ P.m - x.D t₀ := by
      rw [ux0, uy0]
      apply mul_le_mul_of_nonneg_left _ hm.le
      apply Real.exp_le_exp.2
      nlinarith
    have hpos : 0 < P.m - y.D t₀ := by rw [uy0]; positivity
    have hlem : P.m - y.D t₀ ≤ P.m := by
      rw [uy0]
      have : 0 ≤ AA y t₀ := by
        have := AA_mono hP hy le_rfl ht₀.1 ht₀.2
        simpa [AA] using this
      have : Real.exp (-(P.alpha * t₀ + b * AA y t₀)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := ht₀.1
        have : 0 ≤ P.alpha * t₀ + b * AA y t₀ := by positivity
        linarith)
      nlinarith
    have hX0 : 0 ≤ X := by linarith
    have hY0 : 0 ≤ Y := by linarith
    have hEX : Real.exp (-(P.alpha * τ + b * X)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ P.alpha * τ + b * X := by positivity
      linarith)
    have hdiff : Real.exp (-(P.alpha * τ + b * X)) - Real.exp (-(P.alpha * τ + b * Y)) ≤ b * C := by
      rcases le_total X Y with hXY | hXY
      · have := exp_aux (p := P.alpha * τ + b * Y) (q := P.alpha * τ + b * X) (by positivity)
          (by nlinarith)
        nlinarith
      · have : Real.exp (-(P.alpha * τ + b * X)) ≤ Real.exp (-(P.alpha * τ + b * Y)) :=
          Real.exp_le_exp.2 (by nlinarith)
        have : 0 ≤ b * C := by positivity
        linarith
    have hx1 := hX t ht
    have hy1 := hY t ht
    have k1 : sig x t - sig y t ≥ (P.m - x.D t₀) * (1 - Real.exp (-(P.alpha * τ + b * X))) -
        (P.m - y.D t₀) * (1 - Real.exp (-(P.alpha * τ + b * Y))) := by
      have : sig x t - sig y t ≥ (x.D t - x.D t₀) - (y.D t - y.D t₀) := by linarith
      linarith [ex, ey]
    have k2 : (P.m - x.D t₀) * (1 - Real.exp (-(P.alpha * τ + b * X))) ≥
        (P.m - y.D t₀) * (1 - Real.exp (-(P.alpha * τ + b * X))) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    have k3 : (P.m - y.D t₀) *
        (Real.exp (-(P.alpha * τ + b * X)) - Real.exp (-(P.alpha * τ + b * Y))) ≤ P.beta * C := by
      calc _ ≤ (P.m - y.D t₀) * (b * C) := mul_le_mul_of_nonneg_left hdiff hpos.le
        _ ≤ P.m * (b * C) := mul_le_mul_of_nonneg_right hlem (by positivity)
        _ = P.beta * C := by rw [← hbm]; ring
    have k4 : (P.m - y.D t₀) * (1 - Real.exp (-(P.alpha * τ + b * X))) -
        (P.m - y.D t₀) * (1 - Real.exp (-(P.alpha * τ + b * Y))) = -((P.m - y.D t₀) *
        (Real.exp (-(P.alpha * τ + b * X)) - Real.exp (-(P.alpha * τ + b * Y)))) := by ring
    linarith
  have hv : ∀ t ∈ Icc t₀ P.T, 0 ≤ (AA x t - AA x t₀) - (AA y t - AA y t₀) := by
    refine nonneg_of_deriv (C := P.beta) (f' := fun t => x.S t - y.S t) ?_ (by simp) hb ?_ ?_
    · have := ((primAA hP hx).cont hT).mono hs
      have := ((primAA hP hy).cont hT).mono hs
      fun_prop
    · intro s hs'
      have hs2 : s ∈ Ico 0 P.T := ⟨ht₀.1.trans hs'.1, hs'.2⟩
      exact ((hd_int hx.cS hs2).sub_const _).sub ((hd_int hy.cS hs2).sub_const _)
    · intro s hs' hn
      have hs2 : s ∈ Icc t₀ P.T := ⟨hs'.1, hs'.2.le⟩
      rw [S_eq hP hx (hs hs2), S_eq hP hy (hs hs2)]
      have := main s hs2 _ (neg_nonneg.2 hn.le) (by linarith)
      nlinarith
  intro t ht
  have := main t ht 0 le_rfl (by simpa using hv t ht)
  linarith

end
end Ec3

namespace Ec3
section
variable {P : Params} {x y : Traj} (hP : P.Standing)
include hP

lemma primI (h : IsAdmissible P x) : Prim P.T x.I (fun u => x.p u - x.s u) ∧ x.I 0 = P.IL := by
  have hT := hP.2.2.2.2.2.2.1.le
  obtain ⟨h1, h2, _, _, _, h6, _, _⟩ := h
  have h0 : x.I 0 = P.IL := by rw [(h6 0 ⟨le_rfl, hT⟩).2.2]; simp
  exact ⟨⟨(ii_of_on hT h1).sub (ii_of_on hT h2), fun t ht => by rw [h0]; exact (h6 t ht).2.2⟩, h0⟩

/-- `∫ e^{-kt} f` -/
noncomputable def disc (P : Params) (k : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..P.T, Real.exp (-(k * t)) * f t

omit hP in
lemma disc_sub {k : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 P.T)
    (hg : IntervalIntegrable g volume 0 P.T) :
    disc P k (fun t => f t - g t) = disc P k f - disc P k g := by
  unfold disc
  rw [← intervalIntegral.integral_sub (ii_w hf k) (ii_w hg k)]
  congr 1; ext t; ring

omit hP in
lemma disc_cmul {k c : ℝ} {f : ℝ → ℝ} :
    disc P k (fun t => c * f t) = c * disc P k f := by
  unfold disc
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext t; ring

lemma disc_mono {k : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 P.T)
    (hg : IntervalIntegrable g volume 0 P.T) (h : ∀ t ∈ Icc 0 P.T, f t ≤ g t) :
    disc P k f ≤ disc P k g :=
  intervalIntegral.integral_mono_on hP.2.2.2.2.2.2.1.le (ii_w hf k) (ii_w hg k)
    (fun t ht => mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos _).le)

lemma disc_nonneg {k : ℝ} {f : ℝ → ℝ} (h : ∀ t ∈ Icc 0 P.T, 0 ≤ f t) :
    0 ≤ disc P k f :=
  intervalIntegral.integral_nonneg hP.2.2.2.2.2.2.1.le
    (fun t ht => mul_nonneg (Real.exp_pos _).le (h t ht))

lemma profit_disc (h : IsAdmissible P x) :
    profit P x = P.price * disc P P.rho x.s - P.c * disc P P.rho x.p - P.h * disc P P.rho x.I := by
  have hT := hP.2.2.2.2.2.2.1.le
  have i1 := ii_w (ii_of_on hT h.1) P.rho
  have i2 := ii_w (ii_of_on hT h.2.1) P.rho
  have i3 := ii_w (ii_of_cont hT h.2.2.2.2.1) P.rho
  unfold profit disc
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (i2.const_mul _) (i1.const_mul _),
    ← intervalIntegral.integral_sub ((i2.const_mul _).sub (i1.const_mul _)) (i3.const_mul _)]
  congr 1; ext t; ring

lemma disc_inv (h : IsAdmissible P x) (k : ℝ) :
    disc P k x.p - disc P k x.s = Real.exp (-(k * P.T)) * x.I P.T - P.IL + k * disc P k x.I := by
  have hT := hP.2.2.2.2.2.2.1.le
  obtain ⟨h1, h2⟩ := primI hP h
  have := h1.wint hT k
  rw [h2] at this
  rw [← disc_sub (ii_of_on hT h.1) (ii_of_on hT h.2.1)]
  exact this

lemma I_nonneg (h : IsAdmissible P x) {t : ℝ} (ht : t ∈ Icc 0 P.T) : 0 ≤ x.I t := by
  have := (h.2.2.2.2.2.2.1 t ht)
  have hr : 0 < P.r := lt_of_le_of_lt hP.2.2.2.1 hP.2.2.1
  have h2 : 0 ≤ P.r * x.I t := this.1.trans this.2.1
  exact (mul_nonneg_iff_of_pos_left hr).1 h2

/-- part (c) -/
lemma opt_c (hx : IsAdmissible P x) (hy : IsAdmissible P y) (hs : SalesAlwaysOn P x)
    (hp : ProdAlwaysOff P x) : profit P y ≤ profit P x := by
  have hT := hP.2.2.2.2.2.2.1.le
  have sx := adm_sys hx
  have sy := adm_sys hy
  have hsig := comp hP sx sy ⟨le_rfl, hT⟩ hs (by simp [sig]) (by simp [AA])
  rw [profit_disc hP hx, profit_disc hP hy]
  have ip := ii_of_on hT hy.1
  have is1 := ii_of_on hT hx.2.1
  have is2 := ii_of_on hT hy.2.1
  have iI1 := ii_of_cont hT hx.2.2.2.2.1
  have iI2 := ii_of_cont hT hy.2.2.2.2.1
  have a1 : disc P P.rho x.p = 0 := by
    have : disc P P.rho x.p = disc P P.rho (fun _ => 0) := by
      unfold disc
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT] at ht
      simp only [hp t ht]
    rw [this]; simp [disc]
  have a2 : 0 ≤ disc P P.rho y.p := disc_nonneg hP (fun t ht => (hy.2.2.2.2.2.2.1 t ht).1)
  have a3 : disc P P.rho x.I ≤ disc P P.rho y.I := by
    refine disc_mono hP iI1 iI2 (fun t ht => ?_)
    have e1 : x.I t = P.IL - sig x t := by
      rw [(hx.2.2.2.2.2.1 t ht).2.2, sig, sub_eq_add_neg, ← intervalIntegral.integral_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      simp only [hp u ⟨hu.1, hu.2.trans ht.2⟩, zero_sub]
    have e2 : P.IL - sig y t ≤ y.I t := by
      have hsub : uIcc 0 t ⊆ uIcc 0 P.T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
      rw [(hy.2.2.2.2.2.1 t ht).2.2, sig,
        intervalIntegral.integral_sub (ip.mono_set hsub) (is2.mono_set hsub)]
      have := intervalIntegral.integral_nonneg (μ := volume) ht.1
        (fun u hu => (hy.2.2.2.2.2.2.1 u ⟨hu.1, hu.2.trans ht.2⟩).1)
      linarith
    have := hsig t ht
    linarith
  have a4 : disc P P.rho y.s ≤ disc P P.rho x.s := by
    have w1 := (primSig hP sx).wint hT P.rho
    have w2 := (primSig hP sy).wint hT P.rho
    have := disc_mono hP (k := P.rho) (ii_of_cont hT ((primSig hP sy).cont hT))
      (ii_of_cont hT ((primSig hP sx).cont hT)) hsig
    have h2 := mul_le_mul_of_nonneg_left (hsig P.T ⟨hT, le_rfl⟩) (Real.exp_pos (-(P.rho * P.T))).le
    have h3 := mul_le_mul_of_nonneg_left this hP.2.2.2.1
    simp only [sig, intervalIntegral.integral_same] at w1 w2 h2 h3
    unfold disc at *
    simp only [sig] at h3
    linarith
  have hc : 0 ≤ P.c := hP.2.2.2.2.2.2.2.2.2.1
  have hh : 0 ≤ P.h := hP.2.2.2.2.2.2.2.2.2.2
  have hpr : 0 ≤ P.price := hc.trans hP.2.1.le
  rw [a1]
  have := mul_le_mul_of_nonneg_left a4 hpr
  have := mul_le_mul_of_nonneg_left a3 hh
  have := mul_nonneg hc a2
  linarith

/-- the discounted sales are increasing in cumulative sales, with a single crossing. -/
lemma disc_cross (hx : Sys P x) (hy : Sys P y) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 P.T)
    (h1 : ∀ t ∈ Icc 0 t₀, sig x t ≤ sig y t) (h2 : ∀ t ∈ Icc t₀ P.T, sig y t ≤ sig x t)
    (h3 : disc P P.r y.s ≤ disc P P.r x.s) : disc P P.rho y.s ≤ disc P P.rho x.s := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hρ : 0 ≤ P.rho := hP.2.2.2.1
  have hrρ : P.rho < P.r := hP.2.2.1
  have hr : 0 < P.r := lt_of_le_of_lt hρ hrρ
  have ix := primSig hP hx
  have iy := primSig hP hy
  have s0 : ∀ z : Traj, sig z 0 = 0 := fun z => by simp [sig]
  have key : ∀ k, disc P k x.s - disc P k y.s = Real.exp (-(k * P.T)) * (sig x P.T - sig y P.T)
      + k * disc P k (fun t => sig x t - sig y t) := by
    intro k
    have w1 := ix.wint hT k
    have w2 := iy.wint hT k
    rw [disc_sub (ii_of_cont hT (ix.cont hT)) (ii_of_cont hT (iy.cont hT))]
    rw [s0] at w1 w2
    unfold disc
    rw [w1, w2]; ring
  set lam := P.rho / P.r * Real.exp ((P.r - P.rho) * t₀) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have k1 := key P.rho
  have k2 := key P.r
  have hδT := h2 P.T ⟨ht₀.2, le_rfl⟩
  have b1 : lam * Real.exp (-(P.r * P.T)) ≤ Real.exp (-(P.rho * P.T)) := by
    have e1 : Real.exp ((P.r - P.rho) * t₀) * Real.exp (-(P.r * P.T)) ≤
        Real.exp (-(P.rho * P.T)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [ht₀.2]
    have e2 : P.rho / P.r ≤ 1 := (div_le_one hr).2 hrρ.le
    have e3 : 0 ≤ P.rho / P.r := by positivity
    rw [hlam, mul_assoc]
    have := Real.exp_pos (-(P.rho * P.T))
    calc _ ≤ P.rho / P.r * Real.exp (-(P.rho * P.T)) := mul_le_mul_of_nonneg_left e1 e3
      _ ≤ _ := by nlinarith
  have b2 : lam * (P.r * disc P P.r (fun t => sig x t - sig y t)) ≤
      P.rho * disc P P.rho (fun t => sig x t - sig y t) := by
    have hc := ii_of_cont hT ((ix.cont hT).sub (iy.cont hT))
    have i1 := ii_w hc P.r
    have i2 := ii_w hc P.rho
    unfold disc
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT (i1.const_mul _) (i2.const_mul _) (fun t ht => ?_)
    have e1 : lam * P.r = P.rho * Real.exp ((P.r - P.rho) * t₀) := by
      rw [hlam]; field_simp
    have e2 : Real.exp (-(P.rho * t)) = Real.exp ((P.r - P.rho) * t) * Real.exp (-(P.r * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2]
    have hE := Real.exp_pos (-(P.r * t))
    have : 0 ≤ P.rho * Real.exp (-(P.r * t)) *
        ((Real.exp ((P.r - P.rho) * t) - Real.exp ((P.r - P.rho) * t₀)) *
          (sig x t - sig y t)) := by
      refine mul_nonneg (by positivity) ?_
      rcases le_total t t₀ with h | h
      · refine mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith [h1 t ⟨ht.1, h⟩])
        have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ P.r - P.rho))
        linarith
      · refine mul_nonneg ?_ (by linarith [h2 t ⟨h, ht.2⟩])
        have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ P.r - P.rho))
        linarith
    linarith
  have b3 := mul_le_mul_of_nonneg_right b1 (by linarith : 0 ≤ sig x P.T - sig y P.T)
  have b4 : 0 ≤ lam * (disc P P.r x.s - disc P P.r y.s) := mul_nonneg hlam0 (by linarith)
  rw [k2] at b4
  linarith

/-- single crossing for a policy that sells fully from `ts` on. -/
lemma disc_a (hx : Sys P x) (hy : Sys P y) {ts : ℝ} (hts : ts ∈ Icc 0 P.T)
    (hs : SalesOnFrom P x ts) (h3 : disc P P.r y.s ≤ disc P P.r x.s) :
    disc P P.rho y.s ≤ disc P P.rho x.s := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hr : 0 < P.r := lt_of_le_of_lt hP.2.2.2.1 hP.2.2.1
  have ix := primSig hP hx
  have iy := primSig hP hy
  have cx := ix.cont hT
  have cy := iy.cont hT
  have s0 : ∀ z : Traj, sig z 0 = 0 := fun z => by simp [sig]
  have hy0 : ∀ t ∈ Icc 0 P.T, 0 ≤ sig y t := fun t ht => by
    have := iy.mono le_rfl ht.1 ht.2 (fun u hu => hy.nn u ⟨hu.1, hu.2.trans ht.2⟩)
    rwa [s0] at this
  have hx0 : ∀ t ∈ Icc 0 ts, sig x t = 0 := fun t ht => by
    have : sig x t = ∫ u in (0:ℝ)..t, (0:ℝ) := by
      unfold sig
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have h1 : u < ts := hu.2.trans_le ht.2
      simp only [hs u ⟨hu.1.le, h1.le.trans hts.2⟩, h1, if_true]
    rw [this]; simp
  by_cases hex : ∃ t ∈ Icc ts P.T, sig y t ≤ sig x t
  · set Z := {t ∈ Icc ts P.T | sig y t ≤ sig x t} with hZ
    have hsub : Icc ts P.T ⊆ Icc 0 P.T := Icc_subset_Icc_left hts.1
    have hZc : IsClosed Z := isClosed_Icc.isClosed_le (cy.mono hsub) (cx.mono hsub)
    have hZn : Z.Nonempty := hex
    have hZb : BddBelow Z := ⟨ts, fun t ht => ht.1.1⟩
    set t₀ := sInf Z
    have hmem : t₀ ∈ Z := hZc.csInf_mem hZn hZb
    have ht₀ : t₀ ∈ Icc 0 P.T := hsub hmem.1
    have hlt : ∀ t ∈ Ico 0 t₀, sig x t ≤ sig y t := by
      intro t ht
      rcases le_total t ts with h | h
      · rw [hx0 t ⟨ht.1, h⟩]; exact hy0 t ⟨ht.1, ht.2.le.trans ht₀.2⟩
      · by_contra hn
        push Not at hn
        exact absurd (csInf_le hZb (show t ∈ Z from ⟨⟨h, ht.2.le.trans ht₀.2⟩, hn.le⟩))
          (not_le.2 ht.2)
    have hle : ∀ t ∈ Icc 0 t₀, sig x t ≤ sig y t := by
      intro t ht
      rcases ht.2.lt_or_eq with h | h
      · exact hlt t ⟨ht.1, h⟩
      rcases ht₀.1.lt_or_eq with h0 | h0
      · have hs3 : Icc 0 t₀ ⊆ Icc 0 P.T := Icc_subset_Icc_right ht₀.2
        rw [h]
        refine ContinuousWithinAt.closure_le (s := Ico 0 t₀) ?_
          ((cx t₀ ht₀).mono (Ico_subset_Icc_self.trans hs3))
          ((cy t₀ ht₀).mono (Ico_subset_Icc_self.trans hs3)) hlt
        rw [closure_Ico h0.ne]; exact ⟨h0.le, le_rfl⟩
      · rw [h, ← h0, s0, s0]
    refine disc_cross hP hx hy ht₀ hle ?_ h3
    refine comp hP hx hy ht₀ (fun t ht => ?_) hmem.2 (AA_le hP hx hy ht₀ hle)
    rw [hs t ⟨ht₀.1.trans ht.1, ht.2⟩, if_neg (not_lt.2 (hmem.1.1.trans ht.1))]
  · exfalso
    push Not at hex
    have hle : ∀ t ∈ Icc 0 P.T, sig x t ≤ sig y t := fun t ht => by
      rcases le_total t ts with h | h
      · rw [hx0 t ⟨ht.1, h⟩]; exact hy0 t ht
      · exact (hex t ⟨h, ht.2⟩).le
    have w1 := ix.wint hT P.r
    have w2 := iy.wint hT P.r
    have := disc_mono hP (k := P.r) (ii_of_cont hT cx) (ii_of_cont hT cy) hle
    have h2 := mul_lt_mul_of_pos_left (hex P.T ⟨hts.2, le_rfl⟩) (Real.exp_pos (-(P.r * P.T)))
    have h4 := mul_le_mul_of_nonneg_left this hr.le
    rw [s0] at w1 w2
    unfold disc at *
    linarith

/-- part (a) -/
lemma opt_a (hSR : P.StrongRepl) (hx : IsAdmissible P x) (hy : IsAdmissible P y) {ts : ℝ}
    (hts : ts ∈ Icc 0 P.T) (hs : SalesOnFrom P x ts) (hp : ProdAlwaysOn P x) (hI : x.I P.T = 0) :
    profit P y ≤ profit P x := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hc : 0 ≤ P.c := hP.2.2.2.2.2.2.2.2.2.1
  have hh : 0 ≤ P.h := hP.2.2.2.2.2.2.2.2.2.2
  have hρ : 0 ≤ P.rho := hP.2.2.2.1
  have hrρ : 0 < P.r - P.rho := sub_pos.2 hP.2.2.1
  have hpx : ∀ k, disc P k x.p = P.r * disc P k x.I := fun k => by
    rw [← disc_cmul]; unfold disc
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp only [hp t ht]
  have hpy : ∀ k, disc P k y.p ≤ P.r * disc P k y.I := fun k => by
    rw [← disc_cmul]
    exact disc_mono hP (ii_of_on hT hy.1) ((ii_of_cont hT hy.2.2.2.2.1).const_mul _)
      (fun t ht => (hy.2.2.2.2.2.2.1 t ht).2.1)
  have rx := disc_inv hP hx P.r
  have ry := disc_inv hP hy P.r
  have qx := disc_inv hP hx P.rho
  have qy := disc_inv hP hy P.rho
  have h1 := hpx P.r
  have h2 := hpy P.r
  have h3 := hpx P.rho
  have h4 := hpy P.rho
  have hIy : 0 ≤ y.I P.T := hy.2.2.2.2.2.2.2
  have e1 := mul_nonneg (Real.exp_pos (-(P.r * P.T))).le hIy
  have e2 := mul_nonneg (Real.exp_pos (-(P.rho * P.T))).le hIy
  rw [hI, mul_zero] at rx qx
  have hd := disc_a hP (adm_sys hx) (adm_sys hy) hts hs (by linarith)
  rw [profit_disc hP hx, profit_disc hP hy]
  unfold Params.StrongRepl at hSR
  generalize disc P P.rho x.s = sx at *
  generalize disc P P.rho x.p = px at *
  generalize disc P P.rho x.I = Ix at *
  generalize disc P P.rho y.s = sy at *
  generalize disc P P.rho y.p = py at *
  generalize disc P P.rho y.I = Iy at *
  generalize Real.exp (-(P.rho * P.T)) * y.I P.T = E at *
  -- (r-ρ) Ix = sx - IL, (r-ρ) Iy ≥ sy + E - IL
  have f1 : (P.r - P.rho) * Ix = sx - P.IL := by linarith
  have f2 : sy + E - P.IL ≤ (P.r - P.rho) * Iy := by linarith
  have g1 : px = sx - P.IL + P.rho * Ix := by linarith
  have g2 : py = sy + E - P.IL + P.rho * Iy := by linarith
  rw [g1, g2]
  have hk : 0 ≤ P.rho * P.c + P.h := by positivity
  have f3 := mul_le_mul_of_nonneg_left f2 hk
  have f4 : (P.rho * P.c + P.h) * ((P.r - P.rho) * Ix) = (P.rho * P.c + P.h) * (sx - P.IL) := by
    rw [f1]
  have f5 : 0 ≤ ((P.r - P.rho) * P.price - (P.c * P.r + P.h)) * (sx - sy) :=
    mul_nonneg (by linarith) (by linarith)
  have f6 : 0 ≤ (P.r - P.rho) * (P.c * E) := by positivity
  have f7 : 0 ≤ (P.rho * P.c + P.h) * E := by positivity
  refine le_of_mul_le_mul_left ?_ hrρ
  nlinarith

/-- part (b) -/
lemma opt_b (hSR : P.StrongRepl) (hx : IsAdmissible P x) (hy : IsAdmissible P y) {tp : ℝ}
    (htp : tp ∈ Icc 0 P.T) (hs : SalesAlwaysOn P x) (hp : ProdOnFrom P x tp) (hI : x.I P.T = 0) :
    profit P y ≤ profit P x := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hc : 0 ≤ P.c := hP.2.2.2.2.2.2.2.2.2.1
  have hh : 0 ≤ P.h := hP.2.2.2.2.2.2.2.2.2.2
  have hρ : 0 ≤ P.rho := hP.2.2.2.1
  have hrρ : 0 < P.r - P.rho := sub_pos.2 hP.2.2.1
  have hr : 0 < P.r := by linarith
  have sx := adm_sys hx
  have sy := adm_sys hy
  have hsig := comp hP sx sy ⟨le_rfl, hT⟩ hs (by simp [sig]) (by simp [AA])
  have s0 : ∀ z : Traj, sig z 0 = 0 := fun z => by simp [sig]
  have pδ := (primSig hP sx).sub hT (primSig hP sy)
  set δ : ℝ → ℝ := fun t => sig x t - sig y t with hδ
  have hδ0 : ∀ t ∈ Icc 0 P.T, 0 ≤ δ t := fun t ht => sub_nonneg.2 (hsig t ht)
  have hδz : δ 0 = 0 := by simp [hδ, s0]
  obtain ⟨pIx, x0⟩ := primI hP hx
  obtain ⟨pIy, y0⟩ := primI hP hy
  -- W
  set W : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t, Real.exp (-(P.r * u)) * (x.s u - y.s u) with hW
  have pW : Prim P.T W (fun u => Real.exp (-(P.r * u)) * (x.s u - y.s u)) :=
    ⟨ii_w pδ.1 P.r, fun t _ => by simp [hW]⟩
  have hW0 : W 0 = 0 := by simp [hW]
  have pδw := pδ.weighted hT P.r
  -- e^{-rt} δ - W nonincreasing
  have m1 : ∀ t ∈ Icc 0 P.T, Real.exp (-(P.r * P.T)) * δ P.T - W P.T ≤
      Real.exp (-(P.r * t)) * δ t - W t := by
    intro t ht
    have := (pW.sub hT pδw).mono ht.1 ht.2 le_rfl (fun u hu => by
      have := hδ0 u ⟨ht.1.trans hu.1, hu.2⟩
      have e : Real.exp (-(P.r * u)) * (x.s u - y.s u) -
        Real.exp (-(P.r * u)) * (x.s u - y.s u - P.r * δ u) =
        Real.exp (-(P.r * u)) * (P.r * δ u) := by ring
      rw [e]; positivity)
    linarith
  -- pointwise bound
  have m2 : ∀ t ∈ Icc 0 P.T, x.I t - y.I t ≤ Real.exp (-(-P.r * t)) * (W P.T - W t) := by
    intro t ht
    have hE : Real.exp (-(-P.r * t)) * Real.exp (-(P.r * t)) = 1 := by
      rw [← Real.exp_add]; simp
    have hE0 := Real.exp_pos (-(-P.r * t))
    suffices h : Real.exp (-(P.r * t)) * (x.I t - y.I t) ≤ W P.T - W t by
      have := mul_le_mul_of_nonneg_left h hE0.le
      rwa [← mul_assoc, hE, one_mul] at this
    rcases le_total t tp with h | h
    · have hle : x.I t - y.I t ≤ - δ t := by
        have hsub : uIcc 0 t ⊆ uIcc 0 P.T := by
          rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
        have ipx := (ii_of_on hT hx.1).mono_set hsub
        have ipy := (ii_of_on hT hy.1).mono_set hsub
        have isx := (ii_of_on hT hx.2.1).mono_set hsub
        have isy := (ii_of_on hT hy.2.1).mono_set hsub
        have e0 : ∫ u in (0:ℝ)..t, x.p u = 0 := by
          have : ∫ u in (0:ℝ)..t, x.p u = ∫ u in (0:ℝ)..t, (0:ℝ) := by
            rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            apply setIntegral_congr_fun measurableSet_Ioo
            intro u hu
            have h1 : u < tp := hu.2.trans_le h
            simp only [hp u ⟨hu.1.le, h1.le.trans htp.2⟩, h1, if_true]
          rw [this]; simp
        have e1 := intervalIntegral.integral_nonneg (μ := volume) ht.1
          (fun u hu => (hy.2.2.2.2.2.2.1 u ⟨hu.1, hu.2.trans ht.2⟩).1)
        rw [(hx.2.2.2.2.2.1 t ht).2.2, (hy.2.2.2.2.2.1 t ht).2.2,
          intervalIntegral.integral_sub ipx isx, intervalIntegral.integral_sub ipy isy, e0]
        simp only [hδ, sig]
        linarith
      have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(P.r * t))).le
      have h2 := m1 t ht
      have h3 := mul_nonneg (Real.exp_pos (-(P.r * P.T))).le (hδ0 P.T ⟨hT, le_rfl⟩)
      linarith
    · have := (((pIx.sub hT pIy).weighted hT P.r).add hT pW).mono ht.1 ht.2 le_rfl (fun u hu => by
        have hu' : u ∈ Icc 0 P.T := ⟨ht.1.trans hu.1, hu.2⟩
        have hxp := hp u hu'
        rw [if_neg (not_lt.2 (h.trans hu.1))] at hxp
        have hyp := (hy.2.2.2.2.2.2.1 u hu').2.1
        have e : Real.exp (-(P.r * u)) * (x.p u - x.s u - (y.p u - y.s u) -
            P.r * (x.I u - y.I u)) + Real.exp (-(P.r * u)) * (x.s u - y.s u) =
            Real.exp (-(P.r * u)) * (P.r * y.I u - y.p u) := by rw [hxp]; ring
        rw [e]
        exact mul_nonneg (Real.exp_pos _).le (by linarith))
      have h2 := mul_nonneg (Real.exp_pos (-(P.r * P.T))).le hy.2.2.2.2.2.2.2
      rw [hI] at this
      linarith
  -- integrate
  set Q : ℝ → ℝ := fun t => Real.exp (-(-P.r * t)) * (W P.T - W t) with hQ
  have pQ : Prim P.T Q (fun u => P.r * Q u - (x.s u - y.s u)) := by
    have pc : Prim P.T (fun _ => W P.T) (fun _ => 0) :=
      ⟨by simp, fun t _ => by simp⟩
    refine ((pc.sub hT pW).weighted hT (-P.r)).congr hT (fun t _ => ?_)
    have hE : Real.exp (-(-P.r * t)) * Real.exp (-(P.r * t)) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [hQ]
    linear_combination (-(x.s t - y.s t)) * hE
  have w := pQ.wint hT P.rho
  have cQ := ii_of_cont hT (pQ.cont hT)
  have wd := pδ.wint hT P.rho
  have m3 : disc P P.rho x.I - disc P P.rho y.I ≤ disc P P.rho Q := by
    rw [← disc_sub (ii_of_cont hT hx.2.2.2.2.1) (ii_of_cont hT hy.2.2.2.2.1)]
    exact disc_mono hP ((ii_of_cont hT hx.2.2.2.2.1).sub (ii_of_cont hT hy.2.2.2.2.1)) cQ m2
  have e1 : ∫ t in (0:ℝ)..P.T, Real.exp (-(P.rho * t)) * (P.r * Q t - (x.s t - y.s t)) =
      P.r * disc P P.rho Q - (disc P P.rho x.s - disc P P.rho y.s) := by
    rw [← disc_sub (ii_of_on hT hx.2.1) (ii_of_on hT hy.2.1), ← disc_cmul,
      ← disc_sub (cQ.const_mul _) pδ.1]
    rfl
  have e2 : ∫ t in (0:ℝ)..P.T, Real.exp (-(P.rho * t)) * (x.s t - y.s t) =
      disc P P.rho x.s - disc P P.rho y.s := by
    rw [← disc_sub (ii_of_on hT hx.2.1) (ii_of_on hT hy.2.1)]
    rfl
  have hQT : Q P.T = 0 := by simp [hQ]
  have hQ0 : Q 0 = W P.T := by simp [hQ, hW0]
  have hWT : 0 ≤ W P.T := by
    have h2 := m1 0 ⟨le_rfl, hT⟩
    have h3 := mul_nonneg (Real.exp_pos (-(P.r * P.T))).le (hδ0 P.T ⟨hT, le_rfl⟩)
    rw [hδz, hW0] at h2
    linarith
  rw [e1, hQT, hQ0] at w
  have hs' : 0 ≤ disc P P.rho x.s - disc P P.rho y.s := by
    rw [← e2, wd]
    have h1 := mul_nonneg (Real.exp_pos (-(P.rho * P.T))).le (hδ0 P.T ⟨hT, le_rfl⟩)
    have h2 := mul_nonneg hρ (disc_nonneg hP (k := P.rho) hδ0)
    unfold disc at h2
    have h3 : (sig x 0 - sig y 0) = 0 := hδz
    simp only [hδ] at h1 h2
    linarith
  have m4 : (P.r - P.rho) * disc P P.rho Q ≤ disc P P.rho x.s - disc P P.rho y.s := by
    change _ = _ - _ + P.rho * disc P P.rho Q at w
    linarith
  have qx := disc_inv hP hx P.rho
  have qy := disc_inv hP hy P.rho
  rw [hI, mul_zero] at qx
  have hE := mul_nonneg (Real.exp_pos (-(P.rho * P.T))).le hy.2.2.2.2.2.2.2
  rw [profit_disc hP hx, profit_disc hP hy]
  unfold Params.StrongRepl at hSR
  clear w wd e1 e2
  generalize disc P P.rho x.s = sx' at *
  generalize disc P P.rho x.p = px at *
  generalize disc P P.rho x.I = Ix at *
  generalize disc P P.rho y.s = sy' at *
  generalize disc P P.rho y.p = py at *
  generalize disc P P.rho y.I = Iy at *
  generalize disc P P.rho Q = q at *
  generalize Real.exp (-(P.rho * P.T)) * y.I P.T = E at *
  have g1 : px = sx' - P.IL + P.rho * Ix := by linarith
  have g2 : py = sy' + E - P.IL + P.rho * Iy := by linarith
  rw [g1, g2]
  have hk : 0 ≤ P.rho * P.c + P.h := by positivity
  have f1 : (P.r - P.rho) * (Ix - Iy) ≤ sx' - sy' :=
    (mul_le_mul_of_nonneg_left m3 hrρ.le).trans m4
  have f3 := mul_le_mul_of_nonneg_left f1 hk
  have f5 : 0 ≤ ((P.r - P.rho) * P.price - (P.c * P.r + P.h)) * (sx' - sy') :=
    mul_nonneg (by linarith) hs'
  have f6 : 0 ≤ (P.r - P.rho) * (P.c * E) := by positivity
  refine le_of_mul_le_mul_left ?_ hrρ
  nlinarith

end
end Ec3

namespace Ec3

lemma ii_ite {T a : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T) :
    IntervalIntegrable (fun t => if t < a then f t else g t) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at *
  have := Integrable.piecewise (s := Iio a) measurableSet_Iio hf.integrableOn hg.integrableOn
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  by_cases h : t < a <;> simp [piecewise, h]

lemma glue {T a : ℝ} (hT : 0 ≤ T) (ha : a ∈ Icc 0 T) {F G f g : ℝ → ℝ} (hF : Prim T F f)
    (hG : Prim T G g) (h : F a = G a) :
    Prim T (fun t => if t < a then F t else G t) (fun t => if t < a then f t else g t) := by
  have hii := ii_ite (a := a) hT hF.1 hG.1
  refine ⟨hii, fun t ht => ?_⟩
  have key : ∀ b ∈ Icc 0 a, ∫ u in (0:ℝ)..b, (if u < a then f u else g u) = F b - F 0 := by
    intro b hb
    rw [(hF.sub_int le_rfl hb.1 (hb.2.trans ha.2)).2]
    rw [intervalIntegral.integral_of_le hb.1, intervalIntegral.integral_of_le hb.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    simp only [hu.2.trans_le hb.2, if_true]
  have h0 : (if (0:ℝ) < a then F 0 else G 0) = F 0 := by
    split_ifs with h1
    · rfl
    · have : a = 0 := le_antisymm (not_lt.1 h1) ha.1
      rw [← this, h]
  simp only [h0]
  by_cases hta : t < a
  · rw [if_pos hta, key t ⟨ht.1, hta.le⟩]; ring
  · rw [if_neg hta]
    push Not at hta
    have i1 : IntervalIntegrable (fun t => if t < a then f t else g t) volume 0 a :=
      hii.mono_set (by rw [uIcc_of_le ha.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ha.2)
    have i2 : IntervalIntegrable (fun t => if t < a then f t else g t) volume a t :=
      hii.mono_set (by rw [uIcc_of_le hta, uIcc_of_le hT]; exact Icc_subset_Icc ha.1 ht.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, key a ⟨ha.1, le_rfl⟩]
    have : ∫ u in a..t, (if u < a then f u else g u) = G t - G a := by
      rw [(hG.sub_int ha.1 hta ht.2).2]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hta] at hu
      simp only [not_lt.2 hu.1, if_false]
    rw [this, h]; ring

/-- delayed start of a `C¹` function. -/
lemma shift {T a : ℝ} (hT : 0 ≤ T) (ha : a ∈ Icc 0 T) {u u' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) (hc : ContinuousOn u' (Icc 0 T)) :
    Prim T (fun t => u (max 0 (t - a))) (fun t => if t < a then 0 else u' (max 0 (t - a))) := by
  have hmap : MapsTo (fun t : ℝ => max 0 (t - a)) (Icc 0 T) (Icc 0 T) := fun t ht =>
    ⟨le_max_left _ _, max_le hT (by linarith [ht.2, ha.1])⟩
  have hcm : ContinuousOn (fun t : ℝ => max 0 (t - a)) (Icc 0 T) := by fun_prop
  have hcu : ContinuousOn u (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  refine prim_of_deriv hT (countable_singleton a) (hcu.comp hcm hmap) ?_
    (ii_ite hT (by simp) (ii_of_cont hT (hc.comp hcm hmap)))
  intro t ht
  rcases lt_or_gt_of_ne (show t ≠ a from ht.2) with h | h
  · rw [if_pos h]
    refine (hasDerivAt_const t (u 0)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [max_eq_left (by linarith [mem_Iio.1 hs])]
  · rw [if_neg (not_lt.2 h.le), max_eq_right (by linarith)]
    have h1 : HasDerivAt u (u' (t - a)) (t - a) :=
      (hd (t - a) ⟨by linarith, by linarith [ht.1.2, ha.1]⟩).hasDerivAt
        (Icc_mem_nhds (by linarith) (by linarith [ht.1.2, ha.1]))
    refine (h1.comp_sub_const t a).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [max_eq_right (by linarith [mem_Ioi.1 hs])]

section
variable {P : Params} {x y : Traj} (hP : P.Standing)
include hP

lemma adm_mk (hs : Sys P x) (hI : Prim P.T x.I (fun u => x.p u - x.s u)) (h0 : x.I 0 = P.IL)
    (hp : ∀ t ∈ Icc 0 P.T, 0 ≤ x.p t ∧ x.p t ≤ P.r * x.I t) (hT0 : 0 ≤ x.I P.T) :
    IsAdmissible P x := by
  have hT := hP.2.2.2.2.2.2.1.le
  refine ⟨?_, hs.is, hs.cD, hs.cS, hI.cont hT, fun t ht => ⟨hs.eD t ht, hs.eS t ht, ?_⟩,
    fun t ht => ⟨(hp t ht).1, (hp t ht).2, hs.nn t ht, hs.le t ht⟩, hT0⟩
  · rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    have := hI.1.add (ii_of_on hT hs.is)
    simpa using this
  · rw [← h0]; exact hI.2 t ht

/-- cumulated `e^{-rt}`-discounted sales -/
noncomputable def WW (P : Params) (x : Traj) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, Real.exp (-(P.r * u)) * x.s u

lemma primW (hs : Sys P x) : Prim P.T (WW P x) (fun u => Real.exp (-(P.r * u)) * x.s u) :=
  ⟨ii_w (ii_of_on hP.2.2.2.2.2.2.1.le hs.is) P.r, fun t _ => by simp [WW]⟩

/-- inventory under full production depleted at `T` -/
lemma primFull (hs : Sys P x) (J : ℝ) :
    Prim P.T (fun t => Real.exp (P.r * t) * (J - WW P x t))
      (fun t => P.r * (Real.exp (P.r * t) * (J - WW P x t)) - x.s t) := by
  have hT := hP.2.2.2.2.2.2.1.le
  have pc : Prim P.T (fun _ => J) (fun _ => 0) := ⟨by simp, fun t _ => by simp⟩
  have h := ((pc.sub hT (primW hP hs)).weighted hT (-P.r))
  refine (h.congr hT (fun t _ => ?_)).congrF hT (fun t _ => ?_)
  · have hE : Real.exp (P.r * t) * Real.exp (-(P.r * t)) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [neg_mul, neg_neg]
    linear_combination (-(x.s t)) * hE
  · simp only [neg_mul, neg_neg]

lemma W_le (hs : Sys P x) {t : ℝ} (ht : t ∈ Icc 0 P.T) : WW P x t ≤ WW P x P.T :=
  (primW hP hs).mono ht.1 ht.2 le_rfl (fun u hu =>
    mul_nonneg (Real.exp_pos _).le (hs.nn u ⟨ht.1.trans hu.1, hu.2⟩))

lemma W_lt (hs : Sys P x) {a t : ℝ} (ha : a ∈ Ico 0 P.T) (ht : t ∈ Ico 0 P.T)
    (h : ∀ u ∈ Icc a P.T, 0 < x.s u) : WW P x t < WW P x P.T := by
  have hb : max a t < P.T := max_lt ha.2 ht.2
  have h0 : 0 ≤ max a t := ht.1.trans (le_max_right _ _)
  have h1 : WW P x t ≤ WW P x (max a t) :=
    (primW hP hs).mono ht.1 (le_max_right _ _) hb.le (fun u hu =>
      mul_nonneg (Real.exp_pos _).le (hs.nn u ⟨ht.1.trans hu.1, hu.2.trans hb.le⟩))
  obtain ⟨i, e⟩ := (primW hP hs).sub_int h0 hb.le le_rfl
  have := intervalIntegral.intervalIntegral_pos_of_pos_on i (fun u hu =>
    mul_pos (Real.exp_pos _) (h u ⟨(le_max_left _ _).trans hu.1.le, hu.2.le⟩)) hb
  linarith

/-- The flow of the full-sales system. -/
lemma flow : ∃ U : ℝ → ℝ → ℝ × ℝ,
    ContinuousOn (fun q : ℝ × ℝ => U q.1 q.2) (Icc 0 P.m ×ˢ Icc 0 P.T) ∧
    ∀ D₀ ∈ Icc 0 P.m, U D₀ 0 = (D₀, 0) ∧ ∀ t ∈ Icc 0 P.T,
      0 ≤ (U D₀ t).1 ∧ (U D₀ t).1 ≤ P.m ∧ 0 ≤ (U D₀ t).2 ∧
      HasDerivWithinAt (fun t => (U D₀ t).1) (demandRate P (U D₀ t).1 (U D₀ t).2) (Icc 0 P.T) t ∧
      HasDerivWithinAt (fun t => (U D₀ t).2)
        (demandRate P (U D₀ t).1 (U D₀ t).2 - P.w * (U D₀ t).2) (Icc 0 P.T) t := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hw : 0 ≤ P.w := hP.2.2.2.2.1
  have hm : 0 < P.m := hP.2.2.2.2.2.1
  have ha : 0 < P.alpha := hP.2.2.2.2.2.2.2.1
  have hb : 0 ≤ P.beta := hP.2.2.2.2.2.2.2.2.1
  set c : ℝ → ℝ := fun v => max 0 (min P.m v) with hc
  have hcm : ∀ v, c v ∈ Icc 0 P.m := fun v => ⟨le_max_left _ _, max_le hm.le (min_le_left _ _)⟩
  have hcid : ∀ v ∈ Icc 0 P.m, c v = v := fun v hv => by
    simp only [hc]; rw [min_eq_right hv.2, max_eq_right hv.1]
  set F₀ : ℝ × ℝ → ℝ × ℝ := fun z =>
    (demandRate P z.1 z.2, demandRate P z.1 z.2 - P.w * z.2) with hF₀
  set B : Set (ℝ × ℝ) := Icc 0 P.m ×ˢ Icc 0 P.m with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hF₀c : ContDiff ℝ 1 F₀ := by
    simp only [hF₀, demandRate]; fun_prop
  obtain ⟨K, hK⟩ := hF₀c.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) hBc
  obtain ⟨L, hL⟩ := hBc.exists_bound_of_continuousOn hF₀c.continuous.continuousOn
  set Φ : ℝ × ℝ → ℝ × ℝ := fun z => (c z.1, c z.2) with hΦ
  have hΦB : ∀ z, Φ z ∈ B := fun z => ⟨hcm _, hcm _⟩
  have hcL : LipschitzWith 1 c := (LipschitzWith.id.const_min P.m).const_max 0
  have hΦL : LipschitzWith 1 Φ := by
    have h1 := (hcL.comp LipschitzWith.prod_fst).prodMk (hcL.comp LipschitzWith.prod_snd)
    simpa using h1
  have hFL : LipschitzWith K (F₀ ∘ Φ) := by
    have := hK.comp (hΦL.lipschitzOnWith (s := univ)) (fun z _ => hΦB z)
    rw [mul_one, lipschitzOnWith_univ] at this
    exact this
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (0, 0) ⟨⟨le_rfl, hm.le⟩, ⟨le_rfl, hm.le⟩⟩)
  have hpl : IsPicardLindelof (fun _ : ℝ => F₀ ∘ Φ) (tmin := 0) (tmax := P.T) ⟨0, le_rfl, hT⟩
      ((0:ℝ), (0:ℝ)) ⟨P.m + L * P.T, by positivity⟩ ⟨P.m, hm.le⟩ ⟨L, hL0⟩ K :=
    { lipschitzOnWith := fun t _ => hFL.lipschitzOnWith
      continuousOn := fun z _ => continuousOn_const
      norm_le := fun t _ z _ => hL _ (hΦB z)
      mul_max_le := by
        change L * max (P.T - 0) (0 - 0) ≤ (P.m + L * P.T) - P.m
        rw [sub_zero, sub_self, max_eq_left hT]; linarith }
  obtain ⟨α, hα, hαc⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hball : ∀ D₀ ∈ Icc 0 P.m, (D₀, (0:ℝ)) ∈ Metric.closedBall ((0:ℝ), (0:ℝ))
      ((⟨P.m, hm.le⟩ : NNReal) : ℝ) := by
    intro D₀ hD
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg hD.1]
    exact max_le hD.2 hm.le
  refine ⟨fun D₀ t => α ((D₀, 0), t), ?_, ?_⟩
  · refine hαc.comp (by fun_prop) (fun q hq => ⟨hball q.1 hq.1, hq.2⟩)
  · intro D₀ hD
    obtain ⟨h0, hder⟩ := hα _ (hball D₀ hD)
    set D : ℝ → ℝ := fun t => (α ((D₀, 0), t)).1 with hDd
    set S : ℝ → ℝ := fun t => (α ((D₀, 0), t)).2 with hSd
    have dD : ∀ t ∈ Icc 0 P.T, HasDerivWithinAt D (demandRate P (c (D t)) (c (S t)))
        (Icc 0 P.T) t := fun t ht => (hder t ht).fst
    have dS : ∀ t ∈ Icc 0 P.T, HasDerivWithinAt S
        (demandRate P (c (D t)) (c (S t)) - P.w * c (S t)) (Icc 0 P.T) t :=
      fun t ht => (hder t ht).snd
    have cD : ContinuousOn D (Icc 0 P.T) := fun t ht => (dD t ht).continuousWithinAt
    have cS : ContinuousOn S (Icc 0 P.T) := fun t ht => (dS t ht).continuousWithinAt
    have toIci : ∀ {f : ℝ → ℝ} {f' t : ℝ}, t ∈ Ico 0 P.T → HasDerivWithinAt f f' (Icc 0 P.T) t →
        HasDerivWithinAt f f' (Ici t) t := fun {f f' t} ht h =>
      h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2)
        (Icc_subset_Icc_left ht.1))
    have D0 : D 0 = D₀ := by simp only [hDd]; exact congrArg Prod.fst h0
    have S0 : S 0 = 0 := by simp only [hSd]; exact congrArg Prod.snd h0
    have dn : ∀ t, 0 ≤ demandRate P (c (D t)) (c (S t)) := fun t => by
      have h1 := hcm (D t); have h2 := (hcm (S t)).1
      unfold demandRate
      exact mul_nonneg (by positivity) (sub_nonneg.2 h1.2)
    have p1 := nonneg_of_deriv (C := 0) cD (by rw [D0]; exact hD.1) le_rfl
      (fun t ht => toIci ht (dD t ⟨ht.1, ht.2.le⟩)) (fun t _ _ => by rw [zero_mul]; exact dn t)
    have p2 := nonneg_of_deriv (C := 0) (f := fun t => P.m - D t) (continuousOn_const.sub cD)
      (by simp only [D0]; linarith [hD.2]) le_rfl
      (fun t ht => (toIci ht (dD t ⟨ht.1, ht.2.le⟩)).const_sub P.m) (fun t _ hn => by
        have : c (D t) = P.m := by
          simp only [hc]; rw [min_eq_left (by linarith), max_eq_right hm.le]
        rw [this]; simp [demandRate])
    have p3 := nonneg_of_deriv (C := 0) cS (by rw [S0]) le_rfl
      (fun t ht => toIci ht (dS t ⟨ht.1, ht.2.le⟩)) (fun t _ hn => by
        have h1 : c (S t) = 0 := by
          simp only [hc]; rw [min_eq_right (by linarith), max_eq_left hn.le]
        have h2 := dn t
        rw [h1] at h2 ⊢
        simpa using h2)
    have p4 := nonneg_of_deriv (C := 0) (f := fun t => D t - S t) (cD.sub cS)
      (by simp only [D0, S0]; linarith [hD.1]) le_rfl
      (fun t ht => (toIci ht (dD t ⟨ht.1, ht.2.le⟩)).sub (toIci ht (dS t ⟨ht.1, ht.2.le⟩)))
      (fun t _ _ => by
        have := mul_nonneg hw (hcm (S t)).1
        linarith)
    refine ⟨h0, fun t ht => ?_⟩
    have q1 := p1 t ht; have q2 := p2 t ht; have q3 := p3 t ht; have q4 := p4 t ht
    have e1 : c (D t) = D t := hcid _ ⟨q1, by linarith⟩
    have e2 : c (S t) = S t := hcid _ ⟨q3, by linarith⟩
    have r1 := dD t ht; have r2 := dS t ht
    rw [e1, e2] at r1 r2
    exact ⟨q1, by linarith, q3, r1, r2⟩

end
end Ec3

namespace Ec3

lemma ac_exp {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  have hlip : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
      dist (Real.exp (f x)) (Real.exp (f y)) ≤ Real.exp C * dist (f x) (f y) := by
    have aux : ∀ u v : ℝ, u ≤ C → v ≤ C → v ≤ u →
        |Real.exp u - Real.exp v| ≤ Real.exp C * |u - v| := by
      intro u v hu hv huv
      rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 huv)), abs_of_nonneg (sub_nonneg.2 huv)]
      have h1 : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add]; congr 1; ring
      have h2 := Real.add_one_le_exp (v - u)
      have h3 := Real.exp_le_exp.2 hu
      have h4 := Real.exp_pos u
      have h5 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 huv)
      have h6 := mul_le_mul_of_nonneg_left h2 h4.le
      rw [h1]; linarith
    intro x hx y hy
    have hx' := (abs_le.1 (hC x hx)).2
    have hy' := (abs_le.1 (hC y hy)).2
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total (f y) (f x) with h | h
    · exact aux _ _ hx' hy' h
    · rw [abs_sub_comm, abs_sub_comm (f x)]; exact aux _ _ hy' hx' h
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf (ε / Real.exp C) (div_pos hε (Real.exp_pos C))
  refine ⟨δ, hδ, fun E hE hs => ?_⟩
  have h1 := h E hE hs
  rw [lt_div_iff₀ (Real.exp_pos C)] at h1
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => hlip _ (hE.1 i hi).1 _ (hE.1 i hi).2) ?_
  rw [← Finset.mul_sum, mul_comm]; exact h1

lemma Prim.exp {T : ℝ} (hT : 0 ≤ T) {F f : ℝ → ℝ} (hF : Prim T F f) :
    Prim T (fun t => Real.exp (F t)) (fun t => Real.exp (F t) * f t) := by
  obtain ⟨F1, a1, b1, c1⟩ := prim_ac hT hF
  refine prim_of_ac hT (ac_exp a1) (fun t ht => by simp only [b1 ht]) ?_
  filter_upwards [c1] with x h1 hx
  have hx' : x ∈ Icc 0 T := by rwa [uIcc_of_le hT] at hx
  rw [b1 hx']
  exact (h1 hx).exp

lemma bdd {T : ℝ} {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 T)) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, f t ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨|C|, abs_nonneg _, fun t ht => (le_abs_self _).trans ((hC t ht).trans (le_abs_self _))⟩

section
variable {P : Params} {x : Traj} (hP : P.Standing)
include hP

lemma I_low (hx : IsAdmissible P x) {t₁ : ℝ} (h1 : t₁ ∈ Icc 0 P.T) {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    Real.exp (-(P.r * t₁)) * x.I t₁ ≤ Real.exp (-(P.r * t)) * x.I t := by
  have hT := hP.2.2.2.2.2.2.1.le
  have := (((primI hP hx).1.weighted hT P.r).cmul hT (-1)).mono ht.1 ht.2 h1.2 (fun u hu => by
    obtain ⟨_, a2, a3, _⟩ := hx.2.2.2.2.2.2.1 u ⟨ht.1.trans hu.1, hu.2.trans h1.2⟩
    have := mul_nonneg (Real.exp_pos (-(P.r * u))).le
      (by linarith : 0 ≤ P.r * x.I u - x.p u + x.s u)
    linarith)
  linarith

end
end Ec3

namespace Ec3

lemma int_congr {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (h : ∀ u ∈ Ioo a b, f u = g u) :
    ∫ u in a..b, f u = ∫ u in a..b, g u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- word of mouth generated by the sales `s` -/
noncomputable def St (P : Params) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(P.w * t)) * ∫ u in (0:ℝ)..t, Real.exp (-(-P.w * u)) * s u

/-- hazard exponent -/
noncomputable def Ht (P : Params) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  P.alpha * t + P.beta / P.m * ∫ u in (0:ℝ)..t, St P s u

/-- cumulative demand generated by the sales `s` -/
noncomputable def Dt (P : Params) (s : ℝ → ℝ) (t : ℝ) : ℝ := P.m - P.m * Real.exp (-(Ht P s t))

section
variable {P : Params} {x : Traj} (hP : P.Standing)
include hP

lemma primSt {s : ℝ → ℝ} (hs : IntervalIntegrable s volume 0 P.T) :
    Prim P.T (St P s) (fun u => s u - P.w * St P s u) := by
  have hT := hP.2.2.2.2.2.2.1.le
  have p1 : Prim P.T (fun t => ∫ u in (0:ℝ)..t, Real.exp (-(-P.w * u)) * s u)
      (fun u => Real.exp (-(-P.w * u)) * s u) := ⟨ii_w hs _, fun t _ => by simp⟩
  refine ((prim_exp hT P.w).mul hT p1).congr hT (fun t _ => ?_)
  have hE : Real.exp (-(P.w * t)) * Real.exp (-(-P.w * t)) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [St]
  linear_combination s t * hE

lemma primDt {s : ℝ → ℝ} (hs : IntervalIntegrable s volume 0 P.T) :
    Prim P.T (Dt P s) (fun u => demandRate P (Dt P s u) (St P s u)) := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hm : 0 < P.m := hP.2.2.2.2.2.1
  have cS := (primSt hP hs).cont hT
  have p1 : Prim P.T (fun t => ∫ u in (0:ℝ)..t, St P s u) (St P s) :=
    ⟨ii_of_cont hT cS, fun t _ => by simp⟩
  have p2 : Prim P.T (fun t => P.alpha * t) (fun _ => P.alpha) := by
    refine prim_C1 hT (fun t => ?_) continuous_const
    simpa using (hasDerivAt_id' t).const_mul P.alpha
  have p3 := (((p2.add hT (p1.cmul hT (P.beta / P.m))).cmul hT (-1)).exp hT).cmul hT (-P.m)
  have pc : Prim P.T (fun _ => P.m) (fun _ => 0) := ⟨by simp, fun t _ => by simp⟩
  refine ((pc.add hT p3).congr hT (fun t _ => ?_)).congrF hT (fun t _ => ?_)
  · simp only [demandRate, Dt, Ht]
    rw [neg_one_mul]
    field_simp
    ring
  · simp only [Dt, Ht]
    rw [neg_one_mul]; ring

lemma St_congr {s s' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ u ∈ Ioo 0 t, s u = s' u) :
    St P s t = St P s' t := by
  unfold St
  rw [int_congr ht (fun u hu => by rw [h u hu])]

lemma Dt_congr {s s' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ u ∈ Ioo 0 t, s u = s' u) :
    Dt P s t = Dt P s' t := by
  unfold Dt Ht
  rw [int_congr ht (fun u hu => St_congr hP hu.1.le (fun v hv => h v ⟨hv.1, hv.2.trans hu.2⟩))]

lemma sys_St (h : Sys P x) {t : ℝ} (ht : t ∈ Icc 0 P.T) : x.S t = St P x.s t := by
  have hT := hP.2.2.2.2.2.2.1.le
  have h0 : x.S 0 = 0 := by rw [h.eS 0 ⟨le_rfl, hT⟩]; simp
  have e := ((primS hP h).weighted hT (-P.w)).2 t ht
  beta_reduce at e
  rw [h0, mul_zero, zero_add] at e
  have e2 : ∫ u in (0:ℝ)..t, Real.exp (-(-P.w * u)) * (x.s u - P.w * x.S u - -P.w * x.S u) =
      ∫ u in (0:ℝ)..t, Real.exp (-(-P.w * u)) * x.s u := by
    congr 1; ext u; ring
  have hE : Real.exp (-(P.w * t)) * Real.exp (-(-P.w * t)) = 1 := by
    rw [← Real.exp_add]; simp
  unfold St
  rw [← e2, ← e, ← mul_assoc, hE, one_mul]

lemma sys_Dt (h : Sys P x) {t : ℝ} (ht : t ∈ Icc 0 P.T) : x.D t = Dt P x.s t := by
  have := u_eq hP h ht
  have e : AA x t = ∫ u in (0:ℝ)..t, St P x.s u :=
    int_congr ht.1 (fun u hu => sys_St hP h ⟨hu.1.le, hu.2.le.trans ht.2⟩)
  unfold Dt Ht
  rw [← e]; linarith

lemma St_nonneg {s : ℝ → ℝ} (h0 : ∀ t ∈ Icc 0 P.T, 0 ≤ s t) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    0 ≤ St P s t :=
  mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ht.1 (fun u hu =>
    mul_nonneg (Real.exp_pos _).le (h0 u ⟨hu.1, hu.2.trans ht.2⟩)))

lemma St_le {s : ℝ → ℝ} (hs : IntervalIntegrable s volume 0 P.T)
    (h0 : ∀ t ∈ Icc 0 P.T, 0 ≤ s t) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    St P s t ≤ ∫ u in (0:ℝ)..P.T, s u := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hw : 0 ≤ P.w := hP.2.2.2.2.1
  have ps : Prim P.T (fun t => ∫ u in (0:ℝ)..t, s u) s := ⟨hs, fun t _ => by simp⟩
  have a1 : St P s t ≤ ∫ u in (0:ℝ)..t, s u := by
    have := ((ps.sub hT (primSt hP hs))).mono le_rfl ht.1 ht.2 (fun u hu => by
      have := mul_nonneg hw (St_nonneg hP h0 ⟨hu.1, hu.2.trans ht.2⟩)
      linarith)
    simp only [intervalIntegral.integral_same, St, mul_zero, sub_zero] at this
    unfold St
    linarith
  exact a1.trans (ps.mono ht.1 ht.2 le_rfl (fun u hu => h0 u ⟨ht.1.trans hu.1, hu.2⟩))

/-- uniform lower bound of demand -/
lemma dem_low {s : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hs : IntervalIntegrable s volume 0 P.T)
    (h0 : ∀ t ∈ Icc 0 P.T, 0 ≤ s t) (hle : ∫ u in (0:ℝ)..P.T, s u ≤ C) {t : ℝ}
    (ht : t ∈ Icc 0 P.T) :
    P.alpha * (P.m * Real.exp (-(P.alpha * P.T + P.beta / P.m * (P.T * C)))) ≤
      demandRate P (Dt P s t) (St P s t) := by
  have hT := hP.2.2.2.2.2.2.1.le
  have hm : 0 < P.m := hP.2.2.2.2.2.1
  have ha : 0 < P.alpha := hP.2.2.2.2.2.2.2.1
  have hb : 0 ≤ P.beta := hP.2.2.2.2.2.2.2.2.1
  have a1 : ∫ u in (0:ℝ)..t, St P s u ≤ P.T * C := by
    have p1 : Prim P.T (fun t => ∫ u in (0:ℝ)..t, St P s u) (St P s) :=
      ⟨ii_of_cont hT ((primSt hP hs).cont hT), fun t _ => by simp⟩
    have i1 := (p1.sub_int le_rfl ht.1 ht.2).1
    have := intervalIntegral.integral_mono_on ht.1 i1 (by simp : IntervalIntegrable (fun _ => C) volume 0 t)
      (fun u hu => (St_le hP hs h0 ⟨hu.1, hu.2.trans ht.2⟩).trans hle)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right ht.2 hC)
  have a2 : Ht P s t ≤ P.alpha * P.T + P.beta / P.m * (P.T * C) := by
    unfold Ht
    exact add_le_add (mul_le_mul_of_nonneg_left ht.2 ha.le)
      (mul_le_mul_of_nonneg_left a1 (by positivity))
  have a3 := Real.exp_le_exp.2 (neg_le_neg a2)
  have a4 := St_nonneg hP h0 ht
  have a5 : P.m - Dt P s t = P.m * Real.exp (-(Ht P s t)) := by unfold Dt; ring
  unfold demandRate
  rw [a5]
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left a3 hm.le) (by positivity) (by positivity)
  have : 0 ≤ P.beta * St P s t / P.m := by positivity
  linarith

end
end Ec3

namespace Ec3

lemma sp {T a b c : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T) :
    IntervalIntegrable f volume a b ∧ IntervalIntegrable f volume b c ∧
      ∫ u in a..c, f u = (∫ u in a..b, f u) + ∫ u in b..c, f u := by
  have pf : Prim T (fun t => ∫ u in (0:ℝ)..t, f u) f := ⟨hf, fun t _ => by simp⟩
  have i1 := (pf.sub_int ha hab (hbc.trans hc)).1
  have i2 := (pf.sub_int (ha.trans hab) hbc hc).1
  exact ⟨i1, i2, (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm⟩

section
variable {P : Params} {x : Traj} (hP : P.Standing)
include hP

lemma sys_of_prim (hs : Prim P.T x.D (x.d P)) (h0 : x.D 0 = 0)
    (hS : Prim P.T x.S (fun u => x.s u - P.w * x.S u)) (h1 : x.S 0 = 0)
    (hi : IntervalIntegrable x.s volume 0 P.T)
    (hb : ∀ t ∈ Icc 0 P.T, 0 ≤ x.s t ∧ x.s t ≤ x.d P t) : Sys P x := by
  have hT := hP.2.2.2.2.2.2.1.le
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hi, hs.cont hT, hS.cont hT,
    fun t ht => by rw [hs.2 t ht, h0, zero_add], fun t ht => by rw [hS.2 t ht, h1, zero_add],
    fun t ht => (hb t ht).1, fun t ht => (hb t ht).2⟩

lemma profit_dep (hx : IsAdmissible P x) (h : x.I P.T = 0) :
    profit P x = (P.price - P.c) * disc P P.rho x.s + P.c * P.IL
      - (P.rho * P.c + P.h) * disc P P.rho x.I := by
  have := disc_inv hP hx P.rho
  rw [h, mul_zero] at this
  rw [profit_disc hP hx]
  linear_combination (-P.c) * this

set_option maxHeartbeats 1000000 in
/-- An early stock-out can be improved upon. -/
lemma improve (hSR : P.StrongRepl) (hx : IsAdmissible P x) {τ : ℝ} (hτ0 : 0 < τ) (hτT : τ < P.T)
    (hτ : x.I τ = 0) (hpos : ∀ t ∈ Ico 0 τ, 0 < x.I t) :
    ∃ y, IsAdmissible P y ∧ profit P x < profit P y := by
  have hT0 := hP.2.2.2.2.2.2.1
  have hT := hT0.le
  have hm : 0 < P.m := hP.2.2.2.2.2.1
  have hal : 0 < P.alpha := hP.2.2.2.2.2.2.2.1
  have hbe : 0 ≤ P.beta := hP.2.2.2.2.2.2.2.2.1
  have hρ : 0 ≤ P.rho := hP.2.2.2.1
  have hr : 0 < P.r := lt_of_le_of_lt hP.2.2.2.1 hP.2.2.1
  have hc : 0 ≤ P.c := hP.2.2.2.2.2.2.2.2.2.1
  have hh : 0 ≤ P.h := hP.2.2.2.2.2.2.2.2.2.2
  have hpc : 0 < P.price - P.c := sub_pos.2 hP.2.1
  have hκ : 0 < P.r - P.rho := sub_pos.2 hP.2.2.1
  have sx := adm_sys hx
  obtain ⟨pI, I0⟩ := primI hP hx
  have cI := pI.cont hT
  have ip := ii_of_on hT hx.1
  have is := ii_of_on hT hx.2.1
  set κ := P.r - P.rho with hκd
  set θ := (P.T - τ) / 2 with hθd
  have hθ : 0 < θ := by rw [hθd]; linarith
  set R := Real.exp (P.r * P.T) with hR
  have hk : 0 ≤ P.rho * P.c + P.h := by positivity
  -- choice of ν
  set Φ : ℝ → ℝ := fun ν => (P.price - P.c) * (Real.exp (κ * θ) * Real.exp (-(P.rho * ν)) - 1 -
    P.r * ν * R) - (P.rho * P.c + P.h) * ((Real.exp (κ * θ) - 1) / κ + Real.exp (P.r * θ) * ν)
    with hΦ
  have hΦ0 : 0 < Φ 0 := by
    have e1 : 0 < Real.exp (κ * θ) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))
    have e2 : Φ 0 = (Real.exp (κ * θ) - 1) / κ * (κ * (P.price - P.c) - (P.rho * P.c + P.h)) := by
      simp only [hΦ, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_mul, sub_zero, add_zero]
      field_simp
    rw [e2]
    unfold Params.StrongRepl at hSR
    refine mul_pos (by positivity) ?_
    rw [hκd]; linarith
  have hΦc : Continuous Φ := by simp only [hΦ]; fun_prop
  obtain ⟨ζ₀, hζ₀, hball⟩ := Metric.eventually_nhds_iff.1 (hΦc.continuousAt.eventually
    (lt_mem_nhds hΦ0))
  set ν := min (ζ₀ / 2) θ with hν
  have hν0 : 0 < ν := lt_min (by linarith) hθ
  have hνθ : ν ≤ θ := min_le_right _ _
  have hΦν : 0 < Φ ν := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hν0]
    exact (min_le_left _ _).trans_lt (by linarith))
  -- bounds
  obtain ⟨CI, ci0, hCI⟩ := bdd cI
  set C := (∫ u in (0:ℝ)..P.T, x.s u) + CI * Real.exp (P.r * θ) with hC
  have hxs0 : 0 ≤ ∫ u in (0:ℝ)..P.T, x.s u := intervalIntegral.integral_nonneg hT sx.nn
  have hC0 : 0 ≤ C := by positivity
  set dm := P.alpha * (P.m * Real.exp (-(P.alpha * P.T + P.beta / P.m * (P.T * C)))) with hdm
  have hdm0 : 0 < dm := by positivity
  -- choice of σ
  set η := dm * ν / Real.exp (P.r * θ) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ζ, hζ, hζI⟩ := Metric.continuousOn_iff.1 cI τ ⟨hτ0.le, hτT.le⟩ η hη0
  set σ := max 0 (τ - min ν (ζ / 2)) with hσ
  have hmn : 0 < min ν (ζ / 2) := lt_min hν0 (by linarith)
  have hσ0 : 0 ≤ σ := le_max_left _ _
  have hστ : σ < τ := max_lt hτ0 (by linarith)
  have hσν : τ - σ ≤ min ν (ζ / 2) := by linarith [le_max_right 0 (τ - min ν (ζ / 2))]
  have hσT : σ ∈ Icc 0 P.T := ⟨hσ0, (hστ.trans hτT).le⟩
  set J := x.I σ with hJ
  have hJ0 : 0 < J := hpos σ ⟨hσ0, hστ⟩
  have hJη : J < η := by
    have := hζI σ hσT (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      have := hσν.trans (min_le_right _ _)
      linarith)
    rw [hτ, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  set b := σ + θ with hb
  set e := b + ν with he
  have hbσ : σ < b := by rw [hb]; linarith
  have hbe' : b < e := by rw [he]; linarith
  have heT : e ≤ P.T := by
    have : 2 * θ = P.T - τ := by rw [hθd]; ring
    rw [he, hb]; linarith
  have hb0 : 0 ≤ b := hσ0.trans hbσ.le
  have hbT : b ∈ Icc 0 P.T := ⟨hb0, hbe'.le.trans heT⟩
  have heI : e ∈ Icc 0 P.T := ⟨hb0.trans hbe'.le, heT⟩
  set q := J * Real.exp (P.r * θ) / ν with hq
  have hq0 : 0 < q := by positivity
  have hqν : q * ν = J * Real.exp (P.r * θ) := by rw [hq]; field_simp
  have hqd : q ≤ dm := by
    rw [hq, div_le_iff₀ hν0]
    rw [hη, lt_div_iff₀ (Real.exp_pos _)] at hJη
    exact hJη.le
  -- the controls
  set sy : ℝ → ℝ := fun t => if t < σ then x.s t else (if t < b then 0 else
    (if t < e then q else 0)) with hsy
  set Iy : ℝ → ℝ := fun t => if t < σ then x.I t else (if t < b then J * Real.exp (P.r * (t - σ))
    else (if t < e then q * (e - t) else 0)) with hIy
  set py : ℝ → ℝ := fun t => if t < σ then x.p t else (if t < b then
    P.r * (J * Real.exp (P.r * (t - σ))) else 0) with hpy
  have isy : IntervalIntegrable sy volume 0 P.T :=
    ii_ite hT is (ii_ite hT (by simp) (ii_ite hT (by simp) (by simp)))
  have g1 : Prim P.T (fun t => q * (e - t)) (fun _ => -q) := by
    refine prim_C1 hT (fun t => ?_) continuous_const
    simpa using ((hasDerivAt_id' t).const_sub e).const_mul q
  have g2 : Prim P.T (fun t => J * Real.exp (P.r * (t - σ)))
      (fun t => P.r * (J * Real.exp (P.r * (t - σ)))) := by
    refine prim_C1 hT (fun t => ?_) (by fun_prop)
    have h1 : HasDerivAt (fun t => P.r * (t - σ)) P.r t := by
      simpa using ((hasDerivAt_id' t).sub_const σ).const_mul P.r
    refine (h1.exp.const_mul J).congr_deriv ?_
    ring
  have g0 : Prim P.T (fun _ => (0:ℝ)) (fun _ => 0) := ⟨by simp, fun t _ => by simp⟩
  have pIy : Prim P.T Iy (fun u => py u - sy u) := by
    have h3 := glue hT heI g1 g0 (by simp)
    have h2 := glue hT hbT g2 h3 (by
      rw [if_pos hbe', he, hb]
      have : σ + θ + ν - (σ + θ) = ν := by ring
      rw [this, hqν]; congr 3; ring)
    have h1 := glue hT hσT pI h2 (by rw [if_pos hbσ]; simp [hJ])
    refine h1.congr hT (fun t _ => ?_)
    simp only [hpy, hsy]
    split_ifs <;> ring
  set y : Traj := { D := Dt P sy, S := St P sy, I := Iy, p := py, s := sy } with hy
  have hsyn : ∀ t ∈ Icc 0 P.T, 0 ≤ sy t := fun t ht => by
    simp only [hsy]
    split_ifs
    · exact sx.nn t ht
    · exact le_rfl
    · exact hq0.le
    · exact le_rfl
  -- total sales of y
  have hsyC : ∫ u in (0:ℝ)..P.T, sy u ≤ C := by
    obtain ⟨_, _, e1⟩ := sp isy le_rfl hσ0 hσT.2 le_rfl
    obtain ⟨_, _, e2⟩ := sp isy hσ0 hbσ.le hbT.2 le_rfl
    obtain ⟨_, _, e3⟩ := sp isy hb0 hbe'.le heT le_rfl
    have v1 : ∫ u in (0:ℝ)..σ, sy u = ∫ u in (0:ℝ)..σ, x.s u :=
      int_congr hσ0 (fun u hu => by simp only [hsy, hu.2, if_true])
    have v2 : ∫ u in σ..b, sy u = ∫ u in σ..b, (0:ℝ) :=
      int_congr hbσ.le (fun u hu => by simp only [hsy, not_lt.2 hu.1.le, hu.2, if_true, if_false])
    have v3 : ∫ u in b..e, sy u = ∫ u in b..e, q :=
      int_congr hbe'.le (fun u hu => by
        simp only [hsy, not_lt.2 hu.1.le, not_lt.2 (hbσ.le.trans hu.1.le), hu.2, if_true, if_false])
    have v4 : ∫ u in e..P.T, sy u = ∫ u in e..P.T, (0:ℝ) :=
      int_congr heT (fun u hu => by
        simp only [hsy, not_lt.2 hu.1.le, not_lt.2 (hbe'.le.trans hu.1.le),
          not_lt.2 ((hbσ.le.trans hbe'.le).trans hu.1.le), if_false])
    have v5 := (primSig hP sx).mono hσ0 hσT.2 le_rfl
      (fun u hu => sx.nn u ⟨hσ0.trans hu.1, hu.2⟩)
    have v6 : e - b = ν := by rw [he]; ring
    rw [e1, e2, e3, v1, v2, v3, v4]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, v6]
    have := mul_le_mul_of_nonneg_right (hCI σ hσT) (Real.exp_pos (P.r * θ)).le
    unfold sig at v5
    rw [hC]; linarith
  have hdem : ∀ t ∈ Icc 0 P.T, dm ≤ y.d P t := fun t ht => dem_low hP hC0 isy hsyn hsyC ht
  have sysy : Sys P y := by
    refine sys_of_prim hP (primDt hP isy) (by simp [hy, Dt, Ht]) (primSt hP isy)
      (by simp [hy, St]) isy (fun t ht => ⟨hsyn t ht, ?_⟩)
    by_cases h : t < σ
    · have e1 : ∀ u ∈ Ioo 0 t, sy u = x.s u := fun u hu => by
        simp only [hsy, hu.2.trans h, if_true]
      have e2 : y.d P t = x.d P t := by
        unfold Traj.d
        rw [sys_Dt hP sx ht, sys_St hP sx ht]
        simp only [hy]
        rw [Dt_congr hP ht.1 e1, St_congr hP ht.1 e1]
      rw [e2]
      have : y.s t = x.s t := by simp only [hy, hsy, h, if_true]
      rw [this]; exact sx.le t ht
    · refine le_trans ?_ (hdem t ht)
      simp only [hy, hsy, h, if_false]
      split_ifs
      · exact hdm0.le
      · exact hqd
      · exact hdm0.le
  have hIyT : Iy P.T = 0 := by
    simp only [hIy, not_lt.2 heT, not_lt.2 hbT.2, not_lt.2 hσT.2, if_false]
  have hyadm : IsAdmissible P y := by
    refine adm_mk hP sysy pIy ?_ (fun t ht => ?_) hIyT.ge
    · simp only [hy, hIy]
      split_ifs with h1 h2
      · exact I0
      · have : σ = 0 := le_antisymm (not_lt.1 h1) hσ0
        rw [hJ, this, I0]; simp
      · exact absurd (hσ0.trans_lt hbσ) h2
      · exact absurd (hσ0.trans_lt hbσ) h2
    · obtain ⟨a1, a2, _⟩ := hx.2.2.2.2.2.2.1 t ht
      simp only [hy, hpy, hIy]
      split_ifs with h1 h2 h3
      · exact ⟨a1, a2⟩
      · exact ⟨by positivity, le_rfl⟩
      · exact ⟨le_rfl, mul_nonneg hr.le (mul_nonneg hq0.le (by linarith))⟩
      · simp
  refine ⟨y, hyadm, ?_⟩
  -- the inventory of x after σ
  have hx1 : ∀ t ∈ Icc σ P.T, x.I t ≤ R * J := fun t ht => by
    have ht' : t ∈ Icc 0 P.T := ⟨hσ0.trans ht.1, ht.2⟩
    have a1 := I_low hP hx ht' (t := σ) ⟨hσ0, ht.1⟩
    have a2 := mul_le_mul_of_nonneg_left a1 (Real.exp_pos (P.r * t)).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add] at a2
    have a3 : P.r * t + -(P.r * t) = 0 := by ring
    rw [a3, Real.exp_zero, one_mul] at a2
    refine a2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hJ0.le)
    have := mul_nonneg hr.le hσ0
    have := mul_le_mul_of_nonneg_left ht.2 hr.le
    linarith
  have hx2 : ∀ t ∈ Icc τ P.T, x.I t = 0 := fun t ht => by
    have ht' : t ∈ Icc 0 P.T := ⟨hτ0.le.trans ht.1, ht.2⟩
    have a1 := I_low hP hx ht' (t := τ) ⟨hτ0.le, ht.1⟩
    rw [hτ, mul_zero] at a1
    have a2 := I_nonneg hP hx ht'
    have a3 := Real.exp_pos (-(P.r * t))
    by_contra hne
    have := mul_pos a3 (lt_of_le_of_ne a2 (Ne.symm hne))
    linarith
  have hxT : x.I P.T = 0 := hx2 P.T ⟨hτT.le, le_rfl⟩
  -- production of x after σ
  have hpx : ∫ u in σ..P.T, x.p u ≤ P.r * ν * R * J := by
    obtain ⟨i1, i2, e1⟩ := sp ip hσ0 hστ.le hτT.le le_rfl
    have v1 : ∫ u in σ..τ, x.p u ≤ ∫ u in σ..τ, P.r * (R * J) :=
      intervalIntegral.integral_mono_on hστ.le i1 (by simp) (fun u hu => by
        have hu' : u ∈ Icc 0 P.T := ⟨hσ0.trans hu.1, hu.2.trans hτT.le⟩
        exact (hx.2.2.2.2.2.2.1 u hu').2.1.trans
          (mul_le_mul_of_nonneg_left (hx1 u ⟨hu.1, hu'.2⟩) hr.le))
    have v2 : ∫ u in τ..P.T, x.p u = ∫ u in τ..P.T, (0:ℝ) :=
      int_congr hτT.le (fun u hu => by
        have hu' : u ∈ Icc 0 P.T := ⟨hτ0.le.trans hu.1.le, hu.2.le⟩
        obtain ⟨a1, a2, _⟩ := hx.2.2.2.2.2.2.1 u hu'
        rw [hx2 u ⟨hu.1.le, hu.2.le⟩, mul_zero] at a2
        exact le_antisymm a2 a1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at v1
    have v3 : (τ - σ) * (P.r * (R * J)) ≤ ν * (P.r * (R * J)) :=
      mul_le_mul_of_nonneg_right (hσν.trans (min_le_left _ _)) (by positivity)
    rw [e1, v2]
    simp only [intervalIntegral.integral_zero, add_zero]
    linarith
  have hsx : ∫ u in σ..P.T, x.s u ≤ J * (1 + P.r * ν * R) := by
    have a1 := (pI.sub_int hσ0 hσT.2 le_rfl).2
    rw [intervalIntegral.integral_sub (sp ip hσ0 hσT.2 le_rfl le_rfl).1
      (sp is hσ0 hσT.2 le_rfl le_rfl).1, hxT, ← hJ] at a1
    linarith
  set E := Real.exp (-(P.rho * σ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hexp : ∀ t, σ ≤ t → Real.exp (-(P.rho * t)) ≤ E := fun t ht =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ht hρ))
  -- discounted sales of x
  have w1 : disc P P.rho x.s ≤ (∫ u in (0:ℝ)..σ, Real.exp (-(P.rho * u)) * x.s u) +
      E * (J * (1 + P.r * ν * R)) := by
    obtain ⟨i1, i2, e1⟩ := sp (ii_w is P.rho) le_rfl hσ0 hσT.2 le_rfl
    unfold disc
    rw [e1]
    have := intervalIntegral.integral_mono_on hσT.2 i2
      ((sp is hσ0 hσT.2 le_rfl le_rfl).1.const_mul E) (fun u hu =>
        mul_le_mul_of_nonneg_right (hexp u hu.1) (sx.nn u ⟨hσ0.trans hu.1, hu.2⟩))
    rw [intervalIntegral.integral_const_mul] at this
    have := mul_le_mul_of_nonneg_left hsx hE0.le
    linarith
  -- discounted sales of y
  have w2 : (∫ u in (0:ℝ)..σ, Real.exp (-(P.rho * u)) * x.s u) +
      E * (J * (Real.exp (κ * θ) * Real.exp (-(P.rho * ν)))) ≤ disc P P.rho y.s := by
    have hw := ii_w isy P.rho
    obtain ⟨_, _, e1⟩ := sp hw le_rfl hσ0 hσT.2 le_rfl
    obtain ⟨_, _, e2⟩ := sp hw hσ0 hbσ.le hbT.2 le_rfl
    obtain ⟨i3, _, e3⟩ := sp hw hb0 hbe'.le heT le_rfl
    have nn : ∀ u ∈ Icc 0 P.T, 0 ≤ Real.exp (-(P.rho * u)) * sy u := fun u hu =>
      mul_nonneg (Real.exp_pos _).le (hsyn u hu)
    have v1 : ∫ u in (0:ℝ)..σ, Real.exp (-(P.rho * u)) * sy u =
        ∫ u in (0:ℝ)..σ, Real.exp (-(P.rho * u)) * x.s u :=
      int_congr hσ0 (fun u hu => by simp only [hsy, hu.2, if_true])
    have v2 : 0 ≤ ∫ u in σ..b, Real.exp (-(P.rho * u)) * sy u :=
      intervalIntegral.integral_nonneg hbσ.le (fun u hu =>
        nn u ⟨hσ0.trans hu.1, hu.2.trans hbT.2⟩)
    have v4 : 0 ≤ ∫ u in e..P.T, Real.exp (-(P.rho * u)) * sy u :=
      intervalIntegral.integral_nonneg heT (fun u hu => nn u ⟨heI.1.trans hu.1, hu.2⟩)
    have v3 : ν * (Real.exp (-(P.rho * e)) * q) ≤ ∫ u in b..e, Real.exp (-(P.rho * u)) * sy u := by
      have h1 : ∫ u in b..e, Real.exp (-(P.rho * u)) * sy u =
          ∫ u in b..e, Real.exp (-(P.rho * u)) * q :=
        int_congr hbe'.le (fun u hu => by
          simp only [hsy, not_lt.2 hu.1.le, not_lt.2 (hbσ.le.trans hu.1.le), hu.2, if_true,
            if_false])
      have h2 := intervalIntegral.integral_mono_on (μ := volume) hbe'.le
        (f := fun _ => Real.exp (-(P.rho * e)) * q) (g := fun u => Real.exp (-(P.rho * u)) * q)
        (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun u hu => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
          (mul_le_mul_of_nonneg_left hu.2 hρ))) hq0.le)
      have v6 : e - b = ν := by rw [he]; ring
      rw [intervalIntegral.integral_const, smul_eq_mul, v6] at h2
      rw [h1]; exact h2
    have v5 : ν * (Real.exp (-(P.rho * e)) * q) =
        E * (J * (Real.exp (κ * θ) * Real.exp (-(P.rho * ν)))) := by
      have a1 : ν * (Real.exp (-(P.rho * e)) * q) = Real.exp (-(P.rho * e)) * (q * ν) := by ring
      have a2 : Real.exp (-(P.rho * e)) * Real.exp (P.r * θ) =
          E * (Real.exp (κ * θ) * Real.exp (-(P.rho * ν))) := by
        rw [hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; rw [he, hb, hκd]; ring
      rw [a1, hqν]; linear_combination J * a2
    change _ ≤ ∫ u in (0:ℝ)..P.T, Real.exp (-(P.rho * u)) * sy u
    rw [e1, e2, e3, v1]
    linarith
  -- discounted inventory
  have w3 : (∫ u in (0:ℝ)..σ, Real.exp (-(P.rho * u)) * x.I u) ≤ disc P P.rho x.I := by
    obtain ⟨_, _, e1⟩ := sp (ii_w (ii_of_cont hT cI) P.rho) le_rfl hσ0 hσT.2 le_rfl
    have := intervalIntegral.integral_nonneg (μ := volume) hσT.2
      (f := fun u => Real.exp (-(P.rho * u)) * x.I u) (fun u hu =>
        mul_nonneg (Real.exp_pos _).le (I_nonneg hP hx ⟨hσ0.trans hu.1, hu.2⟩))
    unfold disc
    rw [e1]; linarith
  have w4 : disc P P.rho y.I ≤ (∫ u in (0:ℝ)..σ, Real.exp (-(P.rho * u)) * x.I u) +
      E * (J * ((Real.exp (κ * θ) - 1) / κ + Real.exp (P.r * θ) * ν)) := by
    have hw := ii_w (ii_of_cont hT (pIy.cont hT)) P.rho
    obtain ⟨_, _, e1⟩ := sp hw le_rfl hσ0 hσT.2 le_rfl
    obtain ⟨_, _, e2⟩ := sp hw hσ0 hbσ.le hbT.2 le_rfl
    obtain ⟨i3, _, e3⟩ := sp hw hb0 hbe'.le heT le_rfl
    have v1 : ∫ u in (0:ℝ)..σ, Real.exp (-(P.rho * u)) * Iy u =
        ∫ u in (0:ℝ)..σ, Real.exp (-(P.rho * u)) * x.I u :=
      int_congr hσ0 (fun u hu => by simp only [hIy, hu.2, if_true])
    have v2 : ∫ u in σ..b, Real.exp (-(P.rho * u)) * Iy u =
        E * (J * ((Real.exp (κ * θ) - 1) / κ)) := by
      have h1 : ∫ u in σ..b, Real.exp (-(P.rho * u)) * Iy u =
          ∫ u in σ..b, E * J * Real.exp (κ * (u - σ)) :=
        int_congr hbσ.le (fun u hu => by
          simp only [hIy, not_lt.2 hu.1.le, hu.2, if_true, if_false]
          have : Real.exp (-(P.rho * u)) * Real.exp (P.r * (u - σ)) =
              E * Real.exp (κ * (u - σ)) := by
            rw [hE, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hκd]; ring
          linear_combination J * this)
      have h2 : ∀ u ∈ uIcc σ b, HasDerivAt (fun u => E * J * (Real.exp (κ * (u - σ)) / κ))
          (E * J * Real.exp (κ * (u - σ))) u := fun u _ => by
        have h3 : HasDerivAt (fun t => κ * (t - σ)) κ u := by
          simpa using ((hasDerivAt_id' u).sub_const σ).const_mul κ
        refine ((h3.exp.div_const κ).const_mul (E * J)).congr_deriv ?_
        field_simp
      rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt h2
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have : b - σ = θ := by rw [hb]; ring
      rw [this, sub_self, mul_zero, Real.exp_zero]
      ring
    have v4 : ∫ u in e..P.T, Real.exp (-(P.rho * u)) * Iy u = ∫ u in e..P.T, (0:ℝ) :=
      int_congr heT (fun u hu => by
        simp only [hIy, not_lt.2 hu.1.le, not_lt.2 (hbe'.le.trans hu.1.le),
          not_lt.2 ((hbσ.le.trans hbe'.le).trans hu.1.le), if_false, mul_zero])
    have v3 : ∫ u in b..e, Real.exp (-(P.rho * u)) * Iy u ≤ ν * (E * (q * ν)) := by
      have v6 : e - b = ν := by rw [he]; ring
      have h1 : ∫ u in b..e, Real.exp (-(P.rho * u)) * Iy u =
          ∫ u in b..e, Real.exp (-(P.rho * u)) * (q * (e - u)) :=
        int_congr hbe'.le (fun u hu => by
          simp only [hIy, not_lt.2 hu.1.le, not_lt.2 (hbσ.le.trans hu.1.le), hu.2, if_true,
            if_false])
      have h2 := intervalIntegral.integral_mono_on (μ := volume) hbe'.le
        (f := fun u => Real.exp (-(P.rho * u)) * (q * (e - u))) (g := fun _ => E * (q * ν))
        (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp)
        (fun u hu => mul_le_mul (hexp u (hbσ.le.trans hu.1))
          (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hq0.le)
          (mul_nonneg hq0.le (by linarith [hu.2])) hE0.le)
      rw [intervalIntegral.integral_const, smul_eq_mul, v6] at h2
      rw [h1]; exact h2
    change ∫ u in (0:ℝ)..P.T, Real.exp (-(P.rho * u)) * Iy u ≤ _
    rw [e1, e2, e3, v1, v2, v4]
    rw [hqν] at v3
    simp only [intervalIntegral.integral_zero, add_zero]
    linarith
  rw [profit_dep hP hx hxT, profit_dep hP hyadm hIyT]
  have z1 := mul_le_mul_of_nonneg_left (sub_le_sub w2 w1) hpc.le
  have z2 := mul_le_mul_of_nonneg_left (sub_le_sub w4 w3) hk
  have z3 : 0 < E * J * Φ ν := by positivity
  simp only [hΦ] at z3
  linarith

end
end Ec3

theorem solution (P : Params) (hP : P.Standing) (hSR : P.StrongRepl)
    (x : Traj) (hx : IsOptimal P x) :
    ∀ t ∈ Set.Ico 0 P.T, 0 < x.I t := by
  obtain ⟨ha, hopt⟩ := hx
  have hT := hP.2.2.2.2.2.2.1.le
  have hsub : Ico 0 P.T ⊆ Icc 0 P.T := Ico_subset_Icc_self
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, htI⟩ := hcon
  have ht0 : x.I t = 0 := le_antisymm htI (Ec3.I_nonneg hP ha (hsub ht))
  set Z := {s ∈ Icc 0 P.T | x.I s = 0} with hZ
  have hZc : IsClosed Z := by
    have := ha.2.2.2.2.1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0:ℝ)))
    exact this
  have hZb : BddBelow Z := ⟨0, fun s hs => hs.1.1⟩
  have hmem : sInf Z ∈ Z := hZc.csInf_mem ⟨t, hsub ht, ht0⟩ hZb
  have hlt : sInf Z < P.T := (csInf_le hZb ⟨hsub ht, ht0⟩).trans_lt ht.2
  have hpos0 : 0 < sInf Z := by
    rcases hmem.1.1.lt_or_eq with h | h
    · exact h
    · have h1 := hmem.2
      rw [← h, (Ec3.primI hP ha).2] at h1
      exact absurd h1 hP.1.ne'
  obtain ⟨y, hy, hl⟩ := Ec3.improve hP hSR ha hpos0 hlt hmem.2 (fun s hs => by
    have hs' : s ∈ Icc 0 P.T := ⟨hs.1, hs.2.le.trans hlt.le⟩
    refine lt_of_le_of_ne (Ec3.I_nonneg hP ha hs') (fun h => ?_)
    exact absurd (csInf_le hZb (show s ∈ Z from ⟨hs', h.symm⟩)) (not_le.2 hs.2))
  exact absurd (hopt y hy) (not_le.2 hl)
