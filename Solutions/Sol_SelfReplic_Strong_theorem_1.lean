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
section
variable {P : Params} {x y : Traj} (hP : P.Standing)
include hP

lemma sys_of_prim (hs : Prim P.T x.D (x.d P)) (h0 : x.D 0 = 0)
    (hS : Prim P.T x.S (fun u => x.s u - P.w * x.S u)) (h1 : x.S 0 = 0)
    (hi : IntervalIntegrable x.s volume 0 P.T)
    (hb : ∀ t ∈ Icc 0 P.T, 0 ≤ x.s t ∧ x.s t ≤ x.d P t) : Sys P x := by
  have hT := hP.2.2.2.2.2.2.1.le
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hi, hs.cont hT, hS.cont hT,
    fun t ht => by rw [hs.2 t ht, h0, zero_add], fun t ht => by rw [hS.2 t ht, h1, zero_add],
    fun t ht => (hb t ht).1, fun t ht => (hb t ht).2⟩

lemma disc_full_eq (hx : Sys P x) (hy : Sys P y) (h1 : SalesAlwaysOn P x) (h2 : SalesAlwaysOn P y) :
    (∀ t ∈ Icc 0 P.T, sig x t = sig y t) ∧ WW P x P.T = WW P y P.T := by
  have hT := hP.2.2.2.2.2.2.1.le
  have a1 := comp hP hx hy ⟨le_rfl, hT⟩ h1 (by simp [sig]) (by simp [AA])
  have a2 := comp hP hy hx ⟨le_rfl, hT⟩ h2 (by simp [sig]) (by simp [AA])
  have e : ∀ t ∈ Icc 0 P.T, sig x t = sig y t := fun t ht => le_antisymm (a2 t ht) (a1 t ht)
  refine ⟨e, ?_⟩
  have w1 := (primSig hP hx).wint hT P.r
  have w2 := (primSig hP hy).wint hT P.r
  have w3 : ∫ t in (0:ℝ)..P.T, Real.exp (-(P.r * t)) * sig x t =
      ∫ t in (0:ℝ)..P.T, Real.exp (-(P.r * t)) * sig y t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp only [e t ht]
  unfold WW
  rw [w1, w2, w3, e P.T ⟨hT, le_rfl⟩, e 0 ⟨le_rfl, hT⟩]

lemma low_eq {J : ℝ} (h : IsLowLevel P J) : ∃ x, Sys P x ∧ SalesAlwaysOn P x ∧ WW P x P.T = J := by
  have hT := hP.2.2.2.2.2.2.1.le
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  have hs : Sys P x := by
    have := adm_sys h1
    exact ⟨this.is, this.cD, this.cS, this.eD, this.eS, this.nn, this.le⟩
  refine ⟨x, hs, h3, ?_⟩
  have h0 : x.I 0 = J := by
    have := (h1.2.2.2.2.2.1 0 ⟨le_rfl, hT⟩).2.2
    rw [this]; simp [Params.withIL]
  have hI : Prim P.T x.I (fun u => x.p u - x.s u) :=
    ⟨(ii_of_on hT h1.1).sub (ii_of_on hT h1.2.1), fun t ht => by
      rw [h0]; exact (h1.2.2.2.2.2.1 t ht).2.2⟩
  have hW := ((hI.weighted hT P.r).add hT (primW hP hs)).2 P.T ⟨hT, le_rfl⟩
  have e0 : ∫ u in (0:ℝ)..P.T, (Real.exp (-(P.r * u)) * (x.p u - x.s u - P.r * x.I u) +
      Real.exp (-(P.r * u)) * x.s u) = ∫ u in (0:ℝ)..P.T, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    have : x.p t = P.r * x.I t := h2 t ht
    simp only [this]; ring
  have hIT : x.I P.T = 0 := h4.1
  have hW0 : WW P x 0 = 0 := by simp [WW]
  rw [e0] at hW
  simp only [hIT, h0, hW0] at hW
  simpa using hW

/-- Existence of the trajectory of part (a). -/
lemma exists_a {Ilow : ℝ} (hlow : IsLowLevel P Ilow) (hlt : P.IL < Ilow) :
    ∃ ts ∈ Icc 0 P.T, ∃ x : Traj,
      IsAdmissible P x ∧ ProdAlwaysOn P x ∧ SalesOnFrom P x ts ∧ DepletedExactlyAtT P x := by
  have hT0 := hP.2.2.2.2.2.2.1
  have hT := hT0.le
  have hw : 0 ≤ P.w := hP.2.2.2.2.1
  have hm : 0 < P.m := hP.2.2.2.2.2.1
  have ha : 0 < P.alpha := hP.2.2.2.2.2.2.2.1
  have hb : 0 ≤ P.beta := hP.2.2.2.2.2.2.2.2.1
  have hIL : 0 < P.IL := hP.1
  have hr : 0 < P.r := lt_of_le_of_lt hP.2.2.2.1 hP.2.2.1
  obtain ⟨U, hUc, hU⟩ := flow hP
  -- demand along the flow
  set g : ℝ → ℝ → ℝ := fun D₀ t => demandRate P (U D₀ t).1 (U D₀ t).2 with hg
  have hgc : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2) (Icc 0 P.m ×ˢ Icc 0 P.T) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).1) (Icc 0 P.m ×ˢ Icc 0 P.T) :=
      continuous_fst.comp_continuousOn hUc
    have h2 : ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).2) (Icc 0 P.m ×ˢ Icc 0 P.T) :=
      continuous_snd.comp_continuousOn hUc
    simp only [hg, demandRate]
    fun_prop
  set z : ℝ → ℝ := fun ts => P.m * (1 - Real.exp (-(P.alpha * ts))) with hz
  have hzm : ∀ ts ∈ Icc 0 P.T, z ts ∈ Icc 0 P.m := by
    intro ts hts
    have h1 : Real.exp (-(P.alpha * ts)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg ha.le hts.1; linarith)
    have h2 := Real.exp_pos (-(P.alpha * ts))
    simp only [hz]
    exact ⟨mul_nonneg hm.le (by linarith), by nlinarith⟩
  -- the family of trajectories
  set X : ℝ → Traj := fun ts =>
    { D := fun t => if t < ts then z t else (U (z ts) (max 0 (t - ts))).1
      S := fun t => if t < ts then 0 else (U (z ts) (max 0 (t - ts))).2
      I := fun _ => 0
      p := fun _ => 0
      s := fun t => if t < ts then 0 else g (z ts) (max 0 (t - ts)) } with hX
  have hgt : ∀ ts ∈ Icc 0 P.T, ContinuousOn (g (z ts)) (Icc 0 P.T) := fun ts hts =>
    hgc.comp (f := fun t : ℝ => (z ts, t)) (by fun_prop) (fun t ht => ⟨hzm ts hts, ht⟩)
  have hmap : ∀ ts ∈ Icc 0 P.T, ∀ t ∈ Icc 0 P.T, max 0 (t - ts) ∈ Icc 0 P.T := fun ts hts t ht =>
    ⟨le_max_left _ _, max_le hT (by linarith [ht.2, hts.1])⟩
  have hgn : ∀ ts ∈ Icc 0 P.T, ∀ t ∈ Icc 0 P.T, 0 ≤ g (z ts) t := by
    intro ts hts t ht
    obtain ⟨h1, h2, h3, _⟩ := (hU _ (hzm ts hts)).2 t ht
    simp only [hg, demandRate]
    exact mul_nonneg (by positivity) (by linarith)
  have hd : ∀ ts t, (X ts).d P t = if t < ts then P.alpha * (P.m - z t)
      else g (z ts) (max 0 (t - ts)) := by
    intro ts t
    simp only [hX, Traj.d, hg]
    split_ifs with h
    · simp [demandRate]
    · rfl
  have hsys : ∀ ts ∈ Icc 0 P.T, Sys P (X ts) := by
    intro ts hts
    obtain ⟨hU0, hUt⟩ := hU _ (hzm ts hts)
    have pz : Prim P.T z (fun t => P.alpha * (P.m - z t)) := by
      refine prim_C1 hT (fun t => ?_) (by simp only [hz]; fun_prop)
      have h1 : HasDerivAt (fun t : ℝ => -(P.alpha * t)) (-P.alpha) t := by
        have h := (hasDerivAt_id' t).const_mul (-P.alpha)
        simp only [neg_mul, mul_one] at h
        exact h
      have h2 := (h1.exp.const_sub 1).const_mul P.m
      refine h2.congr_deriv ?_
      simp only [hz]; ring
    have cU : ContinuousOn (fun t => U (z ts) t) (Icc 0 P.T) :=
      hUc.comp (f := fun t : ℝ => (z ts, t)) (by fun_prop) (fun t ht => ⟨hzm ts hts, ht⟩)
    have pD := glue hT hts pz (shift hT hts (fun t ht => (hUt t ht).2.2.2.1) (hgt ts hts))
      (by simp [hU0])
    have p0 : Prim P.T (fun _ => (0:ℝ)) (fun _ => 0) := ⟨by simp, fun t _ => by simp⟩
    have pS := glue hT hts p0 (shift hT hts (fun t ht => (hUt t ht).2.2.2.2)
      ((hgt ts hts).sub (continuousOn_const.mul (continuous_snd.comp_continuousOn cU))))
      (by simp [hU0])
    have hz0 : z 0 = 0 := by simp [hz]
    refine sys_of_prim hP (pD.congr hT (fun t _ => ?_)) ?_ (pS.congr hT (fun t _ => ?_)) ?_ ?_ ?_
    · rw [hd]
      by_cases h : t < ts <;> simp [h, hg]
    · simp only [hX]
      split_ifs with h
      · exact hz0
      · have : ts = 0 := le_antisymm (not_lt.1 h) hts.1
        rw [this] at hU0 ⊢
        simp [hz0] at hU0 ⊢
        rw [hU0]
    · simp only [hX]
      by_cases h : t < ts <;> simp [h, hg]
    · simp only [hX]
      split_ifs with h
      · rfl
      · have : ts = 0 := le_antisymm (not_lt.1 h) hts.1
        rw [this] at hU0 ⊢
        simp [hz0] at hU0 ⊢
        rw [hU0]
    · exact ii_ite hT (by simp) (ii_of_cont hT ((hgt ts hts).comp (by fun_prop) (hmap ts hts)))
    · intro t ht
      rw [hd]
      simp only [hX]
      split_ifs with h
      · exact ⟨le_rfl, mul_nonneg ha.le (by linarith [(hzm t ht).2])⟩
      · exact ⟨hgn ts hts _ (hmap ts hts t ht), le_rfl⟩
  have hson : ∀ ts, SalesOnFrom P (X ts) ts := by
    intro ts t _
    rw [hd]
    simp only [hX]
    split_ifs <;> rfl
  -- the discounted sales as a continuous function of `ts`
  set k : ℝ → ℝ → ℝ := fun ts v => Real.exp (-(P.r * (v + ts))) *
    g (z (projIcc 0 P.T hT ts)) (projIcc 0 P.T hT v) with hk
  have hkc : Continuous (Function.uncurry k) := by
    have h1 : Continuous (fun q : ℝ × ℝ =>
        g (z (projIcc 0 P.T hT q.1)) (projIcc 0 P.T hT q.2)) := by
      refine hgc.comp_continuous (f := fun q : ℝ × ℝ =>
        (z (projIcc 0 P.T hT q.1), ((projIcc 0 P.T hT q.2 : Icc 0 P.T) : ℝ))) ?_ (fun q => ?_)
      · simp only [hz]
        have := continuous_projIcc (h := hT)
        fun_prop
      · exact ⟨hzm _ (projIcc 0 P.T hT q.1).2, (projIcc 0 P.T hT q.2).2⟩
    have h2 : Continuous (fun q : ℝ × ℝ => Real.exp (-(P.r * (q.2 + q.1)))) := by fun_prop
    exact h2.mul h1
  have hHc : Continuous (fun ts => ∫ v in (0:ℝ)..(P.T - ts), k ts v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hkc (by fun_prop)
  have hHW : ∀ ts ∈ Icc 0 P.T, ∫ v in (0:ℝ)..(P.T - ts), k ts v = WW P (X ts) P.T := by
    intro ts hts
    have hii := ii_w (ii_of_on hT (hsys ts hts).is) P.r
    have i1 : IntervalIntegrable (fun t => Real.exp (-(P.r * t)) * (X ts).s t) volume 0 ts :=
      hii.mono_set (by rw [uIcc_of_le hts.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hts.2)
    have i2 : IntervalIntegrable (fun t => Real.exp (-(P.r * t)) * (X ts).s t) volume ts P.T :=
      hii.mono_set (by rw [uIcc_of_le hts.2, uIcc_of_le hT]; exact Icc_subset_Icc_left hts.1)
    unfold WW
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have e1 : ∫ t in (0:ℝ)..ts, Real.exp (-(P.r * t)) * (X ts).s t = 0 := by
      have : ∫ t in (0:ℝ)..ts, Real.exp (-(P.r * t)) * (X ts).s t = ∫ t in (0:ℝ)..ts, (0:ℝ) := by
        rw [intervalIntegral.integral_of_le hts.1, intervalIntegral.integral_of_le hts.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u hu
        simp [hX, hu.2]
      rw [this]; simp
    have e2 : ∫ t in ts..P.T, Real.exp (-(P.r * t)) * (X ts).s t =
        ∫ t in ts..P.T, k ts (t - ts) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hts.2] at ht
      have h1 : t - ts ∈ Icc 0 P.T := ⟨by linarith [ht.1], by linarith [ht.2, hts.1]⟩
      simp only [hX, hk, if_neg (not_lt.2 ht.1), projIcc_of_mem hT hts, projIcc_of_mem hT h1,
        max_eq_right h1.1, sub_add_cancel]
    rw [e1, zero_add, e2, intervalIntegral.integral_comp_sub_right (fun v => k ts v), sub_self]
  have hH0 : ∫ v in (0:ℝ)..(P.T - 0), k 0 v = Ilow := by
    obtain ⟨x, h1, h2, h3⟩ := low_eq hP hlow
    rw [hHW 0 ⟨le_rfl, hT⟩, ← h3]
    refine (disc_full_eq hP (hsys 0 ⟨le_rfl, hT⟩) h1 (fun t ht => ?_) h2).2
    rw [hson 0 t ht, if_neg (not_lt.2 ht.1)]
  obtain ⟨ts, hts, hval⟩ := intermediate_value_Icc' hT hHc.continuousOn
    (show P.IL ∈ Icc _ _ from ⟨by simp [hIL.le], by simp only [hH0]; exact hlt.le⟩)
  simp only at hval
  rw [hHW ts hts] at hval
  have htsT : ts < P.T := by
    rcases hts.2.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← hHW ts hts, h] at hval
      simp at hval
      linarith
  set x : Traj :=
    { D := (X ts).D, S := (X ts).S, s := (X ts).s
      I := fun t => Real.exp (P.r * t) * (P.IL - WW P (X ts) t)
      p := fun t => P.r * (Real.exp (P.r * t) * (P.IL - WW P (X ts) t)) } with hx
  have hsx : Sys P x := by
    have := hsys ts hts
    exact ⟨this.is, this.cD, this.cS, this.eD, this.eS, this.nn, this.le⟩
  have hle : ∀ t ∈ Icc 0 P.T, 0 ≤ x.I t := fun t ht =>
    mul_nonneg (Real.exp_pos _).le (by rw [← hval]; linarith [W_le hP (hsys ts hts) ht])
  refine ⟨ts, hts, x, adm_mk hP hsx (primFull hP (hsys ts hts) P.IL) (by simp [hx, WW])
    (fun t ht => ⟨mul_nonneg hr.le (hle t ht), le_rfl⟩) (hle _ ⟨hT, le_rfl⟩), fun t _ => rfl,
    hson ts, ?_, ?_⟩
  · simp only [hx, hval, sub_self, mul_zero]
  · intro t ht
    refine mul_pos (Real.exp_pos _) ?_
    have := W_lt hP (hsys ts hts) ⟨hts.1, htsT⟩ ht (fun u hu => by
      have hu' : u ∈ Icc 0 P.T := ⟨hts.1.trans hu.1, hu.2⟩
      rw [hson ts u hu', if_neg (not_lt.2 hu.1)]
      exact d_pos hP (hsys ts hts) hu')
    linarith

lemma high_eq {J : ℝ} (h : IsHighLevel P J) : ∃ x, Sys P x ∧ SalesAlwaysOn P x ∧ sig x P.T = J := by
  have hT := hP.2.2.2.2.2.2.1.le
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  have hs : Sys P x := by
    have := adm_sys h1
    exact ⟨this.is, this.cD, this.cS, this.eD, this.eS, this.nn, this.le⟩
  refine ⟨x, hs, h3, ?_⟩
  have h5 : x.I P.T = J + ∫ u in (0:ℝ)..P.T, (x.p u - x.s u) := (h1.2.2.2.2.2.1 P.T ⟨hT, le_rfl⟩).2.2
  have h6 : ∫ u in (0:ℝ)..P.T, (x.p u - x.s u) = - sig x P.T := by
    rw [sig, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    have : x.p t = 0 := h2 t ht
    simp only [this, zero_sub]
  have h7 : x.I P.T = 0 := h4.1
  linarith

/-- Existence of the trajectory of part (b). -/
lemma exists_b {Ilow Ihigh : ℝ} (hlow : IsLowLevel P Ilow) (hhigh : IsHighLevel P Ihigh)
    (h1 : Ilow < P.IL) (h2 : P.IL < Ihigh) :
    ∃ tp ∈ Icc 0 P.T, ∃ x : Traj,
      IsAdmissible P x ∧ SalesAlwaysOn P x ∧ ProdOnFrom P x tp ∧ DepletedExactlyAtT P x := by
  have hT0 := hP.2.2.2.2.2.2.1
  have hT := hT0.le
  have hr : 0 < P.r := lt_of_le_of_lt hP.2.2.2.1 hP.2.2.1
  obtain ⟨x₁, a1, a2, a3⟩ := low_eq hP hlow
  obtain ⟨x₀, b1, b2, b3⟩ := high_eq hP hhigh
  have hW : WW P x₀ P.T = Ilow := by rw [← a3]; exact (disc_full_eq hP b1 a1 b2 a2).2
  have pF := primFull hP b1 (WW P x₀ P.T)
  have pσ := primSig hP b1
  have cG : ContinuousOn (fun t => sig x₀ t + Real.exp (P.r * t) * (WW P x₀ P.T - WW P x₀ t))
      (Icc 0 P.T) := (pσ.cont hT).add (pF.cont hT)
  have g0 : sig x₀ 0 + Real.exp (P.r * 0) * (WW P x₀ P.T - WW P x₀ 0) = Ilow := by
    rw [hW]; simp [sig, WW]
  have gT : sig x₀ P.T + Real.exp (P.r * P.T) * (WW P x₀ P.T - WW P x₀ P.T) = Ihigh := by
    rw [b3]; simp
  obtain ⟨tp, htp, hval⟩ := intermediate_value_Icc hT cG
    (show P.IL ∈ Icc _ _ from ⟨by simp only [g0]; exact h1.le, by simp only [gT]; exact h2.le⟩)
  simp only at hval
  have htpT : tp < P.T := by
    rcases htp.2.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h, gT] at hval; linarith
  have hspos : ∀ u ∈ Icc 0 P.T, 0 < x₀.s u := fun u hu => by rw [b2 u hu]; exact d_pos hP b1 hu
  have hFpos : ∀ t ∈ Ico 0 P.T, 0 < Real.exp (P.r * t) * (WW P x₀ P.T - WW P x₀ t) := fun t ht =>
    mul_pos (Real.exp_pos _) (sub_pos.2 (W_lt hP b1 ⟨le_rfl, hT0⟩ ht hspos))
  set x : Traj :=
    { D := x₀.D, S := x₀.S, s := x₀.s
      I := fun t => if t < tp then P.IL - sig x₀ t
        else Real.exp (P.r * t) * (WW P x₀ P.T - WW P x₀ t)
      p := fun t => if t < tp then 0 else P.r * (if t < tp then P.IL - sig x₀ t
        else Real.exp (P.r * t) * (WW P x₀ P.T - WW P x₀ t)) } with hx
  have hsx : Sys P x := ⟨b1.is, b1.cD, b1.cS, b1.eD, b1.eS, b1.nn, b1.le⟩
  have hIpos : ∀ t ∈ Ico 0 P.T, 0 < x.I t := by
    intro t ht
    simp only [hx]
    split_ifs with h
    · have m := pσ.mono ht.1 h.le htp.2 (fun u hu => b1.nn u ⟨ht.1.trans hu.1, hu.2.trans htp.2⟩)
      have := hFpos tp ⟨htp.1, htpT⟩
      linarith
    · exact hFpos t ht
  have hIT : x.I P.T = 0 := by
    simp only [hx, if_neg (not_lt.2 htp.2), sub_self, mul_zero]
  have hInn : ∀ t ∈ Icc 0 P.T, 0 ≤ x.I t := fun t ht => by
    rcases ht.2.lt_or_eq with h | h
    · exact (hIpos t ⟨ht.1, h⟩).le
    · rw [h, hIT]
  have pc : Prim P.T (fun _ => P.IL) (fun _ => 0) := ⟨by simp, fun t _ => by simp⟩
  have pI : Prim P.T x.I (fun u => x.p u - x.s u) := by
    refine (glue hT htp (pc.sub hT pσ) pF (by linarith)).congr hT (fun t _ => ?_)
    simp only [hx]
    split_ifs <;> rfl
  refine ⟨tp, htp, x, adm_mk hP hsx pI ?_ (fun t ht => ?_) hIT.ge, b2, ?_, hIT, hIpos⟩
  · simp only [hx]
    split_ifs with h
    · simp [sig]
    · have : tp = 0 := le_antisymm (not_lt.1 h) htp.1
      rw [← hval, this]; simp [sig]
  · have := hInn t ht
    have h3 : x.p t = if t < tp then 0 else P.r * x.I t := rfl
    rw [h3]
    split_ifs
    · exact ⟨le_rfl, mul_nonneg hr.le this⟩
    · exact ⟨mul_nonneg hr.le this, le_rfl⟩
  · intro t _; rfl

/-- Existence of the trajectory of part (c). -/
lemma exists_c {Ihigh : ℝ} (hhigh : IsHighLevel P Ihigh) (h2 : Ihigh < P.IL) :
    ∃ x : Traj, IsAdmissible P x ∧ SalesAlwaysOn P x ∧ ProdAlwaysOff P x ∧ 0 < x.I P.T := by
  have hT0 := hP.2.2.2.2.2.2.1
  have hT := hT0.le
  have hr : 0 < P.r := lt_of_le_of_lt hP.2.2.2.1 hP.2.2.1
  obtain ⟨x₀, b1, b2, b3⟩ := high_eq hP hhigh
  have pσ := primSig hP b1
  set x : Traj :=
    { D := x₀.D, S := x₀.S, s := x₀.s, I := fun t => P.IL - sig x₀ t, p := fun _ => 0 } with hx
  have hsx : Sys P x := ⟨b1.is, b1.cD, b1.cS, b1.eD, b1.eS, b1.nn, b1.le⟩
  have hpos : ∀ t ∈ Icc 0 P.T, 0 < x.I t := fun t ht => by
    have m := pσ.mono ht.1 ht.2 le_rfl (fun u hu => b1.nn u ⟨ht.1.trans hu.1, hu.2⟩)
    change 0 < P.IL - sig x₀ t
    linarith
  have pc : Prim P.T (fun _ => P.IL) (fun _ => 0) := ⟨by simp, fun t _ => by simp⟩
  exact ⟨x, adm_mk hP hsx (pc.sub hT pσ) (by simp [hx, sig])
    (fun t ht => ⟨le_rfl, mul_nonneg hr.le (hpos t ht).le⟩) (hpos _ ⟨hT, le_rfl⟩).le,
    b2, fun t _ => rfl, hpos _ ⟨hT, le_rfl⟩⟩

end
end Ec3

theorem solution (P : Params) (hP : P.Standing) (hSR : P.StrongRepl)
    (Ilow Ihigh : ℝ) (hlow : IsLowLevel P Ilow) (hhigh : IsHighLevel P Ihigh) :
    (P.IL < Ilow → ∃ ts ∈ Set.Icc 0 P.T, ∃ x : Traj,
        IsOptimal P x ∧ ProdAlwaysOn P x ∧ SalesOnFrom P x ts ∧ DepletedExactlyAtT P x) ∧
    (Ilow < P.IL → P.IL < Ihigh → ∃ tp ∈ Set.Icc 0 P.T, ∃ x : Traj,
        IsOptimal P x ∧ SalesAlwaysOn P x ∧ ProdOnFrom P x tp ∧ DepletedExactlyAtT P x) ∧
    (Ihigh < P.IL → ∃ x : Traj,
        IsOptimal P x ∧ SalesAlwaysOn P x ∧ ProdAlwaysOff P x ∧ 0 < x.I P.T) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · obtain ⟨ts, hts, x, a, b, c, d⟩ := Ec3.exists_a hP hlow h
    exact ⟨ts, hts, x, ⟨a, fun y hy => Ec3.opt_a hP hSR a hy hts c b d.1⟩, b, c, d⟩
  · obtain ⟨tp, htp, x, a, b, c, d⟩ := Ec3.exists_b hP hlow hhigh h1 h2
    exact ⟨tp, htp, x, ⟨a, fun y hy => Ec3.opt_b hP hSR a hy htp b c d.1⟩, b, c, d⟩
  · obtain ⟨x, a, b, c, d⟩ := Ec3.exists_c hP hhigh h
    exact ⟨x, ⟨a, fun y hy => Ec3.opt_c hP a hy b c⟩, b, c, d⟩
