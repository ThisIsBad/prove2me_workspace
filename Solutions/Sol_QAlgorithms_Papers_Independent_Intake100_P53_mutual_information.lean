import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

set_option autoImplicit false

noncomputable section

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open QAlgorithms.Papers.Independent.Intake100.P53

open scoped ComplexConjugate Matrix

namespace P53Bin

lemma D_pos (P : CoherentHeterodyneParameters) : 0 < 2 + P.delta := by linarith [P.delta_nonneg]

/-- common factor of the four sign densities -/
def K (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : ℝ :=
  (Real.exp (-(a.1 ^ 2 + a.2 ^ 2) / (2 * P.kappa)) / (2 * Real.pi * P.kappa)) *
    (2 / (Real.pi * (2 + P.delta)) *
      Real.exp (-2 * (b.1 ^ 2 + (Real.sqrt P.eta * a.1) ^ 2 + (b.2 - Real.sqrt P.eta * a.2) ^ 2) / (2 + P.delta)))

def T (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : ℝ :=
  Real.exp (4 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta))

lemma K_pos (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 < K P a b := by
  have := D_pos P
  have := P.kappa_pos
  unfold K; positivity

lemma T_pos (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 < T P a b := Real.exp_pos _

lemma normSq_signed (a : ℝ × ℝ) (i : Bool) :
    Complex.normSq (signedAmplitude a i) = a.1 ^ 2 + a.2 ^ 2 := by
  cases i <;> simp [signedAmplitude, Complex.normSq_apply] <;> ring

lemma normSq_diff (s : ℝ) (a b : ℝ × ℝ) (i j : Bool) :
    Complex.normSq (signedAmplitude b j - (s : ℂ) * signedAmplitude a i) =
      b.1 ^ 2 + (s * a.1) ^ 2 + (b.2 - s * a.2) ^ 2 - (if i = j then 1 else -1) * (2 * s * a.1 * b.1) := by
  cases i <;> cases j <;> simp [signedAmplitude, Complex.normSq_apply] <;> ring

lemma prior_signed (P : CoherentHeterodyneParameters) (a : ℝ × ℝ) (i : Bool) :
    priorDensity P (signedAmplitude a i) =
      Real.exp (-(a.1 ^ 2 + a.2 ^ 2) / (2 * P.kappa)) / (2 * Real.pi * P.kappa) := by
  rw [priorDensity, normSq_signed]

lemma sad_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i j : Bool) :
    signAnnouncementDensity P a b i j = K P a b * (if i = j then T P a b else (T P a b)⁻¹) := by
  have hD := D_pos P
  have h : Real.exp (-2 * (b.1 ^ 2 + (Real.sqrt P.eta * a.1) ^ 2 + (b.2 - Real.sqrt P.eta * a.2) ^ 2 -
      (if i = j then 1 else -1) * (2 * Real.sqrt P.eta * a.1 * b.1)) / (2 + P.delta)) =
      Real.exp (-2 * (b.1 ^ 2 + (Real.sqrt P.eta * a.1) ^ 2 + (b.2 - Real.sqrt P.eta * a.2) ^ 2) / (2 + P.delta)) *
      (if i = j then T P a b else (T P a b)⁻¹) := by
    rw [T, ← Real.exp_neg]
    split_ifs
    · rw [← Real.exp_add]; congr 1; field_simp; ring
    · rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [signAnnouncementDensity, prior_signed, heterodyneDensity, normSq_diff, h, K]
  ring

lemma ad_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    announcementDensity P a b = 2 * K P a b * (T P a b + (T P a b)⁻¹) := by
  simp [announcementDensity, sad_eq]; ring

lemma ad_pos (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 < announcementDensity P a b := by
  rw [ad_eq]
  have := K_pos P a b
  have := T_pos P a b
  positivity

lemma sk_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i j : Bool) :
    signKernel P a b i j = (if i = j then T P a b else (T P a b)⁻¹) / (2 * (T P a b + (T P a b)⁻¹)) := by
  have h1 := K_pos P a b
  have h2 := T_pos P a b
  have h3 : 0 < T P a b + (T P a b)⁻¹ := by positivity
  rw [signKernel, sad_eq, ad_eq, mul_comm 2 (K P a b), mul_assoc, mul_div_mul_left _ _ h1.ne']

lemma be_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    bitError P a b = (T P a b)⁻¹ / (T P a b + (T P a b)⁻¹) := by
  have h2 := T_pos P a b
  have h3 : 0 < T P a b + (T P a b)⁻¹ := by positivity
  simp [bitError, sk_eq]
  field_simp

lemma be_logistic (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    bitError P a b = 1 / (1 + Real.exp (8 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta))) := by
  have h2 := T_pos P a b
  have : Real.exp (8 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta)) = T P a b * T P a b := by
    rw [T, ← Real.exp_add]; congr 1; ring
  rw [be_eq, this]
  field_simp
  ring

lemma be_nonneg (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 ≤ bitError P a b := by
  rw [be_logistic]; positivity

lemma be_le (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) :
    bitError P a b ≤ 1 / 2 := by
  rw [be_logistic]
  have hD := D_pos P
  have : 1 ≤ Real.exp (8 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta)) :=
    Real.one_le_exp (by positivity)
  apply one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma sk_be (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i j : Bool) :
    signKernel P a b i j = (if i = j then 1 - bitError P a b else bitError P a b) / 2 := by
  have h2 := T_pos P a b
  have h3 : 0 < T P a b + (T P a b)⁻¹ := by positivity
  rw [sk_eq, be_eq]
  split_ifs
  · field_simp; ring
  · field_simp

lemma sk_row (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i : Bool) :
    (∑ j : Bool, signKernel P a b i j) = 1 / 2 := by
  cases i <;> simp [sk_be] <;> ring

lemma sk_col (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i : Bool) :
    (∑ j : Bool, signKernel P a b j i) = 1 / 2 := by
  cases i <;> simp [sk_be] <;> ring

lemma aad_eq (P : CoherentHeterodyneParameters) (a : ℝ × ℝ) :
    aliceAnnouncementDensity P a =
        Real.exp (-(a.1 ^ 2 + a.2 ^ 2) / (2 * P.kappa)) / (Real.pi * P.kappa) := by
  have := P.kappa_pos
  simp [aliceAnnouncementDensity, prior_signed]
  field_simp

lemma aad_pos (P : CoherentHeterodyneParameters) (a : ℝ × ℝ) : 0 < aliceAnnouncementDensity P a := by
  have := P.kappa_pos
  rw [aad_eq]; positivity

lemma ad_fact (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    announcementDensity P a b = aliceAnnouncementDensity P a * bobAnnouncementDensity P a b := by
  rw [bobAnnouncementDensity, mul_div_cancel₀ _ (aad_pos P a).ne']

lemma bad_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    bobAnnouncementDensity P a b = (2 / (Real.pi * (2 + P.delta)) *
      (Real.exp (-2 * (b.1 + Real.sqrt P.eta * a.1) ^ 2 / (2 + P.delta)) +
      Real.exp (-2 * (b.1 - Real.sqrt P.eta * a.1) ^ 2 / (2 + P.delta)))) *
      Real.exp (-(2 / (2 + P.delta)) * (b.2 - Real.sqrt P.eta * a.2) ^ 2) := by
  have hD := D_pos P
  have hk := P.kappa_pos
  have e1 : T P a b * Real.exp (-2 * (b.1 ^ 2 + (Real.sqrt P.eta * a.1) ^ 2 + (b.2 - Real.sqrt P.eta * a.2) ^ 2) / (2 + P.delta))
     = Real.exp (-2 * (b.1 - Real.sqrt P.eta * a.1) ^ 2 / (2 + P.delta)) *
      Real.exp (-(2 / (2 + P.delta)) * (b.2 - Real.sqrt P.eta * a.2) ^ 2) := by
    rw [T, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have e2 : (T P a b)⁻¹ * Real.exp (-2 * (b.1 ^ 2 + (Real.sqrt P.eta * a.1) ^ 2 + (b.2 - Real.sqrt P.eta * a.2) ^ 2) / (2 + P.delta))
     = Real.exp (-2 * (b.1 + Real.sqrt P.eta * a.1) ^ 2 / (2 + P.delta)) *
      Real.exp (-(2 / (2 + P.delta)) * (b.2 - Real.sqrt P.eta * a.2) ^ 2) := by
    rw [T, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [bobAnnouncementDensity, div_eq_iff (aad_pos P a).ne', ad_eq, aad_eq, K]
  generalize Real.exp (-2 * (b.1 ^ 2 + (Real.sqrt P.eta * a.1) ^ 2 + (b.2 - Real.sqrt P.eta * a.2) ^ 2) / (2 + P.delta)) = E at *
  have : (T P a b + (T P a b)⁻¹) * E = (Real.exp (-2 * (b.1 + Real.sqrt P.eta * a.1) ^ 2 / (2 + P.delta)) +
      Real.exp (-2 * (b.1 - Real.sqrt P.eta * a.1) ^ 2 / (2 + P.delta))) *
      Real.exp (-(2 / (2 + P.delta)) * (b.2 - Real.sqrt P.eta * a.2) ^ 2) := by
    rw [add_mul, e1, e2]; ring
  rw [mul_assoc (2 / (Real.pi * (2 + P.delta))), ← this]
  field_simp

lemma sqrt_id (c x y : ℝ) (hc : 0 < c) (hx : 0 < x) (h : c ^ 2 * x = y) : c * Real.sqrt x = Real.sqrt y := by
  rw [← h, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]

lemma alice_marg (P : CoherentHeterodyneParameters) (u : ℝ) :
    (∫ y : ℝ, aliceAnnouncementDensity P (u, y)) = aliceMagnitudeDensity P u := by
  have hk := P.kappa_pos
  have e : ∀ y : ℝ, aliceAnnouncementDensity P (u, y) =
      (Real.exp (-u ^ 2 / (2 * P.kappa)) / (Real.pi * P.kappa)) * Real.exp (-(1 / (2 * P.kappa)) * y ^ 2) := by
    intro y
    rw [aad_eq, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; simp only; field_simp; ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian, aliceMagnitudeDensity]
  have := sqrt_id (y := 2 / (Real.pi * P.kappa)) (1 / (Real.pi * P.kappa)) (Real.pi / (1 / (2 * P.kappa)))
    (by positivity) (by positivity) (by field_simp)
  rw [← this]; ring

lemma bob_marg (P : CoherentHeterodyneParameters) (a : ℝ × ℝ) (w : ℝ) :
    (∫ y : ℝ, bobAnnouncementDensity P a (w, y)) = bobMagnitudeDensity P a.1 w := by
  have hD := D_pos P
  simp_rw [bad_eq]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(2 / (2 + P.delta)) * y ^ 2)),
    integral_gaussian, bobMagnitudeDensity]
  have := sqrt_id (y := 2 / (Real.pi * (2 + P.delta))) (2 / (Real.pi * (2 + P.delta))) (Real.pi / (2 / (2 + P.delta)))
    (by positivity) (by positivity) (by field_simp)
  rw [← this]; ring

/-! ### The public law -/

open ENNReal

def absm (a : ℝ × ℝ) : ℝ × ℝ := (|a.1|, a.2)
def neg1 (a : ℝ × ℝ) : ℝ × ℝ := (-a.1, a.2)

lemma meas_absm : Measurable absm := by unfold absm; fun_prop
lemma meas_neg1 : Measurable neg1 := by unfold neg1; fun_prop

lemma fold1 (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ x, h x = ∫⁻ x, (if 0 ≤ x then h x + h (-x) else 0) := by
  have e : (fun x : ℝ => if 0 ≤ x then h x + h (-x) else 0) =
      (Set.Ici (0:ℝ)).indicator (fun x => h x + h (-x)) := by
    ext x; simp [Set.indicator]
  rw [e, lintegral_indicator measurableSet_Ici, lintegral_add_left hh,
    ← lintegral_add_compl h (measurableSet_Ici (a := (0:ℝ)))]
  congr 1
  have : ∫⁻ x in Set.Ici (0:ℝ), h (-x) = ∫⁻ x in Set.Iic (0:ℝ), h x := by
    have mp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (measurableSet_Iic (a := (0:ℝ))) hh
    rw [← mp]; congr 2; ext x; simp
  rw [this, Set.compl_Ici]
  exact setLIntegral_congr Iio_ae_eq_Iic

lemma fold2 (h : ℝ × ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ a, h a = ∫⁻ a : ℝ × ℝ, (if 0 ≤ a.1 then h a + h (neg1 a) else 0) := by
  have hm : Measurable fun a : ℝ × ℝ => h (neg1 a) := hh.comp meas_neg1
  rw [Measure.volume_eq_prod, lintegral_prod _ hh.aemeasurable, lintegral_prod _ (by
    exact (Measurable.ite (measurableSet_le measurable_const measurable_fst) (hh.add hm)
      measurable_const).aemeasurable), fold1 _ hh.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 ≤ x
  · simp only [hx, if_true]
    rw [lintegral_add_left (by fun_prop)]
    rfl
  · simp [hx]

/-- density in signed real coordinates -/
def rho (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : ℝ :=
  priorDensity P (signedAmplitude a false) *
    heterodyneDensity P (signedAmplitude a false) (signedAmplitude b false)

lemma rho_nonneg (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 ≤ rho P a b := by
  have := D_pos P
  have := P.kappa_pos
  unfold rho priorDensity heterodyneDensity
  positivity

lemma signed_cont (i : Bool) : Continuous fun a : ℝ × ℝ => signedAmplitude a i := by
  cases i <;> simp only [signedAmplitude, Bool.false_eq_true, if_false, if_true] <;> fun_prop

lemma rho_meas (P : CoherentHeterodyneParameters) :
    Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) => rho P z.1 z.2 := by
  have h := signed_cont false
  have h1 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => signedAmplitude z.1 false := h.comp continuous_fst
  have h2 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => signedAmplitude z.2 false := h.comp continuous_snd
  have h3 := Complex.continuous_normSq.comp h1
  have h4 := Complex.continuous_normSq.comp (h2.sub (continuous_const.mul h1) : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    signedAmplitude z.2 false - (Real.sqrt P.eta : ℂ) * signedAmplitude z.1 false)
  apply Continuous.measurable
  unfold rho priorDensity heterodyneDensity
  simp only [Function.comp_def] at h3 h4
  fun_prop

lemma rho_signs (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    rho P a b + rho P a (neg1 b) + (rho P (neg1 a) b + rho P (neg1 a) (neg1 b)) =
      announcementDensity P a b := by
  have h : ∀ c : ℝ × ℝ, signedAmplitude (neg1 c) false = signedAmplitude c true := by
    intro c; simp [signedAmplitude, neg1]
  simp only [rho, h, announcementDensity, signAnnouncementDensity, Fintype.sum_bool]
  ring

/-- fold a four-dimensional integral over the signs -/
lemma fold4 (r g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (r0 : ∀ a b, 0 ≤ r a b)
    (rm : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) => r z.1 z.2)
    (rs : ∀ a b, r a b + r a (neg1 b) + (r (neg1 a) b + r (neg1 a) (neg1 b)) = g a b)
    (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ a : ℝ × ℝ, ∫⁻ b : ℝ × ℝ, ENNReal.ofReal (r a b) * f (absm a, absm b) =
    ∫⁻ a : ℝ × ℝ, ∫⁻ b : ℝ × ℝ,
      ENNReal.ofReal (if 0 ≤ a.1 ∧ 0 ≤ b.1 then g a b else 0) * f (a, b) := by
  have hF : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (r z.1 z.2) * f (absm z.1, absm z.2) :=
    rm.ennreal_ofReal.mul (hf.comp ((meas_absm.comp measurable_fst).prodMk (meas_absm.comp measurable_snd)))
  rw [fold2 _ (hF.lintegral_prod_right' (ν := volume))]
  refine lintegral_congr fun a => ?_
  by_cases ha : 0 ≤ a.1
  swap
  · simp [ha]
  simp only [ha, if_true, true_and]
  have hs : ∀ a, Measurable fun b : ℝ × ℝ => ENNReal.ofReal (r a b) * f (absm a, absm b) :=
    fun a => hF.comp measurable_prodMk_left
  rw [fold2 _ (hs a), fold2 _ (hs (neg1 a)), ← lintegral_add_left]
  swap
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      ((hs a).add ((hs a).comp meas_neg1)) measurable_const
  refine lintegral_congr fun b => ?_
  by_cases hb : 0 ≤ b.1
  swap
  · simp [hb]
  simp only [hb, if_true]
  have e1 : ∀ c : ℝ × ℝ, absm (neg1 c) = absm c := by intro c; simp [absm, neg1]
  have e2 : ∀ c : ℝ × ℝ, 0 ≤ c.1 → absm c = c := by intro c hc; simp [absm, abs_of_nonneg hc]
  rw [e1, e1, e2 a ha, e2 b hb, ← rs, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add]
  · ring
  all_goals first | exact r0 _ _ | exact add_nonneg (r0 _ _) (r0 _ _)

lemma gauss2 (v : NNReal) (hv : v ≠ 0) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂((ProbabilityTheory.gaussianReal 0 v).prod (ProbabilityTheory.gaussianReal 0 v)) =
    ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / (2 * v)) / (2 * Real.pi * v)) * f z := by
  have hv' : (0:ℝ) < v := by positivity
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (ProbabilityTheory.measurable_gaussianPDF _ _) (ProbabilityTheory.measurable_gaussianPDF _ _),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, ← Measure.volume_eq_prod]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, ProbabilityTheory.gaussianPDF]
  rw [← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  congr 2
  simp only [ProbabilityTheory.gaussianPDFReal, sub_zero]
  have h : (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * v))⁻¹ = (2 * Real.pi * v)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have h2 : Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / (2 * v)) = Real.exp (-z.1 ^ 2 / (2 * v)) * Real.exp (-z.2 ^ 2 / (2 * v)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, div_eq_mul_inv _ (2 * Real.pi * (v:ℝ)), ← h]; ring

def emb (z : ℝ × ℝ) : ℂ := (z.1 : ℂ) + Complex.I * (z.2 : ℂ)

lemma emb_meas : Measurable emb := by unfold emb; fun_prop

instance circ_prob (v : NNReal) : IsProbabilityMeasure (circularGaussian v) := by
  unfold circularGaussian
  exact Measure.isProbabilityMeasure_map emb_meas.aemeasurable

lemma circ_lintegral (v : NNReal) (hv : v ≠ 0) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂(circularGaussian v) = ∫⁻ z : ℝ × ℝ,
      ENNReal.ofReal (Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / (2 * v)) / (2 * Real.pi * v)) * f (emb z) := by
  refine Eq.trans ?_ (gauss2 v hv _ (hf.comp emb_meas))
  exact lintegral_map hf emb_meas

lemma ann_meas : Measurable announcement := by
  unfold announcement
  exact (Complex.measurable_re.abs).prodMk Complex.measurable_im

lemma law_lintegral (P : CoherentHeterodyneParameters) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂(announcementLaw P) = ∫⁻ a : ℝ × ℝ, ∫⁻ b : ℝ × ℝ,
      ENNReal.ofReal (if 0 ≤ a.1 ∧ 0 ≤ b.1 then announcementDensity P a b else 0) * f (a, b) := by
  have hD := D_pos P
  have hk := P.kappa_pos
  have h1 : Measurable fun z : ℂ × ℂ => (announcement z.1, announcement z.2) :=
    (ann_meas.comp measurable_fst).prodMk (ann_meas.comp measurable_snd)
  have h2 : Measurable fun z : ℂ × ℂ => (z.1, (Real.sqrt P.eta : ℂ) * z.1 + z.2) := by fun_prop
  have hg : Measurable fun z : ℂ × ℂ => f (announcement z.1, announcement ((Real.sqrt P.eta : ℂ) * z.1 + z.2)) :=
    hf.comp (h1.comp h2)
  obtain ⟨v1, v2, hw1, hw2, key⟩ : ∃ v1 v2 : NNReal, (v1 : ℝ) = P.kappa ∧ (v2 : ℝ) = (2 + P.delta) / 4 ∧
      announcementLaw P = Measure.map (fun z : ℂ × ℂ => (announcement z.1, announcement z.2))
        (Measure.map (fun z : ℂ × ℂ => (z.1, (Real.sqrt P.eta : ℂ) * z.1 + z.2))
          ((circularGaussian v1).prod (circularGaussian v2))) :=
    ⟨⟨P.kappa, P.kappa_pos.le⟩, ⟨(2 + P.delta) / 4, by linarith [P.delta_nonneg]⟩, rfl, rfl, rfl⟩
  have hf1 : Measurable fun z : ℂ × ℂ => f (announcement z.1, announcement z.2) := hf.comp h1
  have hv1 : v1 ≠ 0 := by
    rintro rfl; simp at hw1; linarith
  have hv2 : v2 ≠ 0 := by
    rintro rfl; simp at hw2; linarith
  rw [← fold4 (rho P) (announcementDensity P) (rho_nonneg P) (rho_meas P) (rho_signs P) f hf, key,
    lintegral_map hf h1, lintegral_map hf1 h2]
  rw [lintegral_prod _ hg.aemeasurable, circ_lintegral v1 hv1 _ hg.lintegral_prod_right']
  refine lintegral_congr fun a => ?_
  have hga : Measurable fun y : ℂ => f (announcement (emb a), announcement ((Real.sqrt P.eta : ℂ) * emb a + y)) :=
    hg.comp measurable_prodMk_left
  simp only
  rw [circ_lintegral v2 hv2 _ hga, ← lintegral_const_mul _ (by
        refine Measurable.mul ?_ (hga.comp emb_meas)
        fun_prop)]
  rw [← lintegral_sub_right_eq_self _ ((Real.sqrt P.eta * a.1, Real.sqrt P.eta * a.2) : ℝ × ℝ)]
  refine lintegral_congr fun b => ?_
  have e1 : announcement (emb a) = absm a := by simp [announcement, emb, absm]
  have e2 : announcement ((Real.sqrt P.eta : ℂ) * emb a + emb (b - (Real.sqrt P.eta * a.1, Real.sqrt P.eta * a.2))) = absm b := by
    simp [announcement, emb, absm]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  · congr 1
    have : signedAmplitude b false - (Real.sqrt P.eta : ℂ) * signedAmplitude a false = signedAmplitude (b - (Real.sqrt P.eta * a.1, Real.sqrt P.eta * a.2)) false := by
      simp [signedAmplitude]; ring
    rw [rho, prior_signed, heterodyneDensity, this, normSq_signed]
    rw [hw1, hw2]
    have e : (-(((b - (Real.sqrt P.eta * a.1, Real.sqrt P.eta * a.2)).1) ^ 2 + ((b - (Real.sqrt P.eta * a.1, Real.sqrt P.eta * a.2)).2) ^ 2) / (2 * ((2 + P.delta) / 4))) =
      -2 * (((b - (Real.sqrt P.eta * a.1, Real.sqrt P.eta * a.2)).1) ^ 2 + ((b - (Real.sqrt P.eta * a.1, Real.sqrt P.eta * a.2)).2) ^ 2) / (2 + P.delta) := by
      field_simp; ring
    rw [e]
    field_simp
    try ring
  · exact congrArg f (Prod.ext e1 e2)

lemma ad_cont (P : CoherentHeterodyneParameters) :
    Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => announcementDensity P z.1 z.2 := by
  have : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), (T P z.1 z.2) ≠ 0 := fun z => (T_pos P z.1 z.2).ne'
  have hT : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => T P z.1 z.2 := by unfold T; fun_prop
  have hK : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => K P z.1 z.2 := by unfold K; fun_prop
  simp_rw [ad_eq]
  exact (continuous_const.mul hK).mul (hT.add (hT.inv₀ this))

lemma dens_meas (P : CoherentHeterodyneParameters) :
    Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      (if 0 ≤ z.1.1 ∧ 0 ≤ z.2.1 then announcementDensity P z.1 z.2 else 0) := by
  refine Measurable.ite ?_ (ad_cont P).measurable measurable_const
  exact (measurableSet_le measurable_const (measurable_fst.comp measurable_fst)).inter
    (measurableSet_le measurable_const (measurable_fst.comp measurable_snd))

lemma law_eq (P : CoherentHeterodyneParameters) :
    announcementLaw P = (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).withDensity
      (fun z => ENNReal.ofReal
        (if 0 ≤ z.1.1 ∧ 0 ≤ z.2.1 then announcementDensity P z.1 z.2 else 0)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [law_lintegral P f hf, lintegral_withDensity_eq_lintegral_mul _ (dens_meas P).ennreal_ofReal hf,
    Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), lintegral_prod _ ((dens_meas P).ennreal_ofReal.mul hf).aemeasurable]
  rfl

end P53Bin

namespace P53Bin

instance law_prob (P : CoherentHeterodyneParameters) : IsProbabilityMeasure (announcementLaw P) := by
  have h1 : Measurable fun z : ℂ × ℂ => (announcement z.1, announcement z.2) :=
    (ann_meas.comp measurable_fst).prodMk (ann_meas.comp measurable_snd)
  have h2 : Measurable fun z : ℂ × ℂ => (z.1, (Real.sqrt P.eta : ℂ) * z.1 + z.2) := by fun_prop
  haveI : IsProbabilityMeasure (modulationOutcomeLaw P) := by
    obtain ⟨v1, v2, key⟩ : ∃ v1 v2 : NNReal, modulationOutcomeLaw P =
        (Measure.map (fun z : ℂ × ℂ => (z.1, (Real.sqrt P.eta : ℂ) * z.1 + z.2))
          ((circularGaussian v1).prod (circularGaussian v2))) :=
      ⟨⟨P.kappa, P.kappa_pos.le⟩, ⟨(2 + P.delta) / 4, by linarith [P.delta_nonneg]⟩, rfl⟩
    rw [key]
    exact Measure.isProbabilityMeasure_map h2.aemeasurable
  unfold announcementLaw
  exact Measure.isProbabilityMeasure_map h1.aemeasurable

lemma be_pos (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 < bitError P a b := by
  rw [be_logistic]; positivity

lemma be_lt (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : bitError P a b < 1 := by
  rw [be_logistic]
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (8 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta))]

lemma mi_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    channelMutualInformation P a b = 1 - QAlgorithms.binEntropy2 (bitError P a b) := by
  have h0 := be_pos P a b
  have h1 : 0 < 1 - bitError P a b := by linarith [be_lt P a b]
  have l2 : Real.log 2 ≠ 0 := by positivity
  have key : ∀ x : ℝ, 0 < x → x / 2 * Real.logb 2 (x / 2 / (1 / 2 * (1 / 2))) =
      x / 2 * (1 + Real.log x / Real.log 2) := by
    intro x hx
    rw [show x / 2 / (1 / 2 * (1 / 2)) = 2 * x by ring, Real.logb, Real.log_mul (by norm_num) hx.ne']
    field_simp
  unfold channelMutualInformation
  simp only [sk_row, sk_col]
  simp only [sk_be, Fintype.sum_bool]
  simp only [if_true, Bool.true_eq_false, Bool.false_eq_true, if_false]
  rw [key _ h0, key _ h1, QAlgorithms.binEntropy2, Real.binEntropy, Real.log_inv, Real.log_inv]
  field_simp
  ring

lemma h2_bd (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    0 ≤ channelMutualInformation P a b ∧ channelMutualInformation P a b ≤ 1 := by
  rw [mi_eq, QAlgorithms.binEntropy2]
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a1 := Real.binEntropy_nonneg (be_pos P a b).le (be_lt P a b).le
  have a2 : Real.binEntropy (bitError P a b) ≤ Real.log 2 := Real.binEntropy_le_log_two
  have a3 : Real.binEntropy (bitError P a b) / Real.log 2 ≤ 1 := (div_le_one l2).mpr a2
  have a4 : 0 ≤ Real.binEntropy (bitError P a b) / Real.log 2 := by positivity
  constructor <;> linarith

lemma mi_cont (P : CoherentHeterodyneParameters) :
    Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => channelMutualInformation P z.1 z.2 := by
  have h : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => bitError P z.1 z.2 := by
    simp_rw [be_logistic]
    refine continuous_const.div (by fun_prop) fun z => ?_
    positivity
  simp_rw [mi_eq, QAlgorithms.binEntropy2]
  exact continuous_const.sub ((Real.binEntropy_continuous.comp h).div_const _)

lemma mi_int (P : CoherentHeterodyneParameters) :
    Integrable (fun z => channelMutualInformation P z.1 z.2) (announcementLaw P) := by
  refine Integrable.of_bound (mi_cont P).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h2_bd P _ _).1]
  exact (h2_bd P _ _).2

lemma int_half (h : ℝ → ℝ) : ∫ x, (if 0 ≤ x then h x else 0) = ∫ x in Set.Ioi (0:ℝ), h x := by
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  rfl

/-- iterated form of an integral over the four real coordinates -/
lemma iter4 (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hF : Integrable F volume) :
    ∫ z, F z = ∫ u : ℝ, ∫ y : ℝ, ∫ w : ℝ, ∫ z : ℝ, F ((u, y), (w, z)) := by
  rw [Measure.volume_eq_prod] at hF
  rw [Measure.volume_eq_prod, integral_prod _ hF]
  have h1 : (fun a : ℝ × ℝ => ∫ b : ℝ × ℝ, F (a, b)) =ᵐ[volume]
      fun a => ∫ w : ℝ, ∫ z : ℝ, F (a, (w, z)) := by
    filter_upwards [hF.prod_right_ae] with a ha
    rw [Measure.volume_eq_prod] at ha ⊢
    exact integral_prod _ ha
  have h2 := hF.integral_prod_left.congr h1
  rw [integral_congr_ae h1]
  rw [Measure.volume_eq_prod] at h2 ⊢
  exact integral_prod _ h2

lemma mi_iter (P : CoherentHeterodyneParameters) :
    announcedMutualInformation P =
      ∫ u in Set.Ioi (0 : ℝ), ∫ y : ℝ, ∫ w in Set.Ioi (0 : ℝ), ∫ z : ℝ,
        announcementDensity P (u, y) (w, z) * channelMutualInformation P (u, y) (w, z) := by
  have hm := (dens_meas P)
  have hn : ∀ z : (ℝ × ℝ) × (ℝ × ℝ),
      0 ≤ (if 0 ≤ z.1.1 ∧ 0 ≤ z.2.1 then announcementDensity P z.1 z.2 else 0) := by
    intro z; split_ifs
    · exact (ad_pos P _ _).le
    · exact le_rfl
  have hi := mi_int P
  rw [law_eq, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)] at hi
  rw [announcedMutualInformation, law_eq, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top), iter4 _ hi, ← int_half]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : 0 ≤ u
  swap
  · simp [hu]
  simp only [hu, if_true, true_and]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [← int_half]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : 0 ≤ w
  swap
  · simp [hw]
  simp only [hw, if_true, smul_eq_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (ad_pos P _ _).le]

lemma mi_marg (P : CoherentHeterodyneParameters) (u : ℝ) :
    (∫ y : ℝ, ∫ w in Set.Ioi (0 : ℝ), ∫ z : ℝ,
        announcementDensity P (u, y) (w, z) * (1 - QAlgorithms.binEntropy2 (bitError P (u, y) (w, z)))) =
    ∫ w in Set.Ioi (0 : ℝ),
        aliceMagnitudeDensity P u * bobMagnitudeDensity P u w *
          (1 - QAlgorithms.binEntropy2 (bitError P (u, 0) (w, 0))) := by
  have e : ∀ y w z : ℝ, bitError P (u, y) (w, z) = bitError P (u, 0) (w, 0) := by
    intro y w z; rw [be_logistic, be_logistic]
  have h1 : ∀ y w : ℝ, (∫ z : ℝ, announcementDensity P (u, y) (w, z) *
      (1 - QAlgorithms.binEntropy2 (bitError P (u, y) (w, z)))) =
      aliceAnnouncementDensity P (u, y) * (bobMagnitudeDensity P u w *
        (1 - QAlgorithms.binEntropy2 (bitError P (u, 0) (w, 0)))) := by
    intro y w
    simp_rw [e, ad_fact, mul_assoc]
    rw [integral_const_mul, integral_mul_const, bob_marg]
  simp_rw [h1]
  simp_rw [integral_const_mul]
  rw [integral_mul_const, alice_marg, ← integral_const_mul]
  simp_rw [mul_assoc]

end P53Bin

attribute [local instance] Classical.propDecidable

theorem solution (P : CoherentHeterodyneParameters) :
    Integrable (fun z => channelMutualInformation P z.1 z.2) (announcementLaw P) ∧
    (∀ a b : ℝ × ℝ, 0 ≤ a.1 → 0 ≤ b.1 →
      channelMutualInformation P a b = 1 - QAlgorithms.binEntropy2 (bitError P a b)) ∧
    announcedMutualInformation P =
      (∫ u in Set.Ioi (0 : ℝ), ∫ y : ℝ, ∫ w in Set.Ioi (0 : ℝ), ∫ z : ℝ,
        announcementDensity P (u, y) (w, z) *
          (1 - QAlgorithms.binEntropy2 (bitError P (u, y) (w, z)))) ∧
    announcedMutualInformation P =
      (∫ u in Set.Ioi (0 : ℝ), ∫ w in Set.Ioi (0 : ℝ),
        aliceMagnitudeDensity P u * bobMagnitudeDensity P u w *
          (1 - QAlgorithms.binEntropy2 (bitError P (u, 0) (w, 0)))) ∧
    0 ≤ announcedMutualInformation P ∧ announcedMutualInformation P ≤ 1 := by
  have h := P53Bin.mi_iter P
  simp_rw [P53Bin.mi_eq] at h
  refine ⟨P53Bin.mi_int P, fun a b _ _ => P53Bin.mi_eq P a b, h, ?_, ?_, ?_⟩
  · rw [h]
    simp_rw [P53Bin.mi_marg]
  · exact integral_nonneg fun z => (P53Bin.h2_bd P _ _).1
  · have := integral_mono (P53Bin.mi_int P) (integrable_const (1:ℝ)) fun z => (P53Bin.h2_bd P z.1 z.2).2
    simpa [announcedMutualInformation] using this

end
