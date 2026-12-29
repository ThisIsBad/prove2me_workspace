import Mathlib
import Definitions.Def_RiskEU_OOSUVar_Setting

section chunkA
open MeasureTheory ProbabilityTheory Matrix Module
open scoped RealInnerProductSpace

namespace EoA

/-- integrable with given integral -/
def HI {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (c : ℝ) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ = c

section HI
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

lemma HI.add {f g : α → ℝ} {a b : ℝ} (hf : HI μ f a) (hg : HI μ g b) :
    HI μ (fun x => f x + g x) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma HI.cmul {f : α → ℝ} {a : ℝ} (hf : HI μ f a) (c : ℝ) : HI μ (fun x => c * f x) (c * a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

lemma HI.congr {f g : α → ℝ} {a b : ℝ} (hf : HI μ f a) (h : f =ᵐ[μ] g) (hab : a = b) :
    HI μ g b := ⟨hf.1.congr h, by rw [← integral_congr_ae h, hf.2, hab]⟩

lemma HI.const [IsProbabilityMeasure μ] (c : ℝ) : HI μ (fun _ => c) c :=
  ⟨integrable_const c, by simp⟩

lemma HI.sum {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, HI μ (f i) (a i)) :
    HI μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) :=
  ⟨integrable_finsetSum s fun i hi => (h i hi).1, by
    rw [integral_finsetSum s fun i hi => (h i hi).1]; exact Finset.sum_congr rfl fun i hi => (h i hi).2⟩

lemma HI.comp {f : β → ℝ} {a : ℝ} (hf : HI ν f a) {T : α → β} (hT : MeasurePreserving T μ ν) :
    HI μ (fun x => f (T x)) a :=
  ⟨hT.integrable_comp_of_integrable hf.1, by
    rw [← hf.2, ← hT.map_eq, integral_map hT.measurable.aemeasurable]
    rw [hT.map_eq]; exact hf.1.aestronglyMeasurable⟩

lemma HI.of_comp {f : β → ℝ} {a : ℝ} {T : α → β} (hT : MeasurePreserving T μ ν)
    (hm : AEStronglyMeasurable f ν) (hf : HI μ (fun x => f (T x)) a) : HI ν f a :=
  ⟨(hT.integrable_comp hm).1 hf.1, by
    rw [← hf.2, ← hT.map_eq, integral_map hT.measurable.aemeasurable]
    rw [hT.map_eq]; exact hm⟩

/-- Tonelli for nonnegative functions; second variable outer. -/
lemma HI.prod [SFinite μ] [SFinite ν] {f : α × β → ℝ} (hm : AEStronglyMeasurable f (μ.prod ν))
    (h0 : ∀ z, 0 ≤ f z) {g : β → ℝ} {c : ℝ} (h1 : ∀ᵐ y ∂ν, HI μ (fun x => f (x, y)) (g y))
    (h2 : HI ν g c) : HI (μ.prod ν) f c := by
  have hI : Integrable f (μ.prod ν) := by
    rw [integrable_prod_iff' hm]
    refine ⟨h1.mono fun y hy => hy.1, h2.1.congr ?_⟩
    filter_upwards [h1] with y hy
    rw [← hy.2]; exact integral_congr_ae (.of_forall fun x => by simp [abs_of_nonneg (h0 _)])
  refine ⟨hI, ?_⟩
  rw [integral_prod_symm _ hI, ← h2.2]
  exact integral_congr_ae (h1.mono fun y hy => hy.2)

/-- value by iterated integration -/
lemma HI.prod_val [SFinite μ] [SFinite ν] {f : α × β → ℝ} (hI : Integrable f (μ.prod ν))
    {g : β → ℝ} {c : ℝ} (h1 : ∀ᵐ y ∂ν, ∫ x, f (x, y) ∂μ = g y)
    (h2 : ∫ y, g y ∂ν = c) : HI (μ.prod ν) f c := by
  refine ⟨hI, ?_⟩
  rw [integral_prod_symm _ hI, ← h2]
  exact integral_congr_ae h1
end HI

section gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma std_density : stdGaussian E = (volume : Measure E).withDensity
    (fun x => ENNReal.ofReal (((2 * Real.pi) ^ (finrank ℝ E / 2 : ℝ))⁻¹ * Real.exp (-(1/2) * ‖x‖ ^ 2))) := by
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  have hC : (0:ℝ) < (2 * Real.pi) ^ (finrank ℝ E / 2 : ℝ) := by positivity
  have hint : Integrable (fun x : E => Real.exp (-(1/2) * ‖x‖ ^ 2)) := by
    by_contra h
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1/2) (by norm_num)
    rw [integral_undef h] at h1
    have : (0:ℝ) < (Real.pi / (1/2)) ^ (finrank ℝ E / 2 : ℝ) := by positivity
    linarith
  have hfin : IsFiniteMeasure ((volume : Measure E).withDensity
    (fun x => ENNReal.ofReal (((2 * Real.pi) ^ (finrank ℝ E / 2 : ℝ))⁻¹ * Real.exp (-(1/2) * ‖x‖ ^ 2)))) :=
    isFiniteMeasure_withDensity_ofReal (hint.const_mul _).2
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (1/2 : ℂ)) (by norm_num) Complex.I t
  have h2 : ∀ x : E, (ENNReal.ofReal (((2 * Real.pi) ^ (finrank ℝ E / 2 : ℝ))⁻¹ * Real.exp (-(1/2) * ‖x‖ ^ 2))).toReal • Complex.exp (⟪x, t⟫ * Complex.I)
     = (((2 * Real.pi) ^ (finrank ℝ E / 2 : ℝ) : ℝ) : ℂ)⁻¹ * Complex.exp (-(1/2) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := by
    intro x
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.exp_add, real_inner_comm]
    push_cast; ring_nf
  simp_rw [h2]
  rw [integral_const_mul, h1, Complex.ofReal_cpow hpi.le]
  have h3 : ((2 * Real.pi : ℝ) : ℂ) ^ ((finrank ℝ E / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cpow hpi.le]; exact_mod_cast hC.ne'
  have h4 : (Real.pi / (1/2) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [h4]
  push_cast at h3 ⊢
  rw [← mul_assoc, inv_mul_cancel₀ h3, one_mul]
  congr 1
  rw [Complex.I_sq]; ring

/-- radial integrals -/
noncomputable def J (q : ℝ) : ℝ := ∫ r in Set.Ioi (0:ℝ), r ^ q * Real.exp (-(1/2) * r ^ (2:ℝ))

lemma J_eq {q : ℝ} (hq : -1 < q) : J q = (1/2:ℝ) ^ (-(q+1)/2) * (1/2) * Real.Gamma ((q+1)/2) :=
  integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq (by norm_num)

lemma J_pos {q : ℝ} (hq : -1 < q) : 0 < J q := by
  rw [J_eq hq]
  have := Real.Gamma_pos_of_pos (show 0 < (q+1)/2 by linarith)
  positivity

lemma J_rec {q : ℝ} (hq : -1 < q) : J (q + 2) = (q + 1) * J q := by
  rw [J_eq hq, J_eq (by linarith), show (q + 2 + 1)/2 = (q+1)/2 + 1 by ring,
    Real.Gamma_add_one (by linarith), show -(q+2+1)/2 = -(q+1)/2 + (-1:ℝ) by ring,
    Real.rpow_add (by norm_num), Real.rpow_neg_one]
  ring

lemma J_int {q : ℝ} (hq : -1 < q) :
    IntegrableOn (fun r => r ^ q * Real.exp (-(1/2) * r ^ (2:ℝ))) (Set.Ioi (0:ℝ)) := by
  by_contra h
  have h1 := J_pos hq
  rw [J, integral_undef h] at h1
  exact lt_irrefl _ h1

/-- constant -/
noncomputable def al (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => al d k / ((d:ℝ) - 2 * (k+1))

lemma J_al {d k : ℕ} (h : 2 * k < d) : J ((d:ℝ) - 1 - 2 * k) = al d k * J ((d:ℝ) - 1) := by
  induction k with
  | zero => simp [al]
  | succ k ih =>
    have h1 := ih (by omega)
    have h' : (2:ℝ) * (k+1) < d := by exact_mod_cast h
    have h2 := J_rec (q := (d:ℝ) - 1 - 2 * (k+1)) (by linarith)
    rw [show (d:ℝ) - 1 - 2 * (k+1) + 2 = (d:ℝ) - 1 - 2 * k by ring, h1] at h2
    have h3 : (d:ℝ) - 2 * (k+1) ≠ 0 := by linarith
    push_cast
    rw [al, div_mul_eq_mul_div, h2]
    field_simp
    ring

lemma std_pow_neg {k : ℕ} (h : 2 * k < finrank ℝ E) :
    HI (stdGaussian E) (fun x => (‖x‖ ^ 2)⁻¹ ^ k) (al (finrank ℝ E) k) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E with hd
  set C : ℝ := ((2 * Real.pi) ^ (d / 2 : ℝ))⁻¹ with hC
  have key : ∀ j : ℕ, 2 * j < d → HI (stdGaussian E) (fun x => (‖x‖ ^ 2)⁻¹ ^ j)
      (C * (d * ((volume : Measure E).real (Metric.ball 0 1) * J ((d:ℝ) - 1 - 2 * j)))) := by
    intro j hj
    have hj' : (2:ℝ) * j < d := by exact_mod_cast hj
    have e1 : ∀ y ∈ Set.Ioi (0:ℝ), y ^ ((d:ℝ) - 1 - 2 * j) * Real.exp (-(1/2) * y ^ (2:ℝ)) =
        y ^ (d-1) • (Real.exp (-(1/2) * y ^ 2) * (y ^ 2)⁻¹ ^ j) := by
      intro y hy
      have hy : 0 < y := hy
      rw [Real.rpow_sub hy, Real.rpow_mul hy.le, ← Nat.cast_one, ← Nat.cast_sub (by omega),
        Real.rpow_natCast, Real.rpow_natCast, smul_eq_mul]
      norm_num
      field_simp
    have hdd : Integrable (fun x : E => Real.exp (-(1/2) * ‖x‖ ^ 2) * (‖x‖ ^ 2)⁻¹ ^ j) := by
      rw [integrable_fun_norm_addHaar volume (f := fun y => Real.exp (-(1/2) * y ^ 2) * (y ^ 2)⁻¹ ^ j)]
      exact (integrableOn_congr_fun e1 measurableSet_Ioi).1 (J_int (by linarith))
    have e2 : ∫ x : E, Real.exp (-(1/2) * ‖x‖ ^ 2) * (‖x‖ ^ 2)⁻¹ ^ j =
        d * ((volume : Measure E).real (Metric.ball 0 1) * J ((d:ℝ) - 1 - 2 * j)) := by
      rw [integral_fun_norm_addHaar volume (fun y => Real.exp (-(1/2) * y ^ 2) * (y ^ 2)⁻¹ ^ j),
        J, setIntegral_congr_fun measurableSet_Ioi e1]
      simp [← hd]
    rw [std_density]
    have e3 : ∀ x : E, (ENNReal.ofReal (C * Real.exp (-(1/2) * ‖x‖ ^ 2))).toReal • (‖x‖ ^ 2)⁻¹ ^ j =
        C * (Real.exp (-(1/2) * ‖x‖ ^ 2) * (‖x‖ ^ 2)⁻¹ ^ j) := by
      intro x; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
      simp_rw [← hd, ← hC, e3]; exact hdd.const_mul C
    · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
      simp_rw [← hd, ← hC, e3]; rw [integral_const_mul, e2]
  have h0 := (key 0 (by omega)).2
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, Nat.cast_zero, mul_zero, sub_zero] at h0
  refine (key k h).congr (.of_forall fun _ => rfl) ?_
  rw [J_al h]
  calc _ = al d k * (C * (d * ((volume : Measure E).real (Metric.ball 0 1) * J ((d:ℝ) - 1)))) := by ring
    _ = _ := by rw [← h0, mul_one]

end gauss
end EoA
end chunkA

section chunkB
open MeasureTheory ProbabilityTheory Matrix Module
open scoped RealInnerProductSpace

namespace EoA
section gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma J_al_pos {d : ℕ} (hd : 0 < d) : J ((d:ℝ) + 3) = (d + 2) * d * J ((d:ℝ) - 1) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h1 := J_rec (q := (d:ℝ) - 1) (by linarith)
  have h2 := J_rec (q := (d:ℝ) + 1) (by linarith)
  rw [show (d:ℝ) - 1 + 2 = d + 1 by ring] at h1
  rw [show (d:ℝ) + 1 + 2 = d + 3 by ring, h1] at h2
  rw [h2]; ring

lemma std_four [Nontrivial E] :
    HI (stdGaussian E) (fun x => ‖x‖ ^ 4) ((finrank ℝ E + 2) * finrank ℝ E) := by
  have hdp : 0 < finrank ℝ E := finrank_pos
  set d := finrank ℝ E with hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hdp
  set C : ℝ := ((2 * Real.pi) ^ (d / 2 : ℝ))⁻¹ with hC
  have key : ∀ j : ℕ, HI (stdGaussian E) (fun x => ‖x‖ ^ j)
      (C * (d * ((volume : Measure E).real (Metric.ball 0 1) * J ((d:ℝ) - 1 + j)))) := by
    intro j
    have e1 : ∀ y ∈ Set.Ioi (0:ℝ), y ^ ((d:ℝ) - 1 + j) * Real.exp (-(1/2) * y ^ (2:ℝ)) =
        y ^ (d-1) • (Real.exp (-(1/2) * y ^ 2) * y ^ j) := by
      intro y hy
      have hy : 0 < y := hy
      rw [Real.rpow_add hy, ← Nat.cast_one, ← Nat.cast_sub (by omega),
        Real.rpow_natCast, Real.rpow_natCast, smul_eq_mul]
      norm_num
      ring
    have hdd : Integrable (fun x : E => Real.exp (-(1/2) * ‖x‖ ^ 2) * ‖x‖ ^ j) := by
      rw [integrable_fun_norm_addHaar volume (f := fun y => Real.exp (-(1/2) * y ^ 2) * y ^ j)]
      exact (integrableOn_congr_fun e1 measurableSet_Ioi).1 (J_int (by
        have : (0:ℝ) ≤ j := Nat.cast_nonneg j
        linarith))
    have e2 : ∫ x : E, Real.exp (-(1/2) * ‖x‖ ^ 2) * ‖x‖ ^ j =
        d * ((volume : Measure E).real (Metric.ball 0 1) * J ((d:ℝ) - 1 + j)) := by
      rw [integral_fun_norm_addHaar volume (fun y => Real.exp (-(1/2) * y ^ 2) * y ^ j),
        J, setIntegral_congr_fun measurableSet_Ioi e1]
      simp [← hd]
    rw [std_density]
    have e3 : ∀ x : E, (ENNReal.ofReal (C * Real.exp (-(1/2) * ‖x‖ ^ 2))).toReal • ‖x‖ ^ j =
        C * (Real.exp (-(1/2) * ‖x‖ ^ 2) * ‖x‖ ^ j) := by
      intro x; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
      simp_rw [← hd, ← hC, e3]; exact hdd.const_mul C
    · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
      simp_rw [← hd, ← hC, e3]; rw [integral_const_mul, e2]
  have h0 := (key 0).2
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, Nat.cast_zero, add_zero] at h0
  refine (key 4).congr (.of_forall fun _ => rfl) ?_
  rw [show (d:ℝ) - 1 + (4:ℕ) = d + 3 by push_cast; ring, J_al_pos hdp]
  calc _ = (d+2) * d * (C * (d * ((volume : Measure E).real (Metric.ball 0 1) * J ((d:ℝ) - 1)))) := by ring
    _ = _ := by rw [← h0, mul_one]

/-- images of the standard Gaussian under co-isometries -/
lemma std_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (L : E →L[ℝ] F) (A : F → E)
    (hA : ∀ x t, ⟪L x, t⟫ = ⟪x, A t⟫) (hn : ∀ t, ‖A t‖ = ‖t‖) :
    MeasurePreserving L (stdGaussian E) (stdGaussian F) := by
  refine ⟨L.continuous.measurable, ?_⟩
  have : IsProbabilityMeasure ((stdGaussian E).map L) :=
    Measure.isProbabilityMeasure_map L.continuous.aemeasurable
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, ← hn t, ← charFun_stdGaussian, charFun_apply, charFun_apply,
    integral_map L.continuous.aemeasurable (by fun_prop)]
  simp_rw [hA]

lemma std_inner_four (a : E) : HI (stdGaussian E) (fun x => ⟪a, x⟫ ^ 4) (3 * ‖a‖ ^ 4) := by
  by_cases ha : a = 0
  · subst ha
    simpa using HI.const (μ := stdGaussian E) 0
  have hn : ‖a‖ ≠ 0 := by simpa using ha
  have mp := std_map (E := E) (F := ℝ) (innerSL ℝ (‖a‖⁻¹ • a)) (fun t => t • (‖a‖⁻¹ • a))
    (by intro x t; simp [inner_smul_right, real_inner_comm])
    (by intro t; simp [norm_smul, hn])
  have h := (std_four (E := ℝ)).comp mp
  refine (h.cmul (‖a‖ ^ 4)).congr (.of_forall fun x => ?_) (by simp; ring)
  simp only [innerSL_apply_apply, inner_smul_left, Real.norm_eq_abs, map_inv₀, conj_trivial]
  rw [Even.pow_abs (by decide)]
  field_simp

lemma std_inner_memLp (a : E) : MemLp (fun x => ⟪a, x⟫) 2 (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner a

lemma std_inner_two (a b : E) : HI (stdGaussian E) (fun x => ⟪a, x⟫ * ⟪b, x⟫) ⟪a, b⟫ := by
  refine ⟨(std_inner_memLp a).integrable_mul (std_inner_memLp b), ?_⟩
  have h := covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := stdGaussian E)) a b
  rw [covarianceBilin_stdGaussian, covariance_eq_sub (std_inner_memLp a) (std_inner_memLp b)] at h
  have h0 : ∀ c : E, ∫ x, ⟪c, x⟫ ∂(stdGaussian E) = 0 := by
    intro c
    simpa using integral_strongDual_stdGaussian (innerSL ℝ c)
  rw [h0, h0] at h
  simp only [innerSL_apply_apply, mul_zero, sub_zero, Pi.mul_apply] at h
  exact h.symm

lemma std_inner_one (a : E) : HI (stdGaussian E) (fun x => ⟪a, x⟫) 0 :=
  ⟨(std_inner_memLp a).integrable (by norm_num), by
    simpa using integral_strongDual_stdGaussian (innerSL ℝ a)⟩

lemma std_inner_sq_sq (a b : E) : HI (stdGaussian E) (fun x => ⟪a, x⟫ ^ 2 * ⟪b, x⟫ ^ 2)
    (‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * ⟪a, b⟫ ^ 2) := by
  have h := ((((std_inner_four (a+b)).add (std_inner_four (a-b))).add
    ((std_inner_four a).cmul (-2))).add ((std_inner_four b).cmul (-2))).cmul (1/12)
  refine h.congr (.of_forall fun x => ?_) ?_
  · simp only [inner_add_left, inner_sub_left]; ring
  · rw [show ‖a+b‖^4 = (‖a+b‖^2)^2 by ring, show ‖a-b‖^4 = (‖a-b‖^2)^2 by ring,
      norm_add_sq_real, norm_sub_sq_real]; ring

lemma std_odd (f : E → ℝ) (h : ∀ x, f (-x) = - f x) : ∫ x, f x ∂(stdGaussian E) = 0 := by
  have mp := std_map (E := E) (F := E) (-ContinuousLinearMap.id ℝ E) (fun t => -t)
    (by intro x t; simp) (by intro t; simp)
  have h1 := mp.integral_comp' (f := MeasurableEquiv.neg E) (g := f)
  have h2 : ∀ x, f (MeasurableEquiv.neg E x) = - f x := h
  simp_rw [h2, integral_neg] at h1
  linarith

/-- splitting into a subspace and its complement -/
lemma std_split (K : Submodule ℝ E) :
    MeasurePreserving (fun z : K × Kᗮ => (z.1 : E) + (z.2 : E))
      ((stdGaussian K).prod (stdGaussian Kᗮ)) (stdGaussian E) := by
  have hm : Measurable (fun z : K × Kᗮ => (z.1 : E) + (z.2 : E)) := by fun_prop
  refine ⟨hm, ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := (stdGaussian K).prod (stdGaussian Kᗮ)) hm.aemeasurable
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have e : ∀ z : K × Kᗮ, Complex.exp (⟪(z.1 : E) + (z.2 : E), t⟫ * Complex.I) =
      Complex.exp (⟪z.1, K.orthogonalProjectionOnto t⟫ * Complex.I) *
      Complex.exp (⟪z.2, Kᗮ.orthogonalProjectionOnto t⟫ * Complex.I) := by
    intro z
    rw [← Complex.exp_add, inner_add_left, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    push_cast; ring_nf
  simp_rw [e]
  rw [integral_prod_mul (fun x : K => Complex.exp (⟪x, K.orthogonalProjectionOnto t⟫ * Complex.I))
    (fun x : Kᗮ => Complex.exp (⟪x, Kᗮ.orthogonalProjectionOnto t⟫ * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have h := K.norm_sq_eq_add_norm_sq_projection t
  have h' : ((‖t‖ : ℝ) : ℂ) ^ 2 = (‖K.orthogonalProjectionOnto t‖ : ℂ) ^ 2 + (‖Kᗮ.orthogonalProjectionOnto t‖ : ℂ) ^ 2 := by
    exact_mod_cast h
  rw [h']; ring

/-- independence of the residual and the regression coefficients -/
lemma std_resid {m : ℕ} (K : Submodule ℝ E) (c : Fin m → E) (hc : ∀ i, c i ∈ K)
    {g : (Fin m → ℝ) → ℝ} (hg : Measurable g) {h : ℝ}
    (hh : HI (stdGaussian E) (fun y => g (fun i => ⟪c i, y⟫)) h)
    {k : ℕ} (hk : 2 * k < finrank ℝ Kᗮ) :
    HI (stdGaussian E) (fun y => (‖Kᗮ.orthogonalProjectionOnto y‖ ^ 2)⁻¹ ^ k * g (fun i => ⟪c i, y⟫))
      (al (finrank ℝ Kᗮ) k * h) := by
  have mp := std_split K
  have e : ∀ z : K × Kᗮ, (fun i => ⟪c i, (z.1 : E) + (z.2 : E)⟫) = fun i => ⟪c i, (z.1 : E)⟫ := by
    intro z; ext i
    rw [inner_add_right, (Submodule.mem_orthogonal K _).1 z.2.2 _ (hc i), add_zero]
  have e2 : ∀ z : K × Kᗮ, Kᗮ.orthogonalProjectionOnto ((z.1 : E) + (z.2 : E)) = z.2 := by
    intro z
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (K.le_orthogonal_orthogonal z.1.2), zero_add]
  have h1 := hh.comp mp
  simp_rw [e] at h1
  have h2 : HI (stdGaussian K) (fun x : K => g (fun i => ⟪c i, (x : E)⟫)) h := by
    refine HI.of_comp (measurePreserving_fst (μ := stdGaussian K) (ν := stdGaussian Kᗮ)) ?_ h1
    exact (hg.comp (by fun_prop)).aestronglyMeasurable
  have h3 := std_pow_neg (E := Kᗮ) hk
  refine HI.of_comp mp ?_ ?_
  · refine (Measurable.mul ?_ (hg.comp (by fun_prop))).aestronglyMeasurable
    exact (((Kᗮ.orthogonalProjectionOnto.continuous.norm.pow 2).measurable).inv).pow_const k
  · simp_rw [e, e2]
    refine ⟨(h2.1.mul_prod h3.1).congr (.of_forall fun z => mul_comm _ _), ?_⟩
    rw [← h2.2, ← h3.2, mul_comm, ← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

lemma std_ae_notMem (K : Submodule ℝ E) (hK : K ≠ ⊤) : ∀ᵐ y ∂(stdGaussian E), y ∉ K := by
  have h1 : Kᗮ ≠ ⊥ := by rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨a, haK, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  have hn : ‖a‖ ≠ 0 := by simpa using ha
  have h2 : (stdGaussian E).map (innerSL ℝ a) = gaussianReal 0 (‖a‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp
  have hv : (‖a‖ ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h3 : ∀ᵐ t ∂((stdGaussian E).map (innerSL ℝ a)), t ≠ 0 := by
    rw [h2, ae_iff]; simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton _
  have h4 := ae_of_ae_map (innerSL ℝ a).continuous.aemeasurable h3
  filter_upwards [h4] with y hy hyK
  exact hy (by simpa [real_inner_comm] using (Submodule.mem_orthogonal K a).1 haK y hyK)

end gauss
end EoA
end chunkB

section chunkC
open MeasureTheory ProbabilityTheory Matrix Module
open scoped RealInnerProductSpace

namespace EoA
section alg
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def S {n : ℕ} (Y : Fin n → H) : Matrix (Fin n) (Fin n) ℝ := (Matrix.gram ℝ Y)⁻¹

noncomputable def cv {m : ℕ} (Z : Fin m → H) (i : Fin m) : H := ∑ j, S Z i j • Z j
noncomputable def bv {m : ℕ} (y : H) (Z : Fin m → H) (i : Fin m) : ℝ := ⟪cv Z i, y⟫
noncomputable def vv {m : ℕ} (y : H) (Z : Fin m → H) : ℝ := ‖y‖ ^ 2 - ∑ i, bv y Z i * ⟪Z i, y⟫

lemma gram_symm {n : ℕ} (Y : Fin n → H) : (Matrix.gram ℝ Y)ᵀ = Matrix.gram ℝ Y := by
  ext i j; simp [Matrix.gram_apply, real_inner_comm]

lemma S_symm {n : ℕ} (Y : Fin n → H) : (S Y)ᵀ = S Y := by
  rw [S, Matrix.transpose_nonsing_inv, gram_symm]

lemma S_symm' {n : ℕ} (Y : Fin n → H) (i j : Fin n) : S Y i j = S Y j i :=
  congrFun (congrFun (S_symm Y) j) i

variable {m : ℕ} {y : H} {Z : Fin m → H}

lemma S_mul (h : (Matrix.gram ℝ Z).det ≠ 0) (i k : Fin m) :
    ∑ j, S Z i j * ⟪Z j, Z k⟫ = if i = k then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul (Matrix.gram ℝ Z) (Ne.isUnit h)) i) k
  simpa [Matrix.mul_apply, Matrix.gram_apply, Matrix.one_apply, S] using this

lemma mul_S (h : (Matrix.gram ℝ Z).det ≠ 0) (i k : Fin m) :
    ∑ j, ⟪Z i, Z j⟫ * S Z j k = if i = k then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.gram ℝ Z) (Ne.isUnit h)) i) k
  simpa [Matrix.mul_apply, Matrix.gram_apply, Matrix.one_apply, S] using this

lemma cv_Z (h : (Matrix.gram ℝ Z).det ≠ 0) (i k : Fin m) :
    ⟪cv Z i, Z k⟫ = if i = k then 1 else 0 := by
  rw [cv, sum_inner, ← S_mul h i k]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left]

lemma cv_cv (h : (Matrix.gram ℝ Z).det ≠ 0) (i k : Fin m) : ⟪cv Z i, cv Z k⟫ = S Z i k := by
  conv_lhs => rw [cv.eq_def Z k, inner_sum]
  simp_rw [real_inner_smul_right, cv_Z h]
  simp [S_symm' Z i k]

lemma cv_norm (h : (Matrix.gram ℝ Z).det ≠ 0) (i : Fin m) : ‖cv Z i‖ ^ 2 = S Z i i := by
  rw [← real_inner_self_eq_norm_sq, cv_cv h]

lemma bv_eq (i : Fin m) : bv y Z i = ∑ j, S Z i j * ⟪Z j, y⟫ := by
  rw [bv, cv, sum_inner]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left]

lemma bv_solve (h : (Matrix.gram ℝ Z).det ≠ 0) (i : Fin m) :
    ∑ j, ⟪Z i, Z j⟫ * bv y Z j = ⟪Z i, y⟫ := by
  simp_rw [bv_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, mul_S h]
  simp

lemma cv_mem (i : Fin m) : cv Z i ∈ Submodule.span ℝ (Set.range Z) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- the inverse Gram matrix with one more vector -/
noncomputable def R (v : ℝ) (b : Fin m → ℝ) (S' : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons v⁻¹ fun j => -b j * v⁻¹)
    fun i => Fin.cons (-b i * v⁻¹) fun j => S' i j + b i * b j * v⁻¹)

section R
variable (v : ℝ) (b : Fin m → ℝ) (S' : Matrix (Fin m) (Fin m) ℝ)
@[simp] lemma R00 : R v b S' 0 0 = v⁻¹ := rfl
@[simp] lemma R0s (j : Fin m) : R v b S' 0 j.succ = -b j * v⁻¹ := rfl
@[simp] lemma Rs0 (i : Fin m) : R v b S' i.succ 0 = -b i * v⁻¹ := rfl
@[simp] lemma Rss (i j : Fin m) : R v b S' i.succ j.succ = S' i j + b i * b j * v⁻¹ := rfl
end R

lemma gram_R (h : (Matrix.gram ℝ Z).det ≠ 0) (hv : vv y Z ≠ 0) :
    Matrix.gram ℝ (Fin.cons y Z : Fin (m+1) → H) * R (vv y Z) (bv y Z) (S Z) = 1 := by
  set v := vv y Z with hvd
  have hsum : ∑ i, ⟪y, Z i⟫ * bv y Z i = ‖y‖ ^ 2 - v := by
    rw [hvd, vv]; ring_nf
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]; ring
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
  · simp only [Matrix.gram_apply, Fin.cons_zero, Fin.cons_succ, R00, Rs0, Matrix.one_apply_eq,
      real_inner_self_eq_norm_sq]
    have : ∑ i, ⟪y, Z i⟫ * (-bv y Z i * v⁻¹) = -(∑ i, ⟪y, Z i⟫ * bv y Z i) * v⁻¹ := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hsum]; field_simp; ring
  · simp only [Matrix.gram_apply, Fin.cons_zero, Fin.cons_succ, R0s, Rss,
      real_inner_self_eq_norm_sq]
    rw [Matrix.one_apply_ne (Fin.succ_ne_zero k).symm]
    have h1 : ∑ i, ⟪y, Z i⟫ * (S Z i k + bv y Z i * bv y Z k * v⁻¹) =
        bv y Z k + (∑ i, ⟪y, Z i⟫ * bv y Z i) * (bv y Z k * v⁻¹) := by
      rw [bv_eq k, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [S_symm' Z k i, real_inner_comm (Z i) y]; ring
    rw [h1, hsum]; field_simp; ring
  · simp only [Matrix.gram_apply, Fin.cons_zero, Fin.cons_succ, R00, Rs0]
    rw [Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    have : ∑ j, ⟪Z i, Z j⟫ * (-bv y Z j * v⁻¹) = -(∑ j, ⟪Z i, Z j⟫ * bv y Z j) * v⁻¹ := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, bv_solve h]; ring
  · simp only [Matrix.gram_apply, Fin.cons_zero, Fin.cons_succ, R0s, Rss]
    have h1 : ∑ j, ⟪Z i, Z j⟫ * (S Z j k + bv y Z j * bv y Z k * v⁻¹) =
        ∑ j, ⟪Z i, Z j⟫ * S Z j k + (∑ j, ⟪Z i, Z j⟫ * bv y Z j) * (bv y Z k * v⁻¹) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, bv_solve h, mul_S h, Matrix.one_apply]
    simp only [Fin.succ_inj]; ring

lemma S_cons (h : (Matrix.gram ℝ Z).det ≠ 0) (hv : vv y Z ≠ 0) :
    S (Fin.cons y Z : Fin (m+1) → H) = R (vv y Z) (bv y Z) (S Z) :=
  Matrix.inv_eq_right_inv (gram_R h hv)

lemma det_cons (h : (Matrix.gram ℝ Z).det ≠ 0) (hv : vv y Z ≠ 0) :
    (Matrix.gram ℝ (Fin.cons y Z : Fin (m+1) → H)).det ≠ 0 := by
  have := congrArg Matrix.det (gram_R h hv)
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact left_ne_zero_of_mul_eq_one this

/-! functionals of a symmetric matrix -/
def tr1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, A i i
def tr2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2
def qq {n : ℕ} (b : Fin n → ℝ) : ℝ := ∑ i, b i ^ 2
def ww {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : ℝ := ∑ i, ∑ j, A i j * (b i * b j)

lemma R_tr1 (v : ℝ) (b : Fin m → ℝ) (S' : Matrix (Fin m) (Fin m) ℝ) :
    tr1 (R v b S') = v⁻¹ * (1 + qq b) + tr1 S' := by
  simp only [tr1, qq, Fin.sum_univ_succ, R00, Rss, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have : ∑ i, b i * b i * v⁻¹ = ∑ i, v⁻¹ * b i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

lemma R_sq00 (v : ℝ) (b : Fin m → ℝ) (S' : Matrix (Fin m) (Fin m) ℝ) :
    ∑ j, R v b S' 0 j ^ 2 = v⁻¹ ^ 2 * (1 + qq b) := by
  simp only [qq, Fin.sum_univ_succ, R00, R0s, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma qq_sq (b : Fin m → ℝ) : qq b ^ 2 = ∑ i, ∑ j, b i ^ 2 * b j ^ 2 := by
  rw [qq, sq, Finset.sum_mul_sum]

lemma R_tr2 (v : ℝ) (b : Fin m → ℝ) (S' : Matrix (Fin m) (Fin m) ℝ) :
    tr2 (R v b S') = v⁻¹ ^ 2 * (1 + qq b) ^ 2 + 2 * (v⁻¹ * ww S' b) + tr2 S' := by
  have e1 : ∀ i, ∑ j, (S' i j + b i * b j * v⁻¹) ^ 2 =
      ∑ j, S' i j ^ 2 + 2 * v⁻¹ * ∑ j, S' i j * (b i * b j) + v⁻¹ ^ 2 * ∑ j, b i ^ 2 * b j ^ 2 := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, (-b i * v⁻¹) ^ 2 = v⁻¹ ^ 2 * qq b := by
    rw [qq, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [tr2, Fin.sum_univ_succ, R00, R0s, Rs0, Rss, e1, e2, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← qq_sq, ww]
  ring

lemma R_cub00 (v : ℝ) (b : Fin m → ℝ) (S' : Matrix (Fin m) (Fin m) ℝ) :
    ww (R v b S') (R v b S' 0) = v⁻¹ ^ 3 * (1 + qq b) ^ 2 + v⁻¹ ^ 2 * ww S' b := by
  have e1 : ∀ i, ∑ j, (S' i j + b i * b j * v⁻¹) * (-b i * v⁻¹ * (-b j * v⁻¹)) =
      v⁻¹ ^ 2 * ∑ j, S' i j * (b i * b j) + v⁻¹ ^ 3 * ∑ j, b i ^ 2 * b j ^ 2 := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, -b i * v⁻¹ * (v⁻¹ * (-b i * v⁻¹)) = v⁻¹ ^ 3 * qq b := by
    rw [qq, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i, -b i * v⁻¹ * (-b i * v⁻¹ * v⁻¹) = v⁻¹ ^ 3 * qq b := by
    rw [qq, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [ww, Fin.sum_univ_succ, R00, R0s, Rs0, Rss, e1, e2, e3, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← qq_sq]
  ring

end alg

section fin
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {m : ℕ} {y : H} {Z : Fin m → H}

lemma vv_eq (h : (Matrix.gram ℝ Z).det ≠ 0) :
    vv y Z = ‖(Submodule.span ℝ (Set.range Z))ᗮ.orthogonalProjectionOnto y‖ ^ 2 := by
  set K := Submodule.span ℝ (Set.range Z)
  set p : H := ∑ i, ⟪Z i, y⟫ • cv Z i with hp
  have hpK : p ∈ K := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (cv_mem j)
  have hperp : ∀ k, ⟪Z k, y - p⟫ = 0 := by
    intro k
    rw [inner_sub_right, hp, inner_sum]
    simp_rw [real_inner_smul_right, real_inner_comm (cv Z _) (Z k), cv_Z h]
    simp
  have hq : y - p ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hperp k
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  have e : Kᗮ.orthogonalProjectionOnto y = ⟨y - p, hq⟩ := by
    have h1 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Kᗮ) ⟨y - p, hq⟩
    have h2 : Kᗮ.orthogonalProjectionOnto p = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (K.le_orthogonal_orthogonal hpK)
    rw [← h1]
    simp only [map_sub, h2, sub_zero]
  rw [e]
  change _ = ‖y - p‖ ^ 2
  have h3 : ⟪p, y - p⟫ = 0 := (Submodule.mem_orthogonal K _).1 hq _ hpK
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, h3, sub_zero, inner_sub_right,
    real_inner_self_eq_norm_sq, vv, hp, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, bv, real_inner_comm (cv Z i) y]; ring

lemma vv_ne (h : (Matrix.gram ℝ Z).det ≠ 0) (hy : y ∉ Submodule.span ℝ (Set.range Z)) :
    vv y Z ≠ 0 := by
  rw [vv_eq h]
  intro h0
  have h1 : (Submodule.span ℝ (Set.range Z))ᗮ.orthogonalProjectionOnto y = 0 := norm_eq_zero.1 (by simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] using h0)
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h1
  exact hy h1

lemma finrank_perp (h : (Matrix.gram ℝ Z).det ≠ 0) :
    finrank ℝ (Submodule.span ℝ (Set.range Z))ᗮ = finrank ℝ H - m := by
  have h1 := finrank_span_eq_card (Matrix.linearIndependent_of_det_gram_ne_zero h)
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range Z))
  simp only [Fintype.card_fin] at h1
  omega

lemma span_ne_top (h : (Matrix.gram ℝ Z).det ≠ 0) (hm : m < finrank ℝ H) :
    Submodule.span ℝ (Set.range Z) ≠ ⊤ := by
  intro h0
  have h1 := finrank_span_eq_card (Matrix.linearIndependent_of_det_gram_ne_zero h)
  rw [h0, finrank_top] at h1
  simp at h1; omega

variable [MeasurableSpace H] [BorelSpace H]

lemma cont_gram {n : ℕ} : Continuous (fun Y : Fin n → H => Matrix.gram ℝ Y) := by
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.gram_apply]
  fun_prop

lemma meas_S {n : ℕ} (i j : Fin n) : Measurable (fun Y : Fin n → H => S Y i j) := by
  have h1 : (fun Y : Fin n → H => S Y i j) =
      fun Y => ((Matrix.gram ℝ Y).det)⁻¹ * (Matrix.gram ℝ Y).adjugate i j := by
    ext Y; rw [S, Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [h1]
  exact (cont_gram.matrix_det.measurable.inv).mul
    ((cont_gram.matrix_adjugate).matrix_elem i j).measurable

lemma meas_det {n : ℕ} : MeasurableSet {Y : Fin n → H | (Matrix.gram ℝ Y).det ≠ 0} :=
  (cont_gram.matrix_det.measurable) (measurableSet_singleton 0).compl

/-- the law of the design -/
noncomputable def nu (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] (n : ℕ) : Measure (Fin n → H) :=
  Measure.pi fun _ => stdGaussian H

instance (n : ℕ) : IsProbabilityMeasure (nu H n) := by unfold nu; infer_instance

lemma mp_cons (m : ℕ) : MeasurePreserving
    (fun z : H × (Fin m → H) => (Fin.cons z.1 z.2 : Fin (m+1) → H))
    ((stdGaussian H).prod (nu H m)) (nu H (m+1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => stdGaussian H) 0).symm
  have e : (fun z : H × (Fin m → H) => (Fin.cons z.1 z.2 : Fin (m+1) → H)) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => H) 0).symm := by
    funext z; exact (Fin.insertNth_zero' _ _).symm
  rw [e]; exact h

lemma ae_det {n : ℕ} (hn : n ≤ finrank ℝ H) : ∀ᵐ Y ∂(nu H n), (Matrix.gram ℝ Y).det ≠ 0 := by
  induction n with
  | zero => exact .of_forall fun Y => by simp
  | succ m ih =>
    have ih := ih (by omega)
    rw [← (mp_cons (H := H) m).map_eq, ae_map_iff (mp_cons m).measurable.aemeasurable meas_det]
    have hs : MeasurableSet {z : H × (Fin m → H) | (Matrix.gram ℝ (Fin.cons z.1 z.2 : Fin (m+1) → H)).det ≠ 0} :=
      (mp_cons (H := H) m).measurable meas_det
    rw [ae_iff]
    change ((stdGaussian H).prod (nu H m)) ({z : H × (Fin m → H) | (Matrix.gram ℝ (Fin.cons z.1 z.2 : Fin (m+1) → H)).det ≠ 0}ᶜ) = 0
    rw [Measure.prod_apply_symm hs.compl, lintegral_eq_zero_iff']
    · filter_upwards [ih] with Z hZ
      have h1 := std_ae_notMem _ (span_ne_top hZ (by omega))
      refine measure_mono_null ?_ (ae_iff.1 h1)
      intro y hy hy'
      exact hy (det_cons hZ (vv_ne hZ hy'))
    · exact (measurable_measure_prodMk_right hs.compl).aemeasurable

end fin
end EoA
end chunkC

section chunkD
open MeasureTheory ProbabilityTheory Matrix Module
open scoped RealInnerProductSpace

namespace EoA

section psd
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma S_psd (Y : Fin n → H) : (S Y).PosSemidef := (Matrix.posSemidef_gram ℝ Y).inv

lemma psd_diag {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) (i : Fin n) : 0 ≤ A i i :=
  h.diag_nonneg

lemma psd_tr1 {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) : 0 ≤ tr1 A :=
  Finset.sum_nonneg fun i _ => psd_diag h i

lemma tr2_nn (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ tr2 A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma qq_nn (b : Fin n → ℝ) : 0 ≤ qq b := Finset.sum_nonneg fun i _ => sq_nonneg _

lemma ww_eq (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : ww A b = b ⬝ᵥ (A *ᵥ b) := by
  simp only [ww, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma psd_ww {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) (b : Fin n → ℝ) : 0 ≤ ww A b := by
  rw [ww_eq]; simpa using h.dotProduct_mulVec_nonneg b
end psd

instance matMeas {n : ℕ} : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℝ))

lemma meas_entry {n : ℕ} (i j : Fin n) : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply (X := fun _ : Fin n => Fin n → ℝ) i)

section cond
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {m : ℕ} {Z : Fin m → H}

lemma cond_qq (h : (Matrix.gram ℝ Z).det ≠ 0) :
    HI (stdGaussian H) (fun y => qq (bv y Z)) (tr1 (S Z)) := by
  have := HI.sum (μ := stdGaussian H) Finset.univ
    (f := fun i y => ⟪cv Z i, y⟫ * ⟪cv Z i, y⟫) (a := fun i => ⟪cv Z i, cv Z i⟫)
    (fun i _ => std_inner_two _ _)
  refine this.congr (.of_forall fun y => ?_) ?_
  · simp only [qq, bv]; exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [cv_cv h, tr1]

lemma cond_ww (h : (Matrix.gram ℝ Z).det ≠ 0) :
    HI (stdGaussian H) (fun y => ww (S Z) (bv y Z)) (tr2 (S Z)) := by
  have := HI.sum (μ := stdGaussian H) Finset.univ
    (f := fun i y => ∑ j, S Z i j * (⟪cv Z i, y⟫ * ⟪cv Z j, y⟫)) (a := fun i => ∑ j, S Z i j * ⟪cv Z i, cv Z j⟫)
    (fun i _ => HI.sum _ fun j _ => (std_inner_two _ _).cmul _)
  refine this.congr (.of_forall fun y => rfl) ?_
  simp only [cv_cv h, tr2, sq]

lemma cond_qq2 (h : (Matrix.gram ℝ Z).det ≠ 0) :
    HI (stdGaussian H) (fun y => qq (bv y Z) ^ 2) (tr1 (S Z) ^ 2 + 2 * tr2 (S Z)) := by
  have := HI.sum (μ := stdGaussian H) Finset.univ
    (f := fun i y => ∑ j, ⟪cv Z i, y⟫ ^ 2 * ⟪cv Z j, y⟫ ^ 2)
    (a := fun i => ∑ j, (‖cv Z i‖ ^ 2 * ‖cv Z j‖ ^ 2 + 2 * ⟪cv Z i, cv Z j⟫ ^ 2))
    (fun i _ => HI.sum _ fun j _ => std_inner_sq_sq _ _)
  refine this.congr (.of_forall fun y => (qq_sq _).symm) ?_
  have e : tr1 (S Z) ^ 2 = ∑ i, ∑ j, S Z i i * S Z j j := by rw [tr1, sq, Finset.sum_mul_sum]
  rw [e]
  simp only [cv_cv h, cv_norm h, tr2, Finset.sum_add_distrib, Finset.mul_sum]

/-- residual powers times functions of the coefficients -/
lemma cond_res (h : (Matrix.gram ℝ Z).det ≠ 0) {g : (Fin m → ℝ) → ℝ} (hg : Measurable g) {c : ℝ}
    (hh : HI (stdGaussian H) (fun y => g (bv y Z)) c) {k : ℕ} (hk : 2 * k + m < finrank ℝ H) :
    HI (stdGaussian H) (fun y => (vv y Z)⁻¹ ^ k * g (bv y Z)) (al (finrank ℝ H - m) k * c) := by
  have := std_resid (Submodule.span ℝ (Set.range Z)) (cv Z) cv_mem hg hh (k := k)
    (by rw [finrank_perp h]; omega)
  rw [finrank_perp h] at this
  refine this.congr (.of_forall fun y => ?_) rfl
  simp only [vv_eq h]; rfl

lemma meas_qq : Measurable (fun b : Fin m → ℝ => qq b) := by unfold qq; fun_prop
lemma meas_ww (A : Matrix (Fin m) (Fin m) ℝ) : Measurable (fun b : Fin m → ℝ => ww A b) := by
  unfold ww; fun_prop

variable {p : ℕ}

lemma c1 (h : (Matrix.gram ℝ Z).det ≠ 0) {k : ℕ} (hk : 2 * k + m < finrank ℝ H) :
    HI (stdGaussian H) (fun y => (vv y Z)⁻¹ ^ k * (1 + qq (bv y Z)))
      (al (finrank ℝ H - m) k * (1 + tr1 (S Z))) :=
  cond_res h (g := fun b => 1 + qq b) (meas_qq.const_add 1) ((HI.const 1).add (cond_qq h)) hk

lemma c2 (h : (Matrix.gram ℝ Z).det ≠ 0) {k : ℕ} (hk : 2 * k + m < finrank ℝ H) :
    HI (stdGaussian H) (fun y => (vv y Z)⁻¹ ^ k * (1 + qq (bv y Z)) ^ 2)
      (al (finrank ℝ H - m) k * (1 + 2 * tr1 (S Z) + (tr1 (S Z) ^ 2 + 2 * tr2 (S Z)))) :=
  cond_res h (g := fun b => (1 + qq b) ^ 2) ((meas_qq.const_add 1).pow_const 2)
    ((((HI.const 1).add ((cond_qq h).cmul 2)).add (cond_qq2 h)).congr
      (.of_forall fun y => by ring) rfl) hk

lemma c3 (h : (Matrix.gram ℝ Z).det ≠ 0) {k : ℕ} (hk : 2 * k + m < finrank ℝ H) :
    HI (stdGaussian H) (fun y => (vv y Z)⁻¹ ^ k * ww (S Z) (bv y Z))
      (al (finrank ℝ H - m) k * tr2 (S Z)) :=
  cond_res h (g := fun b => ww (S Z) b) (meas_ww _) (cond_ww h) hk

lemma c0 (h : (Matrix.gram ℝ Z).det ≠ 0) {k : ℕ} (hk : 2 * k + m < finrank ℝ H) :
    HI (stdGaussian H) (fun y => (vv y Z)⁻¹ ^ k) (al (finrank ℝ H - m) k) :=
  (cond_res h (g := fun _ => 1) measurable_const (HI.const 1) hk).congr
    (.of_forall fun y => by simp) (by simp)

lemma meas_S' {n : ℕ} : Measurable (fun Y : Fin n → H => S Y) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => meas_S i j

/-- one step of the recursion -/
lemma step {f : Matrix (Fin (m+1)) (Fin (m+1)) ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ A, A.PosSemidef → 0 ≤ f A) (hm : m + 1 ≤ finrank ℝ H) {g : (Fin m → H) → ℝ} {c : ℝ}
    (h1 : ∀ Z : Fin m → H, (Matrix.gram ℝ Z).det ≠ 0 →
      HI (stdGaussian H) (fun y => f (R (vv y Z) (bv y Z) (S Z))) (g Z))
    (h2 : HI (nu H m) g c) : HI (nu H (m+1)) (fun Y => f (S Y)) c := by
  refine HI.of_comp (mp_cons m) (hf.comp meas_S').aestronglyMeasurable ?_
  refine HI.prod ((hf.comp meas_S').comp (mp_cons m).measurable).aestronglyMeasurable
    (fun z => h0 _ (S_psd _)) ?_ h2
  filter_upwards [ae_det (H := H) (n := m) (by omega)] with Z hZ
  refine (h1 Z hZ).congr ?_ rfl
  filter_upwards [std_ae_notMem _ (span_ne_top hZ (by omega))] with y hy
  change _ = f (S (Fin.cons y Z : Fin (m+1) → H))
  rw [S_cons hZ (vv_ne hZ hy)]

lemma meas_tr1 {n : ℕ} : Measurable (tr1 : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
  Finset.measurable_sum _ fun i _ => meas_entry i i
lemma meas_tr2 {n : ℕ} : Measurable (tr2 : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (meas_entry i j).pow_const 2

noncomputable def Af (p m : ℝ) : ℝ := m / (p - m - 1)
noncomputable def Bf (p m : ℝ) : ℝ := m * (m * (p - m - 2) + 2) / ((p - m) * (p - m - 1) * (p - m - 3))
noncomputable def Cf (p m : ℝ) : ℝ := m * (p - 1) / ((p - m) * (p - m - 1) * (p - m - 3))

lemma al1 {p m : ℕ} (h : m ≤ p) : al (p - m) 1 = 1 / ((p:ℝ) - m - 2) := by
  simp only [al, Nat.cast_sub h]; norm_num
lemma al2 {p m : ℕ} (h : m ≤ p) : al (p - m) 2 = 1 / (((p:ℝ) - m - 2) * ((p:ℝ) - m - 4)) := by
  simp only [al, Nat.cast_sub h]; norm_num; ring
lemma al3 {p m : ℕ} (h : m ≤ p) : al (p - m) 3 = 1 / (((p:ℝ) - m - 2) * ((p:ℝ) - m - 4) * ((p:ℝ) - m - 6)) := by
  simp only [al, Nat.cast_sub h]; norm_num; ring
lemma al4 {p m : ℕ} (h : m ≤ p) : al (p - m) 4 = 1 / (((p:ℝ) - m - 2) * ((p:ℝ) - m - 4) * ((p:ℝ) - m - 6) * ((p:ℝ) - m - 8)) := by
  simp only [al, Nat.cast_sub h]; norm_num; ring

theorem mom (m : ℕ) (hm : m + 4 ≤ finrank ℝ H) :
    HI (nu H m) (fun Y => tr1 (S Y)) (Af (finrank ℝ H) m) ∧
    HI (nu H m) (fun Y => tr1 (S Y) ^ 2) (Bf (finrank ℝ H) m) ∧
    HI (nu H m) (fun Y => tr2 (S Y)) (Cf (finrank ℝ H) m) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;>
    exact (HI.const 0).congr (.of_forall fun Y => by simp [tr1, tr2]) (by simp [Af, Bf, Cf])
  | succ m ih =>
    obtain ⟨hA, hB, hC⟩ := ih (by omega)
    set p := finrank ℝ H with hp
    have hpm : (m:ℝ) + 5 ≤ p := by exact_mod_cast hm
    have e1 : (p:ℝ) - m ≠ 0 := by intro h; linarith
    have e2 : (p:ℝ) - m - 1 ≠ 0 := by intro h; linarith
    have e3 : (p:ℝ) - m - 2 ≠ 0 := by intro h; linarith
    have e4 : (p:ℝ) - m - 3 ≠ 0 := by intro h; linarith
    have e5 : (p:ℝ) - m - 4 ≠ 0 := by intro h; linarith
    have e1' : (p:ℝ) - (m+1) ≠ 0 := by intro h; linarith
    have e2' : (p:ℝ) - (m+1) - 1 ≠ 0 := by intro h; linarith
    have e4' : (p:ℝ) - (m+1) - 3 ≠ 0 := by intro h; linarith
    have h1 := al1 (p := p) (m := m) (by omega)
    have h2 := al2 (p := p) (m := m) (by omega)
    have H1 : HI (nu H m) (fun Z => 1 + tr1 (S Z)) (1 + Af p m) := (HI.const 1).add hA
    have H2 : HI (nu H m) (fun Z => 1 + 2 * tr1 (S Z) + (tr1 (S Z) ^ 2 + 2 * tr2 (S Z)))
      (1 + 2 * Af p m + (Bf p m + 2 * Cf p m)) :=
        ((HI.const 1).add (hA.cmul 2)).add (hB.add (hC.cmul 2))
    refine ⟨?_, ?_, ?_⟩
    · refine (step meas_tr1 (fun A hA => psd_tr1 hA) (by omega)
        (g := fun Z => al (p - m) 1 * (1 + tr1 (S Z)) + tr1 (S Z)) (fun Z hZ => ?_)
        ((H1.cmul _).add hA)).congr (.of_forall fun _ => rfl) ?_
      · exact ((c1 hZ (k := 1) (by omega)).add (HI.const _)).congr
          (.of_forall fun y => by beta_reduce; rw [R_tr1]; ring) rfl
      · rw [h1]; simp only [Af]; push_cast; field_simp; ring
    · refine (step (meas_tr1.pow_const 2) (fun A hA => sq_nonneg _) (by omega)
        (g := fun Z => al (p - m) 2 * (1 + 2 * tr1 (S Z) + (tr1 (S Z) ^ 2 + 2 * tr2 (S Z)))
          + 2 * tr1 (S Z) * (al (p - m) 1 * (1 + tr1 (S Z))) + tr1 (S Z) ^ 2) (fun Z hZ => ?_)
        (c := al (p - m) 2 * (1 + 2 * Af p m + (Bf p m + 2 * Cf p m)) +
          2 * al (p - m) 1 * (Af p m + Bf p m) + Bf p m) ?_).congr (.of_forall fun _ => rfl) ?_
      · exact (((c2 hZ (k := 2) (by omega)).add ((c1 hZ (k := 1) (by omega)).cmul (2 * tr1 (S Z)))).add
          (HI.const _)).congr (.of_forall fun y => by beta_reduce; rw [R_tr1]; ring) rfl
      · exact (((H2.cmul _).add ((hA.add hB).cmul (2 * al (p - m) 1))).add hB).congr
          (.of_forall fun _ => by ring) rfl
      · rw [h1, h2]; simp only [Af, Bf, Cf]; push_cast; field_simp; ring
    · refine (step meas_tr2 (fun A hA => tr2_nn _) (by omega)
        (g := fun Z => al (p - m) 2 * (1 + 2 * tr1 (S Z) + (tr1 (S Z) ^ 2 + 2 * tr2 (S Z)))
          + 2 * (al (p - m) 1 * tr2 (S Z)) + tr2 (S Z)) (fun Z hZ => ?_)
        (((H2.cmul _).add ((hC.cmul _).cmul 2)).add hC)).congr (.of_forall fun _ => rfl) ?_
      · exact (((c2 hZ (k := 2) (by omega)).add ((c3 hZ (k := 1) (by omega)).cmul 2)).add
          (HI.const _)).congr (.of_forall fun y => by beta_reduce; rw [R_tr2]; ring) rfl
      · rw [h1, h2]; simp only [Af, Bf, Cf]; push_cast; field_simp; ring

/-- the nonnegative moments -/
theorem mom0 (m : ℕ) (hm : m + 9 ≤ finrank ℝ H) {p a1 a2 a3 a4 A B C : ℝ} (hp : p = finrank ℝ H)
    (h1 : a1 = 1 / (p - m - 2)) (h2 : a2 = 1 / ((p - m - 2) * (p - m - 4)))
    (h3 : a3 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6)))
    (h4 : a4 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6) * (p - m - 8)))
    (hA : A = Af p m) (hB : B = Bf p m) (hC : C = Cf p m) :
    HI (nu H (m+1)) (fun Y => S Y 0 0) a1 ∧
    HI (nu H (m+1)) (fun Y => S Y 0 0 ^ 2) a2 ∧
    HI (nu H (m+1)) (fun Y => qq (S Y 0)) (a2 * (1 + A)) ∧
    HI (nu H (m+1)) (fun Y => qq (S Y 0) ^ 2) (a4 * (1 + 2 * A + (B + 2 * C))) ∧
    HI (nu H (m+1)) (fun Y => S Y 0 0 * qq (S Y 0)) (a3 * (1 + A)) ∧
    HI (nu H (m+1)) (fun Y => S Y 0 0 * tr1 (S Y)) (a2 * (1 + A) + a1 * A) ∧
    HI (nu H (m+1)) (fun Y => qq (S Y 0) * tr1 (S Y)) (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * (A + B)) ∧
    HI (nu H (m+1)) (fun Y => ww (S Y) (S Y 0)) (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * C) := by
  obtain ⟨mA, mB, mC⟩ := mom (H := H) m (by omega)
  rw [← hp, ← hA] at mA
  rw [← hp, ← hB] at mB
  rw [← hp, ← hC] at mC
  rw [hp, ← al1 (by omega)] at h1
  rw [hp, ← al2 (by omega)] at h2
  rw [hp, ← al3 (by omega)] at h3
  rw [hp, ← al4 (by omega)] at h4
  have H1 : HI (nu H m) (fun Z => 1 + tr1 (S Z)) (1 + A) := (HI.const 1).add mA
  have H2 : HI (nu H m) (fun Z => 1 + 2 * tr1 (S Z) + (tr1 (S Z) ^ 2 + 2 * tr2 (S Z)))
    (1 + 2 * A + (B + 2 * C)) := ((HI.const 1).add (mA.cmul 2)).add (mB.add (mC.cmul 2))
  have hq : ∀ v b (S' : Matrix (Fin m) (Fin m) ℝ), qq (R v b S' 0) = v⁻¹ ^ 2 * (1 + qq b) := R_sq00
  have m00 : Measurable (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => A 0 0) := meas_entry 0 0
  have mq : Measurable (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => qq (A 0)) :=
    Finset.measurable_sum _ fun i _ => (meas_entry 0 i).pow_const 2
  have mw : Measurable (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => ww A (A 0)) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (meas_entry i j).mul ((meas_entry 0 i).mul (meas_entry 0 j))
  subst h1 h2 h3 h4
  have hm1 : m + 1 ≤ finrank ℝ H := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (step m00 (fun A hA => psd_diag hA 0) hm1 (fun Z hZ => ?_) (HI.const _))
    exact (c0 hZ (k := 1) (by omega)).congr (.of_forall fun y => by simp) rfl
  · refine (step (m00.pow_const 2) (fun A hA => sq_nonneg _) hm1 (fun Z hZ => ?_) (HI.const _))
    exact (c0 hZ (k := 2) (by omega)).congr (.of_forall fun y => by simp) rfl
  · refine (step mq (fun A hA => qq_nn _) hm1 (fun Z hZ => ?_) (H1.cmul _))
    exact (c1 hZ (k := 2) (by omega)).congr (.of_forall fun y => by simp only [hq]) rfl
  · refine (step (mq.pow_const 2) (fun A hA => sq_nonneg _) hm1 (fun Z hZ => ?_) (H2.cmul _))
    exact (c2 hZ (k := 4) (by omega)).congr (.of_forall fun y => by simp only [hq]; ring) rfl
  · refine (step (m00.mul mq) (fun A hA => mul_nonneg (psd_diag hA 0) (qq_nn _)) hm1 (fun Z hZ => ?_) (H1.cmul _))
    exact (c1 hZ (k := 3) (by omega)).congr (.of_forall fun y => by simp only [Pi.mul_apply, hq, R00]; ring) rfl
  · refine (step (m00.mul meas_tr1) (fun A hA => mul_nonneg (psd_diag hA 0) (psd_tr1 hA)) hm1 (fun Z hZ => ?_)
      ((H1.cmul _).add (mA.cmul _)))
    exact ((c1 hZ (k := 2) (by omega)).add ((c0 hZ (k := 1) (by omega)).cmul (tr1 (S Z)))).congr
      (.of_forall fun y => by simp only [Pi.mul_apply, R_tr1, R00]; ring) (by ring)
  · refine (step (mq.mul meas_tr1) (fun A hA => mul_nonneg (qq_nn _) (psd_tr1 hA)) hm1 (fun Z hZ => ?_)
      (g := fun Z => al (finrank ℝ H - m) 3 * (1 + 2 * tr1 (S Z) + (tr1 (S Z) ^ 2 + 2 * tr2 (S Z)))
        + al (finrank ℝ H - m) 2 * (tr1 (S Z) + tr1 (S Z) ^ 2))
      ((H2.cmul _).add ((mA.add mB).cmul _)))
    exact ((c2 hZ (k := 3) (by omega)).add ((c1 hZ (k := 2) (by omega)).cmul (tr1 (S Z)))).congr
      (.of_forall fun y => by simp only [Pi.mul_apply, hq, R_tr1]; ring) (by ring)
  · refine (step mw (fun A hA => psd_ww hA _) hm1 (fun Z hZ => ?_) ((H2.cmul _).add (mC.cmul _)))
    exact ((c2 hZ (k := 3) (by omega)).add (c3 hZ (k := 2) (by omega))).congr
      (.of_forall fun y => by simp only [R_cub00]) rfl

end cond
end EoA
end chunkD

section chunkE
open MeasureTheory ProbabilityTheory Matrix Module
open scoped RealInnerProductSpace

namespace EoA

section rot
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {n : ℕ}

/-- linear recombination of the rows -/
noncomputable def act (O : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → H) : Fin n → H := fun i => ∑ j, O i j • Y j

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
lemma gram_act (O : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → H) :
    Matrix.gram ℝ (act O Y) = O * Matrix.gram ℝ Y * Oᵀ := by
  ext i k
  simp only [Matrix.gram_apply, act, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
lemma S_act {O : Matrix (Fin n) (Fin n) ℝ} (hO : O * Oᵀ = 1) (Y : Fin n → H) :
    S (act O Y) = O * S Y * Oᵀ := by
  have h1 : O⁻¹ = Oᵀ := Matrix.inv_eq_right_inv hO
  have h2 : (Oᵀ)⁻¹ = O := Matrix.inv_eq_left_inv hO
  rw [S, gram_act, Matrix.mul_inv_rev, Matrix.mul_inv_rev, h1, h2, S, Matrix.mul_assoc]

lemma nu_act {O : Matrix (Fin n) (Fin n) ℝ} (hO : O * Oᵀ = 1) :
    MeasurePreserving (act O) (nu H n) (nu H n) := by
  have hm : Measurable (act O : (Fin n → H) → Fin n → H) := by unfold act; fun_prop
  refine ⟨hm, ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := nu H n) hm.aemeasurable
  refine (charFun_eq_pi_iff (E := fun _ : Fin n => H) (μ := fun _ => stdGaussian H)
    (ν := (nu H n).map (act O))).1 fun t => ?_
  have h0 := charFun_pi (E := fun _ : Fin n => H) (μ := fun _ => stdGaussian H)
    (WithLp.toLp 2 (act Oᵀ (WithLp.ofLp t)))
  have hm2 : Measurable (WithLp.toLp 2 : (Fin n → H) → PiLp 2 fun _ : Fin n => H) :=
    (MeasurableEquiv.toLp 2 (Fin n → H)).measurable
  have h1 : charFun (((nu H n).map (act O)).map (WithLp.toLp 2)) t =
      charFun ((nu H n).map (WithLp.toLp 2)) (WithLp.toLp 2 (act Oᵀ (WithLp.ofLp t))) := by
    rw [charFun_apply, charFun_apply, integral_map hm2.aemeasurable (by fun_prop),
      integral_map hm2.aemeasurable (by fun_prop), integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun Y => ?_)
    have : ∑ i, ⟪act O Y i, t i⟫ = ∑ i, ⟪Y i, act Oᵀ (WithLp.ofLp t) i⟫ := by
      simp only [act, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    simp only [PiLp.inner_apply]
    rw [this]
  rw [h1, nu, h0]
  simp only [charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  congr 1
  have h2 : ∑ i, ‖act Oᵀ (WithLp.ofLp t) i‖ ^ 2 = ∑ i, ‖t i‖ ^ 2 := by
    have h3 := congrArg Matrix.trace (gram_act Oᵀ (WithLp.ofLp t))
    rw [Matrix.trace_mul_comm, Matrix.transpose_transpose, ← Matrix.mul_assoc, hO, Matrix.one_mul] at h3
    simpa [Matrix.trace, Matrix.gram_apply] using h3
  exact_mod_cast h2

lemma HI_conj {F : Matrix (Fin n) (Fin n) ℝ → ℝ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : O * Oᵀ = 1) {c : ℝ}
    (h : HI (nu H n) (fun Y => F (S Y)) c) : HI (nu H n) (fun Y => F (O * S Y * Oᵀ)) c :=
  (h.comp (nu_act hO)).congr (.of_forall fun Y => by simp only [S_act hO]) rfl

lemma HI_perm {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (σ : Equiv.Perm (Fin n)) {c : ℝ}
    (h : HI (nu H n) (fun Y => F (S Y)) c) : HI (nu H n) (fun Y => F ((S Y).submatrix σ σ)) c := by
  have hO : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ id * ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ id)ᵀ = 1 := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  refine (HI_conj hO h).congr (.of_forall fun Y => ?_) rfl
  beta_reduce
  congr 1
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

/-- sign flips -/
def fl (i k : Fin n) : ℝ := if k = i then -1 else 1
lemma fl_self (i : Fin n) : fl i i = -1 := by simp [fl]
lemma fl_ne {i k : Fin n} (h : k ≠ i) : fl i k = 1 := by simp [fl, h]
lemma fl_sq (i k : Fin n) : fl i k * fl i k = 1 := by unfold fl; split_ifs <;> norm_num
def flp (i : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => fl i a * fl i b * A a b
@[simp] lemma flp_apply (i a b : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) : flp i A a b = fl i a * fl i b * A a b := rfl

lemma HI_flip {F G : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : Measurable F) (i : Fin n)
    (hodd : ∀ A, F (flp i A) = - F A) {c : ℝ} (hG : HI (nu H n) (fun Y => G (S Y)) c)
    (hb : ∀ Y : Fin n → H, |F (S Y)| ≤ G (S Y)) : HI (nu H n) (fun Y => F (S Y)) 0 := by
  have hI : Integrable (fun Y => F (S Y)) (nu H n) :=
    hG.1.mono' (hF.comp meas_S').aestronglyMeasurable (.of_forall fun Y => hb Y)
  have hO : (Matrix.diagonal (fl i)) * (Matrix.diagonal (fl i))ᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    simp only [fl_sq, Matrix.diagonal_one]
  have h1 := (HI_conj hO ⟨hI, rfl⟩).2
  have h2 : ∀ Y : Fin n → H, F (Matrix.diagonal (fl i) * S Y * (Matrix.diagonal (fl i))ᵀ) = - F (S Y) := by
    intro Y
    rw [← hodd]; congr 1
    ext a b
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, flp_apply]; ring
  simp_rw [h2, integral_neg] at h1
  exact ⟨hI, by linarith⟩

end rot

section signed
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {m : ℕ}

lemma le_qq {n : ℕ} (b : Fin n → ℝ) (i : Fin n) : b i ^ 2 ≤ qq b :=
  Finset.single_le_sum (f := fun i => b i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
lemma qq_le_tr2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : qq (A i) ≤ tr2 A :=
  Finset.single_le_sum (f := fun i => qq (A i)) (fun i _ => qq_nn _) (Finset.mem_univ i)
lemma abs_le1 (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
lemma abs_mul_le1 (x y : ℝ) : |x * y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

lemma flp_qq {n : ℕ} (i j : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) : qq (flp i A j) = qq (A j) := by
  simp only [qq, flp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc _ = (fl i j * fl i j) * (fl i k * fl i k) * A j k ^ 2 := by ring
    _ = _ := by rw [fl_sq, fl_sq]; ring
lemma flp_tr1 {n : ℕ} (i : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) : tr1 (flp i A) = tr1 A := by
  simp only [tr1, flp_apply, fl_sq, one_mul]

lemma m_qq {n : ℕ} (i : Fin n) : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ => qq (A i)) :=
  Finset.measurable_sum _ fun j _ => (meas_entry i j).pow_const 2

theorem mom1 (m : ℕ) (hm : m + 9 ≤ finrank ℝ H) {p a1 a2 a3 a4 A B C B' C' : ℝ} (hp : p = finrank ℝ H)
    (h1 : a1 = 1 / (p - m - 2)) (h2 : a2 = 1 / ((p - m - 2) * (p - m - 4)))
    (h3 : a3 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6)))
    (h4 : a4 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6) * (p - m - 8)))
    (hA : A = Af p m) (hB : B = Bf p m) (hC : C = Cf p m)
    (hB' : B' = Bf p (m+1)) (hC' : C' = Cf p (m+1)) (e : Fin (m+1) → ℝ) :
    HI (nu H (m+1)) (fun Y => ∑ i, e i * S Y 0 i) (e 0 * a1) ∧
    HI (nu H (m+1)) (fun Y => (∑ i, e i * S Y 0 i) * qq (S Y 0)) (e 0 * (a3 * (1 + A))) ∧
    HI (nu H (m+1)) (fun Y => (∑ i, e i * S Y 0 i) * tr1 (S Y)) (e 0 * (a2 * (1 + A) + a1 * A)) ∧
    HI (nu H (m+1)) (fun Y => (∑ i, e i * S Y 0 i) ^ 2)
      (a2 * (e 0 ^ 2 + (qq e - e 0 ^ 2) / (p - m - 1))) ∧
    HI (nu H (m+1)) (fun Y => ww (S Y) e) (qq e * a1) ∧
    HI (nu H (m+1)) (fun Y => ∑ i, e i * ∑ j, S Y 0 j * S Y j i) (e 0 * (a2 * (1 + A))) := by
  obtain ⟨M1, M2, M3, M4, M5, M6, M7, M8⟩ := mom0 (H := H) m hm hp h1 h2 h3 h4 hA hB hC
  obtain ⟨-, N2, N3⟩ := mom (H := H) (m+1) (by omega)
  push_cast at N2 N3
  rw [← hp, ← hB'] at N2
  rw [← hp, ← hC'] at N3
  have ite_sum : ∀ c : ℝ, ∑ i : Fin (m+1), e i * (if i = 0 then c else 0) = e 0 * c := by
    intro c; simp
  have q1 : HI (nu H (m+1)) (fun Y => 1 + qq (S Y 0)) _ := (HI.const 1).add M3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (HI.sum Finset.univ (f := fun i Y => e i * S Y 0 i)
      (a := fun i => e i * (if i = 0 then a1 else 0)) fun i _ => HI.cmul ?_ _).congr
      (.of_forall fun _ => rfl) (ite_sum _)
    by_cases hi : i = 0
    · subst hi; simpa using M1
    · rw [if_neg hi]
      refine HI_flip (F := fun A => A 0 i) (G := fun A => 1 + qq (A 0)) (meas_entry 0 i) i
        (fun A => by simp [fl_self, fl_ne (Ne.symm hi)]) q1 fun Y => ?_
      exact (abs_le1 _).trans (by linarith [le_qq (S Y 0) i])
  · refine (HI.sum Finset.univ (f := fun i Y => e i * (S Y 0 i * qq (S Y 0)))
      (a := fun i => e i * (if i = 0 then a3 * (1 + A) else 0)) fun i _ => HI.cmul ?_ _).congr
      (.of_forall fun _ => by simp only [Finset.sum_mul, mul_assoc]) (ite_sum _)
    by_cases hi : i = 0
    · subst hi; simpa using M5
    · rw [if_neg hi]
      refine HI_flip (F := fun A => A 0 i * qq (A 0)) (G := fun A => qq (A 0) + qq (A 0) ^ 2)
        ((meas_entry 0 i).mul (m_qq 0)) i
        (fun A => by simp [flp_qq, fl_self, fl_ne (Ne.symm hi)]) (M3.add M4) fun Y => ?_
      have hq := qq_nn (S Y 0)
      rw [abs_mul, abs_of_nonneg hq]
      nlinarith [abs_le1 (S Y 0 i), le_qq (S Y 0) i, mul_le_mul_of_nonneg_right ((abs_le1 (S Y 0 i)).trans (add_le_add_right (le_qq (S Y 0) i) 1)) hq]
  · refine (HI.sum Finset.univ (f := fun i Y => e i * (S Y 0 i * tr1 (S Y)))
      (a := fun i => e i * (if i = 0 then a2 * (1 + A) + a1 * A else 0)) fun i _ => HI.cmul ?_ _).congr
      (.of_forall fun _ => by simp only [Finset.sum_mul, mul_assoc]) (ite_sum _)
    by_cases hi : i = 0
    · subst hi; simpa using M6
    · rw [if_neg hi]
      refine HI_flip (F := fun A => A 0 i * tr1 A) (G := fun A => qq (A 0) + tr1 A ^ 2)
        ((meas_entry 0 i).mul meas_tr1) i
        (fun A => by simp [flp_tr1, fl_self, fl_ne (Ne.symm hi)]) (M3.add N2) fun Y => ?_
      exact (abs_mul_le1 _ _).trans (by linarith [le_qq (S Y 0) i])
  · -- second moments of a row
    have hpm : (m:ℝ) + 9 ≤ p := by rw [hp]; exact_mod_cast hm
    have e2 : p - m - 1 ≠ 0 := by intro h; linarith
    set c : ℝ := a2 / (p - m - 1) with hc
    have hrow : ∀ i : Fin (m+1), i ≠ 0 → HI (nu H (m+1)) (fun Y => S Y 0 i ^ 2) c := by
      intro i hi
      have hint : ∀ k : Fin (m+1), Integrable (fun Y => S Y 0 k ^ 2) (nu H (m+1)) := fun k =>
        M3.1.mono' (((meas_entry 0 k).comp meas_S').pow_const 2).aestronglyMeasurable
          (.of_forall fun Y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact le_qq (S Y 0) k)
      refine ⟨hint i, ?_⟩
      have hsame : ∀ k : Fin (m+1), k ≠ 0 → ∫ Y, S Y 0 k ^ 2 ∂(nu H (m+1)) = ∫ Y, S Y 0 i ^ 2 ∂(nu H (m+1)) := by
        intro k hk
        have := (HI_perm (F := fun A => A 0 i ^ 2) (Equiv.swap i k) ⟨hint i, rfl⟩).2
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hk)] using this
      have hsum := M3.2
      simp only [qq] at hsum
      rw [integral_finsetSum _ fun k _ => hint k, Fin.sum_univ_succ, M2.2,
        Finset.sum_congr rfl fun k _ => hsame k.succ (Fin.succ_ne_zero k)] at hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hm0 : (m:ℝ) ≠ 0 := by
        rintro h0
        have : m = 0 := by exact_mod_cast h0
        subst this
        exact hi (Fin.fin_one_eq_zero i)
      have : (m:ℝ) * ∫ Y, S Y 0 i ^ 2 ∂(nu H (m+1)) = a2 * A := by linarith
      rw [hA, Af] at this
      rw [hc]; field_simp at this ⊢
      linarith
    refine (HI.sum Finset.univ (f := fun i Y => ∑ j, e i * e j * (S Y 0 i * S Y 0 j))
      (a := fun i => ∑ j, e i * e j * (if i = j then (if i = 0 then a2 else c) else 0))
      fun i _ => HI.sum _ fun j _ => HI.cmul ?_ _).congr
      (.of_forall fun Y => ?_) ?_
    · by_cases hij : i = j
      · subst hij; rw [if_pos rfl]
        by_cases hi : i = 0
        · subst hi; simpa [sq] using M2
        · simpa [hi, sq] using hrow i hi
      · rw [if_neg hij]
        have hb : ∀ Y : Fin (m+1) → H, |S Y 0 i * S Y 0 j| ≤ 2 * qq (S Y 0) := fun Y =>
          (abs_mul_le1 _ _).trans (by linarith [le_qq (S Y 0) i, le_qq (S Y 0) j])
        have hmeas : Measurable (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => A 0 i * A 0 j) :=
          (meas_entry 0 i).mul (meas_entry 0 j)
        by_cases hi : i = 0
        · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
          refine HI_flip (F := fun A => A 0 i * A 0 j) (G := fun A => 2 * qq (A 0)) hmeas j
            (fun A => ?_) (M3.cmul 2) hb
          simp [fl_self, fl_ne (Ne.symm hj), fl_ne hij]
        · refine HI_flip (F := fun A => A 0 i * A 0 j) (G := fun A => 2 * qq (A 0)) hmeas i
            (fun A => ?_) (M3.cmul 2) hb
          simp [fl_self, fl_ne (Ne.symm hi), fl_ne (Ne.symm hij)]
    · beta_reduce
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Fin.sum_univ_succ, qq, Fin.sum_univ_succ, hc]
      simp only [Fin.succ_ne_zero, if_true, if_false, add_sub_cancel_left]
      have : ∑ i : Fin m, e i.succ * e i.succ * (a2 / (p - m - 1)) = (∑ i : Fin m, e i.succ ^ 2) * (a2 / (p - m - 1)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
  · refine (HI.sum Finset.univ (f := fun i Y => ∑ j, e i * e j * S Y i j)
      (a := fun i => ∑ j, e i * e j * (if i = j then a1 else 0))
      fun i _ => HI.sum _ fun j _ => HI.cmul ?_ _).congr
      (.of_forall fun Y => ?_) ?_
    · by_cases hij : i = j
      · subst hij; rw [if_pos rfl]
        have := HI_perm (F := fun A => A 0 0) (Equiv.swap 0 i) M1
        simpa [Matrix.submatrix_apply] using this
      · rw [if_neg hij]
        refine HI_flip (F := fun A => A i j) (G := fun A => 1 + tr2 A) (meas_entry i j) i
          (fun A => by simp [fl_self, fl_ne (Ne.symm hij)]) ((HI.const 1).add N3) fun Y => ?_
        exact (abs_le1 _).trans (by linarith [le_qq (S Y i) j, qq_le_tr2 (S Y) i])
    · simp only [ww]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, qq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  · refine (HI.sum Finset.univ (f := fun i Y => e i * ∑ j, S Y 0 j * S Y j i)
      (a := fun i => e i * (if i = 0 then a2 * (1 + A) else 0)) fun i _ => HI.cmul ?_ _).congr
      (.of_forall fun _ => rfl) (ite_sum _)
    by_cases hi : i = 0
    · subst hi; rw [if_pos rfl]
      refine M3.congr (.of_forall fun Y => ?_) rfl
      simp only [qq]
      exact Finset.sum_congr rfl fun j _ => by rw [S_symm' Y j 0]; ring
    · rw [if_neg hi]
      refine HI_flip (F := fun A => ∑ j, A 0 j * A j i) (G := fun A => qq (A 0) + tr2 A)
        (Finset.measurable_sum _ fun j _ => (meas_entry 0 j).mul (meas_entry j i)) i
        (fun A => ?_) (M3.add N3) fun Y => ?_
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [flp_apply, fl_self, fl_ne (Ne.symm hi)]
        calc _ = -(fl i j * fl i j) * (A 0 j * A j i) := by ring
          _ = _ := by rw [fl_sq]; ring
      · refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j _ => abs_mul_le1 _ _).trans ?_)
        rw [Finset.sum_add_distrib]
        exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => le_qq (S Y j) i)

end signed
end EoA
end chunkE

section chunkF
open MeasureTheory ProbabilityTheory Matrix Module
open scoped RealInnerProductSpace

namespace EoA

/-- conditional mean -/
noncomputable def F1 {n : ℕ} (c s γ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (y e : Fin n → ℝ) : ℝ :=
  c * (e ⬝ᵥ (A *ᵥ y)) - γ / 2 * (c ^ 2 * (y ⬝ᵥ ((A * A) *ᵥ y)) + s ^ 2 * trace A)
/-- conditional variance -/
noncomputable def F2 {n : ℕ} (c s γ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (y e : Fin n → ℝ) : ℝ :=
  s ^ 2 * (e ⬝ᵥ (A *ᵥ e) - 2 * γ * c * (e ⬝ᵥ ((A * A) *ᵥ y)) + γ ^ 2 * c ^ 2 * (y ⬝ᵥ ((A * A * A) *ᵥ y)))
    + γ ^ 2 / 2 * s ^ 4 * trace (A * A)

section alg2
variable {n : ℕ}

lemma dot_conj {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) (A : Matrix (Fin n) (Fin n) ℝ)
    (e y : Fin n → ℝ) : (O *ᵥ e) ⬝ᵥ ((O * A * Oᵀ) *ᵥ (O *ᵥ y)) = e ⬝ᵥ (A *ᵥ y) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hO, Matrix.mul_one, Matrix.dotProduct_mulVec,
    Matrix.vecMul_mulVec, ← Matrix.mul_assoc, hO, Matrix.one_mul, ← Matrix.dotProduct_mulVec]

lemma conj_mul {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) (A B : Matrix (Fin n) (Fin n) ℝ) :
    (O * A * Oᵀ) * (O * B * Oᵀ) = O * (A * B) * Oᵀ := by
  calc _ = O * A * (Oᵀ * O) * B * Oᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hO, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma tr_conj {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) (A : Matrix (Fin n) (Fin n) ℝ) :
    trace (O * A * Oᵀ) = trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hO, Matrix.one_mul]

lemma F1_conj {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) (c s γ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (y e : Fin n → ℝ) : F1 c s γ (O * A * Oᵀ) (O *ᵥ y) (O *ᵥ e) = F1 c s γ A y e := by
  simp only [F1, conj_mul hO, dot_conj hO, tr_conj hO]

lemma F2_conj {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) (c s γ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (y e : Fin n → ℝ) : F2 c s γ (O * A * Oᵀ) (O *ᵥ y) (O *ᵥ e) = F2 c s γ A y e := by
  simp only [F2, conj_mul hO, dot_conj hO, tr_conj hO]

lemma dot_eq_ww (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) : e ⬝ᵥ (A *ᵥ e) = ww A e := (ww_eq A e).symm

lemma tr_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) : trace (A * A) = tr2 A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tr2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show A j i = A i j from congrFun (congrFun hA i) j]; ring

lemma single_col (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hA : Aᵀ = A) (ρ : ℝ) (i : Fin (n+1)) :
    (A *ᵥ (Pi.single 0 ρ)) i = ρ * A 0 i := by
  rw [Matrix.mulVec_single]
  rw [show A 0 i = A i 0 from congrFun (congrFun hA i) 0]
  simp [mul_comm]

lemma single_e1 {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hA : Aᵀ = A) (ρ : ℝ) (e : Fin (n+1) → ℝ) :
    e ⬝ᵥ (A *ᵥ (Pi.single 0 ρ)) = ρ * ∑ i, e i * A 0 i := by
  simp only [dotProduct, single_col A hA, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sq_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) : (A * A)ᵀ = A * A := by
  rw [Matrix.transpose_mul, hA]

lemma single_b {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hA : Aᵀ = A) (ρ : ℝ) :
    (Pi.single 0 ρ) ⬝ᵥ ((A * A) *ᵥ (Pi.single 0 ρ)) = ρ ^ 2 * qq (A 0) := by
  rw [single_dotProduct, single_col _ (sq_symm hA), Matrix.mul_apply, qq]
  rw [Finset.sum_congr rfl fun j _ => show A 0 j * A j 0 = A 0 j ^ 2 by
    rw [show A j 0 = A 0 j from congrFun (congrFun hA 0) j]; ring]
  ring

lemma single_e2 {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hA : Aᵀ = A) (ρ : ℝ) (e : Fin (n+1) → ℝ) :
    e ⬝ᵥ ((A * A) *ᵥ (Pi.single 0 ρ)) = ρ * ∑ i, e i * ∑ j, A 0 j * A j i := by
  rw [single_e1 (sq_symm hA)]; simp only [Matrix.mul_apply]

lemma single_e3 {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hA : Aᵀ = A) (ρ : ℝ) :
    (Pi.single 0 ρ) ⬝ᵥ ((A * A * A) *ᵥ (Pi.single 0 ρ)) = ρ ^ 2 * ww A (A 0) := by
  have h3 : (A * A * A)ᵀ = A * A * A := by rw [Matrix.transpose_mul, sq_symm hA, hA, Matrix.mul_assoc]
  rw [single_dotProduct, single_col _ h3, Matrix.mul_apply, ww]
  have : ∑ j, (A * A) 0 j * A j 0 = ∑ i, ∑ j, A i j * (A 0 i * A 0 j) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show A j 0 = A 0 j from congrFun (congrFun hA 0) j]; ring
  rw [this]; ring

lemma exists_rot (y : Fin (n+1) → ℝ) : ∃ (O : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (ρ : ℝ),
    O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧ O *ᵥ y = Pi.single 0 ρ := by
  have key : ∃ (b : OrthonormalBasis (Fin (n+1)) ℝ (EuclideanSpace ℝ (Fin (n+1)))) (ρ : ℝ), (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n+1))) = ρ • b 0 := by
    by_cases hy : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n+1))) = 0
    · exact ⟨EuclideanSpace.basisFun _ ℝ, 0, by rw [hy, zero_smul]⟩
    · have hv : Orthonormal ℝ (({0} : Set (Fin (n+1))).restrict
          (fun _ => (‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n+1)))‖⁻¹ • (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n+1)))))) := by
        refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
        change ‖(‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n+1)))‖⁻¹ • (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n+1))))‖ = 1
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)
      obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
      refine ⟨b, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n+1)))‖, ?_⟩
      rw [hb 0 (Set.mem_singleton 0), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
  obtain ⟨b, ρ, hb⟩ := key
  have hin : ∀ (i : Fin (n+1)) (x : EuclideanSpace ℝ (Fin (n+1))), ⟪b i, x⟫ = ∑ k, b i k * x k := by
    intro i x
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  set O : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => b i j with hO
  have h1 : O * Oᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 b.orthonormal i j, hin]
    rfl
  refine ⟨O, ρ, h1, mul_eq_one_comm.1 h1, ?_⟩
  ext i
  have h2 := orthonormal_iff_ite.1 b.orthonormal i 0
  have h3 : ⟪b i, (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n+1)))⟫ = ρ * (if i = 0 then 1 else 0) := by
    rw [hb, real_inner_smul_right, h2]
  rw [Pi.single_apply, show (if i = 0 then ρ else 0) = ρ * (if i = 0 then 1 else 0) by split_ifs <;> simp, ← h3, hin]
  rfl
end alg2

section comb
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem EY (m : ℕ) (hm : m + 9 ≤ finrank ℝ H) {p a1 a2 a3 a4 A B C A' B' C' : ℝ} (hp : p = finrank ℝ H)
    (h1 : a1 = 1 / (p - m - 2)) (h2 : a2 = 1 / ((p - m - 2) * (p - m - 4)))
    (h3 : a3 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6)))
    (h4 : a4 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6) * (p - m - 8)))
    (hA : A = Af p m) (hB : B = Bf p m) (hC : C = Cf p m)
    (hA' : A' = Af p (m+1)) (hB' : B' = Bf p (m+1)) (hC' : C' = Cf p (m+1))
    (c s γ : ℝ) (y e : Fin (m+1) → ℝ) :
    HI (nu H (m+1)) (fun Y => F1 c s γ (S Y) y e)
      (c * ((e ⬝ᵥ y) * a1) - γ / 2 * (c ^ 2 * ((y ⬝ᵥ y) * (a2 * (1 + A))) + s ^ 2 * A')) ∧
    HI (nu H (m+1)) (fun Y => F1 c s γ (S Y) y e ^ 2 + F2 c s γ (S Y) y e)
      (c ^ 2 * (a2 * ((e ⬝ᵥ y) ^ 2 + ((e ⬝ᵥ e) * (y ⬝ᵥ y) - (e ⬝ᵥ y) ^ 2) / (p - m - 1)))
        + γ ^ 2 / 4 * (c ^ 4 * ((y ⬝ᵥ y) ^ 2 * (a4 * (1 + 2 * A + (B + 2 * C))))
          + 2 * c ^ 2 * s ^ 2 * ((y ⬝ᵥ y) * (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * (A + B))) + s ^ 4 * B')
        - γ * c * (c ^ 2 * ((e ⬝ᵥ y) * (y ⬝ᵥ y) * (a3 * (1 + A))) + s ^ 2 * ((e ⬝ᵥ y) * (a2 * (1 + A) + a1 * A)))
        + (s ^ 2 * ((e ⬝ᵥ e) * a1 - 2 * γ * c * ((e ⬝ᵥ y) * (a2 * (1 + A)))
            + γ ^ 2 * c ^ 2 * ((y ⬝ᵥ y) * (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * C)))
          + γ ^ 2 / 2 * s ^ 4 * C')) := by
  obtain ⟨O, ρ, hO1, hO2, hy⟩ := exists_rot y
  set e' := O *ᵥ e with he'
  have dd : ∀ u w : Fin (m+1) → ℝ, (O *ᵥ u) ⬝ᵥ (O *ᵥ w) = u ⬝ᵥ w := by
    intro u w
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hO2, ← Matrix.dotProduct_mulVec, Matrix.one_mulVec]
  have hr : y ⬝ᵥ y = ρ ^ 2 := by rw [← dd, hy, single_dotProduct]; simp [sq]
  have hh : e ⬝ᵥ y = e' 0 * ρ := by rw [← dd, hy, dotProduct_single]
  have hps : e ⬝ᵥ e = qq e' := by rw [← dd, qq, dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [sq]
  obtain ⟨M1, M2, M3, M4, M5, M6, M7, M8⟩ := mom0 (H := H) m hm hp h1 h2 h3 h4 hA hB hC
  obtain ⟨N1, N2, N3⟩ := mom (H := H) (m+1) (by omega)
  push_cast at N1 N2 N3
  rw [← hp, ← hA'] at N1
  rw [← hp, ← hB'] at N2
  rw [← hp, ← hC'] at N3
  obtain ⟨L1, L2, L3, L4, L5, L6⟩ := mom1 (H := H) m hm hp h1 h2 h3 h4 hA hB hC hB' hC' e'
  have f1 : ∀ Y : Fin (m+1) → H, F1 c s γ (S Y) (Pi.single 0 ρ) e' =
      c * ρ * (∑ i, e' i * S Y 0 i) - γ / 2 * (c ^ 2 * ρ ^ 2 * qq (S Y 0) + s ^ 2 * tr1 (S Y)) := by
    intro Y
    rw [F1, single_e1 (S_symm Y), single_b (S_symm Y)]
    simp only [tr1, Matrix.trace, Matrix.diag]; ring
  have f2 : ∀ Y : Fin (m+1) → H, F2 c s γ (S Y) (Pi.single 0 ρ) e' =
      s ^ 2 * (ww (S Y) e' - 2 * γ * c * (ρ * ∑ i, e' i * ∑ j, S Y 0 j * S Y j i) +
        γ ^ 2 * c ^ 2 * (ρ ^ 2 * ww (S Y) (S Y 0))) + γ ^ 2 / 2 * s ^ 4 * tr2 (S Y) := by
    intro Y
    rw [F2, single_e2 (S_symm Y), single_e3 (S_symm Y), dot_eq_ww, tr_sq (S_symm Y)]
  refine ⟨?_, ?_⟩
  · refine (HI_conj (F := fun X => F1 c s γ X (O *ᵥ y) e') hO1 ?_).congr
      (.of_forall fun Y => F1_conj hO2 _ _ _ _ _ _) rfl
    rw [hy]
    refine ((L1.cmul (c * ρ)).add ((((M3.cmul (c ^ 2 * ρ ^ 2)).add (N1.cmul (s ^ 2))).cmul (-(γ / 2))))).congr
      (.of_forall fun Y => ?_) ?_
    · beta_reduce; rw [f1]; ring
    · rw [hh, hr]; ring
  · refine (HI_conj (F := fun X => F1 c s γ X (O *ᵥ y) e' ^ 2 + F2 c s γ X (O *ᵥ y) e') hO1 ?_).congr
      (.of_forall fun Y => by beta_reduce; rw [he', F1_conj hO2, F2_conj hO2]) rfl
    rw [hy]
    have T1 := (L4.cmul (c ^ 2 * ρ ^ 2)).add
      (((M4.cmul (c ^ 4 * ρ ^ 4)).add ((M7.cmul (2 * c ^ 2 * s ^ 2 * ρ ^ 2)).add (N2.cmul (s ^ 4)))).cmul (γ ^ 2 / 4))
    have T2 := ((L2.cmul (c ^ 2 * ρ ^ 3)).add (L3.cmul (s ^ 2 * ρ))).cmul (-(γ * c))
    have T3 := ((L5.add (L6.cmul (-(2 * γ * c * ρ)))).add (M8.cmul (γ ^ 2 * c ^ 2 * ρ ^ 2))).cmul (s ^ 2)
    refine (((T1.add T2).add T3).add (N3.cmul (γ ^ 2 / 2 * s ^ 4))).congr (.of_forall fun Y => ?_) ?_
    · beta_reduce; rw [f1, f2]; ring
    · rw [hh, hr, hps]; ring

/-- integration over the regressand -/
theorem EX {n : ℕ} {Y : Fin n → H} (h : (Matrix.gram ℝ Y).det ≠ 0) (c s γ : ℝ) (y e : Fin n → ℝ) :
    HI (stdGaussian H) (fun x => e ⬝ᵥ (c • (S Y *ᵥ y) - s • bv x Y)
        - γ / 2 * qq (c • (S Y *ᵥ y) - s • bv x Y)) (F1 c s γ (S Y) y e) ∧
    HI (stdGaussian H) (fun x => (e ⬝ᵥ (c • (S Y *ᵥ y) - s • bv x Y)
        - γ / 2 * qq (c • (S Y *ᵥ y) - s • bv x Y)) ^ 2) (F1 c s γ (S Y) y e ^ 2 + F2 c s γ (S Y) y e) ∧
    0 ≤ F2 c s γ (S Y) y e := by
  set v := S Y *ᵥ y with hv
  set w : Fin n → ℝ := fun i => s * (γ * c * v i - e i) with hw
  set a : H := ∑ i, w i • cv Y i with ha
  set m0 : ℝ := c * (e ⬝ᵥ v) - γ / 2 * (c ^ 2 * qq v) with hm0
  have hax : ∀ x, ⟪a, x⟫ = ∑ i, w i * bv x Y i := by
    intro x; rw [ha, sum_inner]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; rfl
  have hf : ∀ x, e ⬝ᵥ (c • v - s • bv x Y) - γ / 2 * qq (c • v - s • bv x Y) =
      m0 + ⟪a, x⟫ - γ / 2 * s ^ 2 * qq (bv x Y) := by
    intro x
    rw [hax, hm0]
    simp only [dotProduct, qq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hw]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hqv : qq v = y ⬝ᵥ ((S Y * S Y) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, ← hv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, S_symm, ← hv, qq, dotProduct]
    exact Finset.sum_congr rfl fun i _ => sq _
  have hF1 : F1 c s γ (S Y) y e = m0 - γ / 2 * s ^ 2 * tr1 (S Y) := by
    rw [F1, hm0, hqv, hv]; simp only [tr1, Matrix.trace, Matrix.diag]; ring
  have haa : ‖a‖ ^ 2 = ww (S Y) w := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [ha, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, cv_cv h, ww]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [S_symm' Y i j]; ring
  have hsv : ∀ u : Fin n → ℝ, u ⬝ᵥ (S Y *ᵥ v) = u ⬝ᵥ ((S Y * S Y) *ᵥ y) := by
    intro u; rw [hv, Matrix.mulVec_mulVec]
  have hF2 : F2 c s γ (S Y) y e = ww (S Y) w + γ ^ 2 / 2 * s ^ 4 * tr2 (S Y) := by
    have e1 : w = s • ((γ * c) • v - e) := by ext i; simp [hw]
    have e2 : y ⬝ᵥ ((S Y * S Y * S Y) *ᵥ y) = v ⬝ᵥ (S Y *ᵥ v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        S_symm, ← hv, hsv]
    have e3 : v ⬝ᵥ (S Y *ᵥ e) = e ⬝ᵥ ((S Y * S Y) *ᵥ y) := by
      rw [← hsv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, S_symm, dotProduct_comm]
    rw [F2, tr_sq (S_symm Y), ww_eq, e1, e2]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, smul_dotProduct, dotProduct_smul, sub_dotProduct,
      dotProduct_sub, smul_eq_mul, e3, hsv]
    ring
  have I1 := std_inner_one (E := H) a
  have I2 := (std_inner_two (E := H) a a).congr (.of_forall fun x => (sq _).symm) (real_inner_self_eq_norm_sq a)
  have Q1 := cond_qq (H := H) h
  have Q2 := cond_qq2 (H := H) h
  have mb : Measurable (fun x : H => qq (bv x Y)) := by unfold qq bv; fun_prop
  have hodd : HI (stdGaussian H) (fun x => ⟪a, x⟫ * qq (bv x Y)) 0 := by
    refine ⟨(I2.1.add Q2.1).mono' ?_ (.of_forall fun x => abs_mul_le1 _ _), std_odd _ fun x => ?_⟩
    · exact ((by fun_prop : Measurable fun x : H => ⟪a, x⟫).mul mb).aestronglyMeasurable
    · simp [qq, bv]
  refine ⟨?_, ?_, ?_⟩
  · refine (((HI.const m0).add I1).add (Q1.cmul (-(γ / 2 * s ^ 2)))).congr (.of_forall fun x => ?_) ?_
    · beta_reduce; rw [hf]; ring
    · rw [hF1]; ring
  · refine ((((HI.const (m0 ^ 2)).add I2).add (Q2.cmul ((γ / 2 * s ^ 2) ^ 2))).add
      (((I1.cmul (2 * m0)).add (Q1.cmul (-(2 * m0 * (γ / 2 * s ^ 2))))).add
        (hodd.cmul (-(2 * (γ / 2 * s ^ 2)))))).congr (.of_forall fun x => ?_) ?_
    · beta_reduce; rw [hf]; ring
    · rw [hF1, hF2, haa]; ring
  · rw [hF2]
    have := psd_ww (S_psd Y) w
    have := tr2_nn (S Y)
    positivity

/-- moments of the sample mean -/
theorem EZ {n : ℕ} {f : Fin n → H} (hf : Orthonormal ℝ f) (e : Fin n → ℝ) (t : ℝ) {ps : ℝ} (hps : ps = e ⬝ᵥ e)
    (y : H → Fin n → ℝ) (hy : ∀ z i, y z i = e i + t * ⟪f i, z⟫) :
    HI (stdGaussian H) (fun z => e ⬝ᵥ y z) ps ∧
    HI (stdGaussian H) (fun z => y z ⬝ᵥ y z) (ps + n * t ^ 2) ∧
    HI (stdGaussian H) (fun z => (e ⬝ᵥ y z) ^ 2) (ps ^ 2 + t ^ 2 * ps) ∧
    HI (stdGaussian H) (fun z => (e ⬝ᵥ y z) * (y z ⬝ᵥ y z)) (ps * (ps + n * t ^ 2) + 2 * ps * t ^ 2) ∧
    HI (stdGaussian H) (fun z => (y z ⬝ᵥ y z) ^ 2) ((ps + n * t ^ 2) ^ 2 + 4 * ps * t ^ 2 + 2 * n * t ^ 4) := by
  set a : H := ∑ i, e i • f i with ha
  have hax : ∀ x, ⟪a, x⟫ = ∑ i, e i * ⟪f i, x⟫ := by
    intro x; rw [ha, sum_inner]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
  have hff : ∀ i j, ⟪f i, f j⟫ = if i = j then (1:ℝ) else 0 := orthonormal_iff_ite.1 hf
  have haa : ‖a‖ ^ 2 = ps := by
    rw [← real_inner_self_eq_norm_sq, hax, hps, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha, inner_sum]; simp [real_inner_smul_right, hff]
  set q : H → ℝ := fun z => ∑ i, ⟪f i, z⟫ ^ 2 with hq
  have e1 : ∀ z, e ⬝ᵥ y z = ps + t * ⟪a, z⟫ := by
    intro z
    rw [hax, hps]; simp only [dotProduct, hy, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ z, y z ⬝ᵥ y z = ps + 2 * t * ⟪a, z⟫ + t ^ 2 * q z := by
    intro z
    rw [hax, hps, hq]; simp only [dotProduct, hy, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have I1 := std_inner_one (E := H) a
  have I2 := (std_inner_two (E := H) a a).congr (.of_forall fun x => (sq _).symm)
    ((real_inner_self_eq_norm_sq a).trans haa)
  have Q1 : HI (stdGaussian H) q n := by
    refine (HI.sum Finset.univ fun i _ => std_inner_two (E := H) (f i) (f i)).congr
      (.of_forall fun x => Finset.sum_congr rfl fun i _ => (sq _).symm) (by simp [hf.norm_eq_one])
  have Q2 : HI (stdGaussian H) (fun z => q z ^ 2) (n ^ 2 + 2 * n) := by
    refine (HI.sum Finset.univ (f := fun i z => ∑ j, ⟪f i, z⟫ ^ 2 * ⟪f j, z⟫ ^ 2)
      (a := fun i => ∑ j, (‖f i‖ ^ 2 * ‖f j‖ ^ 2 + 2 * ⟪f i, f j⟫ ^ 2))
      fun i _ => HI.sum _ fun j _ => std_inner_sq_sq (E := H) (f i) (f j)).congr
      (.of_forall fun x => ?_) ?_
    · simp only [hq]; rw [sq, Finset.sum_mul_sum]
    · simp [hff, hf.norm_eq_one, Finset.sum_add_distrib]; ring
  have mq : Measurable q := by simp only [hq]; fun_prop
  have hodd : HI (stdGaussian H) (fun x => ⟪a, x⟫ * q x) 0 := by
    refine ⟨(I2.1.add Q2.1).mono' ?_ (.of_forall fun x => abs_mul_le1 _ _), std_odd _ fun x => ?_⟩
    · exact ((by fun_prop : Measurable fun x : H => ⟪a, x⟫).mul mq).aestronglyMeasurable
    · simp [hq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((HI.const ps).add (I1.cmul t)).congr (.of_forall fun z => (e1 z).symm) (by ring)
  · exact (((HI.const ps).add (I1.cmul (2 * t))).add (Q1.cmul (t ^ 2))).congr
      (.of_forall fun z => (e2 z).symm) (by ring)
  · exact (((HI.const (ps ^ 2)).add (I1.cmul (2 * ps * t))).add (I2.cmul (t ^ 2))).congr
      (.of_forall fun z => by beta_reduce; rw [e1]; ring) (by ring)
  · exact ((((HI.const (ps ^ 2)).add (I1.cmul (3 * ps * t))).add (I2.cmul (2 * t ^ 2))).add
      ((Q1.cmul (ps * t ^ 2)).add (hodd.cmul (t ^ 3)))).congr
      (.of_forall fun z => by beta_reduce; rw [e1, e2]; ring) (by ring)
  · exact ((((HI.const (ps ^ 2)).add (I1.cmul (4 * ps * t))).add (I2.cmul (4 * t ^ 2))).add
      (((Q1.cmul (2 * ps * t ^ 2)).add (hodd.cmul (4 * t ^ 3))).add (Q2.cmul (t ^ 4)))).congr
      (.of_forall fun z => by beta_reduce; rw [e2]; ring) (by ring)

end comb
end EoA
end chunkF

section chunkG
open MeasureTheory ProbabilityTheory Matrix Module
open scoped RealInnerProductSpace

namespace EoA

section model
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the utility in the whitened model -/
noncomputable def fm {n : ℕ} (c s γ : ℝ) (e : Fin n → ℝ) (y : V → Fin n → ℝ) (w : H × ((Fin n → H) × V)) : ℝ :=
  e ⬝ᵥ (c • (S w.2.1 *ᵥ y w.2.2) - s • bv w.1 w.2.1)
    - γ / 2 * qq (c • (S w.2.1 *ᵥ y w.2.2) - s • bv w.1 w.2.1)

/-- model measure -/
noncomputable def mm (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (n : ℕ) : Measure (H × ((Fin n → H) × V)) :=
  (stdGaussian H).prod ((nu H n).prod (stdGaussian V))

instance (n : ℕ) : IsProbabilityMeasure (mm H V n) := by unfold mm; infer_instance

lemma meas_mulVec {n : ℕ} {y : V → Fin n → ℝ} (hy : Measurable y) (i : Fin n) :
    Measurable (fun w : H × ((Fin n → H) × V) => (S w.2.1 *ᵥ y w.2.2) i) := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
  · exact (meas_S i j).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply j).comp (hy.comp (measurable_snd.comp measurable_snd))

lemma meas_bv {n : ℕ} (i : Fin n) :
    Measurable (fun w : H × ((Fin n → H) × V) => bv w.1 w.2.1 i) := by
  simp only [bv_eq]
  refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
  · exact (meas_S i j).comp (measurable_fst.comp measurable_snd)
  · exact Measurable.inner ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) measurable_fst

lemma meas_fm {n : ℕ} (c s γ : ℝ) (e : Fin n → ℝ) {y : V → Fin n → ℝ} (hy : Measurable y) :
    Measurable (fm (H := H) c s γ e y) := by
  have h1 : ∀ i, Measurable (fun w : H × ((Fin n → H) × V) =>
      (c • (S w.2.1 *ᵥ y w.2.2) - s • bv w.1 w.2.1) i) := fun i => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact ((meas_mulVec hy i).const_mul c).sub ((meas_bv i).const_mul s)
  unfold fm
  refine Measurable.sub ?_ (Measurable.const_mul ?_ _)
  · simp only [dotProduct]; exact Finset.measurable_sum _ fun i _ => (h1 i).const_mul _
  · simp only [qq]; exact Finset.measurable_sum _ fun i _ => (h1 i).pow_const 2

theorem EM (m : ℕ) (hm : m + 9 ≤ finrank ℝ H) {p a1 a2 a3 a4 A B C A' B' C' : ℝ} (hp : p = finrank ℝ H)
    (h1 : a1 = 1 / (p - m - 2)) (h2 : a2 = 1 / ((p - m - 2) * (p - m - 4)))
    (h3 : a3 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6)))
    (h4 : a4 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6) * (p - m - 8)))
    (hA : A = Af p m) (hB : B = Bf p m) (hC : C = Cf p m)
    (hA' : A' = Af p (m+1)) (hB' : B' = Bf p (m+1)) (hC' : C' = Cf p (m+1))
    (c s γ : ℝ) (e : Fin (m+1) → ℝ) {f : Fin (m+1) → V} (hf : Orthonormal ℝ f) (t : ℝ) {ps r : ℝ}
    (hps : ps = e ⬝ᵥ e) (hr : r = ps + (m + 1) * t ^ 2)
    (y : V → Fin (m+1) → ℝ) (hy : ∀ z i, y z i = e i + t * ⟪f i, z⟫) :
    HI (mm H V (m+1)) (fm c s γ e y) (c * (ps * a1) - γ / 2 * (c ^ 2 * (r * (a2 * (1 + A))) + s ^ 2 * A')) ∧
    HI (mm H V (m+1)) (fun w => fm c s γ e y w ^ 2)
      (c ^ 2 * (a2 * ((ps ^ 2 + t ^ 2 * ps) + (ps * r - (ps ^ 2 + t ^ 2 * ps)) / (p - m - 1)))
        + γ ^ 2 / 4 * (c ^ 4 * ((r ^ 2 + 4 * ps * t ^ 2 + 2 * (m + 1) * t ^ 4) * (a4 * (1 + 2 * A + (B + 2 * C))))
          + 2 * c ^ 2 * s ^ 2 * (r * (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * (A + B))) + s ^ 4 * B')
        - γ * c * (c ^ 2 * ((ps * r + 2 * ps * t ^ 2) * (a3 * (1 + A))) + s ^ 2 * (ps * (a2 * (1 + A) + a1 * A)))
        + (s ^ 2 * (ps * a1 - 2 * γ * c * (ps * (a2 * (1 + A)))
            + γ ^ 2 * c ^ 2 * (r * (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * C)))
          + γ ^ 2 / 2 * s ^ 4 * C')) := by
  have my : Measurable y := measurable_pi_lambda _ fun i => by simp only [hy]; fun_prop
  have mf := meas_fm (H := H) c s γ e my
  obtain ⟨Z1, Z2, Z3, Z4, Z5⟩ := EZ hf e t hps y hy
  have hr' : ps + ((m + 1 : ℕ) : ℝ) * t ^ 2 = r := by rw [hr]; push_cast; ring
  rw [hr'] at Z2 Z4 Z5
  have hdet : ∀ᵐ q ∂((nu H (m+1)).prod (stdGaussian V)), (Matrix.gram ℝ q.1).det ≠ 0 := by
    have h0 := ae_det (H := H) (n := m + 1) (by omega)
    rw [← (measurePreserving_fst (μ := nu H (m+1)) (ν := stdGaussian V)).map_eq] at h0
    exact ae_of_ae_map measurable_fst.aemeasurable h0
  -- measurability of the conditional second moment
  have mg : Measurable (fun q : (Fin (m+1) → H) × V =>
      F1 c s γ (S q.1) (y q.2) e ^ 2 + F2 c s γ (S q.1) (y q.2) e) := by
    have hSi : ∀ i j, Measurable (fun q : (Fin (m+1) → H) × V => S q.1 i j) := fun i j =>
      (meas_S i j).comp measurable_fst
    have hyi : ∀ i, Measurable (fun q : (Fin (m+1) → H) × V => y q.2 i) := fun i =>
      (measurable_pi_apply i).comp (my.comp measurable_snd)
    simp only [F1, F2, Matrix.trace, Matrix.diag, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    fun_prop
  have hYz := fun z : V => (EY (H := H) m hm hp h1 h2 h3 h4 hA hB hC hA' hB' hC' c s γ (y z) e).2.congr
    (g := fun Y => |F1 c s γ (S Y) (y z) e ^ 2 + F2 c s γ (S Y) (y z) e|)
    ((ae_det (H := H) (n := m + 1) (by omega)).mono fun Y hY =>
      (abs_of_nonneg (add_nonneg (sq_nonneg _) (EX hY c s γ (y z) e).2.2)).symm) rfl
  rw [← hps] at hYz
  have T := (((Z3.cmul (c ^ 2 * a2 * (1 - 1 / (p - m - 1)))).add (Z2.cmul (c ^ 2 * a2 * ps / (p - m - 1)))).add
    (Z5.cmul (γ ^ 2 / 4 * c ^ 4 * (a4 * (1 + 2 * A + (B + 2 * C)))))).add
    (((Z2.cmul (γ ^ 2 / 4 * (2 * c ^ 2 * s ^ 2) * (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * (A + B))
        + s ^ 2 * γ ^ 2 * c ^ 2 * (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * C))).add
      (Z4.cmul (-(γ * c * c ^ 2 * (a3 * (1 + A)))))).add
      ((Z1.cmul (-(γ * c * s ^ 2 * (a2 * (1 + A) + a1 * A)) - s ^ 2 * (2 * γ * c * (a2 * (1 + A))))).add
        (HI.const (γ ^ 2 / 4 * (s ^ 4 * B') + s ^ 2 * (ps * a1) + γ ^ 2 / 2 * s ^ 4 * C'))))
  have habs := HI.prod (f := fun q : (Fin (m+1) → H) × V =>
      |F1 c s γ (S q.1) (y q.2) e ^ 2 + F2 c s γ (S q.1) (y q.2) e|)
    (by simpa only [Real.norm_eq_abs] using mg.norm.aestronglyMeasurable) (fun _ => abs_nonneg _)
    (.of_forall hYz) (T.congr (.of_forall fun z => by beta_reduce; ring) rfl)
  have hq2 := habs.congr (g := fun q : (Fin (m+1) → H) × V =>
      F1 c s γ (S q.1) (y q.2) e ^ 2 + F2 c s γ (S q.1) (y q.2) e)
    (hdet.mono fun q hq => abs_of_nonneg (add_nonneg (sq_nonneg _) (EX hq c s γ (y q.2) e).2.2)) rfl
  have second := HI.prod (f := fun w => fm (H := H) c s γ e y w ^ 2)
    (mf.pow_const 2).aestronglyMeasurable (fun _ => sq_nonneg _)
    (hdet.mono fun q hq => (EX hq c s γ (y q.2) e).2.1) hq2
  refine ⟨?_, second.congr (.of_forall fun _ => rfl) (by push_cast; ring)⟩
  have hL2 : MemLp (fm (H := H) c s γ e y) 2 (mm H V (m+1)) :=
    (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).2 second.1
  have hI := hL2.integrable (by norm_num)
  have hae : ∀ᵐ q ∂((nu H (m+1)).prod (stdGaussian V)),
      ∫ x, fm c s γ e y (x, q) ∂(stdGaussian H) = F1 c s γ (S q.1) (y q.2) e :=
    hdet.mono fun q hq => (EX hq c s γ (y q.2) e).1.2
  have hI2 : Integrable (fun q : (Fin (m+1) → H) × V => F1 c s γ (S q.1) (y q.2) e)
      ((nu H (m+1)).prod (stdGaussian V)) :=
    (Integrable.integral_prod_right hI).congr hae
  have T1 := ((Z1.cmul (c * a1)).add (Z2.cmul (-(γ / 2 * c ^ 2 * (a2 * (1 + A)))))).add
      (HI.const (-(γ / 2 * (s ^ 2 * A'))))
  have T2 := T1.congr (g := fun z => c * ((e ⬝ᵥ y z) * a1) - γ / 2 * (c ^ 2 * ((y z ⬝ᵥ y z) * (a2 * (1 + A))) + s ^ 2 * A'))
    (.of_forall fun z => by beta_reduce; ring) rfl
  have T3 := HI.prod_val hI2 (.of_forall fun z =>
      (EY (H := H) m hm hp h1 h2 h3 h4 hA hB hC hA' hB' hC' c s γ (y z) e).1.2) T2.2
  exact (HI.prod_val hI hae T3.2).congr (.of_forall fun _ => rfl) (by ring)
end model
end EoA
end chunkG

section chunkH
namespace EoA
open RiskEU.OOSUVar

lemma final_id {T N ps γ sg κ : ℝ} (hg : γ ≠ 0) (hT : T ≠ 0)
    (d0 : T - N ≠ 0) (d1 : T - N - 1 ≠ 0) (d2 : T - N - 2 ≠ 0) (d3 : T - N - 3 ≠ 0)
    (d5 : T - N - 5 ≠ 0) (d7 : T - N - 7 ≠ 0) (dm : T - N + 1 ≠ 0)
    {p m a1 a2 a3 a4 A B C A' B' C' c s t r : ℝ} (hp : p = T - 1) (hm : m = N - 2)
    (h1 : a1 = 1 / (p - m - 2)) (h2 : a2 = 1 / ((p - m - 2) * (p - m - 4)))
    (h3 : a3 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6)))
    (h4 : a4 = 1 / ((p - m - 2) * (p - m - 4) * (p - m - 6) * (p - m - 8)))
    (hA : A = Af p m) (hB : B = Bf p m) (hC : C = Cf p m)
    (hA' : A' = Af p (m+1)) (hB' : B' = Bf p (m+1)) (hC' : C' = Cf p (m+1))
    (hc : c = κ * T / γ) (hs : s ^ 2 = sg) (ht : t ^ 2 = 1 / T) (hr : r = ps + (m + 1) * t ^ 2) :
    c * (ps * a1) - γ / 2 * (c ^ 2 * (r * (a2 * (1 + A))) + s ^ 2 * A') =
      1 / γ * T / (T - N - 1) * (κ * ps - κ ^ 2 * (ps + (N - 1) / T) *
      (T * (T - 2)) / (2 * (T - N) * (T - N - 3))) - γ / 2 * (T - 2) / (T - N - 1) * sg + γ / 2 * sg ∧
      (c ^ 2 * (a2 * ((ps ^ 2 + t ^ 2 * ps) + (ps * r - (ps ^ 2 + t ^ 2 * ps)) / (p - m - 1)))
        + γ ^ 2 / 4 * (c ^ 4 * ((r ^ 2 + 4 * ps * t ^ 2 + 2 * (m + 1) * t ^ 4) * (a4 * (1 + 2 * A + (B + 2 * C))))
          + 2 * c ^ 2 * s ^ 2 * (r * (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * (A + B))) + s ^ 4 * B')
        - γ * c * (c ^ 2 * ((ps * r + 2 * ps * t ^ 2) * (a3 * (1 + A))) + s ^ 2 * (ps * (a2 * (1 + A) + a1 * A)))
        + (s ^ 2 * (ps * a1 - 2 * γ * c * (ps * (a2 * (1 + A)))
            + γ ^ 2 * c ^ 2 * (r * (a3 * (1 + 2 * A + (B + 2 * C)) + a2 * C)))
          + γ ^ 2 / 2 * s ^ 4 * C')) -
      (c * (ps * a1) - γ / 2 * (c ^ 2 * (r * (a2 * (1 + A))) + s ^ 2 * A')) ^ 2 =
      varGMV γ T N sg ps + Delta γ T N sg ps κ := by
  set D := T - N with hD
  have hN : N = T - D := by rw [hD]; ring
  have em1 : p - m - 1 = D := by rw [hp, hm, hD]; ring
  have em2 : p - m - 2 = D - 1 := by rw [hp, hm, hD]; ring
  have em4 : p - m - 4 = D - 3 := by rw [hp, hm, hD]; ring
  have em6 : p - m - 6 = D - 5 := by rw [hp, hm, hD]; ring
  have em8 : p - m - 8 = D - 7 := by rw [hp, hm, hD]; ring
  have em0 : p - m = D + 1 := by rw [hp, hm, hD]; ring
  have em3 : p - m - 3 = D - 2 := by rw [hp, hm, hD]; ring
  have en1 : p - (m + 1) - 1 = D - 1 := by rw [hp, hm, hD]; ring
  have en0 : p - (m + 1) = D := by rw [hp, hm, hD]; ring
  have en3 : p - (m + 1) - 3 = D - 3 := by rw [hp, hm, hD]; ring
  have en2 : p - (m + 1) - 2 = D - 2 := by rw [hp, hm, hD]; ring
  have hm' : m = T - D - 2 := by rw [hm, hN]
  have hp1 : p - 1 = T - 2 := by rw [hp]; ring
  rw [em2] at h1 h2 h3 h4
  rw [em4] at h2 h3 h4
  rw [em6] at h3 h4
  rw [em8] at h4
  rw [Af, em1, hm'] at hA
  rw [Bf, em1, em2, em3, em0, hm'] at hB
  rw [Cf, em1, em3, em0, hp1, hm'] at hC
  rw [Af, en1, hm'] at hA'
  rw [Bf, en1, en2, en3, en0, hm'] at hB'
  rw [Cf, en1, en3, en0, hp1, hm'] at hC'
  have X0 : a2 * (1 + A) = (T - 2) / (D * (D - 1) * (D - 3)) := by
    rw [h2, hA]; field_simp; ring
  have X3 : a2 * (1 + A) + a1 * A = ((T - D) * D - (T - D) - T + 4) / (D * (D - 1) * (D - 3)) := by
    rw [h1, h2, hA]; field_simp; ring
  have X4 : a3 * (1 + A) = (T - 2) / (D * (D - 1) * (D - 3) * (D - 5)) := by
    rw [h3, hA]; field_simp; ring
  have K4 : a4 * (1 + 2 * A + (B + 2 * C)) = (T - 2) * (T - 4) / (D * (D - 1) * (D - 2) * (D - 3) * (D - 5) * (D - 7)) := by
    rw [h4, hA, hB, hC]; field_simp; ring
  have X1 : a3 * (1 + 2 * A + (B + 2 * C)) + a2 * (A + B) =
      (T - 2) * ((T - D) * D - 2 * (T - D) - T + 7) / (D * (D + 1) * (D - 1) * (D - 3) * (D - 5)) := by
    rw [h3, h2, hA, hB, hC]; field_simp; ring
  have X2 : a3 * (1 + 2 * A + (B + 2 * C)) + a2 * C =
      (T - 2) * (2 * T - D - 3) / (D * (D + 1) * (D - 1) * (D - 3) * (D - 5)) := by
    rw [h3, h2, hA, hB, hC]; field_simp; ring
  have XA : A' = (T - D - 1) / (D - 1) := by rw [hA']; ring
  have XB : B' = (T - D - 1) * ((T - D) * D - (T - D) - T + 4) / (D * (D - 1) * (D - 3)) := by
    rw [hB']; field_simp; ring
  have XC : C' = (T - D - 1) * (T - 2) / (D * (D - 1) * (D - 3)) := by rw [hC']; ring
  have hr' : r = ps + (T - D - 1) / T := by rw [hr, ht, hm']; ring
  have ht4 : t ^ 4 = 1 / T ^ 2 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht]; ring
  have hs4 : s ^ 4 = sg ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]
  rw [X3, X0, X4, K4, X1, X2, XA, XB, XC, em1, h1, h2, hs, hs4, ht, ht4, hr', hc, hm', hN]
  clear X3 X0 X4 K4 X1 X2 XA XB XC h1 h2 h3 h4 hA hB hC hA' hB' hC' em0 em1 em2 em3 em4 em6 em8 en0 en1 en2 en3 hr' hc hm' hN hm hp1 hp hr hs ht ht4 hs4
  have hD3 : D ≠ 0 := d0
  refine ⟨?_, ?_⟩
  · field_simp; ring
  · have e0 : T - (T - D) = D := by ring
    simp only [varGMV, Delta, RiskEU.OOSUVar.a1, RiskEU.OOSUVar.a2, RiskEU.OOSUVar.a3, RiskEU.OOSUVar.a4, RiskEU.OOSUVar.C, e0]
    field_simp
    ring
end EoA
end chunkH

section chunkI
open MeasureTheory ProbabilityTheory Matrix Module
open scoped RealInnerProductSpace

namespace EoA

section center
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- hyperplane orthogonal to `u` -/
noncomputable abbrev HH (u : G) : Submodule ℝ G := (Submodule.span ℝ {u})ᗮ

omit [MeasurableSpace G] [BorelSpace G] in
lemma norm_split {u : G} (hu : ‖u‖ = 1) (v : G) :
    ‖v‖ ^ 2 = ‖(HH u).orthogonalProjectionOnto v‖ ^ 2 + ⟪u, v⟫ ^ 2 := by
  have h := (Submodule.span ℝ {u}).norm_sq_eq_add_norm_sq_projection v
  have h1 : ‖(Submodule.span ℝ {u}).orthogonalProjectionOnto v‖ ^ 2 = ⟪u, v⟫ ^ 2 := by
    have h2 := Submodule.starProjection_unit_singleton ℝ hu v
    have h3 : ‖(Submodule.span ℝ {u}).orthogonalProjectionOnto v‖ = ‖(Submodule.span ℝ {u}).starProjection v‖ := rfl
    rw [h3, h2, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  rw [h, h1, add_comm]

/-- columns from centred columns and means -/
noncomputable def gm {n : ℕ} (u : G) (w : HH u × ((Fin n → HH u) × EuclideanSpace ℝ (Fin (n+1)))) :
    Fin (n+1) → G := fun i => ((Fin.cons w.1 w.2.1 : Fin (n+1) → HH u) i : G) + w.2.2 i • u

lemma mp_gm {u : G} (hu : ‖u‖ = 1) (n : ℕ) :
    MeasurePreserving (gm u) (mm (HH u) (EuclideanSpace ℝ (Fin (n+1))) n) (nu G (n+1)) := by
  have hm : Measurable (gm (n := n) u) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold gm
    refine Measurable.add ?_ (by fun_prop)
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]; fun_prop
  refine ⟨hm, ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := mm (HH u) (EuclideanSpace ℝ (Fin (n+1))) n) hm.aemeasurable
  refine (charFun_eq_pi_iff (E := fun _ : Fin (n+1) => G) (μ := fun _ => stdGaussian G)
    (ν := (mm (HH u) (EuclideanSpace ℝ (Fin (n+1))) n).map (gm u))).1 fun φ => ?_
  have hm2 : Measurable (WithLp.toLp 2 : (Fin (n+1) → G) → PiLp 2 fun _ : Fin (n+1) => G) :=
    (MeasurableEquiv.toLp 2 (Fin (n+1) → G)).measurable
  have hm3 : Measurable (WithLp.toLp 2 : (Fin n → HH u) → PiLp 2 fun _ : Fin n => HH u) :=
    (MeasurableEquiv.toLp 2 (Fin n → HH u)).measurable
  set P := (HH u).orthogonalProjectionOnto with hP
  set ζ : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 fun i => ⟪u, φ i⟫ with hζ
  set Φ : PiLp 2 fun _ : Fin n => HH u := WithLp.toLp 2 fun i : Fin n => P (φ i.succ) with hΦ
  rw [charFun_apply, integral_map hm2.aemeasurable (by fun_prop), integral_map hm.aemeasurable (by fun_prop)]
  have e : ∀ w : HH u × ((Fin n → HH u) × EuclideanSpace ℝ (Fin (n+1))),
      Complex.exp (⟪(WithLp.toLp 2 (gm u w) : PiLp 2 fun _ : Fin (n+1) => G), φ⟫ * Complex.I) =
      Complex.exp (⟪w.1, P (φ 0)⟫ * Complex.I) *
      (Complex.exp (⟪(WithLp.toLp 2 w.2.1 : PiLp 2 fun _ : Fin n => HH u), Φ⟫ * Complex.I) *
        Complex.exp (⟪w.2.2, ζ⟫ * Complex.I)) := by
    intro w
    rw [← Complex.exp_add, ← Complex.exp_add]
    have : ⟪(WithLp.toLp 2 (gm u w) : PiLp 2 fun _ : Fin (n+1) => G), φ⟫ =
        ⟪w.1, P (φ 0)⟫ + (⟪(WithLp.toLp 2 w.2.1 : PiLp 2 fun _ : Fin n => HH u), Φ⟫ + ⟪w.2.2, ζ⟫) := by
      have hin : ∀ (a : HH u) (b : G), ⟪(a : G), b⟫ = ⟪a, P b⟫ := fun a b =>
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left a b).symm
      simp only [PiLp.inner_apply, gm, inner_add_left, real_inner_smul_left, hin, Finset.sum_add_distrib, hζ, hΦ]
      rw [Fin.sum_univ_succ, add_assoc]
      simp only [Fin.cons_zero, Fin.cons_succ]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    rw [this]; push_cast; ring_nf
  simp_rw [e]
  rw [mm, integral_prod_mul (fun x : HH u => Complex.exp (⟪x, P (φ 0)⟫ * Complex.I))
    (fun q : (Fin n → HH u) × EuclideanSpace ℝ (Fin (n+1)) =>
      Complex.exp (⟪(WithLp.toLp 2 q.1 : PiLp 2 fun _ : Fin n => HH u), Φ⟫ * Complex.I) * Complex.exp (⟪q.2, ζ⟫ * Complex.I)),
    integral_prod_mul (fun Y : Fin n → HH u => Complex.exp (⟪(WithLp.toLp 2 Y : PiLp 2 fun _ : Fin n => HH u), Φ⟫ * Complex.I))
      (fun z : EuclideanSpace ℝ (Fin (n+1)) => Complex.exp (⟪z, ζ⟫ * Complex.I)),
    ← charFun_apply, ← charFun_apply]
  have h2 : ∫ Y : Fin n → HH u, Complex.exp (⟪(WithLp.toLp 2 Y : PiLp 2 fun _ : Fin n => HH u), Φ⟫ * Complex.I) ∂(nu (HH u) n) =
      ∏ i, charFun (stdGaussian (HH u)) (Φ i) := by
    rw [← charFun_pi, charFun_apply, integral_map hm3.aemeasurable (by fun_prop)]
    rfl
  rw [h2, Fin.prod_univ_succ]
  simp only [charFun_stdGaussian, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have h3 : ‖ζ‖ ^ 2 = ⟪u, φ 0⟫ ^ 2 + ∑ i : Fin n, ⟪u, φ i.succ⟫ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [hζ]
  have h4 : -‖P (φ 0)‖ ^ 2 / 2 + (∑ i, -‖Φ i‖ ^ 2 / 2 + -‖ζ‖ ^ 2 / 2) =
      -‖φ 0‖ ^ 2 / 2 + ∑ i : Fin n, -‖φ i.succ‖ ^ 2 / 2 := by
    rw [h3, norm_split hu (φ 0)]
    simp_rw [norm_split hu (φ (Fin.succ _)), hΦ, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    ring
  exact_mod_cast h4
end center

section sample
variable {T N : ℕ}

/-- the sample from the columns -/
noncomputable def Xm (mu : Fin N → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → EuclideanSpace ℝ (Fin T)) :
    Fin T → EuclideanSpace ℝ (Fin N) := fun t => WithLp.toLp 2 fun j => mu j + ∑ i, L j i * g i t

lemma mp_Xm {mu : Fin N → ℝ} {L Sg : Matrix (Fin N) (Fin N) ℝ} (hSg : Sg.PosSemidef) (hL : L * Lᵀ = Sg) :
    MeasurePreserving (Xm (T := T) mu L) (nu (EuclideanSpace ℝ (Fin T)) N)
      (Measure.pi fun _ : Fin T => multivariateGaussian (WithLp.toLp 2 mu) Sg) := by
  have hm : Measurable (Xm (T := T) mu L) := by
    refine measurable_pi_lambda _ fun t => ?_
    unfold Xm; fun_prop
  refine ⟨hm, ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := nu (EuclideanSpace ℝ (Fin T)) N) hm.aemeasurable
  refine (charFun_eq_pi_iff (E := fun _ : Fin T => EuclideanSpace ℝ (Fin N))
    (μ := fun _ => multivariateGaussian (WithLp.toLp 2 mu) Sg)
    (ν := (nu (EuclideanSpace ℝ (Fin T)) N).map (Xm mu L))).1 fun τ => ?_
  have hm2 : Measurable (WithLp.toLp 2 : (Fin T → EuclideanSpace ℝ (Fin N)) → PiLp 2 fun _ : Fin T => EuclideanSpace ℝ (Fin N)) :=
    (MeasurableEquiv.toLp 2 (Fin T → EuclideanSpace ℝ (Fin N))).measurable
  have hm3 : Measurable (WithLp.toLp 2 : (Fin N → EuclideanSpace ℝ (Fin T)) → PiLp 2 fun _ : Fin N => EuclideanSpace ℝ (Fin T)) :=
    (MeasurableEquiv.toLp 2 (Fin N → EuclideanSpace ℝ (Fin T))).measurable
  set φ : PiLp 2 fun _ : Fin N => EuclideanSpace ℝ (Fin T) :=
    WithLp.toLp 2 fun i => WithLp.toLp 2 fun t => ∑ j, L j i * τ t j with hφ
  rw [charFun_apply, integral_map hm2.aemeasurable (by fun_prop), integral_map hm.aemeasurable (by fun_prop)]
  have e : ∀ g : Fin N → EuclideanSpace ℝ (Fin T),
      Complex.exp (⟪(WithLp.toLp 2 (Xm mu L g) : PiLp 2 fun _ : Fin T => EuclideanSpace ℝ (Fin N)), τ⟫ * Complex.I) =
      Complex.exp ((∑ t, ⟪τ t, WithLp.toLp 2 mu⟫ : ℝ) * Complex.I) *
      Complex.exp (⟪(WithLp.toLp 2 g : PiLp 2 fun _ : Fin N => EuclideanSpace ℝ (Fin T)), φ⟫ * Complex.I) := by
    intro g
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    have e1 : ⟪(WithLp.toLp 2 (Xm mu L g) : PiLp 2 fun _ : Fin T => EuclideanSpace ℝ (Fin N)), τ⟫ =
        ∑ t, ∑ j, (mu j + ∑ i, L j i * g i t) * τ t j := by
      simp only [PiLp.inner_apply, Xm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have e2 : ∑ t, ⟪τ t, WithLp.toLp 2 mu⟫ = ∑ t, ∑ j, mu j * τ t j := by
      simp only [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by simp
    have e3 : ⟪(WithLp.toLp 2 g : PiLp 2 fun _ : Fin N => EuclideanSpace ℝ (Fin T)), φ⟫ =
        ∑ t, ∑ i, g i t * ∑ j, L j i * τ t j := by
      rw [Finset.sum_comm]
      simp only [PiLp.inner_apply, hφ]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    rw [e1, e2, e3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_const_mul]
  have h2 : ∫ g : Fin N → EuclideanSpace ℝ (Fin T), Complex.exp (⟪(WithLp.toLp 2 g : PiLp 2 fun _ : Fin N => EuclideanSpace ℝ (Fin T)), φ⟫ * Complex.I) ∂(nu (EuclideanSpace ℝ (Fin T)) N) =
      ∏ i, charFun (stdGaussian (EuclideanSpace ℝ (Fin T))) (φ i) := by
    rw [← charFun_pi, charFun_apply, integral_map hm3.aemeasurable (by fun_prop)]
    rfl
  rw [h2]
  simp only [charFun_stdGaussian, charFun_multivariateGaussian hSg, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have h5 : ∑ i, ‖φ i‖ ^ 2 = ∑ t, (τ t).ofLp ⬝ᵥ (Sg *ᵥ (τ t).ofLp) := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hL, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hφ, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_mul]
  have h6 : (∑ i, (‖φ i‖ : ℂ) ^ 2) = ∑ t, (((τ t).ofLp ⬝ᵥ (Sg *ᵥ (τ t).ofLp) : ℝ) : ℂ) := by exact_mod_cast h5
  rw [h6]; push_cast; ring

lemma hasLaw_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (EuclideanSpace ℝ (Fin N))} {r : Fin T → Ω → EuclideanSpace ℝ (Fin N)}
    (h1 : iIndepFun r P) (h2 : ∀ t, HasLaw (r t) ν P) :
    AEMeasurable (fun ω t => r t ω) P ∧ P.map (fun ω t => r t ω) = Measure.pi fun _ => ν := by
  refine ⟨aemeasurable_pi_lambda _ fun t => (h2 t).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun t => (h2 t).aemeasurable).1 h1]
  congr 1; ext1 t; exact (h2 t).map_eq
end sample
end EoA
end chunkI

section chunkJ
open MeasureTheory ProbabilityTheory Matrix Module RiskEU.OOSUVar
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace EoA

/-- whitening data for a market -/
structure Wh {n : ℕ} (M : Market (n+1)) (L J : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (ρ : ℝ) (m' : Fin (n+1) → ℝ) : Prop where
  hL : L * Lᵀ = M.Sigma
  hJ : J * L = 1
  hJ' : L * J = 1
  he : L *ᵥ (Pi.single 0 ρ) = ones (n+1)
  hρ : ρ ≠ 0
  hm : L *ᵥ m' = M.mu

lemma exists_wh {n : ℕ} (M : Market (n+1)) (hS : M.Sigma.PosDef) : ∃ L J ρ m', Wh M L J ρ m' := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hB
  have hdet : B.det ≠ 0 := by
    intro h0
    have := hS.det_pos
    rw [hB, Matrix.det_mul, h0, mul_zero] at this
    exact lt_irrefl _ this
  have hu : IsUnit (Bᵀ).det := by rw [Matrix.det_transpose]; exact Ne.isUnit hdet
  obtain ⟨O, ρ, h1, h2, h3⟩ := exists_rot ((Bᵀ)⁻¹ *ᵥ ones (n+1))
  have hLe : (Bᵀ * Oᵀ) *ᵥ (Pi.single 0 ρ) = ones (n+1) := by
    rw [← h3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc Bᵀ, h2, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hJ' : (Bᵀ * Oᵀ) * (O * (Bᵀ)⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, h2, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]
  refine ⟨Bᵀ * Oᵀ, O * (Bᵀ)⁻¹, ρ, (O * (Bᵀ)⁻¹) *ᵥ M.mu, ?_, mul_eq_one_comm.1 hJ', hJ', hLe, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Oᵀ, h2, Matrix.one_mul, ← hB]
  · rintro rfl
    rw [Pi.single_zero, Matrix.mulVec_zero] at hLe
    have := congrFun hLe 0
    simp [ones] at this
  · rw [Matrix.mulVec_mulVec, hJ', Matrix.one_mulVec]

section params
variable {n : ℕ} {M : Market (n+1)} {L J : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} {ρ : ℝ} {m' : Fin (n+1) → ℝ}

lemma Wh.inv (h : Wh M L J ρ m') : M.Sigma⁻¹ = Jᵀ * J := by
  apply Matrix.inv_eq_right_inv
  rw [← h.hL, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, ← Matrix.transpose_mul, h.hJ, Matrix.transpose_one,
    Matrix.one_mul, h.hJ']

lemma Wh.Je (h : Wh M L J ρ m') : J *ᵥ ones (n+1) = Pi.single 0 ρ := by
  rw [← h.he, Matrix.mulVec_mulVec, h.hJ, Matrix.one_mulVec]

lemma Wh.Jm (h : Wh M L J ρ m') : J *ᵥ M.mu = m' := by
  rw [← h.hm, Matrix.mulVec_mulVec, h.hJ, Matrix.one_mulVec]

lemma dot_JJ (u w : Fin (n+1) → ℝ) : u ⬝ᵥ ((Jᵀ * J) *ᵥ w) = (J *ᵥ u) ⬝ᵥ (J *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma Wh.sg (h : Wh M L J ρ m') : M.sigmaG2 = (ρ⁻¹) ^ 2 := by
  rw [Market.sigmaG2, h.inv, dot_JJ, h.Je, single_dotProduct, Pi.single_eq_same, inv_pow, sq]

lemma Wh.mug (h : Wh M L J ρ m') : M.muG = ρ⁻¹ * m' 0 := by
  rw [Market.muG, h.sg, h.inv, dot_JJ, h.Je, h.Jm, dotProduct_single]
  have := h.hρ
  field_simp

lemma Wh.ps (h : Wh M L J ρ m') : M.psi2 = (fun i : Fin n => m' i.succ) ⬝ᵥ (fun i => m' i.succ) := by
  rw [Market.psi2, h.mug, h.sg, h.inv, dot_JJ, h.Jm]
  have := h.hρ
  simp only [dotProduct, Fin.sum_univ_succ]
  field_simp
  ring
end params

section sample
variable {n T : ℕ} {M : Market (n+1)} {L J : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} {ρ : ℝ} {m' : Fin (n+1) → ℝ}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- everything about the sample portfolio in whitened coordinates -/
lemma main_alg (h : Wh M L J ρ m') (hT : 0 < T) {x : G} {Y : Fin n → G}
    (hY : (Matrix.gram ℝ Y).det ≠ 0) (hv : vv x Y ≠ 0) (ct : Fin T → Fin (n+1) → ℝ) (ζ : Fin (n+1) → ℝ)
    (hc0 : ∑ t, ct t = 0) (hcG : ∑ t, vecMulVec (ct t) (ct t) = Matrix.gram ℝ (Fin.cons x Y : Fin (n+1) → G))
    (X : Fin T → Fin (n+1) → ℝ) (hX : ∀ t, X t = M.mu + L *ᵥ (ct t + ζ)) (κ : ℝ) :
    (sampleCov X).det ≠ 0 ∧
    Lᵀ *ᵥ (M.wShrink κ X) = (Fin.cons ρ⁻¹ ((κ * T / M.gamma) • (S Y *ᵥ (fun i => m' i.succ + ζ i.succ)) - ρ⁻¹ • bv x Y) : Fin (n+1) → ℝ) := by
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hρ := h.hρ
  have hG : (Matrix.gram ℝ (Fin.cons x Y : Fin (n+1) → G)).det ≠ 0 := det_cons hY hv
  set Γ := Matrix.gram ℝ (Fin.cons x Y : Fin (n+1) → G) with hΓ
  have hSΓ : S (Fin.cons x Y : Fin (n+1) → G) = R (vv x Y) (bv x Y) (S Y) := S_cons hY hv
  set v := vv x Y
  set b := bv x Y
  set A := R v b (S Y) with hA
  have hΓA : Γ * A = 1 := gram_R hY hv
  have hmean : sampleMean X = M.mu + L *ᵥ ζ := by
    have h1 : ∑ t, X t = (T:ℝ) • (M.mu + L *ᵥ ζ) := by
      simp only [hX, Matrix.mulVec_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Matrix.mulVec_sum, hc0, Matrix.mulVec_zero, zero_add, smul_add, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    rw [sampleMean, h1, smul_smul, inv_mul_cancel₀ hT', one_smul]
  have hcov : sampleCov X = (T:ℝ)⁻¹ • (L * Γ * Lᵀ) := by
    rw [sampleCov, ← hcG, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have : X t - sampleMean X = L *ᵥ ct t := by rw [hX, hmean, Matrix.mulVec_add]; abel
    rw [this]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcovR : sampleCov X * ((T:ℝ) • (Jᵀ * A * J)) = 1 := by
    rw [hcov, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hT', one_smul]
    calc L * Γ * Lᵀ * (Jᵀ * A * J) = L * Γ * (Lᵀ * Jᵀ) * A * J := by simp only [Matrix.mul_assoc]
      _ = L * (Γ * A) * J := by
        rw [← Matrix.transpose_mul, h.hJ, Matrix.transpose_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hΓA, Matrix.mul_one, h.hJ']
  have hinv : (sampleCov X)⁻¹ = (T:ℝ) • (Jᵀ * A * J) := Matrix.inv_eq_right_inv hcovR
  refine ⟨fun h0 => ?_, ?_⟩
  · have := congrArg Matrix.det hcovR
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hv0 : v⁻¹ ≠ 0 := inv_ne_zero hv
  -- action of the inverse covariance
  have hact : ∀ d : Fin (n+1) → ℝ, (sampleCov X)⁻¹ *ᵥ (L *ᵥ d) = (T:ℝ) • (Jᵀ *ᵥ (A *ᵥ d)) := by
    intro d
    rw [hinv, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [show Jᵀ * A * J * L = Jᵀ * A by rw [Matrix.mul_assoc, h.hJ, Matrix.mul_one]]
  have hLJ : ∀ d : Fin (n+1) → ℝ, Lᵀ *ᵥ (Jᵀ *ᵥ d) = d := by
    intro d
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h.hJ, Matrix.transpose_one, Matrix.one_mulVec]
  have hdJ : ∀ d w : Fin (n+1) → ℝ, (L *ᵥ w) ⬝ᵥ (Jᵀ *ᵥ d) = w ⬝ᵥ d := by
    intro d w
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h.hJ, Matrix.one_mulVec]
  set g : Fin (n+1) → ℝ := Fin.cons ρ⁻¹ (-(ρ⁻¹ • b)) with hg
  have hAs : A *ᵥ (Pi.single 0 ρ) = (ρ ^ 2 * v⁻¹) • g := by
    ext i
    rw [Matrix.mulVec_single]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hg, hA]; field_simp
    · simp [hg, hA]; field_simp
  have hwG : wHatG X = Jᵀ *ᵥ g := by
    rw [wHatG, ← h.he, hact, hAs, dotProduct_smul, hdJ, single_dotProduct, Matrix.mulVec_smul, smul_smul, smul_smul]
    have : ((T:ℝ) • (ρ * ((ρ ^ 2 * v⁻¹) • g) 0))⁻¹ * (T:ℝ) * (ρ ^ 2 * v⁻¹) = 1 := by
      simp only [hg, Pi.smul_apply, Fin.cons_zero, smul_eq_mul]
      field_simp
    rw [this, one_smul]
  have hwZ : Lᵀ *ᵥ wHatZ X = (T:ℝ) • (Fin.cons 0 (S Y *ᵥ (fun i => m' i.succ + ζ i.succ)) : Fin (n+1) → ℝ) := by
    set a : Fin (n+1) → ℝ := m' + ζ with ha
    have h1 : sampleMean X = L *ᵥ a := by rw [hmean, ha, Matrix.mulVec_add, h.hm]
    have h2 : (1 - vecMulVec (ones (n+1)) (wHatG X)) *ᵥ sampleMean X = L *ᵥ (a - (g ⬝ᵥ a) • Pi.single 0 ρ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, h.he, h1,
        dotProduct_comm (wHatG X), hwG, hdJ, dotProduct_comm a g]
      ext i; simp [mul_comm]
    rw [wHatZ, BHat, ← Matrix.mulVec_mulVec, h2, hact, Matrix.mulVec_smul, hLJ]
    congr 1
    have hd : a - (g ⬝ᵥ a) • Pi.single 0 ρ = (Fin.cons (∑ j, b j * a j.succ) (fun i => a i.succ) : Fin (n+1) → ℝ) := by
      have hga : g ⬝ᵥ a = ρ⁻¹ * a 0 - ρ⁻¹ * ∑ j, b j * a j.succ := by
        simp only [dotProduct, Fin.sum_univ_succ, hg, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Fin.cons_zero, hga]
        field_simp; ring
      · simp [Pi.single_apply]
    rw [hd]
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hA, R00, R0s]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hA, Rs0, Rss]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [ha, Pi.add_apply]; ring
  have hw : M.wShrink κ X = wHatG X + (κ * M.gamma⁻¹) • wHatZ X := by
    ext i; simp only [Market.wShrink, Market.wHatMV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, hwZ, hwG, hLJ, hg]
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Fin.cons_succ, smul_eq_mul]; ring

/-- utility in whitened coordinates -/
lemma U_wh (h : Wh M L J ρ m') (w : Fin (n+1) → ℝ) (u : Fin n → ℝ) (hu : Lᵀ *ᵥ w = Fin.cons ρ⁻¹ u) :
    M.U w = M.muG - M.gamma / 2 * M.sigmaG2 + ((fun i : Fin n => m' i.succ) ⬝ᵥ u - M.gamma / 2 * qq u) := by
  have h1 : ∀ d, w ⬝ᵥ (L *ᵥ d) = (Fin.cons ρ⁻¹ u : Fin (n+1) → ℝ) ⬝ᵥ d := by
    intro d; rw [← hu, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [Market.U, ← h.hm, h1, ← h.hL, ← Matrix.mulVec_mulVec, h1, hu, h.mug, h.sg]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, qq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm (u i) (m' i.succ), Finset.sum_congr rfl fun i _ => (sq (u i)).symm]
  ring

lemma ones_wh (h : Wh M L J ρ m') (w : Fin (n+1) → ℝ) (u : Fin n → ℝ) (hu : Lᵀ *ᵥ w = Fin.cons ρ⁻¹ u) :
    w ⬝ᵥ ones (n+1) = 1 := by
  rw [← h.he, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu, dotProduct_single, Fin.cons_zero,
    inv_mul_cancel₀ h.hρ]
end sample
end EoA
end chunkJ

section chunkK
open MeasureTheory ProbabilityTheory Matrix Module RiskEU.OOSUVar
open scoped RealInnerProductSpace

namespace EoA

section meas
variable {N T : ℕ}

/-- the raw data -/
def dat (x : Fin T → EuclideanSpace ℝ (Fin N)) : Fin T → Fin N → ℝ := fun t => WithLp.ofLp (x t)

lemma cont_cov : Continuous (fun x : Fin T → EuclideanSpace ℝ (Fin N) => sampleCov (dat x)) := by
  refine continuous_matrix fun i j => ?_
  simp only [sampleCov, sampleMean, dat, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  fun_prop

lemma meas_covinv (i j : Fin N) :
    Measurable (fun x : Fin T → EuclideanSpace ℝ (Fin N) => (sampleCov (dat x))⁻¹ i j) := by
  have h1 : (fun x : Fin T → EuclideanSpace ℝ (Fin N) => (sampleCov (dat x))⁻¹ i j) =
      fun x => ((sampleCov (dat x)).det)⁻¹ * (sampleCov (dat x)).adjugate i j := by
    ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [h1]
  exact (cont_cov.matrix_det.measurable.inv).mul
    ((cont_cov.matrix_adjugate).matrix_elem i j).measurable

lemma meas_w (M : Market N) (κ : ℝ) (i : Fin N) :
    Measurable (fun x : Fin T → EuclideanSpace ℝ (Fin N) => M.wShrink κ (dat x) i) := by
  have h1 : ∀ i j, Measurable (fun x : Fin T → EuclideanSpace ℝ (Fin N) => (sampleCov (dat x))⁻¹ i j) := meas_covinv
  have h2 : ∀ i, Measurable (fun x : Fin T → EuclideanSpace ℝ (Fin N) => sampleMean (dat x) i) := fun i => by
    simp only [sampleMean, dat, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; fun_prop
  have h3 : ∀ i, Measurable (fun x : Fin T → EuclideanSpace ℝ (Fin N) => wHatG (dat x) i) := fun i => by
    simp only [wHatG, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
    exact ((Finset.measurable_sum _ fun i _ => (Finset.measurable_sum _ fun j _ =>
      (h1 i j).mul_const _).const_mul _).inv).mul (Finset.measurable_sum _ fun j _ => (h1 i j).mul_const _)
  have h4 : ∀ i, Measurable (fun x : Fin T → EuclideanSpace ℝ (Fin N) => wHatZ (dat x) i) := fun i => by
    simp only [wHatZ, BHat, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply]
    exact Finset.measurable_sum _ fun j _ => (Finset.measurable_sum _ fun k _ =>
      (h1 i k).mul (measurable_const.sub ((h3 j).const_mul _))).mul (h2 j)
  simp only [Market.wShrink, Market.wHatMV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((h3 i).const_mul _).add (((h3 i).add ((h4 i).const_mul _)).const_mul _)

lemma meas_U (M : Market N) (κ : ℝ) :
    Measurable (fun x : Fin T → EuclideanSpace ℝ (Fin N) => M.U (M.wShrink κ (dat x))) := by
  have h := meas_w (T := T) M κ
  simp only [Market.U, dotProduct, Matrix.mulVec]
  exact (Finset.measurable_sum _ fun i _ => (h i).mul_const _).sub
    ((Finset.measurable_sum _ fun i _ => (h i).mul (Finset.measurable_sum _ fun j _ => (h j).const_mul _)).const_mul _)
end meas

lemma ae_vv {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {n : ℕ} (hn : n < finrank ℝ H) :
    ∀ᵐ w ∂(mm H V n), (Matrix.gram ℝ w.2.1).det ≠ 0 ∧ vv w.1 w.2.1 ≠ 0 := by
  have hdet : ∀ᵐ q ∂((nu H n).prod (stdGaussian V)), (Matrix.gram ℝ q.1).det ≠ 0 := by
    have h0 := ae_det (H := H) (n := n) hn.le
    rw [← (measurePreserving_fst (μ := nu H n) (ν := stdGaussian V)).map_eq] at h0
    exact ae_of_ae_map measurable_fst.aemeasurable h0
  have m1 : Measurable (fun w : H × ((Fin n → H) × V) => (Matrix.gram ℝ w.2.1).det) :=
    cont_gram.matrix_det.measurable.comp (measurable_fst.comp measurable_snd)
  have m2 : Measurable (fun w : H × ((Fin n → H) × V) => vv w.1 w.2.1) := by
    unfold vv
    refine (measurable_fst.norm.pow_const 2).sub (Finset.measurable_sum _ fun i _ => (meas_bv i).mul ?_)
    exact Measurable.inner ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) measurable_fst
  have hs : MeasurableSet {w : H × ((Fin n → H) × V) | (Matrix.gram ℝ w.2.1).det ≠ 0 ∧ vv w.1 w.2.1 ≠ 0} :=
    (m1 (measurableSet_singleton 0).compl).inter (m2 (measurableSet_singleton 0).compl)
  rw [ae_iff]
  change ((stdGaussian H).prod ((nu H n).prod (stdGaussian V)))
    ({w : H × ((Fin n → H) × V) | (Matrix.gram ℝ w.2.1).det ≠ 0 ∧ vv w.1 w.2.1 ≠ 0}ᶜ) = 0
  rw [Measure.prod_apply_symm hs.compl, lintegral_eq_zero_iff']
  · filter_upwards [hdet] with q hq
    refine measure_mono_null ?_ (ae_iff.1 (std_ae_notMem _ (span_ne_top hq hn)))
    intro y hy hy'
    exact hy ⟨hq, vv_ne hq hy'⟩
  · exact (measurable_measure_prodMk_right hs.compl).aemeasurable

theorem sample_main {m T : ℕ} (M : Market (m+1+1)) (hS : M.Sigma.PosDef) (hg : 0 < M.gamma)
    (hT : m + 1 + 1 + 7 < T) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : Fin T → Ω → EuclideanSpace ℝ (Fin (m+1+1))) (hr : M.IsGaussianSample P r) (κ : ℝ) :
    (∀ᵐ ω ∂P, (sampleCov (sampleData r ω)).det ≠ 0 ∧ M.wShrink κ (sampleData r ω) ⬝ᵥ ones (m+1+1) = 1) ∧
    MemLp (fun ω => M.U (M.wShrink κ (sampleData r ω))) 2 P ∧
    ∫ ω, M.U (M.wShrink κ (sampleData r ω)) ∂P = M.muG - M.gamma / 2 * M.sigmaG2 +
      (1 / M.gamma * T / (T - ((m+1+1 : ℕ) : ℝ) - 1) * (κ * M.psi2 - κ ^ 2 * (M.psi2 + (((m+1+1 : ℕ) : ℝ) - 1) / T) *
      (T * (T - 2)) / (2 * (T - ((m+1+1 : ℕ) : ℝ)) * (T - ((m+1+1 : ℕ) : ℝ) - 3)))
        - M.gamma / 2 * (T - 2) / (T - ((m+1+1 : ℕ) : ℝ) - 1) * M.sigmaG2 + M.gamma / 2 * M.sigmaG2) ∧
    variance (fun ω => M.U (M.wShrink κ (sampleData r ω))) P =
      varGMV M.gamma T ((m+1+1 : ℕ) : ℝ) M.sigmaG2 M.psi2 + Delta M.gamma T ((m+1+1 : ℕ) : ℝ) M.sigmaG2 M.psi2 κ := by
  obtain ⟨L, J, ρ, m', hW⟩ := exists_wh M hS
  have hTpos : 0 < T := by omega
  have hTr : (0:ℝ) < T := by exact_mod_cast hTpos
  have hsq : (0:ℝ) < Real.sqrt T := Real.sqrt_pos.2 hTr
  have hsq2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTr.le
  -- the constant direction
  set u : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun _ => (Real.sqrt T)⁻¹ with hu
  have hun : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hu, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, hsq2]
      exact mul_inv_cancel₀ hTr.ne'
    nlinarith [norm_nonneg u, sq_nonneg (‖u‖ - 1)]
  have hu0 : u ≠ 0 := by rintro h; rw [h, norm_zero] at hun; exact zero_ne_one hun
  have hfr : finrank ℝ (HH u) = T - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
    rw [finrank_span_singleton hu0, finrank_euclideanSpace, Fintype.card_fin] at h1
    change finrank ℝ (Submodule.span ℝ {u})ᗮ = _
    omega
  set e : Fin (m+1) → ℝ := fun i => m' i.succ with he
  set y : EuclideanSpace ℝ (Fin (m+1+1)) → Fin (m+1) → ℝ := fun z i => m' i.succ + z i.succ * (Real.sqrt T)⁻¹ with hy
  set c : ℝ := κ * T / M.gamma with hc
  -- the two maps
  have mp1 := mp_gm hun (m+1)
  have mp2 := mp_Xm (T := T) (mu := M.mu) hS.posSemidef hW.hL
  have mp := mp2.comp mp1
  -- pointwise algebra
  have key : ∀ᵐ w ∂(mm (HH u) (EuclideanSpace ℝ (Fin (m+1+1))) (m+1)),
      (sampleCov (dat (Xm M.mu L (gm u w)))).det ≠ 0 ∧
      M.wShrink κ (dat (Xm M.mu L (gm u w))) ⬝ᵥ ones (m+1+1) = 1 ∧
      M.U (M.wShrink κ (dat (Xm M.mu L (gm u w)))) =
        M.muG - M.gamma / 2 * M.sigmaG2 + fm c ρ⁻¹ M.gamma e y w := by
    filter_upwards [ae_vv (H := HH u) (V := EuclideanSpace ℝ (Fin (m+1+1))) (n := m+1) (by rw [hfr]; omega)] with w hw
    obtain ⟨h1, h2⟩ := main_alg hW hTpos hw.1 hw.2
      (fun t i => ((Fin.cons w.1 w.2.1 : Fin (m+1+1) → HH u) i : EuclideanSpace ℝ (Fin T)) t)
      (fun i => w.2.2 i * (Real.sqrt T)⁻¹)
      (by
        ext i
        rw [Finset.sum_apply]
        have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1
          ((Fin.cons w.1 w.2.1 : Fin (m+1+1) → HH u) i).2
        rw [PiLp.inner_apply] at h0
        simp only [hu, RCLike.inner_apply, conj_trivial, ← Finset.sum_mul, ← Finset.mul_sum] at h0
        simpa [hsq.ne'] using h0)
      (by
        ext i j
        rw [Matrix.sum_apply, Matrix.gram_apply, Submodule.coe_inner, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [Matrix.vecMulVec_apply, mul_comm])
      (dat (Xm M.mu L (gm u w)))
      (fun t => by
        ext j
        simp only [dat, Xm, gm, Pi.add_apply, Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply, hu, smul_eq_mul])
      κ
    refine ⟨h1, ones_wh hW _ _ h2, ?_⟩
    rw [U_wh hW _ _ h2, fm]
  -- moments in the model
  obtain ⟨E1, E2⟩ := EM (H := HH u) (V := EuclideanSpace ℝ (Fin (m+1+1))) m (by rw [hfr]; omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    c ρ⁻¹ M.gamma e (f := fun i : Fin (m+1) => EuclideanSpace.basisFun (Fin (m+1+1)) ℝ i.succ)
    ((EuclideanSpace.basisFun (Fin (m+1+1)) ℝ).orthonormal.comp Fin.succ (Fin.succ_injective _))
    (Real.sqrt T)⁻¹ rfl rfl y
    (by intro z i; simp [hy, he, PiLp.inner_apply, mul_comm])
  have hNT : ((m+1+1 : ℕ) : ℝ) + 8 ≤ T := by exact_mod_cast hT
  have hfr' : ((finrank ℝ (HH u) : ℕ) : ℝ) = T - 1 := by rw [hfr, Nat.cast_sub (by omega)]; simp
  obtain ⟨I1, I2⟩ := final_id (T := T) (N := ((m+1+1 : ℕ) : ℝ)) (ps := M.psi2) (γ := M.gamma) (sg := M.sigmaG2) (κ := κ)
    hg.ne' hTr.ne' (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) hfr'
    (m := (m:ℝ)) (by push_cast; ring) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hc (s := ρ⁻¹) hW.sg.symm
    (t := (Real.sqrt T)⁻¹) (by rw [inv_pow, hsq2, one_div]) rfl
  rw [← hW.ps, I1] at E1
  rw [← hW.ps] at E2
  rw [I1] at I2
  -- transfer
  obtain ⟨hRm, hR⟩ := hasLaw_sample hr.1 hr.2
  have mUs := meas_U (T := T) M κ
  have hU1 : HI (Measure.pi fun _ : Fin T => multivariateGaussian (WithLp.toLp 2 M.mu) M.Sigma)
      (fun x => M.U (M.wShrink κ (dat x)) - (M.muG - M.gamma / 2 * M.sigmaG2)) _ :=
    HI.of_comp mp (mUs.sub_const _).aestronglyMeasurable
      (E1.congr (key.mono fun w hw => by
        change fm c ρ⁻¹ M.gamma e y w = M.U (M.wShrink κ (dat (Xm M.mu L (gm u w)))) - _
        rw [hw.2.2]; ring) rfl)
  have hU2 : HI (Measure.pi fun _ : Fin T => multivariateGaussian (WithLp.toLp 2 M.mu) M.Sigma)
      (fun x => (M.U (M.wShrink κ (dat x)) - (M.muG - M.gamma / 2 * M.sigmaG2)) ^ 2) _ :=
    HI.of_comp mp ((mUs.sub_const _).pow_const 2).aestronglyMeasurable
      (E2.congr (key.mono fun w hw => by
        change fm c ρ⁻¹ M.gamma e y w ^ 2 = (M.U (M.wShrink κ (dat (Xm M.mu L (gm u w)))) - _) ^ 2
        rw [hw.2.2]; ring) rfl)
  rw [← hR] at hU1 hU2
  have mUd : AEStronglyMeasurable (fun ω => M.U (M.wShrink κ (sampleData r ω)) - (M.muG - M.gamma / 2 * M.sigmaG2)) P :=
    ((mUs.sub_const (M.muG - M.gamma / 2 * M.sigmaG2)).comp_aemeasurable hRm).aestronglyMeasurable
  have hP1 : HI P (fun ω => M.U (M.wShrink κ (sampleData r ω)) - (M.muG - M.gamma / 2 * M.sigmaG2)) _ :=
    ⟨(integrable_map_measure (mUs.sub_const _).aestronglyMeasurable hRm).1 hU1.1,
      (integral_map hRm (mUs.sub_const _).aestronglyMeasurable).symm.trans hU1.2⟩
  have hP2 : HI P (fun ω => (M.U (M.wShrink κ (sampleData r ω)) - (M.muG - M.gamma / 2 * M.sigmaG2)) ^ 2) _ :=
    ⟨(integrable_map_measure ((mUs.sub_const _).pow_const 2).aestronglyMeasurable hRm).1 hU2.1,
      (integral_map hRm ((mUs.sub_const _).pow_const 2).aestronglyMeasurable).symm.trans hU2.2⟩
  have hL2 := (memLp_two_iff_integrable_sq mUd).2 hP2.1
  have hL2' : MemLp (fun ω => M.U (M.wShrink κ (sampleData r ω))) 2 P := by
    have := hL2.add (memLp_const (μ := P) (p := 2) (M.muG - M.gamma / 2 * M.sigmaG2))
    refine this.ae_eq (.of_forall fun ω => ?_)
    simp
  refine ⟨?_, hL2', ?_, ?_⟩
  · have hset : MeasurableSet {x : Fin T → EuclideanSpace ℝ (Fin (m+1+1)) |
        (sampleCov (dat x)).det ≠ 0 ∧ M.wShrink κ (dat x) ⬝ᵥ ones (m+1+1) = 1} := by
      refine (cont_cov.matrix_det.measurable (measurableSet_singleton 0).compl).inter ?_
      have : Measurable (fun x : Fin T → EuclideanSpace ℝ (Fin (m+1+1)) => M.wShrink κ (dat x) ⬝ᵥ ones (m+1+1)) := by
        have h := meas_w (T := T) M κ
        simp only [dotProduct]
        exact Finset.measurable_sum _ fun i _ => (h i).mul_const _
      exact this (measurableSet_singleton 1)
    have h1 : ∀ᵐ x ∂(P.map (fun ω t => r t ω)),
        (sampleCov (dat x)).det ≠ 0 ∧ M.wShrink κ (dat x) ⬝ᵥ ones (m+1+1) = 1 := by
      rw [hR, ← mp.map_eq, ae_map_iff mp.measurable.aemeasurable hset]
      exact key.mono fun w hw => ⟨hw.1, hw.2.1⟩
    exact ae_of_ae_map hRm h1
  · have := hP1.2
    rw [integral_sub (hL2'.integrable (by norm_num)) (integrable_const _), integral_const, probReal_univ, one_smul] at this
    linarith
  · have h1 : variance (fun ω => M.U (M.wShrink κ (sampleData r ω))) P =
        variance (fun ω => M.U (M.wShrink κ (sampleData r ω)) - (M.muG - M.gamma / 2 * M.sigmaG2)) P :=
      (variance_sub_const hL2'.aestronglyMeasurable _).symm
    rw [h1, variance_eq_sub hL2, hP1.2, ← I2]
    congr 1
    exact hP2.2
end EoA
end chunkK

open MeasureTheory ProbabilityTheory Matrix RiskEU.OOSUVar

theorem solution {N T : ℕ} (M : Market N) (hM : M.Standing T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : Fin T → Ω → EuclideanSpace ℝ (Fin N)) (hr : M.IsGaussianSample P r)
    (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun ω => M.U (M.wShrink κ (sampleData r ω))) 2 P ∧
    variance (fun ω => M.U (M.wShrink κ (sampleData r ω))) P =
      varGMV M.gamma T N M.sigmaG2 M.psi2 + Delta M.gamma T N M.sigmaG2 M.psi2 κ ∧
    MemLp (fun ω => M.U (wHatG (sampleData r ω))) 2 P ∧
    variance (fun ω => M.U (wHatG (sampleData r ω))) P =
      varGMV M.gamma T N M.sigmaG2 M.psi2 := by
  obtain ⟨hN, hT, hS, hg⟩ := hM
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 + 1 := ⟨N - 2, by omega⟩
  obtain ⟨-, h1, -, h2⟩ := EoA.sample_main M hS hg hT P r hr κ
  obtain ⟨-, h3, -, h4⟩ := EoA.sample_main M hS hg hT P r hr 0
  have e : ∀ ω, M.wShrink 0 (sampleData r ω) = wHatG (sampleData r ω) := by
    intro ω; simp [Market.wShrink]
  simp only [e] at h3 h4
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4]; simp [Delta]
