import Mathlib
import Definitions.Def_RieszMF_Linear_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal ENNReal FourierTransform Laplacian
open RieszMF.Linear

/-! ### Calculus -/

/-- `|x|^{-2}`. -/
noncomputable def ui (x : E 6) : ℝ := (‖x‖ ^ 2)⁻¹

/-- The potential. -/
noncomputable def cg (x : E 6) : ℝ := 7 * ui x - 2 * (x 0 ^ 2 * ui x ^ 2)

noncomputable abbrev p0 : E 6 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 6)

lemma ui_ne {x : E 6} (hx : x ≠ 0) : ui x ≠ 0 := by
  have := norm_pos_iff.mpr hx; unfold ui; positivity

lemma ui_nonneg (x : E 6) : 0 ≤ ui x := by unfold ui; positivity

lemma ui_mul {x : E 6} (hx : x ≠ 0) : ui x * ‖x‖ ^ 2 = 1 := by
  have := norm_pos_iff.mpr hx; unfold ui; field_simp

lemma x0_sq_le (x : E 6) : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
  have : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  rw [← sq_abs (x 0)]; gcongr

lemma hasFD_p0 (x : E 6) : HasFDerivAt (fun y : E 6 => y 0) p0 x := p0.hasFDerivAt

lemma hasFD_ui {x : E 6} (hx : x ≠ 0) :
    HasFDerivAt ui ((-2 * ui x ^ 2) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : E 6 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : ‖x‖ ^ 2 ≠ 0 := by simpa using hx
  have h3 := (hasDerivAt_inv h2).comp_hasFDerivAt x h1
  refine h3.congr_fderiv ?_
  ext v
  simp [ui]
  ring

lemma hasFD_cg {x : E 6} (hx : x ≠ 0) :
    HasFDerivAt cg ((-14 * ui x ^ 2 + 8 * (x 0 ^ 2 * ui x ^ 3)) • innerSL ℝ x
      - (4 * (x 0 * ui x ^ 2)) • p0) x := by
  have hu := hasFD_ui hx
  have := (hu.const_mul 7).sub ((((hasFD_p0 x).pow 2).mul (hu.pow 2)).const_mul 2)
  refine this.congr_fderiv ?_
  ext v
  simp
  ring

lemma hasFD_dcg {x : E 6} (hx : x ≠ 0) (w : E 6) :
    HasFDerivAt (fun y => fderiv ℝ cg y w)
      ((inner ℝ x w) • ((56 * ui x ^ 3 - 48 * (x 0 ^ 2 * ui x ^ 4)) • innerSL ℝ x
          + (16 * (x 0 * ui x ^ 3)) • p0)
        + (-14 * ui x ^ 2 + 8 * (x 0 ^ 2 * ui x ^ 3)) • innerSL ℝ w
        - (w 0) • ((4 * ui x ^ 2) • p0 - (16 * (x 0 * ui x ^ 3)) • innerSL ℝ x)) x := by
  have hu := hasFD_ui hx
  have hw : HasFDerivAt (fun y : E 6 => inner ℝ y w) (innerSL ℝ w) x := by
    have := (innerSL ℝ w).hasFDerivAt (x := x)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  have h1 := (((hu.pow 2).const_mul (-14)).add
    ((((hasFD_p0 x).pow 2).mul (hu.pow 3)).const_mul 8)).mul hw
  have h2 := (((hasFD_p0 x).mul (hu.pow 2)).const_mul 4).mul_const (w 0)
  have h3 := h1.sub h2
  have he : (fun y => fderiv ℝ cg y w) =ᶠ[𝓝 x] fun y =>
      (-14 * ui y ^ 2 + 8 * (y 0 ^ 2 * ui y ^ 3)) * inner ℝ y w - 4 * (y 0 * ui y ^ 2) * w 0 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [(hasFD_cg hy).fderiv]
    simp
  refine (h3.congr_of_eventuallyEq he).congr_fderiv ?_
  ext v
  simp
  ring

lemma ui_contDiffAt {x : E 6} (hx : x ≠ 0) {n : WithTop ℕ∞} : ContDiffAt ℝ n ui x := by
  unfold ui
  exact (contDiff_norm_sq ℝ).contDiffAt.inv (by simpa using hx)

lemma cg_contDiffAt {x : E 6} (hx : x ≠ 0) {n : WithTop ℕ∞} : ContDiffAt ℝ n cg x := by
  have h := ui_contDiffAt hx (n := n)
  have h0 : ContDiffAt ℝ n (fun y : E 6 => y 0) x := p0.contDiff.contDiffAt
  exact (contDiffAt_const.mul h).sub (contDiffAt_const.mul ((h0.pow 2).mul (h.pow 2)))

lemma cg_laplacian {x : E 6} (hx : x ≠ 0) :
    Δ cg x = -32 * (ui x ^ 2 - x 0 ^ 2 * ui x ^ 3) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis cg
    (EuclideanSpace.basisFun (Fin 6) ℝ)]
  have hd : DifferentiableAt ℝ (fderiv ℝ cg) x :=
    ((cg_contDiffAt hx (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ w v : E 6, fderiv ℝ (fderiv ℝ cg) x v w = fderiv ℝ (fun y => fderiv ℝ cg y w) x v := by
    intro w v
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  simp only [iteratedFDeriv_two_apply, h1, (hasFD_dcg hx _).fderiv]
  have hu := ui_mul hx
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six] at hu
  simp [Fin.sum_univ_six, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  linear_combination (56 * ui x ^ 2 - 48 * (x 0 ^ 2 * ui x ^ 3)) * hu

/-! ### Fourier transform of the potential -/

lemma ae_ne0 : ∀ᵐ x : E 6 ∂volume, x ≠ 0 := by
  rw [ae_iff]; simp

lemma wint {w : E 6 → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα : α < 6) (hm : Measurable w)
    (hw : ∀ x, x ≠ 0 → |w x| ≤ C * ‖x‖ ^ (-α)) (χ : SchwartzMap (E 6) ℂ) :
    Integrable (fun x => (w x : ℂ) * χ x) volume := by
  have hmeas : AEStronglyMeasurable (fun x => (w x : ℂ) * χ x) volume :=
    (Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul χ.continuous.aestronglyMeasurable
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖χ x‖ ≤ B := ⟨_, fun x => SchwartzMap.norm_le_seminorm ℝ χ x⟩
  have h1 : IntegrableOn (fun x => (w x : ℂ) * χ x) (ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := C * B) (α := α) (by simp) (by simpa using hα)
      (ae_restrict_of_ae ?_) hmeas
    filter_upwards [ae_ne0] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul (hw x hx) (hB x) (norm_nonneg _) (by positivity)
    linarith
  have h2 : IntegrableOn (fun x => (w x : ℂ) * χ x) (ball 0 1)ᶜ volume := by
    refine Integrable.mono' (χ.integrable.norm.const_mul C).integrableOn hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).2 (Eventually.of_forall fun x hx => ?_)
    have hx1 : 1 ≤ ‖x‖ := by simpa using hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((hw x hx0).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E 6) 1)]
  exact h1.union h2

lemma sub_swap {K : E 6 → ℝ → ℝ} (hK : Measurable (Function.uncurry K))
    (hK0 : ∀ x t, 0 < t → 0 ≤ K x t) {W : E 6 → ℝ} (hWm : Measurable W) {C α : ℝ}
    (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα : α < 6) (hW : ∀ x, x ≠ 0 → |W x| ≤ C * ‖x‖ ^ (-α))
    (hKi : ∀ x, x ≠ 0 → IntegrableOn (K x) (Ioi 0) ∧ ∫ t in Ioi 0, K x t = W x)
    (χ : SchwartzMap (E 6) ℂ) :
    ∫ x, (W x : ℂ) * χ x = ∫ t in Ioi (0 : ℝ), ∫ x, (K x t : ℂ) * χ x := by
  have hp : Integrable (Function.uncurry fun (x : E 6) (t : ℝ) => (K x t : ℂ) * χ x)
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (x : E 6) (t : ℝ) => (K x t : ℂ) * χ x)
        (volume.prod (volume.restrict (Ioi 0))) :=
      ((Complex.measurable_ofReal.comp hK).mul
        (χ.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    constructor
    · filter_upwards [ae_ne0] with x hx
      show Integrable (fun t => (K x t : ℂ) * χ x) (volume.restrict (Ioi 0))
      exact Integrable.mul_const (Integrable.ofReal (𝕜 := ℂ) (hKi x hx).1) (χ x)
    · refine (wint hC hα0 hα hWm hW χ).norm.congr ?_
      filter_upwards [ae_ne0] with x hx
      have h1 : ∀ t ∈ Ioi (0 : ℝ), ‖(K x t : ℂ) * χ x‖ = K x t * ‖χ x‖ := by
        intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK0 x t ht)]
      have h0 : 0 ≤ W x := by
        rw [← (hKi x hx).2]; exact setIntegral_nonneg measurableSet_Ioi fun t ht => hK0 x t ht
      simp only [Function.uncurry_apply_pair]
      rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_mul_const, (hKi x hx).2,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  rw [← integral_integral_swap hp]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0] with x hx
  rw [integral_mul_const, integral_complex_ofReal, (hKi x hx).2]

lemma gauss_ft {t : ℝ} (ht : 0 < t) (χ : SchwartzMap (E 6) ℂ) :
    ∫ x : E 6, ((Real.exp (-(Real.pi * ‖x‖ ^ 2 * t)) : ℝ) : ℂ) * (𝓕 χ) x
      = ∫ x : E 6, (((t⁻¹) ^ 3 * Real.exp (-(Real.pi * ‖x‖ ^ 2 * t⁻¹)) : ℝ) : ℂ) * χ x := by
  set b : ℂ := ((Real.pi * t : ℝ) : ℂ) with hb
  have hbr : 0 < b.re := by rw [hb, Complex.ofReal_re]; positivity
  have hγ : Integrable (fun v : E 6 => Complex.exp (-b * ‖v‖ ^ 2)) volume := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hbr 0 (0 : E 6)
  have h1 := VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
    (L := innerₗ (E 6)) Real.continuous_fourierChar continuous_inner hγ (χ.integrable (μ := volume))
  have h2 : ∫ ξ : E 6, 𝓕 (fun v : E 6 => Complex.exp (-b * ‖v‖ ^ 2)) ξ * χ ξ
      = ∫ x : E 6, Complex.exp (-b * ‖x‖ ^ 2) * (𝓕 (⇑χ)) x := by
    simpa using! h1
  have e1 : ∀ x : E 6, ((Real.exp (-(Real.pi * ‖x‖ ^ 2 * t)) : ℝ) : ℂ)
      = Complex.exp (-b * ‖x‖ ^ 2) := by
    intro x; rw [hb]; push_cast; congr 1; ring
  have e2 : ∀ x : E 6, (((t⁻¹) ^ 3 * Real.exp (-(Real.pi * ‖x‖ ^ 2 * t⁻¹)) : ℝ) : ℂ)
      = 𝓕 (fun v : E 6 => Complex.exp (-b * ‖v‖ ^ 2)) x := by
    intro x
    rw [fourier_gaussian_innerProductSpace hbr]
    have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have h3 : ((Module.finrank ℝ (E 6) : ℂ) / 2) = ((3 : ℕ) : ℂ) := by
      simp; norm_num
    rw [h3, Complex.cpow_natCast, hb]
    push_cast
    congr 2
    · field_simp
    · field_simp
  simp_rw [e1, e2, SchwartzMap.fourier_coe]
  exact h2.symm

lemma riesz_ft {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 3)
    (χ : SchwartzMap (E 6) ℂ) :
    ∫ x : E 6, (((1 / (Real.pi * ‖x‖ ^ 2)) ^ a * Real.Gamma a : ℝ) : ℂ) * (𝓕 χ) x
      = ∫ x : E 6, (((1 / (Real.pi * ‖x‖ ^ 2)) ^ b * Real.Gamma b : ℝ) : ℂ) * χ x := by
  have hπ := Real.pi_pos
  have hbound : ∀ c : ℝ, 0 < c → ∀ x : E 6, x ≠ 0 →
      |(1 / (Real.pi * ‖x‖ ^ 2)) ^ c * Real.Gamma c|
        ≤ ((1 / Real.pi) ^ c * Real.Gamma c) * ‖x‖ ^ (-(2 * c)) := by
    intro c hc x hx
    have hn := norm_pos_iff.mpr hx
    have hG := Real.Gamma_pos_of_pos hc
    rw [abs_of_nonneg (by positivity)]
    have : (1 / (Real.pi * ‖x‖ ^ 2)) = (1 / Real.pi) * ‖x‖ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hn.le]; norm_cast; field_simp
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn.le]
    apply le_of_eq; ring_nf
  have hmW : ∀ c : ℝ, Measurable fun x : E 6 =>
      (1 / (Real.pi * ‖x‖ ^ 2)) ^ c * Real.Gamma c := by
    intro c; fun_prop
  have hI1 : ∀ c : ℝ, 0 < c → ∀ x : E 6, x ≠ 0 →
      ∫ t in Ioi (0 : ℝ), t ^ (c - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2 * t))
        = (1 / (Real.pi * ‖x‖ ^ 2)) ^ c * Real.Gamma c := by
    intro c hc x hx
    have hn := norm_pos_iff.mpr hx
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi hc (by positivity)
  have hpos : ∀ c : ℝ, 0 < c → ∀ x : E 6, x ≠ 0 →
      (1 / (Real.pi * ‖x‖ ^ 2)) ^ c * Real.Gamma c ≠ 0 := by
    intro c hc x hx
    have hn := norm_pos_iff.mpr hx
    have hG := Real.Gamma_pos_of_pos hc
    positivity
  have hGa := Real.Gamma_pos_of_pos ha
  have hGb := Real.Gamma_pos_of_pos hb
  rw [sub_swap (K := fun x t => t ^ (a - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2 * t)))
      (by unfold Function.uncurry; fun_prop) (fun x t ht => by positivity) (hmW a)
      (C := (1 / Real.pi) ^ a * Real.Gamma a) (by positivity)
      (by positivity) (by linarith : 2 * a < 6) (hbound a ha)
      (fun x hx => ⟨Integrable.of_integral_ne_zero (by rw [hI1 a ha x hx]; exact hpos a ha x hx),
        hI1 a ha x hx⟩) (𝓕 χ)]
  have hI2 : ∀ x : E 6, x ≠ 0 →
      ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * ((t⁻¹) ^ 3 * Real.exp (-(Real.pi * ‖x‖ ^ 2 * t⁻¹)))
        = (1 / (Real.pi * ‖x‖ ^ 2)) ^ b * Real.Gamma b := by
    intro x hx
    rw [← hI1 b hb x hx, ← integral_comp_rpow_Ioi _ (by norm_num : (-1 : ℝ) ≠ 0)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [Real.rpow_neg_one, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, abs_neg, abs_one, one_mul,
      ← Real.rpow_natCast, inv_inv,
      ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    · congr 1
      push_cast
      linarith
    · rw [inv_inv]
  rw [sub_swap (K := fun x t => t ^ (a - 1) *
        ((t⁻¹) ^ 3 * Real.exp (-(Real.pi * ‖x‖ ^ 2 * t⁻¹))))
      (by unfold Function.uncurry; fun_prop) (fun x t ht => by positivity) (hmW b)
      (C := (1 / Real.pi) ^ b * Real.Gamma b) (by positivity)
      (by positivity) (by linarith : 2 * b < 6) (hbound b hb)
      (fun x hx => ⟨Integrable.of_integral_ne_zero (by rw [hI2 x hx]; exact hpos b hb x hx),
        hI2 x hx⟩) χ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h := gauss_ft ht χ
  have e : ∀ (u v w : ℂ), u * v * w = u * (v * w) := fun u v w => mul_assoc u v w
  simp only [Complex.ofReal_mul (t ^ (a - 1)), e, integral_const_mul]
  rw [h]

/-! ### Assembly of the Fourier transform -/

lemma w_int {i j n : ℕ} (h : 2 * j = i + n) (hn : n < 6) (χ : SchwartzMap (E 6) ℂ) :
    Integrable (fun x : E 6 => ((x 0 ^ i * ui x ^ j : ℝ) : ℂ) * χ x) volume := by
  refine wint (w := fun x : E 6 => x 0 ^ i * ui x ^ j) (C := 1) (α := n) zero_le_one
    (by positivity) (by exact_mod_cast hn) (by unfold ui; fun_prop) ?_ χ
  intro x hx
  have hr := norm_pos_iff.mpr hx
  have h0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  rw [abs_mul, abs_pow, abs_of_nonneg (pow_nonneg (ui_nonneg x) j), one_mul,
    Real.rpow_neg hr.le, Real.rpow_natCast]
  have h1 : ui x ^ j = (‖x‖ ^ i)⁻¹ * (‖x‖ ^ n)⁻¹ := by
    unfold ui
    rw [inv_pow, ← pow_mul, h, pow_add, mul_inv]
  rw [h1, ← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  gcongr

lemma fd_ofReal {f : E 6 → ℝ} {f' : E 6 →L[ℝ] ℝ} {x : E 6} (h : HasFDerivAt f f' x) (v : E 6) :
    DifferentiableAt ℝ (fun y => (f y : ℂ)) x ∧ fderiv ℝ (fun y => (f y : ℂ)) x v = (f' v : ℂ) := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp x h
  have h2 : HasFDerivAt (fun y => (f y : ℂ)) (Complex.ofRealCLM.comp f') x := h1
  exact ⟨h2.differentiableAt, by rw [h2.fderiv]; simp⟩

noncomputable abbrev e0 : E 6 := EuclideanSpace.single 0 1

open LineDeriv in
lemma ibp_aux {f : E 6 → ℝ} {f' : E 6 → ℝ}
    (hf : ∀ x, x ≠ 0 → ∃ F : E 6 →L[ℝ] ℝ, HasFDerivAt f F x ∧ F e0 = f' x)
    (χ : SchwartzMap (E 6) ℂ) (hχ : ∀ᶠ x in 𝓝 (0 : E 6), χ x = 0)
    (h1 : Integrable (fun x => (f x : ℂ) * χ x) volume)
    (h2 : Integrable (fun x => (f' x : ℂ) * χ x) volume)
    (h3 : Integrable (fun x => (f x : ℂ) * (∂_{e0} χ) x) volume) :
    ∫ x, (f x : ℂ) * (∂_{e0} χ) x = - ∫ x, (f' x : ℂ) * χ x := by
  have h0 : (0 : E 6) ∉ tsupport χ := by
    rw [notMem_tsupport_iff_eventuallyEq]; exact hχ
  have ha : (fun x => fderiv ℝ (fun y => (f y : ℂ)) x e0 * χ x)
      =ᵐ[volume] fun x => (f' x : ℂ) * χ x := by
    filter_upwards [ae_ne0] with x hx
    obtain ⟨F, hF, hF'⟩ := hf x hx
    rw [(fd_ofReal hF e0).2, hF']
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E 6)))
    (f := fun y => (f y : ℂ)) (g := χ) (v := e0) (h2.congr ha.symm)
    (by simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using h3) h1
    (fun x hx => by
      have hx0 : x ≠ 0 := by rintro rfl; exact h0 hx
      obtain ⟨F, hF, -⟩ := hf x hx0
      exact (fd_ofReal hF e0).1)
    (fun x _ => χ.differentiableAt)
  rw [integral_congr_ae ha] at this
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using this

open LineDeriv in
lemma vanish_deriv (χ : SchwartzMap (E 6) ℂ) (hχ : ∀ᶠ x in 𝓝 (0 : E 6), χ x = 0) :
    ∀ᶠ x in 𝓝 (0 : E 6), (∂_{e0} χ) x = 0 := by
  filter_upwards [hχ.eventually_nhds] with x hx
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have : (χ : E 6 → ℂ) =ᶠ[𝓝 x] fun _ => 0 := hx
  rw [this.fderiv_eq]; simp

open LineDeriv in
lemma ibp2 (φ : SchwartzMap (E 6) ℂ) (hφ : ∀ᶠ x in 𝓝 (0 : E 6), φ x = 0) :
    ∫ x : E 6, (ui x : ℂ) * (∂_{e0} (∂_{e0} φ)) x
      = -2 * (∫ x : E 6, ((ui x ^ 2 : ℝ) : ℂ) * φ x)
        + 8 * ∫ x : E 6, ((x 0 ^ 2 * ui x ^ 3 : ℝ) : ℂ) * φ x := by
  have k1 : ∀ χ : SchwartzMap (E 6) ℂ, Integrable (fun x : E 6 => (ui x : ℂ) * χ x) volume := by
    intro χ; simpa using w_int (i := 0) (j := 1) (n := 2) rfl (by norm_num) χ
  have k2 : ∀ χ : SchwartzMap (E 6) ℂ,
      Integrable (fun x : E 6 => ((ui x ^ 2 : ℝ) : ℂ) * χ x) volume := by
    intro χ; simpa using w_int (i := 0) (j := 2) (n := 4) rfl (by norm_num) χ
  have k3 : ∀ χ : SchwartzMap (E 6) ℂ,
      Integrable (fun x : E 6 => ((x 0 * ui x ^ 2 : ℝ) : ℂ) * χ x) volume := by
    intro χ; simpa using w_int (i := 1) (j := 2) (n := 3) rfl (by norm_num) χ
  have k4 := w_int (i := 2) (j := 3) (n := 4) rfl (by norm_num) φ
  have s1 := ibp_aux (f := ui) (f' := fun x => -2 * (x 0 * ui x ^ 2))
    (fun x hx => ⟨_, hasFD_ui hx, by
      simp [EuclideanSpace.inner_single_right]; ring⟩)
    (∂_{e0} φ) (vanish_deriv φ hφ) (k1 _)
    (((k3 (∂_{e0} φ)).const_mul (-2)).congr (Eventually.of_forall fun x => by push_cast; ring))
    (k1 _)
  have s2 := ibp_aux (f := fun x => x 0 * ui x ^ 2)
    (f' := fun x => ui x ^ 2 - 4 * (x 0 ^ 2 * ui x ^ 3))
    (fun x hx => ⟨_, (hasFD_p0 x).mul ((hasFD_ui hx).pow 2), by
      simp [EuclideanSpace.inner_single_right]; ring⟩)
    φ hφ (k3 _)
    (((k2 φ).sub (k4.const_mul 4)).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]; push_cast; ring))
    (k3 _)
  rw [s1]
  have e1 : ∀ x : E 6, ((-2 * (x 0 * ui x ^ 2) : ℝ) : ℂ) * (∂_{e0} φ) x
      = -2 * (((x 0 * ui x ^ 2 : ℝ) : ℂ) * (∂_{e0} φ) x) := by intro x; push_cast; ring
  have e2 : ∀ x : E 6, ((ui x ^ 2 - 4 * (x 0 ^ 2 * ui x ^ 3) : ℝ) : ℂ) * φ x
      = ((ui x ^ 2 : ℝ) : ℂ) * φ x - 4 * (((x 0 ^ 2 * ui x ^ 3 : ℝ) : ℂ) * φ x) := by
    intro x; push_cast; ring
  simp_rw [e1]
  rw [integral_const_mul, s2]
  simp_rw [e2]
  rw [integral_sub (k2 φ) (k4.const_mul 4), integral_const_mul]
  ring

lemma rft12 (χ : SchwartzMap (E 6) ℂ) :
    ∫ x : E 6, (ui x : ℂ) * (𝓕 χ) x
      = (Real.pi : ℂ)⁻¹ * ∫ x : E 6, ((ui x ^ 2 : ℝ) : ℂ) * χ x := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h := riesz_ft (a := 1) (b := 2) one_pos two_pos (by norm_num) χ
  have e1 : ∀ x : E 6, (((1 / (Real.pi * ‖x‖ ^ 2)) ^ (1 : ℝ) * Real.Gamma 1 : ℝ) : ℂ) * (𝓕 χ) x
      = (Real.pi : ℂ)⁻¹ * ((ui x : ℂ) * (𝓕 χ) x) := by
    intro x; rw [Real.rpow_one, Real.Gamma_one, ui]; push_cast; rw [one_div, mul_inv]; ring
  have e2 : ∀ x : E 6, (((1 / (Real.pi * ‖x‖ ^ 2)) ^ (2 : ℝ) * Real.Gamma 2 : ℝ) : ℂ) * χ x
      = ((Real.pi : ℂ)⁻¹) ^ 2 * (((ui x ^ 2 : ℝ) : ℂ) * χ x) := by
    intro x; rw [Real.rpow_two, Real.Gamma_two, ui]; push_cast; rw [one_div, mul_inv]; ring
  simp_rw [e1, e2] at h
  rw [integral_const_mul, integral_const_mul, pow_two, mul_assoc] at h
  exact mul_left_cancel₀ (inv_ne_zero hπ) h

lemma rft21 (χ : SchwartzMap (E 6) ℂ) :
    ∫ x : E 6, ((ui x ^ 2 : ℝ) : ℂ) * (𝓕 χ) x
      = (Real.pi : ℂ) * ∫ x : E 6, (ui x : ℂ) * χ x := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h := riesz_ft (a := 2) (b := 1) two_pos one_pos (by norm_num) χ
  have e1 : ∀ x : E 6, (((1 / (Real.pi * ‖x‖ ^ 2)) ^ (1 : ℝ) * Real.Gamma 1 : ℝ) : ℂ) * χ x
      = (Real.pi : ℂ)⁻¹ * ((ui x : ℂ) * χ x) := by
    intro x; rw [Real.rpow_one, Real.Gamma_one, ui]; push_cast; rw [one_div, mul_inv]; ring
  have e2 : ∀ x : E 6, (((1 / (Real.pi * ‖x‖ ^ 2)) ^ (2 : ℝ) * Real.Gamma 2 : ℝ) : ℂ) * (𝓕 χ) x
      = ((Real.pi : ℂ)⁻¹) ^ 2 * (((ui x ^ 2 : ℝ) : ℂ) * (𝓕 χ) x) := by
    intro x; rw [Real.rpow_two, Real.Gamma_two, ui]; push_cast; rw [one_div, mul_inv]; ring
  simp_rw [e1, e2] at h
  rw [integral_const_mul, integral_const_mul] at h
  have h2 := congrArg (fun z => (Real.pi : ℂ) ^ 2 * z) h
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ, one_pow, one_mul] at h2
  rw [h2]; field_simp

/-- The Fourier transform of the potential. -/
noncomputable def cgh (ξ : E 6) : ℝ :=
  6 / Real.pi * ui ξ ^ 2 + 4 / Real.pi * (ξ 0 ^ 2 * ui ξ ^ 3)

open LineDeriv in
lemma cg_ft : FTOffZero cg cgh := by
  intro φ hφ
  have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hin : ∀ x : E 6, inner ℝ x e0 = x 0 := by
    intro x; simp [EuclideanSpace.inner_single_right]
  have htg : Function.HasTemperateGrowth (fun x : E 6 => inner ℝ x e0) := by fun_prop
  set ψ : SchwartzMap (E 6) ℂ := ∂_{e0} (∂_{e0} φ) with hψ
  have h1 : ∀ x : E 6, (𝓕 ψ) x
      = (2 * Real.pi * Complex.I) ^ 2 * ((((x 0) ^ 2 : ℝ) : ℂ) * (𝓕 φ) x) := by
    intro x
    rw [hψ, SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_lineDerivOp_eq]
    simp only [map_smul, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg]
    simp only [hin, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  have hc : ((2 * Real.pi * Complex.I) ^ 2 : ℂ) = -4 * (Real.pi : ℂ) ^ 2 := by
    rw [mul_pow, mul_pow, Complex.I_sq]; ring
  have k1 : ∀ χ : SchwartzMap (E 6) ℂ, Integrable (fun x : E 6 => (ui x : ℂ) * χ x) volume := by
    intro χ; simpa using w_int (i := 0) (j := 1) (n := 2) rfl (by norm_num) χ
  have k2 : ∀ χ : SchwartzMap (E 6) ℂ,
      Integrable (fun x : E 6 => ((ui x ^ 2 : ℝ) : ℂ) * χ x) volume := by
    intro χ; simpa using w_int (i := 0) (j := 2) (n := 4) rfl (by norm_num) χ
  have k4 := w_int (i := 2) (j := 3) (n := 4) rfl (by norm_num) φ
  have e1 : ∀ x : E 6, (cg x : ℂ) * 𝓕 (⇑φ) x
      = 7 * ((ui x : ℂ) * (𝓕 φ) x)
        + (2 * (Real.pi : ℂ) ^ 2)⁻¹ * (((ui x ^ 2 : ℝ) : ℂ) * (𝓕 ψ) x) := by
    intro x
    rw [h1, hc, SchwartzMap.fourier_coe, cg]
    push_cast
    field_simp
    ring
  have e2 : ∀ x : E 6, (cgh x : ℂ) * φ x
      = 6 / (Real.pi : ℂ) * (((ui x ^ 2 : ℝ) : ℂ) * φ x)
        + 4 / (Real.pi : ℂ) * (((x 0 ^ 2 * ui x ^ 3 : ℝ) : ℂ) * φ x) := by
    intro x; rw [cgh]; push_cast; ring
  simp_rw [e1, e2]
  refine ⟨((k1 _).const_mul 7).add ((k2 _).const_mul _),
    ((k2 _).const_mul _).add (k4.const_mul _), ?_⟩
  rw [integral_add ((k1 _).const_mul 7) ((k2 _).const_mul _),
    integral_add ((k2 _).const_mul _) (k4.const_mul _)]
  simp only [integral_const_mul]
  rw [rft12, rft21, hψ, ibp2 φ hφ]
  field_simp
  ring

/-! ### The assumptions -/

lemma cg_deriv_bound (k : ℕ) : ∃ C : ℝ, ∀ x : E 6, x ≠ 0 →
    ‖iteratedFDeriv ℝ k cg x‖ ≤ C * (‖x‖⁻¹) ^ (2 + k) := by
  have hcont : ContinuousOn (fun x : E 6 => ‖iteratedFDeriv ℝ k cg x‖) (sphere 0 1) := by
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    exact (((cg_contDiffAt hx0 (n := k)).iteratedFDeriv_right (m := 0)
      (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E 6) 1).bddAbove_image hcont
  refine ⟨C, fun x hx => ?_⟩
  have hr := norm_pos_iff.mpr hx
  set c : ℝ := ‖x‖⁻¹ with hc
  have hcpos : 0 < c := by positivity
  let L : E 6 ≃L[ℝ] E 6 := ContinuousLinearEquiv.smulLeft (Units.mk0 c hcpos.ne')
  have hL : ∀ y, L y = c • y := fun y => rfl
  have hLn : ‖(L : E 6 →L[ℝ] E 6)‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hcpos.le fun y => ?_
    show ‖L y‖ ≤ _
    rw [hL, norm_smul, Real.norm_of_nonneg hcpos.le]
  have hhom : cg = fun y => c ^ 2 • (cg ∘ L) y := by
    funext y
    simp only [Function.comp, hL, cg, ui, norm_smul, Real.norm_of_nonneg hcpos.le, smul_eq_mul,
      PiLp.smul_apply]
    by_cases hy : y = 0
    · simp [hy]
    have := norm_pos_iff.mpr hy
    field_simp
  have hLx : ‖L x‖ = 1 := by
    rw [hL, norm_smul, Real.norm_of_nonneg hcpos.le, hc, inv_mul_cancel₀ hr.ne']
  have hLx0 : L x ≠ 0 := by intro h; simp [h] at hLx
  have hcomp : iteratedFDeriv ℝ k (cg ∘ L) x
      = (iteratedFDeriv ℝ k cg (L x)).compContinuousLinearMap fun _ => (L : E 6 →L[ℝ] E 6) := by
    have := L.iteratedFDerivWithin_comp_right cg uniqueDiffOn_univ (x := x) (mem_univ _) k
    simpa [iteratedFDerivWithin_univ] using this
  have hd : ContDiffAt ℝ k (cg ∘ L) x :=
    ContDiffAt.comp x (cg_contDiffAt hLx0) L.contDiff.contDiffAt
  have h1 : ‖iteratedFDeriv ℝ k cg (L x)‖ ≤ C := hC ⟨L x, by simpa using hLx, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
  rw [hhom, iteratedFDeriv_const_smul_apply' hd, norm_smul, hcomp,
    Real.norm_of_nonneg (by positivity)]
  calc c ^ 2 * ‖(iteratedFDeriv ℝ k cg (L x)).compContinuousLinearMap
          fun _ => (L : E 6 →L[ℝ] E 6)‖
      ≤ c ^ 2 * (C * c ^ k) := by
        gcongr
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
    _ = C * c ^ (2 + k) := by ring

lemma cg_I : AssumpI cg := by
  intro x; simp [cg, ui]

lemma lap_nonneg {x : E 6} (hx : x ≠ 0) : 0 ≤ ui x ^ 2 - x 0 ^ 2 * ui x ^ 3 := by
  have h1 := x0_sq_le x
  have h2 := ui_mul hx
  have h3 := ui_nonneg x
  have : ui x ^ 2 - x 0 ^ 2 * ui x ^ 3 = ui x ^ 3 * (‖x‖ ^ 2 - x 0 ^ 2) := by
    linear_combination (-(ui x ^ 2)) * h2
  rw [this]
  exact mul_nonneg (pow_nonneg h3 3) (by linarith)

lemma cg_III : AssumpIII cg 1 := by
  refine ⟨one_pos, fun x hx _ => ?_⟩
  rw [cg_laplacian hx]
  have := lap_nonneg hx
  linarith

lemma cg_IV : AssumpIV 6 2 cg := by
  refine ⟨fun x hx => (cg_contDiffAt hx).contDiffWithinAt, fun k => ?_⟩
  obtain ⟨C, hC⟩ := cg_deriv_bound k
  refine ⟨C, fun x hx => (hC x hx).trans (le_of_eq ?_)⟩
  have hr := norm_pos_iff.mpr hx
  have : ‖x‖ ^ (-((2 : ℝ) + k)) = (‖x‖⁻¹) ^ (2 + k) := by
    rw [Real.rpow_neg hr.le, inv_pow, ← Real.rpow_natCast]; push_cast; rfl
  rw [this]; simp

lemma cg_VI : AssumpVI 6 2 cg := by
  have hπ := Real.pi_pos
  refine ⟨6 / Real.pi, 10 / Real.pi, cgh, by positivity, by positivity, fun ξ hξ => ?_, cg_ft⟩
  have hr := norm_pos_iff.mpr hξ
  have h4 : ‖ξ‖ ^ (((6 : ℕ) : ℝ) - 2) = ‖ξ‖ ^ 4 := by
    rw [← Real.rpow_natCast]; norm_num
  have hu : ∀ c : ℝ, c / ‖ξ‖ ^ 4 = c * ui ξ ^ 2 := by
    intro c; unfold ui; field_simp
  rw [h4, hu, hu, cgh]
  have h1 := lap_nonneg hξ
  have h2 : 0 ≤ ξ 0 ^ 2 * ui ξ ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg (ui_nonneg _) _)
  constructor
  · have : 0 ≤ 4 / Real.pi * (ξ 0 ^ 2 * ui ξ ^ 3) := by positivity
    linarith
  · have : 4 / Real.pi * (ξ 0 ^ 2 * ui ξ ^ 3) ≤ 4 / Real.pi * ui ξ ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : 10 / Real.pi * ui ξ ^ 2 = 6 / Real.pi * ui ξ ^ 2 + 4 / Real.pi * ui ξ ^ 2 := by ring
    linarith

lemma cg_VIII : AssumpVIII 6 2 cg 1 := by
  intro h; norm_num at h

/-! ### The counterexample -/

/-- `-Δ cg` off the origin. -/
noncomputable def q (x : E 6) : ℝ := 32 * (ui x ^ 2 - x 0 ^ 2 * ui x ^ 3)

lemma q_nonneg (x : E 6) : 0 ≤ q x := by
  by_cases hx : x = 0
  · simp [hx, q, ui]
  · have := lap_nonneg hx; unfold q; linarith

lemma q_even (x : E 6) : q (-x) = q x := by simp [q, ui]

lemma q_eq {x : E 6} (hx : x ≠ 0) : -Δ cg x = q x := by
  rw [cg_laplacian hx, q]; ring

lemma q_line {c : ℝ} (hc : c ≠ 0) : q (c • e0) = 0 := by
  have h1 : ‖c • e0‖ ^ 2 = c ^ 2 := by simp [norm_smul, e0]
  have h2 : (c • e0) 0 = c := by simp [e0]
  rw [q, ui, h1, h2]
  field_simp
  ring

lemma q_locInt : LocallyIntegrable q (volume : Measure (E 6)) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 32) (α := 4) (by simp) (by simp; norm_num) ?_
    (by unfold q ui; fun_prop)
  filter_upwards [ae_ne0] with x hx
  have hr := norm_pos_iff.mpr hx
  rw [Real.norm_of_nonneg (q_nonneg x)]
  have h2 : 0 ≤ x 0 ^ 2 * ui x ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg (ui_nonneg _) _)
  have h4 : ‖x‖ ^ (-4 : ℝ) = ui x ^ 2 := by
    rw [Real.rpow_neg hr.le, ui, inv_pow, ← pow_mul]; norm_cast
  rw [h4, q]; linarith

noncomputable def bmp : ContDiffBump (0 : E 6) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def mu (x : E 6) : ℝ := bmp.normed volume x

lemma mu_cont : Continuous mu := bmp.continuous_normed
lemma mu_supp : HasCompactSupport mu := bmp.hasCompactSupport_normed
lemma mu_nonneg (x : E 6) : 0 ≤ mu x := bmp.nonneg_normed x
lemma mu_int : ∫ x, mu x = 1 := bmp.integral_normed
lemma mu_integrable : Integrable mu volume := bmp.integrable_normed
lemma mu_pos {x : E 6} (hx : ‖x‖ < 2) : mu x ≠ 0 := by
  have : x ∈ Function.support (bmp.normed (volume : Measure (E 6))) := by
    rw [bmp.support_normed_eq]; simpa [bmp] using hx
  exact this

lemma mu_prob : IsProbDensityLinfty mu :=
  ⟨mu_integrable, mu_cont.memLp_of_hasCompactSupport mu_supp,
    Eventually.of_forall mu_nonneg, mu_int⟩

/-- the potential generated by `mu`. -/
noncomputable def A (x : E 6) : ℝ := ∫ y, q (x - y) * mu y

lemma A_cont : Continuous A := by
  have h := mu_supp.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) q_locInt mu_cont
  refine h.congr fun x => ?_
  rw [convolution_eq_swap]; rfl

lemma A_integrable (x : E 6) : Integrable (fun y => q (x - y) * mu y) volume := by
  have h := mu_supp.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) q_locInt mu_cont x
  exact h.integrable_swap

lemma A_nonneg (x : E 6) : 0 ≤ A x :=
  integral_nonneg fun y => mul_nonneg (q_nonneg _) (mu_nonneg _)

lemma A_zero_pos : 0 < A 0 := by
  unfold A
  rw [integral_pos_iff_support_of_nonneg (fun y => mul_nonneg (q_nonneg _) (mu_nonneg _))
    (A_integrable 0)]
  set U : Set (E 6) := ball 0 2 ∩ {y | y 1 ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ball.inter
    (isOpen_ne.preimage (EuclideanSpace.proj (1 : Fin 6) : E 6 →L[ℝ] ℝ).continuous)
  have hUn : U.Nonempty := ⟨EuclideanSpace.single 1 1, by simp, by simp⟩
  refine (hUo.measure_pos volume hUn).trans_le (measure_mono fun y hy => ?_)
  have hy1 : y 1 ≠ 0 := hy.2
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  have hq : q (0 - y) ≠ 0 := by
    rw [zero_sub, q_even, q]
    have h2 := ui_mul hy0
    have h3 := ui_ne hy0
    have : ui y ^ 2 - y 0 ^ 2 * ui y ^ 3 = ui y ^ 3 * (‖y‖ ^ 2 - y 0 ^ 2) := by
      linear_combination (-(ui y ^ 2)) * h2
    rw [this, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]
    have h4 : 0 < y 1 ^ 2 := by positivity
    refine mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ h3) (ne_of_gt ?_))
    nlinarith [sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4), sq_nonneg (y 5)]
  exact mul_ne_zero hq (mu_pos (by simpa using hy.1))

noncomputable def B : ℝ := ∫ x, A x * mu x

lemma Amu_integrable : Integrable (fun x => A x * mu x) volume :=
  (A_cont.mul mu_cont).integrable_of_hasCompactSupport mu_supp.mul_left

lemma B_pos : 0 < B :=
  (A_cont.mul mu_cont).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    mu_supp.mul_left (fun x => mul_nonneg (A_nonneg x) (mu_nonneg x))
    (mul_ne_zero A_zero_pos.ne' (mu_pos (by simp)))

lemma exists_large : ∃ x, 3 / 4 * B < A x := by
  by_contra h
  push Not at h
  have h1 : B ≤ ∫ x, 3 / 4 * B * mu x :=
    integral_mono Amu_integrable (mu_integrable.const_mul _) fun x =>
      mul_le_mul_of_nonneg_right (h x) (mu_nonneg x)
  rw [integral_const_mul, mu_int] at h1
  have := B_pos
  linarith

lemma ae_ne' (x : E 6) : ∀ᵐ y : E 6 ∂volume, y ≠ x := by
  rw [ae_iff]; simp

lemma cross (x : E 6) :
    ∫ y, (-Δ cg (x - y) + -Δ cg (y - x)) * mu y = 2 * A x := by
  rw [A, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne' x] with y hy
  rw [q_eq (sub_ne_zero.mpr hy.symm), q_eq (sub_ne_zero.mpr hy), ← neg_sub x y, q_even]
  ring

lemma dbl : ∫ x', ∫ y, -Δ cg (x' - y) * mu x' * mu y = B := by
  unfold B
  refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
  simp only
  rw [A, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne' x'] with y hy
  rw [q_eq (sub_ne_zero.mpr hy.symm)]
  ring

theorem solution : ¬ (∀ (d : ℕ) (hd : 3 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s < d - 2)
    (g : E d → ℝ) (r₀ : ℝ) (h1 : AssumpI g) (h3 : AssumpIII g r₀) (h4 : AssumpIV d s g)
    (h6 : AssumpVI d s g) (h8 : AssumpVIII d s g r₀),
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ x : Fin N → E d, Pairwise (fun i j => x i ≠ x j) →
      ∀ μ : E d → ℝ, IsProbDensityLinfty μ →
        -C * (1 + RieszMF.Linear.lpNorm μ ⊤) *
            (N : ℝ) ^ (-(min 2 ((d : ℝ) - s - 2) / min (s + 4) d))
          ≤ RieszMF.Linear.offDiag N (fun a b => -Δ g (a - b)) x μ) := by
  intro H
  obtain ⟨C, -, hH⟩ := H 6 (by norm_num) 2 (by norm_num) (by norm_num) cg 1 cg_I cg_III cg_IV
    cg_VI cg_VIII
  obtain ⟨z, hz⟩ := exists_large
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
    (A_cont.continuousAt.eventually (lt_mem_nhds hz))
  have hB := B_pos
  have key : ∀ N : ℕ, 0 < N →
      -C * (1 + RieszMF.Linear.lpNorm mu ⊤) * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ -(B / 2) := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set x : Fin N → E 6 := fun i => z + (ρ * (i : ℕ) / N) • e0 with hx
    have hdiff : ∀ i j, x i - x j = (ρ * ((i : ℕ) - (j : ℕ) : ℝ) / N) • e0 := by
      intro i j
      simp only [hx, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1; ring
    have hcoef : ∀ i j : Fin N, i ≠ j → (ρ * ((i : ℕ) - (j : ℕ) : ℝ) / N) ≠ 0 := by
      intro i j hij
      have : ((i : ℕ) : ℝ) - (j : ℕ) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast fun h => hij (Fin.ext h)
      positivity
    have he : e0 ≠ 0 := by
      intro h; have := congrArg norm h; simp [e0] at this
    have hne : ∀ i j, i ≠ j → x i - x j ≠ 0 := by
      intro i j hij; rw [hdiff]; exact smul_ne_zero (hcoef i j hij) he
    have h := hH N hN x (fun i j hij => sub_ne_zero.mp (hne i j hij)) mu mu_prob
    have hexp : (-(min 2 (((6 : ℕ) : ℝ) - 2 - 2) / min ((2 : ℝ) + 4) ((6 : ℕ) : ℝ)))
        = -(1 / 3 : ℝ) := by norm_num
    rw [hexp] at h
    refine h.trans ?_
    have hA : ∀ i, 3 / 4 * B < A (x i) := by
      intro i
      apply hball
      have hi : ((i : ℕ) : ℝ) < N := by exact_mod_cast i.2
      rw [hx, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_smul]
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [e0, EuclideanSpace.norm_single, norm_one, mul_one]
      rw [div_lt_iff₀ hNr]
      exact mul_lt_mul_of_pos_left hi hρ
    have hsum0 : ∑ i, ∑ j ∈ Finset.univ.erase i, -Δ cg (x i - x j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [q_eq (hne i j hij), hdiff, q_line (hcoef i j hij)]
    have hS : (N : ℝ) * (3 / 2 * B) ≤ ∑ i, 2 * A (x i) := by
      have : ∑ _i : Fin N, 3 / 2 * B ≤ ∑ i, 2 * A (x i) :=
        Finset.sum_le_sum fun i _ => by have := hA i; linarith
      simpa using this
    have h2 : 3 / 2 * B ≤ 1 / (N : ℝ) * ∑ i, 2 * A (x i) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hNr]; linarith
    unfold RieszMF.Linear.offDiag
    simp only [cross, dbl]
    rw [hsum0]
    linarith
  have hlim : Tendsto (fun N : ℕ => -C * (1 + RieszMF.Linear.lpNorm mu ⊤) *
      (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul (-C * (1 + RieszMF.Linear.lpNorm mu ⊤))
    simpa using this
  have := le_of_tendsto hlim (eventually_atTop.2 ⟨1, fun N hN => key N hN⟩)
  linarith
