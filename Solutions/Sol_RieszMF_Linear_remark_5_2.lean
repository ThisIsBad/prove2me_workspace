import Mathlib
import Definitions.Def_RieszMF_Linear_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal ENNReal FourierTransform Laplacian
open RieszMF.Linear

section Part1

/-! ### Gaussians -/

lemma gauss_poly {b : ℝ} (hb : 0 < b) (M : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ M * Real.exp (-b * r ^ 2) ≤ Real.exp b * (M.factorial * (2 / b) ^ M) := by
  have h1 : (1 + r) ^ M ≤ (M.factorial * (2 / b) ^ M) * Real.exp (b / 2 * (1 + r) ^ 2) := by
    have h := Real.pow_div_factorial_le_exp (b / 2 * (1 + r) ^ 2) (by positivity) M
    rw [div_le_iff₀ (by positivity)] at h
    have h2 : (1 + r) ^ M ≤ (1 + r) ^ (2 * M) := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (1 + r) ^ (2 * M) = (2 / b) ^ M * (b / 2 * (1 + r) ^ 2) ^ M := by
      rw [← mul_pow, pow_mul]; congr 1; field_simp
    calc (1 + r) ^ M ≤ (2 / b) ^ M * (b / 2 * (1 + r) ^ 2) ^ M := h2.trans h3.le
      _ ≤ (2 / b) ^ M * (Real.exp (b / 2 * (1 + r) ^ 2) * M.factorial) := by gcongr
      _ = _ := by ring
  have h4 : Real.exp (b / 2 * (1 + r) ^ 2) * Real.exp (-b * r ^ 2) ≤ Real.exp b := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (r - 1)]
  calc (1 + r) ^ M * Real.exp (-b * r ^ 2)
      ≤ (M.factorial * (2 / b) ^ M) * Real.exp (b / 2 * (1 + r) ^ 2) * Real.exp (-b * r ^ 2) := by
        gcongr
    _ = (M.factorial * (2 / b) ^ M) * (Real.exp (b / 2 * (1 + r) ^ 2) * Real.exp (-b * r ^ 2)) := by
        ring
    _ ≤ (M.factorial * (2 / b) ^ M) * Real.exp b := by gcongr
    _ = _ := by ring

/-- The Gaussian `e^{-b|x|²}` as a Schwartz function. -/
noncomputable def gaussS (d : ℕ) {b : ℝ} (hb : 0 < b) : SchwartzMap (E d) ℝ where
  toFun x := Real.exp (-b * ‖x‖ ^ 2)
  smooth' := Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  decay' := by
    intro k n
    have htg : Function.HasTemperateGrowth (fun x : E d => -b * ‖x‖ ^ 2) :=
      (Function.HasTemperateGrowth.const (-b)).mul (by fun_prop)
    obtain ⟨l, C, hC, hb1⟩ := htg.norm_iteratedFDeriv_le_uniform n
    refine ⟨n.factorial * (C + 1) ^ n *
      (Real.exp b * ((k + l * n).factorial * (2 / b) ^ (k + l * n))), fun x => ?_⟩
    have h1 : ‖iteratedFDeriv ℝ n (Real.exp ∘ fun x : E d => -b * ‖x‖ ^ 2) x‖
        ≤ n.factorial * Real.exp (-b * ‖x‖ ^ 2) * ((C + 1) * (1 + ‖x‖) ^ l) ^ n := by
      refine norm_iteratedFDeriv_comp_le (N := n) (Real.contDiff_exp)
        (contDiff_const.mul (contDiff_norm_sq ℝ)) le_rfl x
        (fun i _ => ?_) (fun i hi hin => ?_)
      · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      · have h2 : 1 ≤ (C + 1) * (1 + ‖x‖) ^ l := by
          have : 1 ≤ (1 + ‖x‖) ^ l := one_le_pow₀ (by linarith [norm_nonneg x])
          nlinarith
        calc _ ≤ C * (1 + ‖x‖) ^ l := hb1 i hin x
          _ ≤ (C + 1) * (1 + ‖x‖) ^ l := by gcongr; linarith
          _ ≤ _ := le_self_pow₀ h2 (by omega)
    have h3 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := by gcongr; linarith [norm_nonneg x]
    have h4 := gauss_poly hb (k + l * n) ‖x‖ (norm_nonneg _)
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E d => Real.exp (-b * ‖x‖ ^ 2)) x‖
        ≤ (1 + ‖x‖) ^ k *
          (n.factorial * Real.exp (-b * ‖x‖ ^ 2) * ((C + 1) * (1 + ‖x‖) ^ l) ^ n) := by
          gcongr; exact h1
      _ = n.factorial * (C + 1) ^ n * ((1 + ‖x‖) ^ (k + l * n) * Real.exp (-b * ‖x‖ ^ 2)) := by
          rw [mul_pow, pow_add, pow_mul]; ring
      _ ≤ _ := by gcongr

variable {d : ℕ}

/-- The heat kernel centred at `z` as a (complex) Schwartz function. -/
noncomputable def PhiS (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (z : E d) : SchwartzMap (E d) ℂ :=
  SchwartzMap.compSubConstCLM ℂ z (SchwartzMap.postcompCLM Complex.ofRealCLM
    (((4 * Real.pi * τ) ^ (-(d : ℝ) / 2)) • gaussS d (b := 1 / (4 * τ)) (by positivity)))

lemma PhiS_apply {τ : ℝ} (hτ : 0 < τ) (z x : E d) :
    PhiS d hτ z x = ((heatKernel d τ (x - z) : ℝ) : ℂ) := by
  rw [PhiS, SchwartzMap.compSubConstCLM_apply, SchwartzMap.postcompCLM_apply]
  show ((((4 * Real.pi * τ) ^ (-(d : ℝ) / 2)) * Real.exp (-(1 / (4 * τ)) * ‖x - z‖ ^ 2) : ℝ) : ℂ) = _
  rw [heatKernel]
  congr 3; ring

lemma hk_pos {τ : ℝ} (hτ : 0 < τ) (x : E d) : 0 < heatKernel d τ x := by
  unfold heatKernel; have := Real.pi_pos; positivity

lemma hk_neg (τ : ℝ) (x : E d) : heatKernel d τ (-x) = heatKernel d τ x := by
  simp [heatKernel]

lemma hk_symm (τ : ℝ) (x y : E d) : heatKernel d τ (x - y) = heatKernel d τ (y - x) := by
  rw [← hk_neg, neg_sub]

lemma hk_cont (τ : ℝ) : Continuous (heatKernel d τ) := by
  unfold heatKernel; fun_prop

lemma hk_le {τ : ℝ} (hτ : 0 < τ) (x : E d) : heatKernel d τ x ≤ heatKernel d τ 0 := by
  unfold heatKernel
  have := Real.pi_pos
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [norm_zero]
  have : 0 ≤ ‖x‖ ^ 2 / (4 * τ) := by positivity
  rw [neg_div]; simp; exact this

lemma hk_anti {τ : ℝ} (hτ : 0 < τ) {x y : E d} (h : ‖x‖ ≤ ‖y‖) :
    heatKernel d τ y ≤ heatKernel d τ x := by
  unfold heatKernel
  have := Real.pi_pos
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]; gcongr

lemma hk_integral {τ : ℝ} (hτ : 0 < τ) : ∫ x : E d, heatKernel d τ x = 1 := by
  have hπ := Real.pi_pos
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E d)
    (b := 1 / (4 * τ)) (by positivity)
  unfold heatKernel
  rw [integral_const_mul]
  have e : ∀ x : E d, Real.exp (-‖x‖ ^ 2 / (4 * τ)) = Real.exp (-(1 / (4 * τ)) * ‖x‖ ^ 2) := by
    intro x; congr 1; ring
  simp_rw [e]
  rw [h, finrank_euclideanSpace_fin]
  have : Real.pi / (1 / (4 * τ)) = 4 * Real.pi * τ := by field_simp
  rw [this, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]

lemma hk_integrable {τ : ℝ} (hτ : 0 < τ) : Integrable (heatKernel d τ) volume :=
  Integrable.of_integral_ne_zero (by rw [hk_integral hτ]; exact one_ne_zero)

lemma hk_integral_shift {τ : ℝ} (hτ : 0 < τ) (z : E d) :
    ∫ x : E d, heatKernel d τ (z - x) = 1 := by
  rw [integral_sub_left_eq_self (fun x => heatKernel d τ x) volume z, hk_integral hτ]

lemma hk_integrable_shift {τ : ℝ} (hτ : 0 < τ) (z : E d) :
    Integrable (fun x => heatKernel d τ (z - x)) volume :=
  (hk_integrable hτ).comp_sub_left z

/-- Fourier transform of the shifted heat kernel. -/
lemma PhiS_fourier {τ : ℝ} (hτ : 0 < τ) (z ξ : E d) :
    𝓕 (PhiS d hτ z) ξ = Complex.exp (-(2 * Real.pi * inner ℝ z ξ : ℝ) * Complex.I) *
      ((Real.exp (-(4 * Real.pi ^ 2 * τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have h0 : 𝓕 (fun v : E d => ((heatKernel d τ v : ℝ) : ℂ)) ξ
      = ((Real.exp (-(4 * Real.pi ^ 2 * τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    set b : ℂ := ((1 / (4 * τ) : ℝ) : ℂ) with hb
    have hbr : 0 < b.re := by rw [hb, Complex.ofReal_re]; positivity
    have h := fourier_gaussian_innerProductSpace (V := E d) hbr ξ
    have e : (fun v : E d => ((heatKernel d τ v : ℝ) : ℂ))
        = fun v => (((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • Complex.exp (-b * ‖v‖ ^ 2) := by
      funext v
      rw [heatKernel, hb, Complex.ofReal_mul, Complex.ofReal_exp, smul_eq_mul]
      congr 2; push_cast; ring
    have h2 : 𝓕 (fun v : E d => (((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        Complex.exp (-b * ‖v‖ ^ 2)) ξ
        = (((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          𝓕 (fun v : E d => Complex.exp (-b * ‖v‖ ^ 2)) ξ := by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [e, h2, h, finrank_euclideanSpace_fin]
    have h3 : (Real.pi : ℂ) / b = ((4 * Real.pi * τ : ℝ) : ℂ) := by
      rw [hb, ← Complex.ofReal_div]; congr 1; field_simp
    have h4 : ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h3, h4, ← Complex.ofReal_cpow (by positivity), ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
      one_mul, Complex.ofReal_exp]
    congr 1
    rw [hb]; push_cast; field_simp
  rw [SchwartzMap.fourier_coe, ← h0, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul,
    ← integral_add_right_eq_self _ z]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, smul_eq_mul, PhiS_apply, add_sub_cancel_right]
  rw [← mul_assoc]
  congr 1
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
  congr 1
  rw [inner_add_left]
  push_cast; ring

/-! ### Integrability against Schwartz functions -/

lemma ae_ne0 (hd : 0 < d) : ∀ᵐ x : E d ∂volume, x ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (E d) := inferInstance
  rw [ae_iff]; simp

lemma ball_pow_integrable (hd : 0 < d) {β : ℝ} (hβ : β < d) (r : ℝ) :
    IntegrableOn (fun x : E d => ‖x‖ ^ (-β)) (ball 0 r) volume := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := β) (by rw [finrank_euclideanSpace_fin]; exact hd) (by simpa using hβ)
    (Eventually.of_forall fun x => ?_) (by fun_prop : Measurable _).aestronglyMeasurable
  rw [one_mul, Real.norm_of_nonneg (by positivity)]

lemma wint (hd : 0 < d) {w : E d → ℝ} {C β : ℝ} (hC : 0 ≤ C) (hβ0 : 0 ≤ β) (hβ : β < d)
    (hm : AEStronglyMeasurable w volume)
    (hw : ∀ x, x ≠ 0 → |w x| ≤ C * ((1 + ‖x‖) * (1 + ‖x‖ ^ (-β)))) (χ : SchwartzMap (E d) ℂ) :
    Integrable (fun x => (w x : ℂ) * χ x) volume := by
  have hmeas : AEStronglyMeasurable (fun x => (w x : ℂ) * χ x) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul χ.continuous.aestronglyMeasurable
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖χ x‖ ≤ B := ⟨_, fun x => SchwartzMap.norm_le_seminorm ℝ χ x⟩
  have h1 : IntegrableOn (fun x => (w x : ℂ) * χ x) (ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := (4 * C) * B) (α := β) (by rw [finrank_euclideanSpace_fin]; exact hd)
      (by simpa using hβ) ((ae_restrict_iff' measurableSet_ball).2 ?_) hmeas
    filter_upwards [ae_ne0 hd] with x hx hxb
    have hx1 : ‖x‖ ≤ 1 := by simpa using (mem_ball_zero_iff.mp hxb).le
    have hr := norm_pos_iff.mpr hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : (1 : ℝ) ≤ ‖x‖ ^ (-β) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hx1 (by linarith)
    have h3 : |w x| ≤ 4 * C * ‖x‖ ^ (-β) := by
      refine (hw x hx).trans ?_
      have : (1 + ‖x‖) * (1 + ‖x‖ ^ (-β)) ≤ 2 * (2 * ‖x‖ ^ (-β)) := by
        gcongr
        · linarith
        · linarith
      nlinarith
    have := mul_le_mul h3 (hB x) (norm_nonneg _) (by positivity)
    linarith
  have h2 : IntegrableOn (fun x => (w x : ℂ) * χ x) (ball 0 1)ᶜ volume := by
    have hi : Integrable (fun x => (2 * C) * (‖χ x‖ + ‖x‖ ^ 1 * ‖χ x‖)) volume :=
      (χ.integrable.norm.add (χ.integrable_pow_mul volume 1)).const_mul _
    refine Integrable.mono' hi.integrableOn hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).2 (Eventually.of_forall fun x hx => ?_)
    have hx1 : 1 ≤ ‖x‖ := by simpa using hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 : ‖x‖ ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h4 : |w x| ≤ 2 * C * (1 + ‖x‖) := by
      refine (hw x hx0).trans ?_
      have : (1 + ‖x‖) * (1 + ‖x‖ ^ (-β)) ≤ (1 + ‖x‖) * 2 := by gcongr; linarith
      nlinarith
    calc |w x| * ‖χ x‖ ≤ 2 * C * (1 + ‖x‖) * ‖χ x‖ := by gcongr
      _ = _ := by ring
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E d) 1)]
  exact h1.union h2

lemma wint_real (hd : 0 < d) {w : E d → ℝ} {C β : ℝ} (hC : 0 ≤ C) (hβ0 : 0 ≤ β) (hβ : β < d)
    (hm : AEStronglyMeasurable w volume)
    (hw : ∀ x, x ≠ 0 → |w x| ≤ C * ((1 + ‖x‖) * (1 + ‖x‖ ^ (-β)))) {τ : ℝ} (hτ : 0 < τ) (z : E d) :
    Integrable (fun x => w x * heatKernel d τ (z - x)) volume := by
  have h := (wint hd hC hβ0 hβ hm hw (PhiS d hτ z)).re
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [PhiS_apply, ← Complex.ofReal_mul]
  rw [hk_symm]; simp

end Part1

section Part2

variable {d : ℕ}

/-! ### Growth of the potential -/

/-- the logarithmic weight, present only for `s = 0`. -/
noncomputable def lg (s : ℝ) (x : E d) : ℝ := if s = 0 then Real.log (1 + ‖x‖) else 0

lemma lg_nonneg (s : ℝ) (x : E d) : 0 ≤ lg s x := by
  unfold lg; split_ifs
  · exact Real.log_nonneg (by linarith [norm_nonneg x])
  · exact le_rfl

lemma lg_le (s : ℝ) (x : E d) : lg s x ≤ ‖x‖ := by
  unfold lg; split_ifs
  · have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖x‖ by positivity); linarith
  · exact norm_nonneg x

lemma lg_add (s : ℝ) (x y : E d) : lg s (x + y) ≤ lg s x + lg s y := by
  unfold lg; split_ifs
  · rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have := norm_add_le x y
    nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  · simp

lemma lg_neg (s : ℝ) (x : E d) : lg s (-x) = lg s x := by simp [lg]

lemma lg_cont (s : ℝ) : Continuous (lg s : E d → ℝ) := by
  unfold lg; split_ifs
  · exact Continuous.log (by fun_prop) (fun x => by positivity)
  · exact continuous_const

/-- The quantitative consequences of (iv) that are used below. -/
structure GB (d : ℕ) (s : ℝ) (g : E d → ℝ) (A β : ℝ) : Prop where
  hd : 3 ≤ d
  hA : 1 ≤ A
  hβ1 : 1 ≤ β
  hβd : β ≤ d - 2
  sm : ∀ x : E d, x ≠ 0 → ContDiffAt ℝ 3 g x
  meas : Measurable g
  b0 : ∀ x : E d, x ≠ 0 → |g x| ≤ A * (1 + lg s x + ‖x‖ ^ (-β))
  b1 : ∀ x : E d, x ≠ 0 → ‖fderiv ℝ g x‖ ≤ A * (‖x‖⁻¹ + ‖x‖ ^ (-(β + 1)))
  b2 : ∀ x : E d, x ≠ 0 → ‖iteratedFDeriv ℝ 2 g x‖ ≤ A * (1 + ‖x‖ ^ (-(β + 2)))

lemma rpow_split {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) :
    r ^ (-a) ≤ 1 + r ^ (-b) := by
  rcases le_total r 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hr h (neg_le_neg hab)
    linarith
  · have := Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr ha)
    have h2 : 0 ≤ r ^ (-b) := by positivity
    linarith

lemma rpow_split1 {r a b : ℝ} (hr : 0 < r) (ha : 1 ≤ a) (hab : a ≤ b) :
    r ^ (-a) ≤ r⁻¹ + r ^ (-b) := by
  have h1 : r⁻¹ = r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  have h0 : 0 < r ^ (-1 : ℝ) := by positivity
  rcases le_total r 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hr h (neg_le_neg hab)
    rw [h1]; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (neg_le_neg ha)
    have h2 : 0 ≤ r ^ (-b) := by positivity
    rw [h1]; linarith

lemma gb_of_IV (hd : 3 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ d - 2) {g : E d → ℝ}
    (h4 : AssumpIV d s g) : ∃ A β, GB d s g A β := by
  obtain ⟨hsm, hb⟩ := h4
  obtain ⟨C0, h0⟩ := hb 0
  obtain ⟨C1, h1⟩ := hb 1
  obtain ⟨C2, h2⟩ := hb 2
  set A := 1 + |C0| + |C1| + |C2| with hA
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have a0 := abs_nonneg C0
  have a1 := abs_nonneg C1
  have a2 := abs_nonneg C2
  have l0 := le_abs_self C0
  have l1 := le_abs_self C1
  have l2 := le_abs_self C2
  have hs1 : s ≤ max s 1 := le_max_left _ _
  refine ⟨A, max s 1, hd, by linarith, le_max_right _ _, max_le hsd (by linarith), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ((hsm x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le
      (by
        have h3 : (((3 : ℕ∞)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
        exact h3)
  · exact measurable_of_continuousOn_compl_singleton 0 hsm.continuousOn
  · intro x hx
    have hr := norm_pos_iff.mpr hx
    have h := h0 x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have hz : 0 ≤ ‖x‖ ^ (-(max s 1)) := by positivity
    refine h.trans ?_
    have key : ‖x‖ ^ (-(s + ((0 : ℕ) : ℝ))) + |Real.log ‖x‖| * (if s = 0 ∧ 0 = 0 then 1 else 0)
        ≤ 1 + lg s x + ‖x‖ ^ (-(max s 1)) := by
      by_cases hs : s = 0
      · subst hs
        simp only [lg, and_self, if_true, mul_one, Nat.cast_zero, add_zero, neg_zero,
          Real.rpow_zero, max_eq_right zero_le_one, Real.rpow_neg_one]
        have : |Real.log ‖x‖| ≤ Real.log (1 + ‖x‖) + ‖x‖⁻¹ := by
          have e0 : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith)
          have e1 : 0 < ‖x‖⁻¹ := by positivity
          rw [abs_le]; constructor
          · have := Real.log_le_sub_one_of_pos e1
            rw [Real.log_inv] at this; linarith
          · have := Real.log_le_log hr (show ‖x‖ ≤ 1 + ‖x‖ by linarith); linarith
        linarith
      · have := rpow_split hr hs0 hs1
        simp only [lg, hs, false_and, if_false, mul_zero, add_zero, Nat.cast_zero]
        exact this
    have k0 : 0 ≤ ‖x‖ ^ (-(s + ((0 : ℕ) : ℝ))) + |Real.log ‖x‖| * (if s = 0 ∧ 0 = 0 then 1 else 0) := by
      positivity
    calc _ ≤ |C0| * _ := mul_le_mul_of_nonneg_right l0 k0
      _ ≤ A * _ := mul_le_mul (by linarith) key k0 (by linarith)
  · intro x hx
    have hr := norm_pos_iff.mpr hx
    have h := h1 x hx
    rw [norm_iteratedFDeriv_one] at h
    simp only [one_ne_zero, and_false, if_false, mul_zero, add_zero, Nat.cast_one] at h
    refine h.trans ?_
    have key := rpow_split1 hr (show 1 ≤ s + 1 by linarith) (show s + 1 ≤ max s 1 + 1 by linarith)
    have k0 : 0 ≤ ‖x‖ ^ (-(s + 1)) := by positivity
    calc _ ≤ |C1| * _ := mul_le_mul_of_nonneg_right l1 k0
      _ ≤ A * _ := mul_le_mul (by linarith) key k0 (by linarith)
  · intro x hx
    have hr := norm_pos_iff.mpr hx
    have h := h2 x hx
    simp only [OfNat.ofNat_ne_zero, and_false, if_false, mul_zero, add_zero, Nat.cast_ofNat] at h
    refine h.trans ?_
    have key := rpow_split hr (show 0 ≤ s + 2 by linarith) (show s + 2 ≤ max s 1 + 2 by linarith)
    have k0 : 0 ≤ ‖x‖ ^ (-(s + 2)) := by positivity
    calc _ ≤ |C2| * _ := mul_le_mul_of_nonneg_right l2 k0
      _ ≤ A * _ := mul_le_mul (by linarith) key k0 (by linarith)

namespace GB
variable {s : ℝ} {g : E d → ℝ} {A β : ℝ}

lemma d0 (h : GB d s g A β) : 0 < d := by have := h.hd; omega
lemma βd (h : GB d s g A β) : β < d := by have := h.hβd; linarith
lemma β0 (h : GB d s g A β) : 0 ≤ β := by have := h.hβ1; linarith
lemma A0 (h : GB d s g A β) : 0 ≤ A := by have := h.hA; linarith

lemma b0' (h : GB d s g A β) (x : E d) (hx : x ≠ 0) :
    |g x| ≤ A * ((1 + ‖x‖) * (1 + ‖x‖ ^ (-β))) := by
  refine (h.b0 x hx).trans (mul_le_mul_of_nonneg_left ?_ h.A0)
  have h1 := lg_le s x
  have h2 : 0 ≤ ‖x‖ ^ (-β) := by positivity
  nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) h2]

lemma int_hk (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (z : E d) :
    Integrable (fun x => g x * heatKernel d t (z - x)) volume :=
  wint_real h.d0 h.A0 h.β0 h.βd h.meas.aestronglyMeasurable h.b0' ht z

/-- near part -/
lemma near_int (h : GB d s g A β) : Integrable ((ball (0 : E d) 1).indicator g) volume := by
  rw [integrable_indicator_iff measurableSet_ball]
  have hi := ((ball_pow_integrable h.d0 h.βd 1).const_mul (4 * A))
  refine hi.mono' h.meas.aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' measurableSet_ball).2 ?_
  filter_upwards [ae_ne0 h.d0] with x hx hxb
  have hx1 : ‖x‖ ≤ 1 := by simpa using (mem_ball_zero_iff.mp hxb).le
  have h2 : (1 : ℝ) ≤ ‖x‖ ^ (-β) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hx) hx1 (by linarith [h.β0])
  rw [Real.norm_eq_abs]
  refine (h.b0' x hx).trans ?_
  have : (1 + ‖x‖) * (1 + ‖x‖ ^ (-β)) ≤ 2 * (2 * ‖x‖ ^ (-β)) := by
    gcongr
    · linarith
    · linarith
  have := mul_le_mul_of_nonneg_left this h.A0
  linarith

lemma far_le (h : GB d s g A β) (x : E d) :
    |(ball (0 : E d) 1)ᶜ.indicator g x| ≤ A * (2 + lg s x) := by
  have hl := lg_nonneg s x
  have hA := h.A0
  by_cases hx : x ∈ (ball (0 : E d) 1)ᶜ
  · rw [indicator_of_mem hx]
    have hx1 : 1 ≤ ‖x‖ := by simpa using hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have h3 : ‖x‖ ^ (-β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [h.β0])
    exact (h.b0 x hx0).trans (mul_le_mul_of_nonneg_left (by linarith) hA)
  · rw [indicator_of_notMem hx, abs_zero]; positivity

lemma far_meas (h : GB d s g A β) : Measurable ((ball (0 : E d) 1)ᶜ.indicator g) :=
  h.meas.indicator measurableSet_ball.compl

lemma far_diff (h : GB d s g A β) (w : E d) :
    (∃ M, ∀ a, |(ball (0 : E d) 1)ᶜ.indicator g (w + a) - (ball (0 : E d) 1)ᶜ.indicator g a| ≤ M) ∧
    Tendsto (fun a => (ball (0 : E d) 1)ᶜ.indicator g (w + a) - (ball (0 : E d) 1)ᶜ.indicator g a)
      (cocompact (E d)) (𝓝 0) := by
  have hA := h.A0
  have key : ∀ a : E d, ‖w‖ + 2 ≤ ‖a‖ →
      |(ball (0 : E d) 1)ᶜ.indicator g (w + a) - (ball (0 : E d) 1)ᶜ.indicator g a|
        ≤ 2 * A * ‖w‖ * (‖a‖ - ‖w‖)⁻¹ := by
    intro a ha
    have hpos : 0 < ‖a‖ - ‖w‖ := by linarith
    have hball : ∀ x ∈ closedBall a ‖w‖, ‖a‖ - ‖w‖ ≤ ‖x‖ := by
      intro x hx
      have h1 : ‖x - a‖ ≤ ‖w‖ := by simpa [dist_eq_norm] using hx
      have h2 := norm_sub_norm_le a x
      rw [norm_sub_rev] at h2; linarith
    have hwa : w + a ∈ closedBall a ‖w‖ := by simp [dist_eq_norm]
    have haa : a ∈ closedBall a ‖w‖ := by simp
    have m1 : w + a ∈ (ball (0 : E d) 1)ᶜ := by
      have := hball _ hwa; simp only [mem_compl_iff, mem_ball_zero_iff, not_lt]; linarith
    have m2 : a ∈ (ball (0 : E d) 1)ᶜ := by
      have := hball _ haa; simp only [mem_compl_iff, mem_ball_zero_iff, not_lt]; linarith
    rw [indicator_of_mem m1, indicator_of_mem m2]
    have := (convex_closedBall a ‖w‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
      (C := 2 * A * (‖a‖ - ‖w‖)⁻¹)
      (fun x hx => ((h.sm x (norm_pos_iff.mp (by linarith [hball x hx]))).differentiableAt
        (by norm_num)))
      (fun x hx => by
        have hx1 := hball x hx
        have hx0 : 0 < ‖x‖ := by linarith
        refine (h.b1 x (norm_pos_iff.mp hx0)).trans ?_
        have e1 : ‖x‖⁻¹ ≤ (‖a‖ - ‖w‖)⁻¹ := by gcongr
        have e2 : ‖x‖ ^ (-(β + 1)) ≤ ‖x‖⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [h.β0])
        have : ‖x‖⁻¹ + ‖x‖ ^ (-(β + 1)) ≤ 2 * (‖a‖ - ‖w‖)⁻¹ := by linarith
        have := mul_le_mul_of_nonneg_left this hA
        linarith) haa hwa
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [add_sub_cancel_right]; ring
  constructor
  · refine ⟨2 * A * ‖w‖ + 2 * (A * (2 + (2 * ‖w‖ + 2))), fun a => ?_⟩
    rcases le_total (‖w‖ + 2) ‖a‖ with ha | ha
    · refine (key a ha).trans ?_
      have : (‖a‖ - ‖w‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h1 : 0 ≤ 2 * A * ‖w‖ := by positivity
      have h2 : 0 ≤ A * (2 + (2 * ‖w‖ + 2)) := by positivity
      nlinarith
    · have e1 := h.far_le (w + a)
      have e2 := h.far_le a
      have l1 := (lg_le s (w + a)).trans (norm_add_le w a)
      have l2 := lg_le s a
      have t1 := mul_le_mul_of_nonneg_left (show 2 + lg s (w + a) ≤ 2 + (2 * ‖w‖ + 2) by linarith) hA
      have t2 := mul_le_mul_of_nonneg_left
        (show 2 + lg s a ≤ 2 + (2 * ‖w‖ + 2) by linarith [norm_nonneg w]) hA
      have h1 : 0 ≤ 2 * A * ‖w‖ := by positivity
      refine (abs_sub _ _).trans ?_
      linarith
  · refine squeeze_zero_norm' (a := fun a : E d => 2 * A * ‖w‖ * (‖a‖ - ‖w‖)⁻¹) ?_ ?_
    · filter_upwards [(tendsto_norm_cocompact_atTop (E := E d)).eventually_ge_atTop (‖w‖ + 2)] with a ha
      rw [Real.norm_eq_abs]; exact key a ha
    · have h1 : Tendsto (fun a : E d => ‖a‖ - ‖w‖) (cocompact (E d)) atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop (E := E d))
      simpa using h1.inv_tendsto_atTop.const_mul (2 * A * ‖w‖)

end GB

/-- the regularized kernel `g ∗ Φ_t`. -/
noncomputable def kk (g : E d → ℝ) (t : ℝ) (z : E d) : ℝ := ∫ x, g x * heatKernel d t (z - x)

namespace GB
variable {s : ℝ} {g : E d → ℝ} {A β : ℝ}

lemma kk_meas (h : GB d s g A β) (t : ℝ) : Measurable (kk g t) := by
  have : StronglyMeasurable (fun p : E d × E d => g p.2 * heatKernel d t (p.1 - p.2)) := by
    refine ((h.meas.comp measurable_snd).mul ?_).stronglyMeasurable
    exact ((hk_cont t).comp (continuous_fst.sub continuous_snd)).measurable
  exact this.integral_prod_right'.measurable

lemma split (h : GB d s g A β) (x : E d) :
    g x = (ball (0 : E d) 1).indicator g x + (ball (0 : E d) 1)ᶜ.indicator g x := by
  exact (congrFun (indicator_self_add_compl (ball (0 : E d) 1) g) x).symm

lemma near_int_hk (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (z : E d) :
    Integrable (fun x => (ball (0 : E d) 1).indicator g x * heatKernel d t (z - x)) volume := by
  refine (h.int_hk ht z).indicator (s := ball (0 : E d) 1) measurableSet_ball |>.congr
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0 : E d) 1 <;> simp [indicator, hx]

lemma far_int_hk (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (z : E d) :
    Integrable (fun x => (ball (0 : E d) 1)ᶜ.indicator g x * heatKernel d t (z - x)) volume := by
  refine (h.int_hk ht z).indicator (s := (ball (0 : E d) 1)ᶜ) measurableSet_ball.compl |>.congr
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0 : E d) 1 <;> simp [indicator, hx]

lemma kk_split (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (z : E d) :
    kk g t z = (∫ x, (ball (0 : E d) 1).indicator g x * heatKernel d t (z - x))
      + ∫ u, (ball (0 : E d) 1)ᶜ.indicator g (z - u) * heatKernel d t u := by
  have e : (∫ u, (ball (0 : E d) 1)ᶜ.indicator g (z - u) * heatKernel d t u)
      = ∫ x, (ball (0 : E d) 1)ᶜ.indicator g x * heatKernel d t (z - x) := by
    rw [← integral_sub_left_eq_self
      (fun x => (ball (0 : E d) 1)ᶜ.indicator g x * heatKernel d t (z - x)) volume z]
    simp only [sub_sub_cancel]
  rw [e, ← integral_add (h.near_int_hk ht z) (h.far_int_hk ht z)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← add_mul, ← h.split]

lemma far_int_u (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (z : E d) :
    Integrable (fun u => (ball (0 : E d) 1)ᶜ.indicator g (z - u) * heatKernel d t u) volume := by
  have := (h.far_int_hk ht z).comp_sub_left z
  simpa only [sub_sub_cancel] using this

lemma lg_int (h : GB d s g A β) {t : ℝ} (ht : 0 < t) :
    Integrable (fun u : E d => lg s u * heatKernel d t u) volume := by
  have := wint_real h.d0 (w := (lg s : E d → ℝ)) zero_le_one h.β0 h.βd
    (lg_cont s).aestronglyMeasurable (fun x _ => by
      rw [abs_of_nonneg (lg_nonneg s x), one_mul]
      have h1 := lg_le s x
      have h2 : 0 ≤ ‖x‖ ^ (-β) := by positivity
      nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) h2]) ht 0
  simpa [hk_neg] using this

lemma near_le (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (z : E d) :
    |∫ x, (ball (0 : E d) 1).indicator g x * heatKernel d t (z - x)|
      ≤ (∫ x, |(ball (0 : E d) 1).indicator g x|) * heatKernel d t (0 : E d) := by
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h.near_int.abs.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hk_pos ht _)]
  exact mul_le_mul_of_nonneg_left (hk_le ht _) (abs_nonneg _)

lemma kk_bound (h : GB d s g A β) {t : ℝ} (ht : 0 < t) :
    ∃ K, 0 ≤ K ∧ ∀ z, |kk g t z| ≤ K * (1 + lg s z) := by
  set I1 := (∫ x, |(ball (0 : E d) 1).indicator g x|) * heatKernel d t (0 : E d) with hI1
  set I2 := ∫ u : E d, lg s u * heatKernel d t u with hI2
  have p1 : 0 ≤ I1 := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (hk_pos ht _).le
  have p2 : 0 ≤ I2 := integral_nonneg fun u => mul_nonneg (lg_nonneg _ _) (hk_pos ht _).le
  have hA := h.A0
  refine ⟨I1 + A * (2 + I2) + A, by positivity, fun z => ?_⟩
  have hl := lg_nonneg s z
  have e1 : |∫ u, (ball (0 : E d) 1)ᶜ.indicator g (z - u) * heatKernel d t u|
      ≤ A * (2 + lg s z) + A * I2 := by
    have hi1 := (hk_integrable (d := d) ht).const_mul (A * (2 + lg s z))
    have hi2 := (h.lg_int ht).const_mul A
    have : ∫ u : E d, (A * (2 + lg s z) * heatKernel d t u + A * (lg s u * heatKernel d t u))
        = A * (2 + lg s z) + A * I2 := by
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hk_integral ht, mul_one]
    rw [← this, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi1.add hi2) (Eventually.of_forall fun u => ?_)
    have hk := (hk_pos (d := d) ht u).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    have l1 : lg s (z - u) ≤ lg s z + lg s u := by
      have := lg_add s z (-u); rwa [lg_neg, ← sub_eq_add_neg] at this
    calc _ ≤ A * (2 + lg s (z - u)) * heatKernel d t u :=
          mul_le_mul_of_nonneg_right (h.far_le _) hk
      _ ≤ A * (2 + (lg s z + lg s u)) * heatKernel d t u := by gcongr
      _ = _ := by ring
  rw [h.kk_split ht]
  refine (abs_add_le _ _).trans ((add_le_add (h.near_le ht z) e1).trans ?_)
  rw [← hI1]
  nlinarith [mul_nonneg p1 hl, mul_nonneg (mul_nonneg hA p2) hl, mul_nonneg hA hl]

lemma kk_diff (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (w : E d) :
    (∃ M, ∀ y, |kk g t (w + y) - kk g t y| ≤ M) ∧
    Tendsto (fun y => kk g t (w + y) - kk g t y) (cocompact (E d)) (𝓝 0) := by
  obtain ⟨⟨M, hM⟩, hlim⟩ := h.far_diff w
  have e : ∀ y, kk g t (w + y) - kk g t y
      = ((∫ x, (ball (0 : E d) 1).indicator g x * heatKernel d t (w + y - x))
          - ∫ x, (ball (0 : E d) 1).indicator g x * heatKernel d t (y - x))
        + ∫ u, ((ball (0 : E d) 1)ᶜ.indicator g (w + (y - u))
            - (ball (0 : E d) 1)ᶜ.indicator g (y - u)) * heatKernel d t u := by
    intro y
    have h1 := h.far_int_u ht (w + y)
    have h2 := h.far_int_u ht y
    have : ∫ u, ((ball (0 : E d) 1)ᶜ.indicator g (w + (y - u))
            - (ball (0 : E d) 1)ᶜ.indicator g (y - u)) * heatKernel d t u
        = (∫ u, (ball (0 : E d) 1)ᶜ.indicator g (w + y - u) * heatKernel d t u)
          - ∫ u, (ball (0 : E d) 1)ᶜ.indicator g (y - u) * heatKernel d t u := by
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [add_sub_assoc]; ring
    rw [this, h.kk_split ht, h.kk_split ht]; ring
  constructor
  · set I1 := (∫ x, |(ball (0 : E d) 1).indicator g x|) * heatKernel d t (0 : E d) with hI1
    refine ⟨(I1 + I1) + M, fun y => ?_⟩
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (h.near_le ht _) (h.near_le ht _))) ?_)
    have : ∫ u : E d, M * heatKernel d t u = M := by
      rw [integral_const_mul, hk_integral ht, mul_one]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hk_integrable ht).const_mul M)
      (Eventually.of_forall fun u => ?_)).trans this.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hk_pos ht _)]
    exact mul_le_mul_of_nonneg_right (hM _) (hk_pos ht _).le
  · have hcg : (cocompact (E d)).IsCountablyGenerated := by
      rw [← cobounded_eq_cocompact, ← comap_norm_atTop]; infer_instance
    have hk0 : Tendsto (heatKernel d t) (cocompact (E d)) (𝓝 0) := by
      have h1 : Tendsto (fun x : E d => ‖x‖ ^ 2 / (4 * t)) (cocompact (E d)) atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_norm_cocompact_atTop (E := E d))).atTop_div_const (by positivity)
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2))
      rw [mul_zero] at h2
      refine h2.congr fun x => ?_
      simp only [Function.comp, heatKernel, neg_div]
    have near0 : ∀ v : E d, Tendsto
        (fun y => ∫ x, (ball (0 : E d) 1).indicator g x * heatKernel d t (v + y - x))
        (cocompact (E d)) (𝓝 0) := by
      intro v
      have : (0 : ℝ) = ∫ _x : E d, (0 : ℝ) := by simp
      rw [this]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => |(ball (0 : E d) 1).indicator g x| * heatKernel d t (0 : E d)) ?_ ?_
        (h.near_int.abs.mul_const _) ?_
      · exact Eventually.of_forall fun y => (h.near_int_hk ht _).aestronglyMeasurable
      · refine Eventually.of_forall fun y => Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hk_pos ht _)]
        exact mul_le_mul_of_nonneg_left (hk_le ht _) (abs_nonneg _)
      · refine Eventually.of_forall fun x => ?_
        have hc : Tendsto (fun y : E d => v + y - x) (cocompact (E d)) (cocompact (E d)) := by
          have := (Homeomorph.addLeft (v - x)).isClosedEmbedding.tendsto_cocompact
          refine this.congr fun y => ?_
          simp only [Homeomorph.coe_addLeft]; abel
        simpa using (hk0.comp hc).const_mul ((ball (0 : E d) 1).indicator g x)
    have far0 : Tendsto (fun y => ∫ u, ((ball (0 : E d) 1)ᶜ.indicator g (w + (y - u))
            - (ball (0 : E d) 1)ᶜ.indicator g (y - u)) * heatKernel d t u)
        (cocompact (E d)) (𝓝 0) := by
      have : (0 : ℝ) = ∫ _x : E d, (0 : ℝ) := by simp
      rw [this]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u => M * heatKernel d t u) ?_ ?_ ((hk_integrable ht).const_mul M) ?_
      · refine Eventually.of_forall fun y => ?_
        have m1 := h.far_meas.comp (by fun_prop : Measurable fun u : E d => w + (y - u))
        have m2 := h.far_meas.comp (by fun_prop : Measurable fun u : E d => (y - u))
        exact ((m1.sub m2).mul (hk_cont t).measurable).aestronglyMeasurable
      · refine Eventually.of_forall fun y => Eventually.of_forall fun u => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hk_pos ht _)]
        exact mul_le_mul_of_nonneg_right (hM _) (hk_pos ht _).le
      · refine Eventually.of_forall fun u => ?_
        have hc : Tendsto (fun y : E d => y - u) (cocompact (E d)) (cocompact (E d)) := by
          have := (Homeomorph.addLeft (-u)).isClosedEmbedding.tendsto_cocompact
          refine this.congr fun y => ?_
          simp only [Homeomorph.coe_addLeft]; abel
        simpa using (hlim.comp hc).mul_const (heatKernel d t u)
    simp_rw [e]
    have n0 := near0 0
    simp only [zero_add] at n0
    simpa using ((near0 w).sub n0).add far0

end GB

end Part2

section Part3

variable {d : ℕ}

/-! ### Conditional positive definiteness of `g ∗ Φ_t` -/

namespace GB
variable {s : ℝ} {g : E d → ℝ} {A β : ℝ}

lemma abs_int_hk (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (z : E d) :
    Integrable (fun x => |g x| * heatKernel d t (z - x)) volume := by
  refine (h.int_hk ht z).abs.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [abs_mul, abs_of_pos (hk_pos ht _)]

lemma kk_abs (h : GB d s g A β) {t : ℝ} (ht : 0 < t) :
    ∃ K, 0 ≤ K ∧ ∀ z, ∫ x, |g x| * heatKernel d t (z - x) ≤ K * (1 + lg s z) := by
  set I1 := (∫ x, |(ball (0 : E d) 1).indicator g x|) * heatKernel d t (0 : E d) with hI1
  set I2 := ∫ u : E d, lg s u * heatKernel d t u with hI2
  have p1 : 0 ≤ I1 := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (hk_pos ht _).le
  have p2 : 0 ≤ I2 := integral_nonneg fun u => mul_nonneg (lg_nonneg _ _) (hk_pos ht _).le
  have hA := h.A0
  refine ⟨I1 + A * (2 + I2) + A, by positivity, fun z => ?_⟩
  have hl := lg_nonneg s z
  have hi0 := h.near_int.abs.mul_const (heatKernel d t (0 : E d))
  have hi1 := (hk_integrable_shift (d := d) ht z).const_mul (A * (2 + lg s z))
  have hi2 := ((h.lg_int ht).comp_sub_left z).const_mul A
  have e : ∫ x : E d, (|(ball (0 : E d) 1).indicator g x| * heatKernel d t (0 : E d)
      + (A * (2 + lg s z) * heatKernel d t (z - x) + A * (lg s (z - x) * heatKernel d t (z - x))))
      = I1 + (A * (2 + lg s z) + A * I2) := by
    rw [integral_add hi0 (hi1.fun_add hi2), integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, hk_integral_shift ht, mul_one, integral_mul_const,
      integral_sub_left_eq_self (fun u => lg s u * heatKernel d t u) volume z]
  have : ∫ x, |g x| * heatKernel d t (z - x) ≤ I1 + (A * (2 + lg s z) + A * I2) := by
    rw [← e]
    refine integral_mono (h.abs_int_hk ht z) (hi0.add (hi1.add hi2)) fun x => ?_
    have hk := (hk_pos (d := d) ht (z - x)).le
    have l1 : lg s x ≤ lg s z + lg s (z - x) := by
      have := lg_add s z (x - z)
      rwa [← lg_neg s (x - z), neg_sub, add_sub_cancel] at this
    have e2 : |g x| ≤ |(ball (0 : E d) 1).indicator g x| + A * (2 + lg s x) := by
      conv_lhs => rw [h.split x]
      exact (abs_add_le _ _).trans (by linarith [h.far_le x])
    calc |g x| * heatKernel d t (z - x)
        ≤ (|(ball (0 : E d) 1).indicator g x| + A * (2 + (lg s z + lg s (z - x))))
            * heatKernel d t (z - x) := by
          refine mul_le_mul_of_nonneg_right (e2.trans ?_) hk; gcongr
      _ = |(ball (0 : E d) 1).indicator g x| * heatKernel d t (z - x) +
          (A * (2 + lg s z) * heatKernel d t (z - x)
            + A * (lg s (z - x) * heatKernel d t (z - x))) := by ring
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          exact mul_le_mul_of_nonneg_left (hk_le ht _) (abs_nonneg _)
  refine this.trans ?_
  nlinarith [mul_nonneg p1 hl, mul_nonneg (mul_nonneg hA p2) hl, mul_nonneg hA hl]

end GB

noncomputable def bump1 (d : ℕ) : ContDiffBump (0 : E d) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def chiS (d : ℕ) : SchwartzMap (E d) ℂ :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    ((bump1 d).hasCompactSupport.toSchwartzMap (bump1 d).contDiff)

lemma chiS_apply (x : E d) : chiS d x = ((bump1 d x : ℝ) : ℂ) := rfl

noncomputable def dil {R : ℝ} (hR : 0 < R) : E d ≃L[ℝ] E d :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 R⁻¹ (inv_pos.mpr hR).ne')

lemma dil_apply {R : ℝ} (hR : 0 < R) (x : E d) : dil hR x = R⁻¹ • x := rfl

/-- `R^{-d} κ(x/R)`, `κ = 𝓕⁻ χ`. -/
noncomputable def kapS (d : ℕ) {R : ℝ} (hR : 0 < R) : SchwartzMap (E d) ℂ :=
  (((R ^ d)⁻¹ : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dil hR) (𝓕⁻ (chiS d))

lemma kapS_apply {R : ℝ} (hR : 0 < R) (x : E d) :
    kapS d hR x = (((R ^ d)⁻¹ : ℝ) : ℂ) * (𝓕⁻ (chiS d)) (R⁻¹ • x) := rfl

lemma kap_change {R : ℝ} (hR : 0 < R) (F : E d → ℂ) :
    ∫ x, kapS d hR x * F x = ∫ v, (𝓕⁻ (chiS d)) v * F (R • v) := by
  have h := Measure.integral_comp_inv_smul (volume : Measure (E d))
    (fun v => (𝓕⁻ (chiS d)) v * F (R • v)) R
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h
  have e : ∀ x : E d, kapS d hR x * F x = (((R ^ d)⁻¹ : ℝ) : ℂ) *
      ((𝓕⁻ (chiS d)) (R⁻¹ • x) * F (R • R⁻¹ • x)) := by
    intro x; rw [kapS_apply, smul_inv_smul₀ hR.ne', mul_assoc]
  simp_rw [e]
  rw [integral_const_mul, h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

lemma kapS_fourier {R : ℝ} (hR : 0 < R) (ξ : E d) :
    𝓕 (kapS d hR) ξ = chiS d (R • ξ) := by
  have h1 : 𝓕 (𝓕⁻ (chiS d)) (R • ξ) = chiS d (R • ξ) := by
    rw [FourierTransform.fourier_fourierInv_eq]
  rw [← h1, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have h2 := kap_change hR (fun v => ((𝐞 (-inner ℝ v ξ) : Circle) : ℂ))
  have e1 : ∀ v : E d, 𝐞 (-inner ℝ v ξ) • kapS d hR v
      = kapS d hR v * ((𝐞 (-inner ℝ v ξ) : Circle) : ℂ) := by
    intro v; rw [Circle.smul_def, smul_eq_mul, mul_comm]
  have e2 : ∀ v : E d, 𝐞 (-inner ℝ v (R • ξ)) • (𝓕⁻ (chiS d)) v
      = (𝓕⁻ (chiS d)) v * ((𝐞 (-inner ℝ (R • v) ξ) : Circle) : ℂ) := by
    intro v; rw [Circle.smul_def, smul_eq_mul, mul_comm, inner_smul_right, real_inner_smul_left]
  simp_rw [e1, e2]
  exact h2

lemma fourier_fourier (f : SchwartzMap (E d) ℂ) (x : E d) : 𝓕 (𝓕 f) x = f (-x) := by
  have h1 : 𝓕⁻ (𝓕 f) (-x) = f (-x) := by rw [FourierTransform.fourierInv_fourier_eq]
  rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
    SchwartzMap.fourier_coe]

section cpd
variable {ι : Type} [Fintype ι]

/-- `Σ_{a,b} c_a c_b Φ_t(x - (y_a - y_b))`. -/
noncomputable def PhiH {t : ℝ} (ht : 0 < t) (c : ι → ℝ) (y : ι → E d) : SchwartzMap (E d) ℂ :=
  ∑ a, ∑ b, ((c a * c b : ℝ) : ℂ) • PhiS d ht (y a - y b)

lemma PhiH_apply {t : ℝ} (ht : 0 < t) (c : ι → ℝ) (y : ι → E d) (x : E d) :
    PhiH ht c y x = ((∑ a, ∑ b, c a * c b * heatKernel d t ((y a - y b) - x) : ℝ) : ℂ) := by
  simp only [PhiH, sum_apply, smul_apply, PhiS_apply, smul_eq_mul]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hk_symm]

lemma PhiH_fourier {t : ℝ} (ht : 0 < t) (c : ι → ℝ) (y : ι → E d) (ξ : E d) :
    ∃ r : ℝ, 0 ≤ r ∧ 𝓕 (PhiH ht c y) ξ = (r : ℂ) := by
  set p : ℂ := ∑ a, (c a : ℂ) * Complex.exp (-(2 * Real.pi * inner ℝ (y a) ξ : ℝ) * Complex.I) with hp
  refine ⟨Complex.normSq p * Real.exp (-(4 * Real.pi ^ 2 * t) * ‖ξ‖ ^ 2),
    mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le, ?_⟩
  have h1 : 𝓕 (PhiH ht c y) = ∑ a, ∑ b, ((c a * c b : ℝ) : ℂ) • 𝓕 (PhiS d ht (y a - y b)) := by
    simp only [PhiH, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_sum, map_smul]
  rw [h1]
  simp only [sum_apply, smul_apply, PhiS_fourier, smul_eq_mul]
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, mul_comm ((starRingEnd ℂ) p) p, hp,
    map_sum, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, map_neg,
    Complex.conj_ofReal]
  have : Complex.exp (-(2 * Real.pi * inner ℝ (y a - y b) ξ : ℝ) * Complex.I)
      = Complex.exp (-(2 * Real.pi * inner ℝ (y a) ξ : ℝ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * inner ℝ (y b) ξ : ℝ) * -Complex.I) := by
    rw [← Complex.exp_add]; congr 1; rw [inner_sub_left]; push_cast; ring
  rw [this]; push_cast; ring

variable {s : ℝ} {g ĝ : E d → ℝ} {A β : ℝ}

/-- `D(y) = Σ c_a c_b (g∗Φ_t)(-(y_a-y_b) + y)`. -/
noncomputable def DD (g : E d → ℝ) (t : ℝ) (c : ι → ℝ) (y : ι → E d) (v : E d) : ℝ :=
  ∑ a, ∑ b, c a * c b * kk g t (-(y a - y b) + v)

lemma DD_facts (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (c : ι → ℝ) (y : ι → E d)
    (hc : ∑ a, c a = 0) : Measurable (DD g t c y) ∧ (∃ M, ∀ v, |DD g t c y v| ≤ M) ∧
      Tendsto (DD g t c y) (cocompact (E d)) (𝓝 0) := by
  have e : DD g t c y = fun v => ∑ a, ∑ b, c a * c b * (kk g t (-(y a - y b) + v) - kk g t v) := by
    funext v
    have : ∑ a, ∑ b, c a * c b * kk g t v = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hc, zero_mul]
    simp only [DD, mul_sub, Finset.sum_sub_distrib, this, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold DD
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    exact ((h.kk_meas t).comp (measurable_const_add _)).const_mul _
  · choose M hM using fun p : ι × ι => (h.kk_diff ht (-(y p.1 - y p.2))).1
    refine ⟨∑ a, ∑ b, |c a * c b| * M (a, b), fun v => ?_⟩
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM (a, b) v) (abs_nonneg _)
  · rw [e]
    have : (0 : ℝ) = ∑ a : ι, ∑ b : ι, c a * c b * 0 := by simp
    rw [this]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
    exact (h.kk_diff ht (-(y a - y b))).2.const_mul _

lemma int_g_PhiH (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (c : ι → ℝ) (y : ι → E d) (v : E d) :
    ∫ x, (g x : ℂ) * PhiH ht c y (-x - v) = ((DD g t c y (-v) : ℝ) : ℂ) ∧
    ∫ x, (g x : ℂ) * PhiH ht c y x
      = ((∑ a, ∑ b, c a * c b * kk g t (y a - y b) : ℝ) : ℂ) := by
  have key : ∀ w : ι → ι → E d,
      ∫ x, (g x : ℂ) * ((∑ a, ∑ b, c a * c b * heatKernel d t (w a b - x) : ℝ) : ℂ)
        = ((∑ a, ∑ b, c a * c b * kk g t (w a b) : ℝ) : ℂ) := by
    intro w
    simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    congr 1
    have e : ∀ x, g x * ∑ a, ∑ b, c a * c b * heatKernel d t (w a b - x)
        = ∑ a, ∑ b, c a * c b * (g x * heatKernel d t (w a b - x)) := by
      intro x; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (h.int_hk ht (w a b)).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (h.int_hk ht (w a b)).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]; rfl
  constructor
  · have := key fun a b => -(y a - y b) + -v
    rw [DD, ← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PhiH_apply]
    congr 2
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hk_neg]; congr 2; abel
  · rw [← key fun a b => y a - y b]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PhiH_apply]

lemma int_prodR {G H P : E d → ℂ} (hG : Measurable G) (hH : Measurable H) (hP : Measurable P)
    (R : ℝ) (h1 : ∀ v, Integrable (fun x => G x * (H v * P (-x - R • v))) volume) {q : E d → ℝ}
    (hq : Integrable q volume) (hb : ∀ v, ∫ x, ‖G x * (H v * P (-x - R • v))‖ ≤ q v) :
    Integrable (Function.uncurry fun (x v : E d) => G x * (H v * P (-x - R • v)))
      (volume.prod volume) := by
  have hm : Measurable (fun p : E d × E d => G p.1 * (H p.2 * P (-p.1 - R • p.2))) :=
    (hG.comp measurable_fst).mul ((hH.comp measurable_snd).mul (hP.comp (by fun_prop)))
  have hs : StronglyMeasurable (fun p : E d × E d => ‖G p.2 * (H p.1 * P (-p.2 - R • p.1))‖) :=
    ((hm.comp measurable_swap).norm).stronglyMeasurable
  have hms : AEStronglyMeasurable (fun v => ∫ x, ‖G x * (H v * P (-x - R • v))‖) volume :=
    hs.integral_prod_right'.aestronglyMeasurable
  have h2 : Integrable (fun v => ∫ x, ‖G x * (H v * P (-x - R • v))‖) volume := by
    refine hq.mono' hms (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    exact hb v
  exact (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Eventually.of_forall h1, h2⟩

lemma fubini_cpd (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (c : ι → ℝ) (y : ι → E d) (R : ℝ) :
    ∫ x, (g x : ℂ) * ∫ v, (𝓕⁻ (chiS d)) v * PhiH ht c y (-x - R • v)
      = ∫ v, (𝓕⁻ (chiS d)) v * ((DD g t c y (-(R • v)) : ℝ) : ℂ) := by
  obtain ⟨K, hK0, hK⟩ := h.kk_abs ht
  have mg : Measurable (fun x : E d => (g x : ℂ)) := Complex.measurable_ofReal.comp h.meas
  have mc : Measurable (⇑(𝓕⁻ (chiS d) : SchwartzMap (E d) ℂ)) :=
    (𝓕⁻ (chiS d) : SchwartzMap (E d) ℂ).continuous.measurable
  have mp : Measurable (⇑(PhiH ht c y)) := (PhiH ht c y).continuous.measurable
  have hbd : ∀ v x, ‖(g x : ℂ) * ((𝓕⁻ (chiS d)) v * PhiH ht c y (-x - R • v))‖
      ≤ ‖(𝓕⁻ (chiS d)) v‖ * ∑ a, ∑ b, |c a * c b| *
        (|g x| * heatKernel d t ((-(y a - y b) + -(R • v)) - x)) := by
    intro v x
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, PhiH_apply, Complex.norm_real,
      Real.norm_eq_abs, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc |g x| * |∑ a, ∑ b, c a * c b * heatKernel d t (y a - y b - (-x - R • v))|
        ≤ |g x| * ∑ a, ∑ b, |c a * c b| * heatKernel d t ((-(y a - y b) + -(R • v)) - x) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_of_pos (hk_pos ht _), ← hk_neg]
          apply le_of_eq; congr 2; abel
      _ = _ := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hbi : ∀ v, Integrable (fun x => ‖(𝓕⁻ (chiS d)) v‖ * ∑ a, ∑ b, |c a * c b| *
        (|g x| * heatKernel d t ((-(y a - y b) + -(R • v)) - x))) volume := fun v =>
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (h.abs_int_hk ht _).const_mul _).const_mul _
  have hprod : Integrable (Function.uncurry fun (x v : E d) =>
      (g x : ℂ) * ((𝓕⁻ (chiS d)) v * PhiH ht c y (-x - R • v))) (volume.prod volume) := by
    set Q := ∑ a, ∑ b, |c a * c b| * (K * (1 + (‖y a - y b‖ + |R|))) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hi : Integrable (fun v => Q * (‖(𝓕⁻ (chiS d)) v‖ + ‖v‖ ^ 1 * ‖(𝓕⁻ (chiS d)) v‖))
        volume := ((𝓕⁻ (chiS d)).integrable.norm.add
          ((𝓕⁻ (chiS d)).integrable_pow_mul volume 1)).const_mul _
    refine int_prodR (G := fun x : E d => (g x : ℂ)) (H := ⇑(𝓕⁻ (chiS d) : SchwartzMap (E d) ℂ)) (P := ⇑(PhiH ht c y))
      mg mc mp R (fun v => ?_) hi (fun v => ?_)
    · refine (hbi v).mono' ?_ (Eventually.of_forall fun x => hbd v x)
      exact (mg.mul (measurable_const.mul (mp.comp (by fun_prop)))).aestronglyMeasurable
    · calc _ ≤ ∫ x, ‖(𝓕⁻ (chiS d)) v‖ * ∑ a, ∑ b, |c a * c b| *
            (|g x| * heatKernel d t ((-(y a - y b) + -(R • v)) - x)) :=
            integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) (hbi v)
              (Eventually.of_forall fun x => hbd v x)
        _ = ‖(𝓕⁻ (chiS d)) v‖ * ∑ a, ∑ b, |c a * c b| *
            ∫ x, |g x| * heatKernel d t ((-(y a - y b) + -(R • v)) - x) := by
            rw [integral_const_mul, integral_finsetSum _ fun a _ =>
              integrable_finsetSum _ fun b _ => (h.abs_int_hk ht _).const_mul _]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [integral_finsetSum _ fun b _ => (h.abs_int_hk ht _).const_mul _]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [integral_const_mul]
        _ ≤ ‖(𝓕⁻ (chiS d)) v‖ * (Q * (1 + ‖v‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [hQ, Finset.sum_mul]
            refine Finset.sum_le_sum fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun b _ => ?_
            rw [mul_assoc, mul_assoc]
            refine mul_le_mul_of_nonneg_left ((hK _).trans
              (mul_le_mul_of_nonneg_left ?_ hK0)) (abs_nonneg _)
            have l1 := lg_le s (-(y a - y b) + -(R • v))
            have l2 := norm_add_le (-(y a - y b)) (-(R • v))
            rw [norm_neg, norm_neg, norm_smul, Real.norm_eq_abs] at l2
            nlinarith [norm_nonneg v, norm_nonneg (y a - y b), abs_nonneg R,
              mul_nonneg (norm_nonneg (y a - y b)) (norm_nonneg v)]
        _ = _ := by ring
  have e1 : ∀ x, (g x : ℂ) * ∫ v, (𝓕⁻ (chiS d)) v * PhiH ht c y (-x - R • v)
      = ∫ v, (g x : ℂ) * ((𝓕⁻ (chiS d)) v * PhiH ht c y (-x - R • v)) := by
    intro x; rw [integral_const_mul]
  simp_rw [e1]
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [← (int_g_PhiH h ht c y (R • v)).1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

theorem cpd (h : GB d s g A β) (hpos : ∀ ξ : E d, ξ ≠ 0 → 0 ≤ ĝ ξ) (hF : FTOffZero g ĝ)
    {t : ℝ} (ht : 0 < t) (c : ι → ℝ) (y : ι → E d) (hc : ∑ a, c a = 0) :
    0 ≤ ∑ a, ∑ b, c a * c b * kk g t (y a - y b) := by
  set S0 := ∑ a, ∑ b, c a * c b * kk g t (y a - y b) with hS0
  obtain ⟨hDm, ⟨M, hM⟩, hD0⟩ := DD_facts h ht c y hc
  choose r hr0 hr using PhiH_fourier ht c y
  have hlim : Tendsto (fun n : ℕ => ∫ v, (𝓕⁻ (chiS d)) v *
      ((DD g t c y (-(((n : ℝ) + 1) • v)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have : (0 : ℂ) = ∫ _x : E d, (0 : ℂ) := by simp
    rw [this]
    refine tendsto_integral_of_dominated_convergence (fun v => ‖(𝓕⁻ (chiS d)) v‖ * M) ?_
      ((𝓕⁻ (chiS d)).integrable.norm.mul_const M) ?_ ?_
    · intro n
      refine ((𝓕⁻ (chiS d)).continuous.measurable.mul (Complex.measurable_ofReal.comp
        (hDm.comp ?_))).aestronglyMeasurable
      fun_prop
    · intro n
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · filter_upwards [ae_ne0 h.d0] with v hv
      have hco : Tendsto (fun n : ℕ => -(((n : ℝ) + 1) • v)) atTop (cocompact (E d)) := by
        rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have : ∀ n : ℕ, ‖-(((n : ℝ) + 1) • v)‖ = ((n : ℝ) + 1) * ‖v‖ := by
          intro n; rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        simp_rw [this]
        exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
          (norm_pos_iff.mpr hv)
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp (hD0.comp hco)
      simpa using h1.const_mul ((𝓕⁻ (chiS d)) v)
  have key : ∀ n : ℕ, 0 ≤ S0 - (∫ v, (𝓕⁻ (chiS d)) v *
      ((DD g t c y (-(((n : ℝ) + 1) • v)) : ℝ) : ℂ)).re := by
    intro n
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set R : ℝ := (n : ℝ) + 1 with hRdef
    set Ψ := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (kapS d hR) (PhiH ht c y) with hΨ
    set φ : SchwartzMap (E d) ℂ := 𝓕 (PhiH ht c y - Ψ) with hφ
    have hφv : ∀ ξ, φ ξ = (((1 - bump1 d (R • ξ)) * r ξ : ℝ) : ℂ) := by
      intro ξ
      have h1 : φ = 𝓕 (PhiH ht c y) - 𝓕 Ψ := by
        simp only [hφ, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_sub]
      rw [h1, sub_apply, hΨ, SchwartzMap.fourier_convolution,
        SchwartzMap.pairing_apply_apply, kapS_fourier, hr, chiS_apply]
      simp only [ContinuousLinearMap.mul_apply']
      push_cast; ring
    have hφ0 : ∀ᶠ ξ in 𝓝 (0 : E d), φ ξ = 0 := by
      have : Tendsto (fun ξ : E d => R • ξ) (𝓝 0) (𝓝 0) := by
        have := (continuous_const_smul R).tendsto (0 : E d); simpa using this
      filter_upwards [this.eventually (closedBall_mem_nhds (0 : E d) one_pos)] with ξ hξ
      rw [hφv, (bump1 d).one_of_mem_closedBall (by simpa [bump1] using hξ)]; simp
    obtain ⟨i1, i2, i3⟩ := hF φ hφ0
    have hre : 0 ≤ (∫ ξ, (ĝ ξ : ℂ) * φ ξ).re := by
      have : ∀ ξ, (ĝ ξ : ℂ) * φ ξ = ((ĝ ξ * ((1 - bump1 d (R • ξ)) * r ξ) : ℝ) : ℂ) := by
        intro ξ; rw [hφv]; push_cast; ring
      simp_rw [this]
      rw [integral_complex_ofReal, Complex.ofReal_re]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_ne0 h.d0] with ξ hξ
      exact mul_nonneg (hpos ξ hξ) (mul_nonneg (sub_nonneg.mpr (bump1 d).le_one) (hr0 ξ))
    rw [← i3] at hre
    have hΨx : ∀ x, Ψ (-x) = ∫ v, (𝓕⁻ (chiS d)) v * PhiH ht c y (-x - R • v) := by
      intro x
      rw [hΨ, SchwartzMap.convolution_apply]
      exact kap_change hR (fun u => PhiH ht c y (-x - u))
    have hsym : ∀ x, PhiH ht c y (-x) = PhiH ht c y x := by
      intro x
      rw [PhiH_apply, PhiH_apply, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← hk_neg, mul_comm (c b)]; congr 2; abel
    have hff : ∀ x, 𝓕 (⇑φ) x = PhiH ht c y x - Ψ (-x) := by
      intro x
      rw [← SchwartzMap.fourier_coe, hφ, fourier_fourier, sub_apply, hsym]
    simp_rw [hff, mul_sub] at hre
    have j1 : Integrable (fun x => (g x : ℂ) * PhiH ht c y x) volume :=
      wint h.d0 h.A0 h.β0 h.βd h.meas.aestronglyMeasurable h.b0' _
    have j2 : Integrable (fun x => (g x : ℂ) * Ψ (-x)) volume := by
      have := wint h.d0 h.A0 h.β0 h.βd h.meas.aestronglyMeasurable h.b0' (𝓕 (𝓕 Ψ))
      simpa only [fourier_fourier] using this
    rw [integral_sub j1 j2, (int_g_PhiH h ht c y 0).2] at hre
    simp_rw [hΨx] at hre
    rw [fubini_cpd h ht c y R, Complex.sub_re, Complex.ofReal_re] at hre
    exact hre
  have hl2 := ((Complex.continuous_re.tendsto 0).comp hlim).const_sub S0
  simp only [Complex.zero_re, sub_zero] at hl2
  exact ge_of_tendsto hl2 (Eventually.of_forall key)

end cpd

end Part3

section Part4

variable {d : ℕ}

/-! ### Positivity of the regularized modulated energy -/

lemma isub {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ} (hf : Integrable f ν)
    (hg : Integrable g ν) : Integrable (fun x => f x - g x) ν := hf.sub hg

/-- the measure with density `μ`. -/
noncomputable def dm (μ : E d → ℝ) : Measure (E d) :=
  volume.withDensity fun x => ENNReal.ofReal (μ x)

section dens
variable {μ : E d → ℝ}

lemma dm_ae (hμ : Integrable μ volume) (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (f : E d → ℝ) :
    ∫ x, f x ∂(dm μ) = ∫ x, f x * μ x := by
  rw [dm, integral_withDensity_eq_integral_toReal_smul₀ hμ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [h0] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

lemma dm_int (hμ : Integrable μ volume) (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (f : E d → ℝ) :
    Integrable f (dm μ) ↔ Integrable (fun x => f x * μ x) volume := by
  rw [dm, integrable_withDensity_iff_integrable_smul₀'
    hμ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [h0] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

lemma dm_prob (hμ : Integrable μ volume) (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (h1 : ∫ x, μ x = 1) :
    IsProbabilityMeasure (dm μ) := by
  constructor
  rw [dm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hμ h0, h1, ENNReal.ofReal_one]

lemma lg_dm {s : ℝ} (hp : IsProbDensityLinfty μ) (hl : s = 0 → LogMoment μ) :
    Integrable (lg s : E d → ℝ) (dm μ) := by
  rw [dm_int hp.1 hp.2.2.1]
  unfold lg
  split_ifs with hs
  · exact hl hs
  · simp

end dens

/-- Averaging over an i.i.d. sample. -/
lemma iid_avg {s K : ℝ} {k : E d → ℝ} (hkm : Measurable k) (hk : ∀ z, |k z| ≤ K * (1 + lg s z))
    (hK : 0 ≤ K)
    (hpd : ∀ (ι : Type) [Fintype ι] (c : ι → ℝ) (y : ι → E d), ∑ a, c a = 0 →
      0 ≤ ∑ a, ∑ b, c a * c b * k (y a - y b))
    (Q : Measure (E d)) [IsProbabilityMeasure Q] (hlQ : Integrable (lg s : E d → ℝ) Q)
    (N : ℕ) (hN : 0 < N) (x : Fin N → E d) :
    0 ≤ (1 / (N : ℝ) ^ 2) * ∑ i, ∑ j, k (x i - x j)
      - (1 / (N : ℝ)) * ∑ i, (∫ y, (k (x i - y) + k (y - x i)) ∂Q)
      + ∫ x', ∫ y, k (x' - y) ∂Q ∂Q := by
  set A0 := (1 / (N : ℝ) ^ 2) * ∑ i, ∑ j, k (x i - x j) with hA0
  set A1 := (1 / (N : ℝ)) * ∑ i, (∫ y, (k (x i - y) + k (y - x i)) ∂Q) with hA1
  set A2 := ∫ x', ∫ y, k (x' - y) ∂Q ∂Q with hA2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  clear_value A0 A1 A2
  have key : ∀ m : ℕ, 0 < m → 0 ≤ (A0 - A1 + A2) + (k 0 - A2) * (1 / (m : ℝ)) := by
    intro m hm
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨Ω, _, P, Y, hYm, hYl, hYi, hP⟩ := exists_iid (Fin m) Q
    have hlY : ∀ a, Integrable (fun ω => lg s (Y a ω)) P := fun a =>
      ((hYl a).map_eq ▸ hlQ : Integrable (lg s) (P.map (Y a))).comp_measurable (hYm a)
    have hsub : ∀ u v : E d, |k (u - v)| ≤ K * (1 + (lg s u + lg s v)) := fun u v => by
      refine (hk _).trans (mul_le_mul_of_nonneg_left ?_ hK)
      have := lg_add s u (-v)
      rw [lg_neg, ← sub_eq_add_neg] at this; linarith
    have i1 : ∀ i a, Integrable (fun ω => k (x i - Y a ω)) P := fun i a =>
      (((integrable_const (1 : ℝ)).add ((integrable_const (lg s (x i))).add (hlY a))).const_mul K).mono'
        (hkm.comp (measurable_const.sub (hYm a))).aestronglyMeasurable
        (Eventually.of_forall fun ω => hsub _ _)
    have i2 : ∀ i a, Integrable (fun ω => k (Y a ω - x i)) P := fun i a =>
      (((integrable_const (1 : ℝ)).add ((hlY a).add (integrable_const (lg s (x i))))).const_mul K).mono'
        (hkm.comp ((hYm a).sub measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun ω => hsub _ _)
    have i3 : ∀ a b, Integrable (fun ω => k (Y a ω - Y b ω)) P := fun a b =>
      (((integrable_const (1 : ℝ)).add ((hlY a).add (hlY b))).const_mul K).mono'
        (hkm.comp ((hYm a).sub (hYm b))).aestronglyMeasurable
        (Eventually.of_forall fun ω => hsub _ _)
    have e1 : ∀ i a, ∫ ω, k (x i - Y a ω) ∂P = ∫ y, k (x i - y) ∂Q := fun i a =>
      (hYl a).integral_comp (f := fun y => k (x i - y))
        (hkm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    have e2 : ∀ i a, ∫ ω, k (Y a ω - x i) ∂P = ∫ y, k (y - x i) ∂Q := fun i a =>
      (hYl a).integral_comp (f := fun y => k (y - x i))
        (hkm.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    have e3 : ∀ a b, a ≠ b → ∫ ω, k (Y a ω - Y b ω) ∂P = A2 := by
      intro a b hab
      have hind := hYi.indepFun hab
      rw [indepFun_iff_map_prod_eq_prod_map_map (hYm a).aemeasurable (hYm b).aemeasurable,
        (hYl a).map_eq, (hYl b).map_eq] at hind
      have hkm2 : Measurable (fun p : E d × E d => k (p.1 - p.2)) :=
        hkm.comp (measurable_fst.sub measurable_snd)
      have hi : Integrable (fun p : E d × E d => k (p.1 - p.2)) (Q.prod Q) := by
        rw [← hind]
        exact (integrable_map_measure hkm2.aestronglyMeasurable
          ((hYm a).prodMk (hYm b)).aemeasurable).2 (i3 a b)
      rw [hA2, ← integral_prod _ hi, ← hind,
        integral_map ((hYm a).prodMk (hYm b)).aemeasurable hkm2.aestronglyMeasurable]
    have h0 : ∀ ω, 0 ≤ A0 - (1 / (N * m : ℝ)) * ∑ i, ∑ a, (k (x i - Y a ω) + k (Y a ω - x i))
        + (1 / (m : ℝ) ^ 2) * ∑ a, ∑ b, k (Y a ω - Y b ω) := by
      intro ω
      have h := hpd (Fin N ⊕ Fin m) (Sum.elim (fun _ => 1 / (N : ℝ)) (fun _ => -(1 / (m : ℝ))))
        (Sum.elim x fun a => Y a ω) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp; ring)
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum] at h
      refine h.trans (le_of_eq ?_)
      have c1 : ∑ a, ∑ i, k (Y a ω - x i) = ∑ i, ∑ a, k (Y a ω - x i) := Finset.sum_comm
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, c1, hA0]
      field_simp
      ring
    have h1 : 0 ≤ ∫ ω, (A0 - (1 / (N * m : ℝ)) * ∑ i, ∑ a, (k (x i - Y a ω) + k (Y a ω - x i))
        + (1 / (m : ℝ) ^ 2) * ∑ a, ∑ b, k (Y a ω - Y b ω)) ∂P := integral_nonneg h0
    have j1 : Integrable (fun ω => (1 / (N * m : ℝ)) *
        ∑ i, ∑ a, (k (x i - Y a ω) + k (Y a ω - x i))) P :=
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
        (i1 i a).fun_add (i2 i a)).const_mul _
    have j2 : Integrable (fun ω => (1 / (m : ℝ) ^ 2) * ∑ a, ∑ b, k (Y a ω - Y b ω)) P :=
      (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i3 a b).const_mul _
    have q1 : Integrable (fun _ : Ω => A0) P := integrable_const _
    rw [integral_add (isub q1 j1) j2, integral_sub q1 j1, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => (i1 i a).fun_add (i2 i a),
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i3 a b] at h1
    have s1 : ∑ i, ∫ ω, ∑ a, (k (x i - Y a ω) + k (Y a ω - x i)) ∂P
        = m * ∑ i, ∫ y, (k (x i - y) + k (y - x i)) ∂Q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun a _ => (i1 i a).fun_add (i2 i a)]
      have : ∀ a, ∫ ω, (k (x i - Y a ω) + k (Y a ω - x i)) ∂P
          = ∫ y, (k (x i - y) + k (y - x i)) ∂Q := by
        intro a
        have l1 : Integrable (fun y => k (x i - y)) Q := by
          rw [← (hYl a).map_eq]
          exact (integrable_map_measure (hkm.comp (measurable_const.sub
            measurable_id)).aestronglyMeasurable (hYm a).aemeasurable).2 (i1 i a)
        have l2 : Integrable (fun y => k (y - x i)) Q := by
          rw [← (hYl a).map_eq]
          exact (integrable_map_measure (hkm.comp (measurable_id.sub
            measurable_const)).aestronglyMeasurable (hYm a).aemeasurable).2 (i2 i a)
        rw [integral_add (i1 i a) (i2 i a), integral_add l1 l2, e1, e2]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have s2 : ∑ a, ∫ ω, ∑ b, k (Y a ω - Y b ω) ∂P = m * (k 0 + (m - 1) * A2) := by
      have : ∀ a : Fin m, ∫ ω, ∑ b, k (Y a ω - Y b ω) ∂P = k 0 + (m - 1) * A2 := by
        intro a
        rw [integral_finsetSum _ fun b _ => i3 a b,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        congr 1
        · simp
        · rw [Finset.sum_congr rfl fun b hb => e3 a b (Finset.ne_of_mem_erase hb).symm,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [s1, s2] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hA1]
    field_simp
    ring
  have hlim : Tendsto (fun m : ℕ => (A0 - A1 + A2) + (k 0 - A2) * (1 / (m : ℝ))) atTop
      (𝓝 (A0 - A1 + A2)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k 0 - A2)
      |>.const_add (A0 - A1 + A2)
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun m hm => key m hm⟩)

theorem posE {s : ℝ} {g ĝ : E d → ℝ} {A β : ℝ} (h : GB d s g A β)
    (hpos : ∀ ξ : E d, ξ ≠ 0 → 0 ≤ ĝ ξ) (hF : FTOffZero g ĝ) {t : ℝ} (ht : 0 < t)
    {μ : E d → ℝ} (hμ : IsProbDensityLinfty μ) (hl : s = 0 → LogMoment μ)
    (N : ℕ) (hN : 0 < N) (x : Fin N → E d) :
    0 ≤ (1 / (N : ℝ) ^ 2) * ∑ i, ∑ j, kk g t (x i - x j)
      - (1 / (N : ℝ)) * ∑ i, (∫ y, (kk g t (x i - y) + kk g t (y - x i)) * μ y)
      + ∫ x', ∫ y, kk g t (x' - y) * μ x' * μ y := by
  obtain ⟨K, hK0, hK⟩ := h.kk_bound ht
  have := dm_prob hμ.1 hμ.2.2.1 hμ.2.2.2
  have h1 := iid_avg (h.kk_meas t) hK hK0
    (fun ι _ c y hc => cpd h hpos hF ht c y hc) (dm μ) (lg_dm hμ hl) N hN x
  simp only [dm_ae hμ.1 hμ.2.2.1] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only; ring

end Part4

section Part5

variable {d : ℕ}

/-! ### The heat equation for `g ∗ Φ_t` : time derivative -/

/-- `ΔΦ_τ = ∂_τ Φ_τ`. -/
noncomputable def LK (d : ℕ) (τ : ℝ) (x : E d) : ℝ :=
  (‖x‖ ^ 2 / (4 * τ ^ 2) - d / (2 * τ)) * heatKernel d τ x

lemma hk_time {τ : ℝ} (hτ : 0 < τ) (x : E d) :
    HasDerivAt (fun τ => heatKernel d τ x) (LK d τ x) τ := by
  have hπ := Real.pi_pos
  have h1 : HasDerivAt (fun τ : ℝ => 4 * Real.pi * τ) (4 * Real.pi) τ := by
    simpa using (hasDerivAt_id τ).const_mul (4 * Real.pi)
  have h2 := h1.rpow_const (p := -(d : ℝ) / 2) (Or.inl (by positivity))
  have h3 : HasDerivAt (fun τ : ℝ => -‖x‖ ^ 2 / (4 * τ)) (‖x‖ ^ 2 / (4 * τ ^ 2)) τ := by
    have h4 : HasDerivAt (fun τ : ℝ => 4 * τ) 4 τ := by
      simpa using (hasDerivAt_id τ).const_mul (4 : ℝ)
    have := (hasDerivAt_const τ (-‖x‖ ^ 2)).div h4 (by positivity)
    refine this.congr_deriv ?_
    field_simp; ring
  have h5 := h2.mul h3.exp
  refine (h5.congr_deriv ?_)
  rw [LK, heatKernel, Real.rpow_sub_one (by positivity)]
  field_simp
  ring

lemma hk_cont_time (x : E d) : ContinuousOn (fun τ => LK d τ x) (Ioi 0) := by
  have h1 : ContinuousOn (fun τ => heatKernel d τ x) (Ioi 0) := fun τ hτ =>
    (hk_time hτ x).continuousAt.continuousWithinAt
  unfold LK
  refine ContinuousOn.mul (ContinuousOn.sub ?_ ?_) h1
  · exact continuousOn_const.div (by fun_prop) fun τ hτ => by
      have : (0 : ℝ) < τ := hτ
      positivity
  · exact continuousOn_const.div (by fun_prop) fun τ hτ => by
      have : (0 : ℝ) < τ := hτ
      positivity

lemma LK_bound {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    ∃ C, 0 ≤ C ∧ ∀ τ, a ≤ τ → τ ≤ t → ∀ x : E d, |LK d τ x| ≤ C * heatKernel d (2 * t) x := by
  have hπ := Real.pi_pos
  have ht : 0 < t := by linarith
  set b := 1 / (8 * t) with hb
  have hb0 : 0 < b := by positivity
  set G := Real.exp b * ((2 : ℕ).factorial * (2 / b) ^ 2) with hG
  set D := 1 / (4 * a ^ 2) + d / (2 * a) with hD
  set c := (4 * Real.pi * a) ^ (-(d : ℝ) / 2) with hc
  set c' := (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) with hc'
  have hcp : 0 < c := by positivity
  have hcp' : 0 < c' := by positivity
  refine ⟨D * c * G / c', by positivity, fun τ h1 h2 x => ?_⟩
  have hτ : 0 < τ := by linarith
  set r := ‖x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg x
  have e1 : |r ^ 2 / (4 * τ ^ 2) - d / (2 * τ)| ≤ D * (1 + r) ^ 2 := by
    have a1 : r ^ 2 / (4 * τ ^ 2) ≤ r ^ 2 / (4 * a ^ 2) := by gcongr
    have a2 : (d : ℝ) / (2 * τ) ≤ d / (2 * a) := by gcongr
    have a3 : 0 ≤ r ^ 2 / (4 * τ ^ 2) := by positivity
    have a4 : 0 ≤ (d : ℝ) / (2 * τ) := by positivity
    have a5 : r ^ 2 / (4 * a ^ 2) ≤ 1 / (4 * a ^ 2) * (1 + r) ^ 2 := by
      rw [div_eq_mul_one_div, mul_comm]
      gcongr; linarith
    have a6 : (d : ℝ) / (2 * a) ≤ d / (2 * a) * (1 + r) ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    calc _ ≤ |r ^ 2 / (4 * τ ^ 2)| + |(d : ℝ) / (2 * τ)| := abs_sub _ _
      _ = r ^ 2 / (4 * τ ^ 2) + d / (2 * τ) := by rw [abs_of_nonneg a3, abs_of_nonneg a4]
      _ ≤ 1 / (4 * a ^ 2) * (1 + r) ^ 2 + d / (2 * a) * (1 + r) ^ 2 := by linarith
      _ = _ := by rw [hD]; ring
  have e2 : heatKernel d τ x ≤ c * Real.exp (-r ^ 2 / (4 * t)) := by
    unfold heatKernel
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le hcp.le
    · refine Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) ?_
      have : (0 : ℝ) ≤ d := by positivity
      linarith
    · apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]; gcongr
  have e3 : Real.exp (-r ^ 2 / (4 * t)) = Real.exp (-b * r ^ 2) * Real.exp (-r ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]; congr 1; rw [hb]; field_simp; ring
  have e4 := gauss_poly hb0 2 r hr0
  have e5 := (Real.exp_pos (-r ^ 2 / (4 * (2 * t)))).le
  have hhk : heatKernel d (2 * t) x = c' * Real.exp (-r ^ 2 / (4 * (2 * t))) := rfl
  rw [LK, abs_mul, abs_of_pos (hk_pos hτ x), hhk]
  calc _ ≤ D * (1 + r) ^ 2 * (c * Real.exp (-r ^ 2 / (4 * t))) :=
        mul_le_mul e1 e2 (hk_pos hτ x).le (by positivity)
    _ = D * c * ((1 + r) ^ 2 * Real.exp (-b * r ^ 2)) * Real.exp (-r ^ 2 / (4 * (2 * t))) := by
        rw [e3]; ring
    _ ≤ D * c * G * Real.exp (-r ^ 2 / (4 * (2 * t))) := by gcongr
    _ = _ := by field_simp

noncomputable def JJ (g : E d → ℝ) (τ : ℝ) (z : E d) : ℝ := ∫ x, g x * LK d τ (z - x)

namespace GB
variable {s : ℝ} {g : E d → ℝ} {A β : ℝ}

lemma abs_int_hk' (h : GB d s g A β) {t : ℝ} (ht : 0 < t) (z : E d) :
    Integrable (fun x => |g x| * heatKernel d t (z - x)) volume := by
  refine (h.int_hk ht z).abs.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [abs_mul, abs_of_pos (hk_pos ht _)]

lemma kk_time (h : GB d s g A β) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (z : E d) :
    IntegrableOn (fun τ => JJ g τ z) (Ioc a t) volume ∧
    kk g t z - kk g a z = ∫ τ in Ioc a t, JJ g τ z := by
  have ht : 0 < t := by linarith
  obtain ⟨C, hC0, hC⟩ := LK_bound (d := d) ha hat
  have hLKm : Measurable (fun p : E d × ℝ => LK d p.2 (z - p.1)) := by
    unfold LK heatKernel
    fun_prop
  have hm : Measurable (fun p : E d × ℝ => g p.1 * LK d p.2 (z - p.1)) :=
    (h.meas.comp measurable_fst).mul hLKm
  have hprod : Integrable (Function.uncurry fun (x : E d) (τ : ℝ) => g x * LK d τ (z - x))
      (volume.prod (volume.restrict (Ioc a t))) := by
    have hdom : Integrable (fun p : E d × ℝ => (C * (|g p.1| * heatKernel d (2 * t) (z - p.1))) * 1)
        (volume.prod (volume.restrict (Ioc a t))) :=
      ((h.abs_int_hk' (by linarith : 0 < 2 * t) z).const_mul C).mul_prod
        (integrable_const (1 : ℝ))
    refine hdom.mono' hm.aestronglyMeasurable ?_
    have : ∀ᵐ p : E d × ℝ ∂(volume.prod (volume.restrict (Ioc a t))), p.2 ∈ Ioc a t :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [this] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, mul_one]
    calc _ ≤ |g p.1| * (C * heatKernel d (2 * t) (z - p.1)) :=
          mul_le_mul_of_nonneg_left (hC _ hp.1.le hp.2 _) (abs_nonneg _)
      _ = _ := by ring
  refine ⟨hprod.integral_prod_right, ?_⟩
  unfold JJ
  rw [← integral_integral_swap hprod, kk, kk, ← integral_sub (h.int_hk ht z) (h.int_hk ha z)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul, ← mul_sub]
  congr 1
  rw [← intervalIntegral.integral_of_le hat]
  have hsub : uIcc a t ⊆ Ioi 0 := by
    rw [uIcc_of_le hat]; intro τ hτ; exact lt_of_lt_of_le ha hτ.1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ => hk_time (hsub hτ) (z - x))
    ((hk_cont_time (z - x)).mono hsub).intervalIntegrable).symm

end GB

end Part5

section Part6

open LineDeriv

variable {d : ℕ}

/-! ### The heat equation for `g ∗ Φ_t` : moving the Laplacian on `g` -/

noncomputable abbrev ee (d : ℕ) (i : Fin d) : E d := EuclideanSpace.single i 1

/-- The heat kernel centred at `z` as a real Schwartz function. -/
noncomputable def PhiR (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (z : E d) : SchwartzMap (E d) ℝ :=
  SchwartzMap.compSubConstCLM ℝ z
    (((4 * Real.pi * τ) ^ (-(d : ℝ) / 2)) • gaussS d (b := 1 / (4 * τ)) (by positivity))

lemma PhiR_apply {τ : ℝ} (hτ : 0 < τ) (z x : E d) :
    PhiR d hτ z x = heatKernel d τ (x - z) := by
  rw [PhiR, SchwartzMap.compSubConstCLM_apply]
  show ((4 * Real.pi * τ) ^ (-(d : ℝ) / 2)) * Real.exp (-(1 / (4 * τ)) * ‖x - z‖ ^ 2) = _
  rw [heatKernel]
  congr 2; ring

lemma sch_bdd (χ : SchwartzMap (E d) ℝ) : ∃ M, 0 ≤ M ∧ ∀ x, |χ x| ≤ M :=
  ⟨SchwartzMap.seminorm ℝ 0 0 χ, apply_nonneg _ _, fun x => SchwartzMap.norm_le_seminorm ℝ χ x⟩

lemma wintR (hd : 0 < d) {w : E d → ℝ} {C β : ℝ} (hC : 0 ≤ C) (hβ0 : 0 ≤ β) (hβ : β < d)
    (hm : AEStronglyMeasurable w volume)
    (hw : ∀ x, x ≠ 0 → |w x| ≤ C * ((1 + ‖x‖) * (1 + ‖x‖ ^ (-β)))) (χ : SchwartzMap (E d) ℝ) :
    Integrable (fun x => w x * χ x) volume := by
  have h := (wint hd hC hβ0 hβ hm hw (SchwartzMap.postcompCLM Complex.ofRealCLM χ)).re
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← Complex.ofReal_mul]
  simp

lemma wintR0 (hd : 0 < d) {w : E d → ℝ} {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hm : Measurable w) (hw : ∀ x, x ≠ 0 → |w x| ≤ C * (1 + ‖x‖ ^ (-γ)))
    (χ : SchwartzMap (E d) ℝ) (hχ : ∀ᶠ x in 𝓝 (0 : E d), χ x = 0) :
    Integrable (fun x => w x * χ x) volume := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.mp hχ
  have hi := wintR hd (w := (ball (0 : E d) ρ)ᶜ.indicator w) (C := C * (1 + ρ ^ (-γ))) (β := 0)
    (by positivity) le_rfl (by exact_mod_cast hd)
    (hm.indicator measurableSet_ball.compl).aestronglyMeasurable (fun x _ => by
      have p : (1 : ℝ) ≤ (1 + ‖x‖) * (1 + ‖x‖ ^ (-(0 : ℝ))) := by
        simp; nlinarith [norm_nonneg x]
      have q : 0 ≤ C * (1 + ρ ^ (-γ)) := by positivity
      refine le_trans ?_ (le_mul_of_one_le_right q p)
      by_cases hx : x ∈ (ball (0 : E d) ρ)ᶜ
      · rw [indicator_of_mem hx]
        have hx1 : ρ ≤ ‖x‖ := by simpa using hx
        have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
        refine (hw x hx0).trans ?_
        have := Real.rpow_le_rpow_of_nonpos hρ hx1 (neg_nonpos.mpr hγ)
        gcongr
      · rw [indicator_of_notMem hx, abs_zero]; exact q) χ
  refine hi.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ (ball (0 : E d) ρ)ᶜ
  · simp only [indicator_of_mem hx]
  · have : dist x 0 < ρ := by simpa using hx
    simp only [hb this, mul_zero]

lemma van (χ : SchwartzMap (E d) ℝ) (e : E d) {x : E d} (h : ∀ᶠ y in 𝓝 x, χ y = 0) :
    ∀ᶠ y in 𝓝 x, (∂_{e} χ) y = 0 := by
  filter_upwards [h.eventually_nhds] with y hy
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have : (χ : E d → ℝ) =ᶠ[𝓝 y] fun _ => 0 := hy
  rw [this.fderiv_eq]; simp

lemma ibpR {f : E d → ℝ} (hf : ∀ x, x ≠ 0 → DifferentiableAt ℝ f x) (e : E d)
    (χ : SchwartzMap (E d) ℝ) (hχ : ∀ᶠ x in 𝓝 (0 : E d), χ x = 0)
    (h1 : Integrable (fun x => f x * χ x) volume)
    (h2 : Integrable (fun x => fderiv ℝ f x e * χ x) volume)
    (h3 : Integrable (fun x => f x * (∂_{e} χ) x) volume) :
    ∫ x, f x * (∂_{e} χ) x = - ∫ x, fderiv ℝ f x e * χ x := by
  have h0 : (0 : E d) ∉ tsupport χ := by
    rw [notMem_tsupport_iff_eventuallyEq]; exact hχ
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h3 ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (f := f) (g := χ) (v := e) h2 h3 h1
    (fun x hx => hf x (by rintro rfl; exact h0 hx)) (fun x _ => χ.differentiableAt)

/-- products of Schwartz functions -/
noncomputable def pr (a b : SchwartzMap (E d) ℝ) : SchwartzMap (E d) ℝ :=
  SchwartzMap.smulLeftCLM ℝ (⇑a) b

lemma pr_apply (a b : SchwartzMap (E d) ℝ) (x : E d) : pr a b x = a x * b x := by
  rw [pr, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul]

lemma pr_deriv (a b : SchwartzMap (E d) ℝ) (e : E d) :
    ∂_{e} (pr a b) = pr a (∂_{e} b) + pr (∂_{e} a) b := by
  ext x
  have h : (⇑(pr a b)) = fun x => a x * b x := funext fun x => pr_apply a b x
  rw [add_apply, pr_apply, pr_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, h,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    fderiv_fun_mul a.differentiableAt b.differentiableAt]
  simp
  ring

lemma pr_deriv2 (a b : SchwartzMap (E d) ℝ) (e : E d) (x : E d) :
    (∂_{e} (∂_{e} (pr a b))) x
      = a x * (∂_{e} (∂_{e} b)) x + 2 * ((∂_{e} a) x * (∂_{e} b) x) + (∂_{e} (∂_{e} a)) x * b x := by
  rw [pr_deriv, lineDerivOp_add, pr_deriv, pr_deriv]
  simp only [add_apply, pr_apply]
  ring

/-! derivatives of the heat kernel -/

lemma hk_fderiv {τ : ℝ} (hτ : 0 < τ) (z x : E d) :
    HasFDerivAt (fun y => heatKernel d τ (y - z))
      ((-(1 / (2 * τ)) * heatKernel d τ (x - z)) • innerSL ℝ (x - z)) x := by
  have h1 : HasFDerivAt (fun y : E d => ‖y - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x := by
    have := (hasStrictFDerivAt_norm_sq (x - z)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const z)
    refine this.congr_fderiv ?_
    ext v; simp
  have h2 := ((h1.const_mul (-(1 / (4 * τ)))).exp).const_mul ((4 * Real.pi * τ) ^ (-(d : ℝ) / 2))
  have e : (fun y : E d => heatKernel d τ (y - z)) = fun y =>
      (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (4 * τ)) * ‖y - z‖ ^ 2) := by
    funext y; rw [heatKernel]; congr 2; ring
  rw [e]
  refine h2.congr_fderiv ?_
  ext v
  have e2 := congrFun e x
  rw [e2]
  simp
  try field_simp
  try ring

lemma PhiR_d1 {τ : ℝ} (hτ : 0 < τ) (z x : E d) (i : Fin d) :
    (∂_{ee d i} (PhiR d hτ z)) x = -(1 / (2 * τ)) * (heatKernel d τ (x - z) * (x - z) i) := by
  have h : (⇑(PhiR d hτ z)) = fun y => heatKernel d τ (y - z) := funext fun y => PhiR_apply hτ z y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h, (hk_fderiv hτ z x).fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

lemma PhiR_d2 {τ : ℝ} (hτ : 0 < τ) (z x : E d) (i : Fin d) :
    (∂_{ee d i} (∂_{ee d i} (PhiR d hτ z))) x
      = (1 / (4 * τ ^ 2) * (x - z) i ^ 2 - 1 / (2 * τ)) * heatKernel d τ (x - z) := by
  have h : (⇑(∂_{ee d i} (PhiR d hτ z) : SchwartzMap (E d) ℝ)) = fun y => -(1 / (2 * τ)) *
      (heatKernel d τ (y - z) * (y - z) i) := funext fun y => PhiR_d1 hτ z y i
  have h1 : HasFDerivAt (fun y : E d => (y - z) i)
      (EuclideanSpace.proj i : E d →L[ℝ] ℝ) x := by
    have := ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const (z i)
    exact this
  have h2 : HasFDerivAt (fun y : E d => -(1 / (2 * τ)) * (heatKernel d τ (y - z) * (y - z) i)) _ x :=
    ((hk_fderiv hτ z x).mul h1).const_mul (-(1 / (2 * τ)))
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h, h2.fderiv]
  simp [EuclideanSpace.inner_single_right]
  try field_simp
  try ring

lemma PhiR_lap {τ : ℝ} (hτ : 0 < τ) (z x : E d) :
    ∑ i, (∂_{ee d i} (∂_{ee d i} (PhiR d hτ z))) x = LK d τ (z - x) := by
  simp_rw [PhiR_d2]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
    LK, ← hk_symm, norm_sub_rev]
  congr 1
  simp
  field_simp

/-! partial derivatives of `g` -/

namespace GB
variable {s : ℝ} {g : E d → ℝ} {A β : ℝ}

lemma d1_diff (h : GB d s g A β) (e : E d) {x : E d} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y => fderiv ℝ g y e) x ∧
      fderiv ℝ (fun y => fderiv ℝ g y e) x e = iteratedFDeriv ℝ 2 g x ![e, e] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((h.sm x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨hd.clm_apply (differentiableAt_const e), ?_⟩
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const e)]
  simp

lemma ee_norm (i : Fin d) : ‖ee d i‖ = 1 := by simp

lemma d1_le (h : GB d s g A β) (i : Fin d) {x : E d} (hx : x ≠ 0) :
    |fderiv ℝ g x (ee d i)| ≤ 2 * A * (1 + ‖x‖ ^ (-(β + 1))) := by
  have h1 := (fderiv ℝ g x).le_opNorm (ee d i)
  rw [ee_norm, mul_one, Real.norm_eq_abs] at h1
  refine h1.trans ((h.b1 x hx).trans ?_)
  have hr := norm_pos_iff.mpr hx
  have h2 := rpow_split hr (zero_le_one' ℝ) (show (1 : ℝ) ≤ β + 1 by linarith [h.β0])
  rw [Real.rpow_neg_one] at h2
  have h3 : 0 ≤ ‖x‖ ^ (-(β + 1)) := by positivity
  nlinarith [h.A0]

lemma d2_le (h : GB d s g A β) (i : Fin d) {x : E d} (hx : x ≠ 0) :
    |fderiv ℝ (fun y => fderiv ℝ g y (ee d i)) x (ee d i)| ≤ A * (1 + ‖x‖ ^ (-(β + 2))) := by
  rw [(h.d1_diff (ee d i) hx).2]
  have h1 := (iteratedFDeriv ℝ 2 g x).le_opNorm ![ee d i, ee d i]
  rw [Fin.prod_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ee_norm, mul_one, Real.norm_eq_abs] at h1
  exact h1.trans (h.b2 x hx)

lemma lap_eq (h : GB d s g A β) {x : E d} (hx : x ≠ 0) :
    Δ g x = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (ee d i)) x (ee d i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.d1_diff (ee d i) hx).2]; simp

lemma g_sch (h : GB d s g A β) (χ : SchwartzMap (E d) ℝ) :
    Integrable (fun x => g x * χ x) volume :=
  wintR h.d0 h.A0 h.β0 h.βd h.meas.aestronglyMeasurable h.b0' χ

lemma d2_sch (h : GB d s g A β) (i : Fin d) (χ : SchwartzMap (E d) ℝ)
    (hχ : ∀ᶠ x in 𝓝 (0 : E d), χ x = 0) :
    Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ g y (ee d i)) x (ee d i) * χ x) volume :=
  wintR0 h.d0 h.A0 (by linarith [h.β0]) (measurable_fderiv_apply_const ℝ _ _)
    (fun x hx => h.d2_le i hx) χ hχ

lemma ibpG (h : GB d s g A β) (i : Fin d) (χ : SchwartzMap (E d) ℝ)
    (hχ : ∀ᶠ x in 𝓝 (0 : E d), χ x = 0) :
    ∫ x, g x * (∂_{ee d i} (∂_{ee d i} χ)) x
      = ∫ x, fderiv ℝ (fun y => fderiv ℝ g y (ee d i)) x (ee d i) * χ x := by
  have k1 : ∀ χ' : SchwartzMap (E d) ℝ, (∀ᶠ x in 𝓝 (0 : E d), χ' x = 0) →
      Integrable (fun x => fderiv ℝ g x (ee d i) * χ' x) volume := fun χ' hχ' =>
    wintR0 h.d0 (by linarith [h.A0]) (by linarith [h.β0]) (measurable_fderiv_apply_const ℝ _ _)
      (fun x hx => h.d1_le i hx) χ' hχ'
  have hv := van χ (ee d i) hχ
  rw [ibpR (fun x hx => (h.sm x hx).differentiableAt (by norm_num)) (ee d i) _ hv (h.g_sch _)
      (k1 _ hv) (h.g_sch _),
    ibpR (fun x hx => (h.d1_diff (ee d i) hx).1) (ee d i) χ hχ (k1 _ hχ) (h.d2_sch i χ hχ)
      (k1 _ hv), neg_neg]

lemma lap_sch (h : GB d s g A β) (χ : SchwartzMap (E d) ℝ)
    (hχ : ∀ᶠ x in 𝓝 (0 : E d), χ x = 0) :
    Integrable (fun x => Δ g x * χ x) volume ∧
    ∫ x, Δ g x * χ x = ∑ i, ∫ x, g x * (∂_{ee d i} (∂_{ee d i} χ)) x := by
  have e : (fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (ee d i)) x (ee d i) * χ x)
      =ᵐ[volume] fun x => Δ g x * χ x := by
    filter_upwards [ae_ne0 h.d0] with x hx
    rw [h.lap_eq hx, Finset.sum_mul]
  refine ⟨(integrable_finsetSum _ fun i _ => h.d2_sch i χ hχ).congr e, ?_⟩
  rw [← integral_congr_ae e, integral_finsetSum _ fun i _ => h.d2_sch i χ hχ]
  exact Finset.sum_congr rfl fun i _ => (h.ibpG i χ hχ).symm

/-- small balls carry little of `g`. -/
lemma small (h : GB d s g A β) : ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → 3 * ε ≤ 1 → ∀ (u : E d → ℝ) (U : ℝ),
    0 ≤ U → (∀ x, |u x| ≤ U) → (∀ x, 2 * ε < ‖x‖ → u x = 0) →
      |∫ x, g x * u x| ≤ U * (C * ε ^ 2) := by
  set I := ∫ x in ball (0 : E d) 1, ‖x‖ ^ (-β) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
  have hA := h.A0
  refine ⟨4 * A * I * 9, by positivity, fun ε hε hε1 u U hU hu hu0 => ?_⟩
  set r := 3 * ε with hr
  have hr0 : 0 < r := by positivity
  have hscale : ∫ x in ball (0 : E d) r, ‖x‖ ^ (-β) = r ^ ((d : ℝ) - β) * I := by
    have h1 := Measure.integral_comp_smul (volume : Measure (E d))
      ((ball (0 : E d) r).indicator fun x => ‖x‖ ^ (-β)) r
    rw [finrank_euclideanSpace_fin, integral_indicator measurableSet_ball,
      abs_of_pos (by positivity), smul_eq_mul] at h1
    have h2 : ∀ x : E d, (ball (0 : E d) r).indicator (fun x => ‖x‖ ^ (-β)) (r • x)
        = r ^ (-β) * (ball (0 : E d) 1).indicator (fun x => ‖x‖ ^ (-β)) x := by
      intro x
      have hm : r • x ∈ ball (0 : E d) r ↔ x ∈ ball (0 : E d) 1 := by
        simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
        exact mul_lt_iff_lt_one_right hr0
      by_cases hx : x ∈ ball (0 : E d) 1
      · rw [indicator_of_mem hx, indicator_of_mem (hm.2 hx), norm_smul,
          Real.norm_of_nonneg hr0.le, Real.mul_rpow hr0.le (norm_nonneg _)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h' => hx (hm.1 h')), mul_zero]
    simp_rw [h2] at h1
    rw [integral_const_mul, integral_indicator measurableSet_ball, ← hI] at h1
    have h3 : (0 : ℝ) < r ^ d := by positivity
    have h4 : r ^ ((d : ℝ) - β) = r ^ d * r ^ (-β) := by
      rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_natCast]
    rw [h4, mul_assoc, h1]; field_simp
  have hle : r ^ ((d : ℝ) - β) ≤ r ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hε1 (by linarith [h.hβd])
  have hint := (((ball_pow_integrable h.d0 h.βd r).const_mul (4 * A)).mul_const U)
  have hbd : |∫ x, g x * u x| ≤ ∫ x in ball (0 : E d) r, 4 * A * ‖x‖ ^ (-β) * U := by
    rw [← integral_indicator measurableSet_ball, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_ball).2 hint) ?_
    filter_upwards [ae_ne0 h.d0] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hxb : x ∈ ball (0 : E d) r
    · rw [indicator_of_mem hxb]
      have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hxb).le.trans hε1
      have h2 : (1 : ℝ) ≤ ‖x‖ ^ (-β) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hx) hx1 (by linarith [h.β0])
      refine mul_le_mul ((h.b0' x hx).trans ?_) (hu x) (abs_nonneg _) (by positivity)
      have h5 : (1 + ‖x‖) * (1 + ‖x‖ ^ (-β)) ≤ 2 * (2 * ‖x‖ ^ (-β)) := by
        gcongr
        · linarith
        · linarith
      have := mul_le_mul_of_nonneg_left h5 hA
      linarith
    · rw [indicator_of_notMem hxb]
      have : 2 * ε < ‖x‖ := by
        have : r ≤ ‖x‖ := by simpa using hxb
        linarith
      rw [hu0 x this, abs_zero, mul_zero]
  refine hbd.trans ?_
  rw [integral_mul_const, integral_const_mul, hscale]
  have hUI : 0 ≤ 4 * A * I * U := by positivity
  calc 4 * A * (r ^ ((d : ℝ) - β) * I) * U = 4 * A * I * U * r ^ ((d : ℝ) - β) := by ring
    _ ≤ 4 * A * I * U * r ^ 2 := by gcongr
    _ = _ := by rw [hr]; ring

end GB

/-! the cut-offs -/

noncomputable def bmpR (d : ℕ) : ContDiffBump (0 : E d) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def chiR (d : ℕ) : SchwartzMap (E d) ℝ :=
  (bmpR d).hasCompactSupport.toSchwartzMap (bmpR d).contDiff

lemma chiR_apply (x : E d) : chiR d x = bmpR d x := rfl

noncomputable def dilR {ε : ℝ} (hε : 0 < ε) : E d ≃L[ℝ] E d :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_pos.mpr hε).ne')

noncomputable def cut (d : ℕ) {ε : ℝ} (hε : 0 < ε) : SchwartzMap (E d) ℝ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilR hε) (chiR d)

lemma cut_apply {ε : ℝ} (hε : 0 < ε) (x : E d) : cut d hε x = bmpR d (ε⁻¹ • x) := rfl

lemma cut_d1 {ε : ℝ} (hε : 0 < ε) (e x : E d) :
    (∂_{e} (cut d hε)) x = ε⁻¹ * (∂_{e} (chiR d)) (ε⁻¹ • x) := by
  rw [cut, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  show (∂_{ε⁻¹ • e} (chiR d)) (ε⁻¹ • x) = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv, map_smul,
    smul_eq_mul]

lemma cut_d2 {ε : ℝ} (hε : 0 < ε) (e x : E d) :
    (∂_{e} (∂_{e} (cut d hε))) x = ε⁻¹ ^ 2 * (∂_{e} (∂_{e} (chiR d))) (ε⁻¹ • x) := by
  have h : ∂_{e} (cut d hε) = ε⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilR hε)
      (∂_{e} (chiR d)) := by
    ext y; rw [cut_d1]; rfl
  rw [h, lineDerivOp_smul, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  show ε⁻¹ * (∂_{ε⁻¹ • e} (∂_{e} (chiR d))) (ε⁻¹ • x) = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv (ε⁻¹ • e),
    SchwartzMap.lineDerivOp_apply_eq_fderiv e (∂_{e} (chiR d)), map_smul, smul_eq_mul]
  ring

lemma chi_far {x : E d} (hx : 2 < ‖x‖) (e : E d) :
    chiR d x = 0 ∧ (∂_{e} (chiR d)) x = 0 ∧ (∂_{e} (∂_{e} (chiR d))) x = 0 := by
  have h0 : ∀ᶠ y in 𝓝 x, chiR d y = 0 := by
    have : {y : E d | 2 < ‖y‖} ∈ 𝓝 x := (isOpen_lt continuous_const continuous_norm).mem_nhds hx
    filter_upwards [this] with y hy
    rw [chiR_apply]
    exact (bmpR d).zero_of_le_dist (by simpa [bmpR] using (le_of_lt hy))
  exact ⟨h0.self_of_nhds, (van _ e h0).self_of_nhds, (van _ e (van _ e h0)).self_of_nhds⟩

lemma cut_far {ε : ℝ} (hε : 0 < ε) {x : E d} (hx : 2 * ε < ‖x‖) (e : E d) :
    cut d hε x = 0 ∧ (∂_{e} (cut d hε)) x = 0 ∧ (∂_{e} (∂_{e} (cut d hε))) x = 0 := by
  have h : 2 < ‖ε⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, lt_div_iff₀ hε]; exact hx
  obtain ⟨a, b, c⟩ := chi_far h e
  refine ⟨a, ?_, ?_⟩
  · rw [cut_d1, b, mul_zero]
  · rw [cut_d2, c, mul_zero]

lemma cut_mem {ε : ℝ} (hε : 0 < ε) (x : E d) : 0 ≤ cut d hε x ∧ cut d hε x ≤ 1 :=
  ⟨(bmpR d).nonneg, (bmpR d).le_one⟩

lemma cut_near {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝 (0 : E d), cut d hε x = 1 := by
  filter_upwards [closedBall_mem_nhds (0 : E d) hε] with x hx
  rw [cut_apply]
  refine (bmpR d).one_of_mem_closedBall ?_
  have : ‖x‖ ≤ ε := by simpa using hx
  simp only [bmpR, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
  rw [← div_eq_inv_mul, div_le_one hε]; exact this

/-- `ε_n = 1/(n+3)`. -/
noncomputable def en (n : ℕ) : ℝ := 1 / ((n : ℝ) + 3)
lemma en_pos (n : ℕ) : 0 < en n := by unfold en; positivity
lemma en_le (n : ℕ) : 3 * en n ≤ 1 := by
  unfold en; rw [mul_one_div, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
lemma en_lim : Tendsto en atTop (𝓝 0) := by
  unfold en
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

noncomputable def cn (d : ℕ) (n : ℕ) : SchwartzMap (E d) ℝ := cut d (en_pos n)

/-- the charge at the origin seen at scale `ε_n`. -/
noncomputable def Qn (g : E d → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∫ x, g x * (∂_{ee d i} (∂_{ee d i} (cn d n))) x

namespace GB
variable {s : ℝ} {g : E d → ℝ} {A β : ℝ}

lemma Qn_bdd (h : GB d s g A β) : ∃ K, ∀ n, |Qn g n| ≤ K := by
  obtain ⟨C, hC, hs⟩ := h.small
  choose M hM0 hM using fun i : Fin d => sch_bdd (∂_{ee d i} (∂_{ee d i} (chiR d)))
  refine ⟨∑ i, M i * C, fun n => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hε := en_pos n
  have := hs (en n) hε (en_le n) (⇑(∂_{ee d i} (∂_{ee d i} (cn d n)) : SchwartzMap (E d) ℝ)) ((en n)⁻¹ ^ 2 * M i)
    (mul_nonneg (by positivity) (hM0 i)) (fun x => by
      show |(∂_{ee d i} (∂_{ee d i} (cn d n))) x| ≤ _
      rw [cn, cut_d2, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM i _) (by positivity))
    (fun x hx => (cut_far hε hx _).2.2)
  refine this.trans (le_of_eq ?_)
  field_simp

lemma space_lim (h : GB d s g A β) {τ : ℝ} (hτ : 0 < τ) (z : E d) :
    (∀ n, Integrable (fun x => Δ g x * ((1 - cn d n x) * heatKernel d τ (z - x))) volume) ∧
    Tendsto (fun n => JJ g τ z - (∫ x, Δ g x * ((1 - cn d n x) * heatKernel d τ (z - x)))
      - heatKernel d τ z * Qn g n) atTop (𝓝 0) := by
  set Φ := PhiR d hτ z with hΦ
  have hΦx : ∀ x, Φ x = heatKernel d τ (z - x) := fun x => by rw [hΦ, PhiR_apply, hk_symm]
  set W : ℕ → SchwartzMap (E d) ℝ := fun n => Φ - pr (cn d n) Φ with hW
  have hWx : ∀ n x, W n x = (1 - cn d n x) * heatKernel d τ (z - x) := fun n x => by
    rw [hW]; simp only [sub_apply, pr_apply, hΦx]; ring
  have hW0 : ∀ n, ∀ᶠ x in 𝓝 (0 : E d), W n x = 0 := fun n => by
    filter_upwards [cut_near (d := d) (en_pos n)] with x hx
    rw [hWx, cn, hx]; ring
  have hWl : ∀ n, _ := fun n => h.lap_sch (W n) (hW0 n)
  simp_rw [hWx] at hWl
  refine ⟨fun n => (hWl n).1, ?_⟩
  -- the error terms
  set T : ℕ → Fin d → ℝ := fun n i =>
    (∫ x, g x * (cn d n x * (∂_{ee d i} (∂_{ee d i} Φ)) x))
      + 2 * (∫ x, g x * ((∂_{ee d i} (cn d n)) x * (∂_{ee d i} Φ) x))
      + ∫ x, g x * ((∂_{ee d i} (∂_{ee d i} (cn d n))) x * (Φ x - Φ 0)) with hT
  have hpp : ∀ a b : SchwartzMap (E d) ℝ, Integrable (fun x => g x * (a x * b x)) volume := by
    intro a b; simpa only [pr_apply] using h.g_sch (pr a b)
  have hid : ∀ n, JJ g τ z - (∫ x, Δ g x * ((1 - cn d n x) * heatKernel d τ (z - x)))
      - heatKernel d τ z * Qn g n = ∑ i, T n i := by
    intro n
    have hJ : JJ g τ z = ∑ i, ∫ x, g x * (∂_{ee d i} (∂_{ee d i} Φ)) x := by
      rw [← integral_finsetSum _ fun i _ => h.g_sch _]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← Finset.mul_sum, hΦ, PhiR_lap]
    have hΦ0 : heatKernel d τ z = Φ 0 := by rw [hΦx, sub_zero]
    rw [hJ, (hWl n).2, Qn, hΦ0, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∀ x, g x * (∂_{ee d i} (∂_{ee d i} (W n))) x
        = g x * (∂_{ee d i} (∂_{ee d i} Φ)) x - (g x * (cn d n x * (∂_{ee d i} (∂_{ee d i} Φ)) x)
          + 2 * (g x * ((∂_{ee d i} (cn d n)) x * (∂_{ee d i} Φ) x))
          + g x * ((∂_{ee d i} (∂_{ee d i} (cn d n))) x * Φ x)) := by
      intro x
      have : ∂_{ee d i} (∂_{ee d i} (W n)) = ∂_{ee d i} (∂_{ee d i} Φ)
          - ∂_{ee d i} (∂_{ee d i} (pr (cn d n) Φ)) := by
        rw [hW]; simp only [sub_eq_add_neg, lineDerivOp_add, lineDerivOp_neg]
      rw [this, sub_apply, pr_deriv2]; ring
    have e2 : ∀ x, g x * ((∂_{ee d i} (∂_{ee d i} (cn d n))) x * (Φ x - Φ 0))
        = g x * ((∂_{ee d i} (∂_{ee d i} (cn d n))) x * Φ x)
          - Φ 0 * (g x * (∂_{ee d i} (∂_{ee d i} (cn d n))) x) := by intro x; ring
    simp only [hT]
    simp_rw [e1, e2]
    have i0 := h.g_sch (∂_{ee d i} (∂_{ee d i} Φ))
    have i1 := hpp (cn d n) (∂_{ee d i} (∂_{ee d i} Φ))
    have i2 := (hpp (∂_{ee d i} (cn d n)) (∂_{ee d i} Φ)).const_mul 2
    have i3 := hpp (∂_{ee d i} (∂_{ee d i} (cn d n))) Φ
    have i4 := (h.g_sch (∂_{ee d i} (∂_{ee d i} (cn d n)))).const_mul (Φ 0)
    rw [integral_sub i0 ((i1.fun_add i2).fun_add i3), integral_add (i1.fun_add i2) i3, integral_add i1 i2,
      integral_sub i3 i4, integral_const_mul, integral_const_mul]
    ring
  simp_rw [hid]
  have : (0 : ℝ) = ∑ _i : Fin d, (0 : ℝ) := by simp
  rw [this]
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨C, hC, hs⟩ := h.small
  obtain ⟨M0, h00, h0⟩ := sch_bdd (∂_{ee d i} (∂_{ee d i} Φ))
  obtain ⟨M1, h10, h1⟩ := sch_bdd (∂_{ee d i} Φ)
  obtain ⟨M2, h20, h2⟩ := sch_bdd (∂_{ee d i} (chiR d))
  obtain ⟨M3, h30, h3⟩ := sch_bdd (∂_{ee d i} (∂_{ee d i} (chiR d)))
  have l1 : Tendsto (fun n => ∫ x, g x * (cn d n x * (∂_{ee d i} (∂_{ee d i} Φ)) x)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => M0 * (C * en n ^ 2)) (fun n => ?_) ?_
    · refine hs (en n) (en_pos n) (en_le n) _ M0 h00 (fun x => ?_) (fun x hx => ?_)
      · obtain ⟨a, b⟩ := cut_mem (d := d) (en_pos n) x
        rw [abs_mul, cn, abs_of_nonneg a]
        exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (h0 x)
      · rw [cn, (cut_far (en_pos n) hx (ee d i)).1, zero_mul]
    · simpa using ((en_lim.pow 2).const_mul C).const_mul M0
  have l2 : Tendsto (fun n => ∫ x, g x * ((∂_{ee d i} (cn d n)) x * (∂_{ee d i} Φ) x)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => M2 * M1 * C * en n) (fun n => ?_) ?_
    · have hε := en_pos n
      refine (hs (en n) hε (en_le n) _ ((en n)⁻¹ * M2 * M1) (by positivity) (fun x => ?_)
        (fun x hx => ?_)).trans (le_of_eq ?_)
      · rw [abs_mul, cn, cut_d1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (en n)⁻¹)]
        gcongr
        · exact h2 _
        · exact h1 _
      · rw [cn, (cut_far hε hx (ee d i)).2.1, zero_mul]
      · field_simp
    · simpa using en_lim.const_mul (M2 * M1 * C)
  have l3 : Tendsto (fun n => ∫ x, g x * ((∂_{ee d i} (∂_{ee d i} (cn d n))) x * (Φ x - Φ 0)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set δ' := δ / (2 * (M3 * C + 1)) with hδ'
    have hδ'0 : 0 < δ' := by positivity
    obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp (Φ.continuous.continuousAt (x := 0)) δ' hδ'0
    obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.mp en_lim (ρ / 2) (by positivity)
    refine ⟨n0, fun n hn => ?_⟩
    have hε := en_pos n
    have hen : 2 * en n < ρ := by
      have := hn0 n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos hε] at this; linarith
    rw [Real.dist_eq, sub_zero]
    refine (hs (en n) hε (en_le n) _ ((en n)⁻¹ ^ 2 * M3 * δ') (by positivity) (fun x => ?_)
        (fun x hx => ?_)).trans_lt ?_
    · by_cases hx : 2 * en n < ‖x‖
      · rw [cn, (cut_far hε hx (ee d i)).2.2, zero_mul, abs_zero]; positivity
      · have hx' : dist x 0 < ρ := by rw [dist_zero_right]; linarith
        have := (hball hx').le
        rw [Real.dist_eq] at this
        rw [abs_mul, cn, cut_d2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (en n)⁻¹ ^ 2)]
        gcongr
        exact h3 _
    · rw [cn, (cut_far hε hx (ee d i)).2.2, zero_mul]
    · have : (en n)⁻¹ ^ 2 * M3 * δ' * (C * en n ^ 2) = δ * (M3 * C / (2 * (M3 * C + 1))) := by
        rw [hδ']; field_simp
      rw [this]
      refine mul_lt_of_lt_one_right hδ ?_
      rw [div_lt_one (by positivity)]
      nlinarith [mul_nonneg h30 hC]
  simpa [hT] using (l1.add (l2.const_mul 2)).add l3

end GB

end Part6

section Part7

variable {d : ℕ}

/-! ### The heat equation for `g ∗ Φ_t` : passage to the limit -/

/-- Fatou's lemma for real functions. -/
lemma fatouR {α : Type*} [MeasurableSpace α] {ν : Measure α} {u : ℕ → α → ℝ} {v : α → ℝ} {K : ℝ}
    (hi : ∀ n, Integrable (u n) ν) (h0 : ∀ n, ∀ᵐ x ∂ν, 0 ≤ u n x) (hK : ∀ n, ∫ x, u n x ∂ν ≤ K)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Integrable v ν ∧ ∫ x, v x ∂ν ≤ K := by
  have hK0 : 0 ≤ K := (integral_nonneg_of_ae (h0 0)).trans (hK 0)
  have hvm : AEStronglyMeasurable v ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) hl
  have hv0 : 0 ≤ᵐ[ν] v := by
    filter_upwards [hl, ae_all_iff.2 h0] with x h1 h2
    exact ge_of_tendsto h1 (Eventually.of_forall h2)
  have h1 : ∫⁻ x, ENNReal.ofReal (v x) ∂ν ≤ ENNReal.ofReal K := by
    have e : ∫⁻ x, ENNReal.ofReal (v x) ∂ν
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) atTop ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hl] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
    rw [e]
    refine (lintegral_liminf_le' fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (h0 n)]
    exact ENNReal.ofReal_le_ofReal (hK n)
  have hvi : Integrable v ν := by
    refine ⟨hvm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hv0]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hvi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hvi hv0] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hK0).1 h1

lemma one_sub_cn_mem (n : ℕ) (x : E d) : 0 ≤ 1 - cn d n x ∧ 1 - cn d n x ≤ 1 := by
  obtain ⟨a, b⟩ := cut_mem (d := d) (en_pos n) x
  constructor
  · rw [cn]; linarith
  · rw [cn]; linarith

lemma one_sub_cn_lim {x : E d} (hx : x ≠ 0) :
    Tendsto (fun n => 1 - cn d n x) atTop (𝓝 1) := by
  have hr := norm_pos_iff.mpr hx
  refine tendsto_const_nhds.congr' ?_
  have := (en_lim.const_mul 2).eventually_lt_const (u := ‖x‖) (by simpa using hr)
  filter_upwards [this] with n hn
  rw [cn, (cut_far (en_pos n) hn 0).1, sub_zero]

namespace GB
variable {s : ℝ} {g : E d → ℝ} {A β : ℝ}

lemma lap_le (h : GB d s g A β) {x : E d} (hx : x ≠ 0) :
    |Δ g x| ≤ d * A * (1 + ‖x‖ ^ (-(β + 2))) := by
  rw [h.lap_eq hx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => h.d2_le i hx).trans (le_of_eq ?_))
  simp; ring

lemma lap_far (h : GB d s g A β) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C, 0 ≤ C ∧ ∀ x : E d, ρ ≤ ‖x‖ → |Δ g x| ≤ C := by
  have hA := h.A0
  refine ⟨d * A * (1 + ρ ^ (-(β + 2))), by positivity, fun x hx => ?_⟩
  refine (h.lap_le (norm_pos_iff.mp (by linarith))).trans ?_
  have := Real.rpow_le_rpow_of_nonpos hρ hx (show -(β + 2) ≤ 0 by linarith [h.β0])
  gcongr

lemma lap_meas (h : GB d s g A β) : AEStronglyMeasurable (Δ g) (volume : Measure (E d)) := by
  have m : Measurable fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (ee d i)) x (ee d i) :=
    Finset.measurable_sum _ fun i _ => measurable_fderiv_apply_const ℝ _ _
  refine m.aestronglyMeasurable.congr ?_
  filter_upwards [ae_ne0 h.d0] with x hx
  exact (h.lap_eq hx).symm

/-- superharmonicity makes `Δg` integrable at the origin. -/
lemma lap_near (h : GB d s g A β) {r₀ : ℝ} (h3 : AssumpIII g r₀) :
    IntegrableOn (Δ g) (ball (0 : E d) r₀) volume := by
  obtain ⟨hr, hneg⟩ := h3
  obtain ⟨C0, hC0, hfar⟩ := h.lap_far hr
  obtain ⟨hi, hlim⟩ := h.space_lim one_pos 0
  obtain ⟨Kq, hKq⟩ := h.Qn_bdd
  obtain ⟨Ke, hKe⟩ := hlim.bddAbove_range
  have hKe' : ∀ n, JJ g 1 0 - (∫ x, Δ g x * ((1 - cn d n x) * heatKernel d 1 (0 - x)))
      - heatKernel d 1 0 * Qn g n ≤ Ke := fun n => hKe ⟨n, rfl⟩
  have hp0 := hk_pos (d := d) one_pos (0 : E d)
  set K := Ke - JJ g 1 0 + heatKernel d 1 (0 : E d) * Kq + C0 with hK
  have hf := fatouR (ν := volume.restrict (ball (0 : E d) r₀))
    (u := fun n x => -(Δ g x * ((1 - cn d n x) * heatKernel d 1 (0 - x))))
    (v := fun x => -(Δ g x * heatKernel d 1 (0 - x))) (K := K)
    (fun n => (hi n).neg.integrableOn) (fun n => by
      refine (ae_restrict_iff' measurableSet_ball).2 ?_
      filter_upwards [ae_ne0 h.d0] with x hx hxb
      have h1 := hneg x hx (by simpa using hxb)
      have h2 : 0 ≤ (1 - cn d n x) * heatKernel d 1 (0 - x) :=
        mul_nonneg (one_sub_cn_mem n x).1 (hk_pos one_pos _).le
      nlinarith) (fun n => by
      have e1 := integral_add_compl (measurableSet_ball (x := (0 : E d)) (ε := r₀)) (hi n)
      have e2 : ∫ x in (ball (0 : E d) r₀)ᶜ, Δ g x * ((1 - cn d n x) * heatKernel d 1 (0 - x))
          ≤ C0 := by
        have hb : Integrable (fun x : E d => C0 * heatKernel d 1 (0 - x)) volume :=
          (hk_integrable_shift one_pos 0).const_mul C0
        calc _ ≤ ∫ x in (ball (0 : E d) r₀)ᶜ, C0 * heatKernel d 1 (0 - x) := by
              refine setIntegral_mono_on (hi n).integrableOn hb.integrableOn
                measurableSet_ball.compl fun x hx => ?_
              have h1 := (le_abs_self _).trans (hfar x (by simpa using hx))
              obtain ⟨a, b⟩ := one_sub_cn_mem n x
              have hk := (hk_pos (d := d) one_pos (0 - x)).le
              calc _ ≤ C0 * ((1 - cn d n x) * heatKernel d 1 (0 - x)) :=
                    mul_le_mul_of_nonneg_right h1 (mul_nonneg a hk)
                _ ≤ C0 * heatKernel d 1 (0 - x) :=
                    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hk b) hC0
          _ ≤ ∫ x, C0 * heatKernel d 1 (0 - x) :=
              setIntegral_le_integral hb (Eventually.of_forall fun x =>
                mul_nonneg hC0 (hk_pos one_pos _).le)
          _ = C0 := by rw [integral_const_mul, hk_integral_shift one_pos, mul_one]
      have e3 := hKe' n
      have e4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hKq n)) hp0.le
      rw [integral_neg, hK]
      linarith) (by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_ne0 h.d0] with x hx
      have := (((one_sub_cn_lim hx).mul_const (heatKernel d 1 (0 - x))).const_mul (Δ g x)).neg
      simpa using this)
  -- divide by the kernel
  have hc : ContinuousOn (fun x : E d => (heatKernel d 1 (0 - x))⁻¹) (closedBall 0 r₀) :=
    (((hk_cont 1).comp (continuous_const.sub continuous_id)).inv₀
      fun x => (hk_pos one_pos _).ne').continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E d) r₀).exists_bound_of_continuousOn hc
  have hfi := hf.1.neg.mul_bdd (c := M) (g := fun x : E d => (heatKernel d 1 (0 - x))⁻¹)
    (((hk_cont 1).comp (continuous_const.sub continuous_id)).inv₀
      fun x => (hk_pos one_pos _).ne').aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx =>
      hM x (ball_subset_closedBall hx)))
  refine hfi.congr (Eventually.of_forall fun x => ?_)
  have := (hk_pos (d := d) one_pos (0 - x)).ne'
  simp only [Pi.neg_apply, neg_neg]
  field_simp

/-- `|Δg|` near the origin. -/
noncomputable def fn (g : E d → ℝ) (r₀ : ℝ) : E d → ℝ :=
  (ball (0 : E d) r₀).indicator fun x => |Δ g x|

lemma fn_int (h : GB d s g A β) {r₀ : ℝ} (h3 : AssumpIII g r₀) :
    Integrable (fn g r₀) volume :=
  (integrable_indicator_iff measurableSet_ball).2 (h.lap_near h3).abs

lemma fn_nonneg (r₀ : ℝ) (x : E d) : 0 ≤ fn g r₀ x :=
  indicator_nonneg (fun _ _ => abs_nonneg _) x

lemma fn_le {r₀ C0 : ℝ} (hC0 : 0 ≤ C0) (hfar : ∀ x : E d, r₀ ≤ ‖x‖ → |Δ g x| ≤ C0) (x : E d) :
    |Δ g x| ≤ fn g r₀ x + C0 := by
  unfold fn
  by_cases hx : x ∈ ball (0 : E d) r₀
  · rw [indicator_of_mem hx]; linarith
  · rw [indicator_of_notMem hx, zero_add]; exact hfar x (by simpa using hx)

lemma fn_hk (h : GB d s g A β) {r₀ : ℝ} (h3 : AssumpIII g r₀) {τ : ℝ} (hτ : 0 < τ) (z : E d) :
    Integrable (fun x => fn g r₀ x * heatKernel d τ (z - x)) volume :=
  (h.fn_int h3).mul_bdd (c := heatKernel d τ 0)
    ((hk_cont τ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hk_pos hτ _).le]; exact hk_le hτ _)

lemma lap_hk (h : GB d s g A β) {r₀ : ℝ} (h3 : AssumpIII g r₀) {τ : ℝ} (hτ : 0 < τ) (z : E d) :
    Integrable (fun x => Δ g x * heatKernel d τ (z - x)) volume := by
  obtain ⟨C0, hC0, hfar⟩ := h.lap_far h3.1
  refine ((h.fn_hk h3 hτ z).add ((hk_integrable_shift hτ z).const_mul C0)).mono'
    (h.lap_meas.mul ((hk_cont τ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have hk := (hk_pos hτ (z - x)).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
  refine (mul_le_mul_of_nonneg_right (fn_le hC0 hfar x) hk).trans (le_of_eq ?_)
  simp only [Pi.add_apply]; ring

theorem heat (h : GB d s g A β) {r₀ : ℝ} (h3 : AssumpIII g r₀) :
    ∃ L : ℝ, ∀ τ, 0 < τ → ∀ z : E d,
      JJ g τ z = (∫ x, Δ g x * heatKernel d τ (z - x)) + L * heatKernel d τ z := by
  obtain ⟨Kq, hKq⟩ := h.Qn_bdd
  obtain ⟨L, -, φ, hφ, hL⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℝ)) (r := Kq))
    (x := Qn g) (fun n => by simpa using hKq n)
  refine ⟨L, fun τ hτ z => ?_⟩
  obtain ⟨hi, hlim⟩ := h.space_lim hτ z
  have h1 := hlim.comp hφ.tendsto_atTop
  have h2 : Tendsto (fun n => ∫ x, Δ g x * ((1 - cn d n x) * heatKernel d τ (z - x))) atTop
      (𝓝 (∫ x, Δ g x * heatKernel d τ (z - x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |Δ g x * heatKernel d τ (z - x)|) (fun n => (hi n).aestronglyMeasurable)
      (h.lap_hk h3 hτ z).abs (fun n => Eventually.of_forall fun x => ?_) ?_
    · obtain ⟨a, b⟩ := one_sub_cn_mem n x
      have hk := (hk_pos hτ (z - x)).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg a]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) b) (abs_nonneg _)
    · filter_upwards [ae_ne0 h.d0] with x hx
      simpa using ((one_sub_cn_lim hx).mul_const (heatKernel d τ (z - x))).const_mul (Δ g x)
  have h3' := (h2.comp hφ.tendsto_atTop).const_sub (JJ g τ z)
  have h4 := h3'.sub (hL.const_mul (heatKernel d τ z))
  have := tendsto_nhds_unique h1 h4
  linarith

/-- `g ∗ Φ_a → g` away from the origin. -/
lemma kk_lim (h : GB d s g A β) {z : E d} (hz : z ≠ 0) :
    Tendsto (fun n => kk g (en n) z) atTop (𝓝 (g z)) := by
  have hc : ContinuousAt g z := (h.sm z hz).continuousAt
  have hIi : Integrable (fun x => |g x - g z| * heatKernel d 1 (z - x)) volume := by
    have := ((h.int_hk one_pos z).sub ((hk_integrable_shift one_pos z).const_mul (g z))).abs
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul, abs_of_pos (hk_pos one_pos _)]
  set I := ∫ x, |g x - g z| * heatKernel d 1 (z - x) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hk_pos one_pos _).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by positivity)
  set b := δ ^ 2 / 4 with hb
  have hb0 : 0 < b := by positivity
  set ω : ℕ → ℝ := fun n => Real.exp b * (((n : ℝ) + 3) ^ ((d : ℝ) / 2) * Real.exp (-b * ((n : ℝ) + 3)))
    with hω
  have hωl : Tendsto (fun n => ω n * I) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) b hb0).comp
      (tendsto_atTop_add_const_right atTop (3 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h2 := (h1.const_mul (Real.exp b)).mul_const I
    rw [mul_zero, zero_mul] at h2
    exact h2
  obtain ⟨n0, hn0⟩ := (hωl.eventually_lt_const (u := ε / 2) (by positivity)).exists_forall_of_atTop
  refine ⟨n0, fun n hn => ?_⟩
  have ha := en_pos n
  have hN : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hω0 : 0 ≤ ω n := by simp only [hω]; positivity
  have hker : ∀ u : E d, δ ≤ ‖u‖ → heatKernel d (en n) u ≤ ω n * heatKernel d 1 u := by
    intro u hu
    have hπ := Real.pi_pos
    have e1 : (4 * Real.pi * en n) ^ (-(d : ℝ) / 2)
        = ((n : ℝ) + 3) ^ ((d : ℝ) / 2) * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
      rw [en, mul_one_div, mul_one, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hN.le, ← Real.rpow_neg hN.le, mul_comm]
      congr 2; ring
    have e2 : Real.exp (-‖u‖ ^ 2 / (4 * en n))
        ≤ Real.exp b * Real.exp (-b * ((n : ℝ) + 3)) * Real.exp (-‖u‖ ^ 2 / (4 * 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have e3 : -‖u‖ ^ 2 / (4 * en n) = -(‖u‖ ^ 2 / 4) * ((n : ℝ) + 3) := by
        rw [en]; field_simp
      have e4 : b ≤ ‖u‖ ^ 2 / 4 := by
        rw [hb]; have := pow_le_pow_left₀ hδ.le hu 2; linarith
      have e5 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
      rw [e3]
      nlinarith [mul_le_mul_of_nonneg_right e4 e5]
    unfold heatKernel
    rw [e1]
    calc _ ≤ ((n : ℝ) + 3) ^ ((d : ℝ) / 2) * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) *
          (Real.exp b * Real.exp (-b * ((n : ℝ) + 3)) * Real.exp (-‖u‖ ^ 2 / (4 * 1))) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by simp only [hω]; ring
  have hb2 : Integrable (fun x => ε / 2 * heatKernel d (en n) (z - x)
      + ω n * (|g x - g z| * heatKernel d 1 (z - x))) volume :=
    ((hk_integrable_shift ha z).const_mul _).add (hIi.const_mul _)
  have hdiff : kk g (en n) z - g z = ∫ x, (g x - g z) * heatKernel d (en n) (z - x) := by
    have : g z = ∫ x, g z * heatKernel d (en n) (z - x) := by
      rw [integral_const_mul, hk_integral_shift ha, mul_one]
    conv_lhs => rw [this]
    rw [kk, ← integral_sub (h.int_hk ha z) ((hk_integrable_shift ha z).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hb2 (Eventually.of_forall fun x => ?_)).trans_lt ?_
  · have hk := (hk_pos ha (z - x)).le
    have hk1 := (hk_pos (d := d) one_pos (z - x)).le
    have q1 : 0 ≤ ε / 2 * heatKernel d (en n) (z - x) := by positivity
    have q2 : 0 ≤ ω n * (|g x - g z| * heatKernel d 1 (z - x)) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    by_cases hx : dist x z < δ
    · have := (hball hx).le
      rw [Real.dist_eq] at this
      have := mul_le_mul_of_nonneg_right this hk
      linarith
    · have hx' : δ ≤ ‖z - x‖ := by rw [← dist_eq_norm, dist_comm]; exact not_lt.mp hx
      have := mul_le_mul_of_nonneg_left (hker _ hx') (abs_nonneg (g x - g z))
      linarith
  · rw [integral_add ((hk_integrable_shift ha z).const_mul _) (hIi.const_mul _),
      integral_const_mul, integral_const_mul, hk_integral_shift ha, ← hI]
    have := hn0 n hn
    linarith

/-- The residual point mass is nonpositive. -/
theorem heat' (h : GB d s g A β) {r₀ : ℝ} (h3 : AssumpIII g r₀) {ĝ : E d → ℝ}
    (hpos : ∀ ξ : E d, ξ ≠ 0 → 0 ≤ ĝ ξ) (hF : FTOffZero g ĝ) :
    ∃ L : ℝ, L ≤ 0 ∧ ∀ τ, 0 < τ → ∀ z : E d,
      JJ g τ z = (∫ x, Δ g x * heatKernel d τ (z - x)) + L * heatKernel d τ z := by
  obtain ⟨L, hL⟩ := h.heat h3
  refine ⟨L, ?_, hL⟩
  by_contra hcon
  push Not at hcon
  have hr := h3.1
  -- small mass near the origin
  have hsm : Tendsto (fun n => ∫ x, (ball (0 : E d) (en n)).indicator (fn g r₀) x) atTop (𝓝 0) := by
    have : (0 : ℝ) = ∫ _x : E d, (0 : ℝ) := by simp
    rw [this]
    refine tendsto_integral_of_dominated_convergence (fn g r₀)
      (fun n => ((h.fn_int h3).indicator measurableSet_ball).aestronglyMeasurable)
      (h.fn_int h3) (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => fn_nonneg r₀ _) x)]
      exact indicator_le_self' (fun _ _ => fn_nonneg r₀ _) x
    · filter_upwards [ae_ne0 h.d0] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [en_lim.eventually_lt_const (norm_pos_iff.mpr hx)] with n hn
      rw [indicator_of_notMem]
      simp only [mem_ball_zero_iff, not_lt]; exact hn.le
  obtain ⟨m, hm⟩ := (hsm.eventually_lt_const (u := L / 2) (by positivity)).exists
  obtain ⟨C0, hC0, hfar⟩ := h.lap_far hr
  obtain ⟨C1, hC1, hfar1⟩ := h.lap_far (en_pos m)
  have hpt : ∀ x : E d, -(Δ g x) ≤ (ball (0 : E d) (en m)).indicator (fn g r₀) x + (C0 + C1) := by
    intro x
    refine (neg_le_abs _).trans ?_
    by_cases hx : x ∈ ball (0 : E d) (en m)
    · rw [indicator_of_mem hx]; linarith [fn_le hC0 hfar x]
    · rw [indicator_of_notMem hx]; linarith [hfar1 x (by simpa using hx)]
  have hJ : ∀ τ, 0 < τ → L / 2 * heatKernel d τ (0 : E d) - (C0 + C1) ≤ JJ g τ 0 := by
    intro τ hτ
    have hp0 := hk_pos (d := d) hτ (0 : E d)
    have hii := (h.fn_int h3).indicator (measurableSet_ball (x := (0 : E d)) (ε := en m))
    have hI1 : Integrable (fun x => (ball (0 : E d) (en m)).indicator (fn g r₀) x
        * heatKernel d τ (0 : E d) + (C0 + C1) * heatKernel d τ (0 - x)) volume :=
      (hii.mul_const _).add ((hk_integrable_shift hτ 0).const_mul _)
    have e1 : ∫ x, -(Δ g x * heatKernel d τ (0 - x)) ≤
        ∫ x, ((ball (0 : E d) (en m)).indicator (fn g r₀) x
          * heatKernel d τ (0 : E d) + (C0 + C1) * heatKernel d τ (0 - x)) := by
      refine integral_mono (h.lap_hk h3 hτ 0).neg hI1 fun x => ?_
      have hk := (hk_pos hτ (0 - x)).le
      have t1 := mul_le_mul_of_nonneg_right (hpt x) hk
      have t2 := mul_le_mul_of_nonneg_left (hk_le hτ (0 - x))
        (indicator_nonneg (fun _ _ => fn_nonneg r₀ _) x :
          0 ≤ (ball (0 : E d) (en m)).indicator (fn g r₀) x)
      simp only [Pi.neg_apply]
      linarith
    rw [integral_neg, integral_add (hii.mul_const _) ((hk_integrable_shift hτ 0).const_mul _),
      integral_mul_const, integral_const_mul, hk_integral_shift hτ] at e1
    have e2 := mul_le_mul_of_nonneg_right hm.le hp0.le
    rw [hL τ hτ 0]
    linarith
  -- lower bound of the kernel at the origin
  have hπ := Real.pi_pos
  set c := (4 * Real.pi) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  have hd2 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast h.hd
    linarith
  have hk0 : ∀ τ, 0 < τ → τ ≤ 1 → c * (1 / τ) ≤ heatKernel d τ (0 : E d) := by
    intro τ hτ h1
    unfold heatKernel
    rw [Real.mul_rpow (by positivity) hτ.le, one_div, ← Real.rpow_neg_one]
    have := Real.rpow_le_rpow_of_exponent_ge hτ h1 (show -(d : ℝ) / 2 ≤ -1 by linarith)
    simp only [norm_zero]
    norm_num
    exact mul_le_mul_of_nonneg_left this hc0.le
  have hup : ∀ n, kk g (en n) (0 : E d)
      ≤ kk g 1 (0 : E d) + (C0 + C1) - L / 2 * c * Real.log ((n : ℝ) + 3) := by
    intro n
    have ha := en_pos n
    have ha1 : en n ≤ 1 := by linarith [en_le n]
    obtain ⟨i1, i2⟩ := h.kk_time ha ha1 0
    have hlog : ∫ τ in Ioc (en n) 1, (1 / τ : ℝ) = Real.log ((n : ℝ) + 3) := by
      rw [← intervalIntegral.integral_of_le ha1, integral_one_div_of_pos ha one_pos, en]
      simp
    have i3 : IntegrableOn (fun τ : ℝ => 1 / τ) (Ioc (en n) 1) volume := by
      have : IntervalIntegrable (fun τ : ℝ => 1 / τ) volume (en n) 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ha1]
        exact continuousOn_const.div continuousOn_id fun τ hτ => (lt_of_lt_of_le ha hτ.1).ne'
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).1 this
    have i4 : IntegrableOn (fun τ : ℝ => L / 2 * c * (1 / τ) - (C0 + C1)) (Ioc (en n) 1) volume :=
      (i3.const_mul _).sub (integrableOn_const (by simp))
    have e1 : ∫ τ in Ioc (en n) 1, (L / 2 * c * (1 / τ) - (C0 + C1))
        ≤ ∫ τ in Ioc (en n) 1, JJ g τ 0 := by
      refine setIntegral_mono_on i4 i1 measurableSet_Ioc fun τ hτ => ?_
      have hτ0 : 0 < τ := ha.trans hτ.1
      have := mul_le_mul_of_nonneg_left (hk0 τ hτ0 hτ.2) (show 0 ≤ L / 2 by positivity)
      linarith [hJ τ hτ0]
    rw [integral_sub (i3.const_mul _) (integrableOn_const (by simp)), integral_const_mul, hlog,
      setIntegral_const] at e1
    simp only [Real.volume_real_Ioc_of_le ha1, smul_eq_mul] at e1
    have : (1 - en n) * (C0 + C1) ≤ C0 + C1 := by
      have : 0 ≤ en n * (C0 + C1) := by positivity
      linarith
    linarith
  have : Nonempty (Fin d) := ⟨⟨0, h.d0⟩⟩
  obtain ⟨z, hz⟩ : ∃ z : E d, z ≠ 0 := exists_ne 0
  have hcp : ∀ n, kk g (en n) z + kk g (en n) (-z) ≤ 2 * kk g (en n) (0 : E d) := by
    intro n
    have := cpd h hpos hF (en_pos n) (ι := Fin 2) ![1, -1] ![0, z] (by simp)
    simp [Fin.sum_univ_two] at this
    linarith
  have hlim := (h.kk_lim hz).add (h.kk_lim (neg_ne_zero.mpr hz))
  have hlogl : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (3 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h1 := hlogl.const_mul_atTop (show 0 < L * c by positivity)
  obtain ⟨n, hn1, hn2⟩ := ((hlim.eventually_const_lt (sub_one_lt (g z + g (-z)))).and
    (h1.eventually_gt_atTop (2 * (kk g 1 (0 : E d) + (C0 + C1)) - (g z + g (-z) - 1)))).exists
  have a1 := hcp n
  have a2 := hup n
  linarith

end GB

end Part7

section Part8

variable {d : ℕ}

/-! ### Comparison of `g` with `g ∗ Φ_t` -/

lemma hk0_anti {a τ : ℝ} (ha : 0 < a) (h : a ≤ τ) :
    heatKernel d τ (0 : E d) ≤ heatKernel d a (0 : E d) := by
  have := Real.pi_pos
  unfold heatKernel
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, Real.exp_zero, mul_one]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) ?_
  have : (0 : ℝ) ≤ d := by positivity
  linarith

lemma prodJ {J : ℝ → E d → ℝ} (hJ : Measurable (fun p : ℝ × E d => J p.1 p.2)) {T : E d → E d}
    (hT : Measurable T) {μ : E d → ℝ} (hμ : Integrable μ volume) {a t Ka : ℝ}
    (hb : ∀ τ, a ≤ τ → ∀ z : E d, |J τ z| ≤ Ka) :
    Integrable (Function.uncurry fun (y : E d) (τ : ℝ) => -J τ (T y) * μ y)
      (volume.prod (volume.restrict (Ioc a t))) := by
  have hdom : Integrable (fun p : E d × ℝ => (Ka * |μ p.1|) * 1)
      (volume.prod (volume.restrict (Ioc a t))) :=
    (hμ.abs.const_mul Ka).mul_prod (integrable_const (1 : ℝ))
  have hm1 : Measurable (fun p : E d × ℝ => J p.2 (T p.1)) :=
    hJ.comp (measurable_snd.prodMk (hT.comp measurable_fst))
  refine hdom.mono' (hm1.neg.aestronglyMeasurable.mul hμ.aestronglyMeasurable.comp_fst) ?_
  have : ∀ᵐ p : E d × ℝ ∂(volume.prod (volume.restrict (Ioc a t))), p.2 ∈ Ioc a t :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [this] with p hp
  simp only [Function.uncurry]
  rw [Real.norm_eq_abs, abs_mul, abs_neg, mul_one]
  exact mul_le_mul_of_nonneg_right (hb _ hp.1.le _) (abs_nonneg _)

lemma measT {J : ℝ → E d → ℝ} (hJ : Measurable (fun p : ℝ × E d => J p.1 p.2)) {T : E d → E d}
    (hT : Measurable T) (τ : ℝ) : AEStronglyMeasurable (fun y => -J τ (T y)) volume :=
  (hJ.comp (measurable_const.prodMk hT)).neg.aestronglyMeasurable

namespace GB
variable {s : ℝ} {g : E d → ℝ} {A β : ℝ}

lemma JJ_meas (h : GB d s g A β) :
    StronglyMeasurable (fun p : ℝ × E d => JJ g p.1 p.2) := by
  have : StronglyMeasurable (fun p : (ℝ × E d) × E d => g p.2 * LK d p.1.1 (p.1.2 - p.2)) := by
    refine ((h.meas.comp measurable_snd).mul ?_).stronglyMeasurable
    unfold LK heatKernel
    fun_prop
  exact this.integral_prod_right'

set_option maxHeartbeats 2000000 in
theorem res (h : GB d s g A β) {r₀ : ℝ} (h3 : AssumpIII g r₀) {ĝ : E d → ℝ}
    (hpos : ∀ ξ : E d, ξ ≠ 0 → 0 ≤ ĝ ξ) (hF : FTOffZero g ĝ) :
    ∃ C0 B : ℝ, 0 ≤ C0 ∧ 0 ≤ B ∧
      (∀ t, 0 < t → ∀ z : E d, z ≠ 0 → -(C0 * t) ≤ g z - kk g t z) ∧
      ∀ t, 0 < t → ∀ μ : E d → ℝ, Integrable μ volume → (∀ᵐ x ∂volume, 0 ≤ μ x) →
        ∫ x, μ x = 1 → ∀ M, 0 ≤ M → (∀ᵐ x ∂volume, μ x ≤ M) →
        ∀ T : E d → E d, MeasurePreserving T volume volume →
          Integrable (fun y => (g (T y) - kk g t (T y)) * μ y) volume →
          ∫ y, (g (T y) - kk g t (T y)) * μ y ≤ (C0 + M * B) * t := by
  obtain ⟨L, hL0, hL⟩ := h.heat' h3 hpos hF
  obtain ⟨C0, hC0, hfar⟩ := h.lap_far h3.1
  have hfi := h.fn_int h3
  set I := ∫ x, fn g r₀ x with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => fn_nonneg r₀ x
  -- upper bound
  have hJu : ∀ τ, 0 < τ → ∀ z : E d, JJ g τ z ≤ C0 := by
    intro τ hτ z
    rw [hL τ hτ]
    have e1 : ∫ x, Δ g x * heatKernel d τ (z - x) ≤ ∫ x, C0 * heatKernel d τ (z - x) := by
      refine integral_mono_ae (h.lap_hk h3 hτ z) ((hk_integrable_shift hτ z).const_mul C0) ?_
      filter_upwards [ae_ne0 h.d0] with x hx
      refine mul_le_mul_of_nonneg_right ?_ (hk_pos hτ _).le
      rcases lt_or_ge ‖x‖ r₀ with h' | h'
      · exact (h3.2 x hx h').trans hC0
      · exact (le_abs_self _).trans (hfar x h')
    rw [integral_const_mul, hk_integral_shift hτ, mul_one] at e1
    have := mul_nonpos_of_nonpos_of_nonneg hL0 (hk_pos hτ z).le
    linarith
  -- lower bound
  have hJl : ∀ τ, 0 < τ → ∀ z : E d,
      -JJ g τ z ≤ (∫ x, fn g r₀ x * heatKernel d τ (z - x)) + C0 + |L| * heatKernel d τ z := by
    intro τ hτ z
    rw [hL τ hτ]
    have e1 : ∫ x, -(Δ g x * heatKernel d τ (z - x))
        ≤ ∫ x, (fn g r₀ x * heatKernel d τ (z - x) + C0 * heatKernel d τ (z - x)) := by
      refine integral_mono (h.lap_hk h3 hτ z).neg
        ((h.fn_hk h3 hτ z).add ((hk_integrable_shift hτ z).const_mul C0)) fun x => ?_
      have := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (fn_le hC0 hfar x))
        (hk_pos hτ (z - x)).le
      simp only [Pi.neg_apply]
      linarith
    rw [integral_neg, integral_add (h.fn_hk h3 hτ z) ((hk_integrable_shift hτ z).const_mul C0),
      integral_const_mul, hk_integral_shift hτ, mul_one] at e1
    have := mul_le_mul_of_nonneg_right (neg_le_abs L) (hk_pos hτ z).le
    linarith
  have hconv : ∀ τ, 0 < τ → Integrable (fun z : E d => ∫ x, fn g r₀ x * heatKernel d τ (z - x)) volume
      ∧ ∫ z : E d, ∫ x, fn g r₀ x * heatKernel d τ (z - x) = I := by
    intro τ hτ
    have a := hfi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (hk_integrable (d := d) hτ)
    have b := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hfi (hk_integrable (d := d) hτ)
    refine ⟨a, ?_⟩
    refine Eq.trans b ?_
    simp [hk_integral hτ, hI]
  have hconvle : ∀ τ, 0 < τ → ∀ z : E d,
      ∫ x, fn g r₀ x * heatKernel d τ (z - x) ≤ I * heatKernel d τ (0 : E d) := by
    intro τ hτ z
    rw [hI, ← integral_mul_const]
    exact integral_mono (h.fn_hk h3 hτ z) (hfi.mul_const _) fun x =>
      mul_le_mul_of_nonneg_left (hk_le hτ _) (fn_nonneg r₀ x)
  -- time integration
  have hdu : ∀ a t, 0 < a → a ≤ t → ∀ z : E d, kk g t z - kk g a z ≤ C0 * t := by
    intro a t ha hat z
    obtain ⟨i1, i2⟩ := h.kk_time ha hat z
    rw [i2]
    have e := setIntegral_mono_on i1 (integrableOn_const (C := C0) (by simp)) measurableSet_Ioc
      fun τ hτ => hJu τ (ha.trans hτ.1) z
    rw [setIntegral_const] at e
    simp only [Real.volume_real_Ioc_of_le hat, smul_eq_mul] at e
    have := mul_nonneg ha.le hC0
    linarith
  refine ⟨C0, I + |L|, hC0, by positivity, fun t ht z hz => ?_, ?_⟩
  · have h1 := (h.kk_lim hz).const_sub (kk g t z)
    have : kk g t z - g z ≤ C0 * t := by
      refine le_of_tendsto h1 ?_
      filter_upwards [en_lim.eventually_lt_const ht] with n hn
      exact hdu _ _ (en_pos n) hn.le z
    linarith
  · intro t ht μ hμ h0 h1 M hM hμM T hT hTi
    -- finite `a`
    have hfin : ∀ a, 0 < a → a ≤ t →
        Integrable (fun y => (kk g a (T y) - kk g t (T y)) * μ y) volume ∧
        ∫ y, (kk g a (T y) - kk g t (T y)) * μ y ≤ (C0 + M * (I + |L|)) * t := by
      intro a ha hat
      set Ka := (I + |L|) * heatKernel d a (0 : E d) + C0 with hKa
      have hka := hk_pos (d := d) ha (0 : E d)
      have hJab : ∀ τ, a ≤ τ → ∀ z : E d, |JJ g τ z| ≤ Ka := by
        intro τ hτ z
        have hτ0 := ha.trans_le hτ
        have e1 := hJu τ hτ0 z
        have e2 := hJl τ hτ0 z
        have e3 := hconvle τ hτ0 z
        have e4 := mul_le_mul_of_nonneg_left (hk0_anti (d := d) ha hτ) hI0
        have e5 := mul_le_mul_of_nonneg_left ((hk_le hτ0 z).trans (hk0_anti (d := d) ha hτ))
          (abs_nonneg L)
        have e6 : 0 ≤ (I + |L|) * heatKernel d a (0 : E d) := by positivity
        rw [abs_le]; constructor <;> linarith
      have hprod : Integrable (Function.uncurry fun (y : E d) (τ : ℝ) => -JJ g τ (T y) * μ y)
          (volume.prod (volume.restrict (Ioc a t))) := by
        exact prodJ (J := JJ g) h.JJ_meas.measurable hT.measurable hμ hJab
      have heq : ∀ y, (kk g a (T y) - kk g t (T y)) * μ y
          = ∫ τ in Ioc a t, -JJ g τ (T y) * μ y := by
        intro y
        rw [integral_mul_const, integral_neg, ← (h.kk_time ha hat (T y)).2]; ring
      have hτb : ∀ τ ∈ Ioc a t, ∫ y, -JJ g τ (T y) * μ y ≤ C0 + M * (I + |L|) := by
        intro τ hτ
        have hτ0 : 0 < τ := ha.trans hτ.1
        have hT1 := (hconv τ hτ0).1
        have c1 : Integrable (fun y => ∫ x, fn g r₀ x * heatKernel d τ (T y - x)) volume :=
          hT.integrable_comp_of_integrable hT1
        have c2 : Integrable (fun y => heatKernel d τ (T y)) volume :=
          hT.integrable_comp_of_integrable (hk_integrable hτ0)
        have c1' : ∫ y, ∫ x, fn g r₀ x * heatKernel d τ (T y - x) = I := by
          rw [← (hconv τ hτ0).2]
          have := integral_map (μ := (volume : Measure (E d))) hT.measurable.aemeasurable
            (f := fun z => ∫ x, fn g r₀ x * heatKernel d τ (z - x))
            (by rw [hT.map_eq]; exact hT1.aestronglyMeasurable)
          rw [hT.map_eq] at this
          exact this.symm
        have c2' : ∫ y, heatKernel d τ (T y) = 1 := by
          rw [← hk_integral (d := d) hτ0]
          have := integral_map (μ := (volume : Measure (E d))) hT.measurable.aemeasurable
            (f := heatKernel d τ) (hk_cont τ).aestronglyMeasurable
          rw [hT.map_eq] at this
          exact this.symm
        have i1 : Integrable (fun y => -JJ g τ (T y) * μ y) volume := by
          refine hμ.bdd_mul (c := Ka) (measT (J := JJ g) h.JJ_meas.measurable hT.measurable τ)
            (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_neg]; exact hJab τ hτ.1.le _
        have i2 : Integrable (fun y => C0 * μ y + M * ((∫ x, fn g r₀ x * heatKernel d τ (T y - x))
            + |L| * heatKernel d τ (T y))) volume :=
          (hμ.const_mul _).add ((c1.fun_add (c2.const_mul _)).const_mul _)
        calc _ ≤ ∫ y, (C0 * μ y + M * ((∫ x, fn g r₀ x * heatKernel d τ (T y - x))
            + |L| * heatKernel d τ (T y))) := by
              refine integral_mono_ae i1 i2 ?_
              filter_upwards [h0, hμM] with y y0 yM
              have q1 := mul_le_mul_of_nonneg_right (hJl τ hτ0 (T y)) y0
              have q2 : 0 ≤ (∫ x, fn g r₀ x * heatKernel d τ (T y - x))
                  + |L| * heatKernel d τ (T y) :=
                add_nonneg (integral_nonneg fun x => mul_nonneg (fn_nonneg r₀ x) (hk_pos hτ0 _).le)
                  (mul_nonneg (abs_nonneg _) (hk_pos hτ0 _).le)
              have q3 := mul_le_mul_of_nonneg_left yM q2
              try simp only
              linarith
          _ = _ := by
              rw [integral_add (hμ.const_mul _) ((c1.fun_add (c2.const_mul _)).const_mul _),
                integral_const_mul, integral_const_mul, h1, integral_add c1 (c2.const_mul _),
                integral_const_mul, c1', c2']
              ring
      simp_rw [heq]
      refine ⟨hprod.integral_prod_left, ?_⟩
      rw [integral_integral_swap hprod]
      have e := setIntegral_mono_on hprod.integral_prod_right
        (integrableOn_const (C := C0 + M * (I + |L|)) (by simp)) measurableSet_Ioc hτb
      rw [setIntegral_const] at e
      simp only [Real.volume_real_Ioc_of_le hat, smul_eq_mul] at e
      have : 0 ≤ C0 + M * (I + |L|) := by positivity
      have := mul_nonneg ha.le this
      refine e.trans ?_
      linarith
    obtain ⟨n0, hn0⟩ := (en_lim.eventually_lt_const ht).exists_forall_of_atTop
    have hle : ∀ n, en (n + n0) ≤ t := fun n => (hn0 _ (Nat.le_add_left _ _)).le
    have hC : Integrable (fun y => C0 * t * μ y) volume := hμ.const_mul _
    have hff := fatouR (ν := (volume : Measure (E d)))
      (u := fun n y => (kk g (en (n + n0)) (T y) - kk g t (T y)) * μ y + C0 * t * μ y)
      (v := fun y => (g (T y) - kk g t (T y)) * μ y + C0 * t * μ y)
      (K := (C0 + M * (I + |L|)) * t + C0 * t)
      (fun n => (hfin _ (en_pos _) (hle n)).1.add hC)
      (fun n => by
        filter_upwards [h0] with y y0
        have := hdu _ _ (en_pos (n + n0)) (hle n) (T y)
        rw [← add_mul]
        exact mul_nonneg (by linarith) y0)
      (fun n => by
        rw [integral_add (hfin _ (en_pos _) (hle n)).1 hC, integral_const_mul, h1, mul_one]
        linarith [(hfin _ (en_pos (n + n0)) (hle n)).2])
      (by
        filter_upwards [hT.quasiMeasurePreserving.ae (ae_ne0 h.d0)] with y hy
        have := (h.kk_lim hy).comp (tendsto_add_atTop_nat n0)
        exact ((this.sub_const _).mul_const _).add_const _)
    have e := hff.2
    rw [integral_add hTi hC, integral_const_mul, h1, mul_one] at e
    linarith

/-- the self-interaction of the regularized kernel. -/
lemma kk0 (h : GB d s g A β) (hs0 : 0 ≤ s) (hsd : s ≤ d - 2) (h4 : AssumpIV d s g) :
    ∃ K, 0 ≤ K ∧ ∀ t, 0 < t →
      kk g t (0 : E d) ≤ K * (t ^ (-s / 2) * (1 + |Real.log t| * (if s = 0 then 1 else 0))) := by
  obtain ⟨C, hC⟩ := h4.2 0
  set W : E d → ℝ := fun u => ‖u‖ ^ (-s) + 1 + ‖u‖ + ‖u‖⁻¹ with hW
  have hWm : Measurable W := by simp only [hW]; fun_prop
  have hd : (3 : ℝ) ≤ d := by exact_mod_cast h.hd
  set b := max s 1 with hb
  have hb0 : 0 ≤ b := le_trans zero_le_one (le_max_right _ _)
  have hWi : Integrable (fun u => W u * heatKernel d 1 (0 - u)) volume := by
    refine wint_real h.d0 (C := 3) (β := b) (by norm_num) hb0
      (max_lt (by linarith) (by linarith)) hWm.aestronglyMeasurable (fun u hu => ?_) one_pos 0
    have hr := norm_pos_iff.mpr hu
    have e1 := rpow_split hr hs0 (le_max_left s 1)
    have e2 := rpow_split hr zero_le_one (le_max_right s 1)
    rw [Real.rpow_neg_one, ← hb] at e2
    rw [← hb] at e1
    have e3 : 0 ≤ ‖u‖ ^ (-b) := by positivity
    have e4 : 0 ≤ W u := by simp only [hW]; positivity
    rw [abs_of_nonneg e4]
    simp only [hW]
    nlinarith [mul_nonneg hr.le e3]
  have hI0 : 0 ≤ ∫ u, W u * heatKernel d 1 (0 - u) := integral_nonneg fun u =>
    mul_nonneg (by simp only [hW]; positivity) (hk_pos one_pos _).le
  refine ⟨|C| * ∫ u, W u * heatKernel d 1 (0 - u), by positivity, fun t ht => ?_⟩
  set r := Real.sqrt t with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr ht
  have hrt : r ^ 2 = t := Real.sq_sqrt ht.le
  have hπ := Real.pi_pos
  have hrd : 0 < r ^ d := by positivity
  have hp2 : ∀ q : ℝ, t ^ q = r ^ (2 * q) := by
    intro q
    rw [← hrt, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; norm_num
  have hsc : ∀ u : E d, heatKernel d t (0 - r • u) = (r ^ d)⁻¹ * heatKernel d 1 (0 - u) := by
    intro u
    unfold heatKernel
    have e1 : (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
        = (r ^ d)⁻¹ * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) ht.le, hp2, mul_one,
        show 2 * (-(d : ℝ) / 2) = -(d : ℝ) by ring, Real.rpow_neg hr0.le, Real.rpow_natCast,
        mul_comm]
    have e2 : -‖0 - r • u‖ ^ 2 / (4 * t) = -‖0 - u‖ ^ 2 / (4 * 1) := by
      rw [zero_sub, zero_sub, norm_neg, norm_neg, norm_smul, Real.norm_of_nonneg hr0.le, mul_pow,
        hrt]
      field_simp
    rw [e1, e2]; ring
  have hcv : kk g t (0 : E d) = ∫ u, g (r • u) * heatKernel d 1 (0 - u) := by
    have h1 := Measure.integral_comp_smul (volume : Measure (E d))
      (fun x => g x * heatKernel d t (0 - x)) r
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at h1
    simp_rw [hsc] at h1
    have h2 : ∀ u : E d, g (r • u) * ((r ^ d)⁻¹ * heatKernel d 1 (0 - u))
        = (r ^ d)⁻¹ * (g (r • u) * heatKernel d 1 (0 - u)) := fun u => by ring
    simp_rw [h2] at h1
    rw [integral_const_mul] at h1
    exact (mul_left_cancel₀ (inv_pos.mpr hrd).ne' h1).symm
  set P := t ^ (-s / 2) * (1 + |Real.log t| * (if s = 0 then 1 else 0)) with hP
  have hP0 : 0 ≤ P := by simp only [hP]; positivity
  have hpt : ∀ u : E d, u ≠ 0 → |g (r • u)| ≤ |C| * P * W u := by
    intro u hu
    have hur := norm_pos_iff.mpr hu
    have h1 := hC (r • u) (smul_ne_zero hr0.ne' hu)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hr0.le,
      Real.mul_rpow hr0.le hur.le, Real.log_mul hr0.ne' hur.ne'] at h1
    have hrs : r ^ (-(s + ((0 : ℕ) : ℝ))) = t ^ (-s / 2) := by
      rw [hp2]; congr 1; push_cast; ring
    rw [hrs, Nat.cast_zero, add_zero] at h1
    have hinv : 0 < ‖u‖⁻¹ := by positivity
    have hlogu : |Real.log ‖u‖| ≤ ‖u‖ + ‖u‖⁻¹ := by
      have a1 := Real.log_le_sub_one_of_pos hur
      have a2 := Real.log_le_sub_one_of_pos hinv
      rw [Real.log_inv] at a2
      rw [abs_le]; constructor <;> linarith
    have hlogr : |Real.log r| ≤ |Real.log t| := by
      rw [hr, Real.log_sqrt ht.le, abs_div, abs_two]
      linarith [abs_nonneg (Real.log t)]
    have key : t ^ (-s / 2) * ‖u‖ ^ (-s) + |Real.log r + Real.log ‖u‖| *
        (if s = 0 ∧ 0 = 0 then 1 else 0) ≤ P * W u := by
      by_cases hs : s = 0
      · subst hs
        simp only [hP, hW, neg_zero, zero_div, Real.rpow_zero, and_self, if_true, mul_one, one_mul]
        have a1 := abs_add_le (Real.log r) (Real.log ‖u‖)
        have a2 := abs_nonneg (Real.log t)
        nlinarith [mul_nonneg a2 hur.le, mul_nonneg a2 hinv.le]
      · simp only [hP, hW, hs, false_and, if_false, mul_zero, add_zero, mul_one]
        have a1 : 0 ≤ t ^ (-s / 2) := by positivity
        refine mul_le_mul_of_nonneg_left ?_ a1
        linarith
    have k0 : 0 ≤ t ^ (-s / 2) * ‖u‖ ^ (-s) + |Real.log r + Real.log ‖u‖| *
        (if s = 0 ∧ 0 = 0 then 1 else 0) := by positivity
    calc _ ≤ _ := h1
      _ ≤ |C| * _ := mul_le_mul_of_nonneg_right (le_abs_self C) k0
      _ ≤ |C| * (P * W u) := mul_le_mul_of_nonneg_left key (abs_nonneg C)
      _ = _ := by ring
  rw [hcv]
  have hbi : Integrable (fun u => |C| * P * (W u * heatKernel d 1 (0 - u))) volume :=
    hWi.const_mul _
  have := norm_integral_le_of_norm_le (f := fun u => g (r • u) * heatKernel d 1 (0 - u)) hbi (by
    filter_upwards [ae_ne0 h.d0] with u hu
    have hk := (hk_pos (d := d) one_pos (0 - u)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpt u hu) hk)
  rw [integral_const_mul] at this
  refine ((le_abs_self _).trans this).trans (le_of_eq ?_)
  ring

end GB

/-! ### Integrability against a bounded density -/

section conv
variable {s : ℝ} {μ : E d → ℝ}

lemma mp_sub_left (x : E d) : MeasurePreserving (fun y : E d => x - y) volume volume :=
  Measure.measurePreserving_sub_left volume x

lemma mp_sub_right (x : E d) : MeasurePreserving (fun y : E d => y - x) volume volume :=
  measurePreserving_sub_right volume x

lemma conv_ok {w u : E d → ℝ} {K M : ℝ} (hw : Measurable w) (hu : Integrable u volume)
    (hu0 : ∀ z, 0 ≤ u z) (hwb : ∀ z, |w z| ≤ u z + K * (1 + lg s z)) (hK : 0 ≤ K)
    (hμ : Integrable μ volume) (h0 : ∀ᵐ x ∂volume, 0 ≤ μ x) (hM : 0 ≤ M)
    (hμM : ∀ᵐ x ∂volume, μ x ≤ M) (hl : Integrable (fun x => lg s x * μ x) volume) :
    (∀ x, Integrable (fun y => w (x - y) * μ y) volume) ∧
    (∀ x, Integrable (fun y => w (y - x) * μ y) volume) ∧
    Integrable (fun x' => (∫ y, w (x' - y) * μ y) * μ x') volume := by
  have hμb : ∀ᵐ x ∂volume, ‖μ x‖ ≤ M := by
    filter_upwards [h0, hμM] with x a b
    rwa [Real.norm_of_nonneg a]
  have hd1 : ∀ T : E d → E d, MeasurePreserving T volume volume →
      Integrable (fun y => u (T y) * μ y) volume := fun T hT =>
    (hT.integrable_comp_of_integrable hu).mul_bdd (c := M) hμ.aestronglyMeasurable hμb
  have hd2 : ∀ x : E d, Integrable (fun y => K * (1 + lg s x) * μ y + K * (lg s y * μ y)) volume :=
    fun x => (hμ.const_mul _).add (hl.const_mul _)
  have hgen : ∀ (x : E d) (T : E d → E d), MeasurePreserving T volume volume →
      (∀ y, lg s (T y) ≤ lg s x + lg s y) →
      Integrable (fun y => w (T y) * μ y) volume ∧ ∀ᵐ y ∂volume, ‖w (T y) * μ y‖
        ≤ u (T y) * μ y + (K * (1 + lg s x) * μ y + K * (lg s y * μ y)) := by
    intro x T hT hlg
    have hb : ∀ᵐ y ∂volume, ‖w (T y) * μ y‖
        ≤ u (T y) * μ y + (K * (1 + lg s x) * μ y + K * (lg s y * μ y)) := by
      filter_upwards [h0] with y y0
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg y0]
      have e1 := mul_le_mul_of_nonneg_right (hwb (T y)) y0
      have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlg y) hK) y0
      linarith
    exact ⟨((hd1 T hT).add (hd2 x)).mono'
      ((hw.comp hT.measurable).aestronglyMeasurable.mul hμ.aestronglyMeasurable) hb, hb⟩
  have hla : ∀ x y : E d, lg s (x - y) ≤ lg s x + lg s y := fun x y => by
    have := lg_add s x (-y); rwa [lg_neg, ← sub_eq_add_neg] at this
  have hlb : ∀ x y : E d, lg s (y - x) ≤ lg s x + lg s y := fun x y => by
    have := hla y x; linarith
  refine ⟨fun x => (hgen x _ (mp_sub_left x) (hla x)).1,
    fun x => (hgen x _ (mp_sub_right x) (hlb x)).1, ?_⟩
  set Λ := ∫ y, lg s y * μ y with hΛ
  set m := ∫ y, μ y with hm
  have hb3 : ∀ x', |∫ y, w (x' - y) * μ y| ≤ M * (∫ z, u z) + (K * (1 + lg s x') * m + K * Λ) := by
    intro x'
    obtain ⟨-, hb⟩ := hgen x' _ (mp_sub_left x') (hla x')
    have i1 := hd1 _ (mp_sub_left x')
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i1.fun_add (hd2 x')) hb).trans ?_
    rw [integral_add i1 (hd2 x'), integral_add (hμ.const_mul _) (hl.const_mul _),
      integral_const_mul, integral_const_mul]
    refine add_le_add ?_ le_rfl
    have i2 : Integrable (fun y => M * u (x' - y)) volume :=
      ((mp_sub_left x').integrable_comp_of_integrable hu).const_mul M
    calc _ ≤ ∫ y, M * u (x' - y) := by
          refine integral_mono_ae i1 i2 ?_
          filter_upwards [hμM] with y yM
          have := mul_le_mul_of_nonneg_left yM (hu0 (x' - y))
          (try simp only); linarith
      _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self (fun y => u y) volume x']
  have hmeas : AEStronglyMeasurable (fun x' => ∫ y, w (x' - y) * μ y) volume := by
    have : AEStronglyMeasurable (fun p : E d × E d => w (p.1 - p.2) * μ p.2)
        (volume.prod volume) :=
      (hw.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
        hμ.aestronglyMeasurable.comp_snd
    exact this.integral_prod_right'
  have hdom : Integrable (fun x' => (M * (∫ z, u z) + K * m + K * Λ) * μ x'
      + K * m * (lg s x' * μ x')) volume := (hμ.const_mul _).add (hl.const_mul _)
  refine hdom.mono' (hmeas.mul hμ.aestronglyMeasurable) ?_
  filter_upwards [h0] with x' y0
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg y0]
  refine (mul_le_mul_of_nonneg_right (hb3 x') y0).trans (le_of_eq ?_)
  ring

end conv

end Part8

lemma fin_arith {C0 B K0 M t ℓ R F : ℝ} (hC0 : 0 ≤ C0) (hB : 0 ≤ B) (hK0 : 0 ≤ K0) (hM0 : 0 ≤ M)
    (ht0 : 0 < t) (hℓ0 : 0 ≤ ℓ) (hℓ' : 1 + ℓ ≤ R)
    (hF : -(4 * C0 * t + 2 * (M * B * t) + K0 * (t * (1 + ℓ))) ≤ F) :
    -(1 + 4 * C0 + 2 * B + K0) * (1 + M) * t * R ≤ F := by
  refine le_trans ?_ hF
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R - 1 := by linarith
  have p1 : 0 ≤ (1 + M) * t * (R - 1) := by positivity
  have b0 : 0 ≤ M * t := by positivity
  have b1 : t ≤ (1 + M) * t * R := by linarith
  have b2 : M * t ≤ (1 + M) * t * R := by linarith
  have b3 : t * (1 + ℓ) ≤ (1 + M) * t * R := by
    have c1 : t * (1 + ℓ) ≤ t * R := mul_le_mul_of_nonneg_left hℓ' ht0.le
    have c2 : 0 ≤ M * (t * R) := by positivity
    linarith
  have a1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 4 * C0 by positivity)
  have a2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 * B by positivity)
  have a3 := mul_le_mul_of_nonneg_left b3 hK0
  have a4 : 0 ≤ (1 + M) * t * R := by positivity
  linarith

/-- absorbing the errors -/
lemma main_arith {a1 a2 a3 b1 b2 b3 k e u : ℝ} (hE : 0 ≤ a1 - a2 + a3)
    (hP : a1 - k - e ≤ b1) (hS : b2 ≤ a2 + 2 * u) (hD : a3 - e ≤ b3) :
    -(2 * e + 2 * u + k) ≤ b1 - b2 + b3 := by linarith

theorem solution (d : ℕ) (hd : 3 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s ≤ d - 2)
    (g : E d → ℝ) (r₀ : ℝ) (h3 : AssumpIII g r₀) (h4 : AssumpIV d s g) (h6 : AssumpVI d s g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ x : Fin N → E d, Pairwise (fun i j => x i ≠ x j) →
      ∀ μ : E d → ℝ, IsProbDensityLinfty μ → (s = 0 → LogMoment μ) →
        -C * (1 + RieszMF.Linear.lpNorm μ ⊤) * (N : ℝ) ^ (-(2 / (s + 2)))
            * (1 + Real.log N * ((if s = 0 then 1 else 0) + (if s = (d : ℝ) - 2 then 1 else 0)))
          ≤ modEnergy N g x μ := by
  obtain ⟨A, β, h⟩ := gb_of_IV hd hs0 hsd h4
  obtain ⟨C₁, C₂, ĝ, hC₁, hC₂, hĝ, hF⟩ := h6
  have hpos : ∀ ξ : E d, ξ ≠ 0 → 0 ≤ ĝ ξ := fun ξ hξ =>
    le_trans (by positivity) (hĝ ξ hξ).1
  obtain ⟨C0, B, hC0, hB, hlow, hup⟩ := h.res h3 hpos hF
  obtain ⟨K0, hK0, hkk0⟩ := h.kk0 hs0 hsd h4
  refine ⟨1 + 4 * C0 + 2 * B + K0, by positivity, fun N hN x hx μ hμ hlog => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNr : (0 : ℝ) < N := by linarith
  set M := RieszMF.Linear.lpNorm μ ⊤ with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hμM : ∀ᵐ y ∂volume, μ y ≤ M := by
    have hfin : eLpNormEssSup μ volume ≠ ⊤ := by
      rw [← eLpNorm_exponent_top]; exact hμ.2.1.2.ne
    filter_upwards [ae_le_eLpNormEssSup (f := μ) (μ := (volume : Measure (E d)))] with y hy
    have h1 := ENNReal.toReal_mono hfin hy
    rw [toReal_enorm, Real.norm_eq_abs] at h1
    rw [hM, RieszMF.Linear.lpNorm, eLpNorm_exponent_top]
    exact (le_abs_self _).trans h1
  have hp := hμ.2.2.2
  have h0 := hμ.2.2.1
  have hlμ : Integrable (fun y => lg s y * μ y) volume :=
    (dm_int hμ.1 h0 _).1 (lg_dm hμ hlog)
  set t := (N : ℝ) ^ (-(2 / (s + 2))) with ht
  have ht0 : 0 < t := by positivity
  have hs2 : 0 < s + 2 := by linarith
  -- integrability
  obtain ⟨Kk, hKk0, hKk⟩ := h.kk_bound ht0
  obtain ⟨g1, g2, g3⟩ := conv_ok (s := s) (u := fun z => |(ball (0 : E d) 1).indicator g z|)
    (K := 2 * A) h.meas h.near_int.abs (fun z => abs_nonneg _) (fun z => by
      have e1 := abs_add_le ((ball (0 : E d) 1).indicator g z) ((ball (0 : E d) 1)ᶜ.indicator g z)
      rw [← h.split z] at e1
      have e2 := h.far_le z
      have e3 := mul_nonneg h.A0 (lg_nonneg s z)
      linarith) (by linarith [h.A0]) hμ.1 h0 hM0 hμM hlμ
  obtain ⟨k1, k2, k3⟩ := conv_ok (s := s) (u := fun _ => 0) (K := Kk) (h.kk_meas t)
    (integrable_zero _ _ _) (fun z => le_rfl) (fun z => by simpa using hKk z) hKk0
    hμ.1 h0 hM0 hμM hlμ
  -- the regularized energy
  have hE := posE h hpos hF ht0 hμ hlog N hN x
  -- mixed terms
  have hmix : ∀ i, ∫ y, (g (x i - y) + g (y - x i)) * μ y
      ≤ (∫ y, (kk g t (x i - y) + kk g t (y - x i)) * μ y) + 2 * ((C0 + M * B) * t) := by
    intro i
    have d1 : Integrable (fun y => (g (x i - y) - kk g t (x i - y)) * μ y) volume :=
      ((g1 (x i)).sub (k1 (x i))).congr (Eventually.of_forall fun y => by
        (try simp only [Pi.sub_apply]); ring)
    have d2 : Integrable (fun y => (g (y - x i) - kk g t (y - x i)) * μ y) volume :=
      ((g2 (x i)).sub (k2 (x i))).congr (Eventually.of_forall fun y => by
        (try simp only [Pi.sub_apply]); ring)
    have u1 := hup t ht0 μ hμ.1 h0 hp M hM0 hμM _ (mp_sub_left (x i)) d1
    have u2 := hup t ht0 μ hμ.1 h0 hp M hM0 hμM _ (mp_sub_right (x i)) d2
    have dk : Integrable (fun y => (kk g t (x i - y) + kk g t (y - x i)) * μ y) volume :=
      ((k1 (x i)).add (k2 (x i))).congr (Eventually.of_forall fun y => by
        (try simp only [Pi.add_apply]); ring)
    have e : ∫ y, (g (x i - y) + g (y - x i)) * μ y
        = (∫ y, (kk g t (x i - y) + kk g t (y - x i)) * μ y)
          + ((∫ y, (g (x i - y) - kk g t (x i - y)) * μ y)
            + ∫ y, (g (y - x i) - kk g t (y - x i)) * μ y) := by
      rw [← integral_add d1 d2, ← integral_add dk (d1.fun_add d2)]
      exact integral_congr_ae (Eventually.of_forall fun y => by (try simp only); ring)
    rw [e]; linarith
  -- the double integral
  have hform : ∀ w : E d → ℝ, ∫ x', ∫ y, w (x' - y) * μ x' * μ y
      = ∫ x', (∫ y, w (x' - y) * μ y) * μ x' := by
    intro w
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    try simp only
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y => by (try simp only); ring)
  have hdbl : (∫ x', ∫ y, kk g t (x' - y) * μ x' * μ y) - C0 * t
      ≤ ∫ x', ∫ y, g (x' - y) * μ x' * μ y := by
    rw [hform, hform]
    have i1 : Integrable (fun x' => C0 * t * μ x') volume := hμ.1.const_mul _
    have e1 : (∫ x', (∫ y, kk g t (x' - y) * μ y) * μ x') - C0 * t
        = ∫ x', ((∫ y, kk g t (x' - y) * μ y) * μ x' - C0 * t * μ x') := by
      rw [integral_sub k3 i1, integral_const_mul, hp, mul_one]
    rw [e1]
    refine integral_mono_ae (k3.sub i1) g3 ?_
    filter_upwards [h0] with x' y0
    have i2 : Integrable (fun y => C0 * t * μ y) volume := hμ.1.const_mul _
    have e2 : (∫ y, kk g t (x' - y) * μ y) - C0 * t ≤ ∫ y, g (x' - y) * μ y := by
      have e3 : (∫ y, kk g t (x' - y) * μ y) - C0 * t
          = ∫ y, (kk g t (x' - y) * μ y - C0 * t * μ y) := by
        rw [integral_sub (k1 x') i2, integral_const_mul, hp, mul_one]
      rw [e3]
      refine integral_mono_ae ((k1 x').sub i2) (g1 x') ?_
      filter_upwards [h0, (mp_sub_left x').quasiMeasurePreserving.ae (ae_ne0 h.d0)] with y y0 hy
      have := mul_le_mul_of_nonneg_right (hlow t ht0 _ hy) y0
      try simp only
      linarith
    have := mul_le_mul_of_nonneg_right e2 y0
    try simp only
    linarith
  -- the particle interactions
  have hpart : (∑ i, ∑ j, kk g t (x i - x j)) - N * kk g t 0 - N ^ 2 * (C0 * t)
      ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, g (x i - x j) := by
    have e1 : ∀ i, (∑ j, kk g t (x i - x j)) - kk g t 0 - N * (C0 * t)
        ≤ ∑ j ∈ Finset.univ.erase i, g (x i - x j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self]
      have e2 : ∑ j ∈ Finset.univ.erase i, (kk g t (x i - x j) - C0 * t)
          ≤ ∑ j ∈ Finset.univ.erase i, g (x i - x j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have := hlow t ht0 (x i - x j) (sub_ne_zero.mpr (hx (Finset.ne_of_mem_erase hj).symm))
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one] at e2
      have : 0 ≤ C0 * t := by positivity
      linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => e1 i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  -- self-interaction
  set ℓ := Real.log N * (if s = 0 then 1 else 0) with hℓ
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hself : kk g t (0 : E d) / N ≤ K0 * (t * (1 + ℓ)) := by
    have e0 := hkk0 t ht0
    have e1 : t ^ (-s / 2) = N * t := by
      rw [ht, ← Real.rpow_mul hNr.le]
      nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNr]
      congr 1; field_simp; ring
    have e2 : |Real.log t| * (if s = 0 then 1 else 0) = ℓ := by
      by_cases hs : s = 0
      · rw [hℓ, ht, Real.log_rpow hNr, hs]
        norm_num
        exact hlogN
      · simp [hℓ, hs]
    rw [e1, e2] at e0
    rw [div_le_iff₀ hNr]
    linarith
  -- conclusion
  have hS : (1 / (N : ℝ)) * ∑ i, ∫ y, (g (x i - y) + g (y - x i)) * μ y
      ≤ (1 / (N : ℝ)) * (∑ i, ∫ y, (kk g t (x i - y) + kk g t (y - x i)) * μ y)
        + 2 * ((C0 + M * B) * t) := by
    have e1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hmix i)
      (show 0 ≤ 1 / (N : ℝ) by positivity)
    refine e1.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hP : (1 / (N : ℝ) ^ 2) * (∑ i, ∑ j, kk g t (x i - x j)) - kk g t (0 : E d) / N - C0 * t
      ≤ (1 / (N : ℝ) ^ 2) * ∑ i, ∑ j ∈ Finset.univ.erase i, g (x i - x j) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpart
      (show 0 ≤ 1 / (N : ℝ) ^ 2 by positivity))
    field_simp
  have hmain : -(4 * C0 * t + 2 * (M * B * t) + K0 * (t * (1 + ℓ))) ≤ modEnergy N g x μ := by
    unfold modEnergy RieszMF.Linear.offDiag
    refine le_trans ?_ (main_arith hE hP hS hdbl)
    linarith only [hself]
  have hℓ' : 1 + ℓ ≤ 1 + Real.log N *
      ((if s = 0 then 1 else 0) + (if s = (d : ℝ) - 2 then 1 else 0)) := by
    rw [hℓ, mul_add]
    have : 0 ≤ Real.log N * (if s = (d : ℝ) - 2 then (1 : ℝ) else 0) := by positivity
    linarith only [this]
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  exact fin_arith hC0 hB hK0 hM0 ht0 hℓ0 hℓ' hmain
