import Mathlib
import Definitions.Def_Arxiv1611_09952_Basic

open MeasureTheory Filter Topology Asymptotics

open Arxiv1611_09952

lemma exists_rot (a : E3) (ρ : ℝ) (hρ : 0 < ρ) (ha : ‖a‖ = ρ) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, R a = EuclideanSpace.single (2 : Fin 3) ρ := by
  refine ⟨Submodule.reflection (ℝ ∙ (a - EuclideanSpace.single (2 : Fin 3) ρ))ᗮ, ?_⟩
  apply Submodule.reflection_sub
  rw [ha]; simp [abs_of_pos hρ]

lemma normsq3 (y : E3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

noncomputable def psi (ρ w : ℝ) : ℝ :=
  Real.sqrt (ρ ^ 2 - w * Real.smoothTransition (3 - 4 * w / ρ ^ 2))

lemma psi_pos (ρ w : ℝ) (hρ : 0 < ρ) :
    0 < ρ ^ 2 - w * Real.smoothTransition (3 - 4 * w / ρ ^ 2) := by
  have h2 : 0 < ρ ^ 2 := by positivity
  have h0 := Real.smoothTransition.nonneg (3 - 4 * w / ρ ^ 2)
  have h1 := Real.smoothTransition.le_one (3 - 4 * w / ρ ^ 2)
  rcases le_total w 0 with hw | hw
  · nlinarith [mul_nonneg (neg_nonneg.2 hw) h0]
  · rcases le_total (3 * ρ ^ 2 / 4) w with h | h
    · rw [Real.smoothTransition.zero_of_nonpos]
      · simpa using h2
      · have : 3 ≤ 4 * w / ρ ^ 2 := by
          rw [le_div_iff₀ h2]; linarith
        linarith
    · nlinarith [mul_le_mul_of_nonneg_left h1 hw]

lemma psi_contDiff (ρ : ℝ) (hρ : 0 < ρ) : ContDiff ℝ 2 (psi ρ) := by
  unfold psi
  apply ContDiff.sqrt
  · have : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
    have h2 : ContDiff ℝ 2 (fun w : ℝ => 3 - 4 * w / ρ ^ 2) := by fun_prop
    exact contDiff_const.sub (contDiff_id.mul (this.comp h2))
  · intro w; exact (psi_pos ρ w hρ).ne'

lemma psi_eq (ρ w : ℝ) (hρ : 0 < ρ) (hw : w ≤ ρ ^ 2 / 2) : psi ρ w = Real.sqrt (ρ ^ 2 - w) := by
  have h2 : 0 < ρ ^ 2 := by positivity
  unfold psi
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  have : 4 * w / ρ ^ 2 ≤ 2 := by
    rw [div_le_iff₀ h2]; linarith
  linarith

lemma isObstacle_ball (c : E3) (ρ : ℝ) (hρ : 0 < ρ) : IsObstacle (Metric.ball c ρ) := by
  have hr : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]; simp
  refine ⟨Metric.isOpen_ball, (Metric.isConnected_ball hρ), Metric.isBounded_ball, ?_, ?_⟩
  · rw [frontier_ball c hρ.ne']
    exact isConnected_sphere hr c hρ.le
  · intro p hp
    rw [frontier_ball c hρ.ne', mem_sphere_iff_norm] at hp
    obtain ⟨R, hR⟩ := exists_rot (p - c) ρ hρ hp
    refine ⟨R, fun z => R c 2 + psi ρ ((z.1 - R c 0) ^ 2 + (z.2 - R c 1) ^ 2), ρ / 2, by positivity,
      ?_, ?_⟩
    · have := psi_contDiff ρ hρ
      exact contDiff_const.add (this.comp (by fun_prop))
    · intro x hx
      have e : ∀ i, R x i - R c i = R (x - c) i := by intro i; simp
      have h1 : ‖R (x - c) - EuclideanSpace.single (2 : Fin 3) ρ‖ < ρ / 2 := by
        rw [← hR, ← map_sub, R.norm_map]
        rw [mem_ball_iff_norm] at hx
        simpa using hx
      have h2 : ‖R (x - c)‖ ^ 2 = ‖x - c‖ ^ 2 := by rw [R.norm_map]
      rw [normsq3] at h2
      have h3 : ‖R (x - c) - EuclideanSpace.single (2 : Fin 3) ρ‖ ^ 2 < (ρ / 2) ^ 2 := by
        gcongr
      rw [normsq3] at h3
      simp only [e]
      generalize R (x - c) = y at *
      simp at h3
      have hy : 0 < y 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have hw : y 0 ^ 2 + y 1 ^ 2 ≤ ρ ^ 2 / 2 := by nlinarith [sq_nonneg (y 2 - ρ)]
      rw [psi_eq ρ _ hρ hw, mem_ball_iff_norm, ← sub_lt_iff_lt_add', e, Real.lt_sqrt hy.le]
      rw [← sq_lt_sq₀ (norm_nonneg _) hρ.le, ← h2]
      constructor <;> intro h <;> linarith

lemma tcone_neg {D : Set E3} {s y : E3} (h : y ∈ tangentConeAt ℝ D s) :
    -y ∈ tangentConeAt ℝ D s := by
  obtain ⟨α, l, hl, c, d, hd, hs, hc⟩ := exists_fun_of_mem_tangentConeAt h
  refine mem_tangentConeAt_of_frequently l (fun a => -c a) d hd hs.frequently ?_
  simpa using hc.neg

lemma not_normal (D : Set E3) (s n : E3) : ¬ IsOuterNormal D s n := by
  rintro ⟨_, hn, hT⟩
  have h1 : (-n) ∈ tangentConeAt ℝ D s := by
    rw [hT]; simp [hn]
  have h2 := tcone_neg h1
  rw [hT] at h2
  simp [hn] at h2
  linarith

lemma outerNormal_zero (D : Set E3) (s : E3) : outerNormal D s = 0 := by
  unfold outerNormal
  rw [dif_neg]
  rintro ⟨n, hn⟩
  exact not_normal D s n hn

lemma bd_zero (c : E3) (ρ : ℝ) (hρ : 0 < ρ) (u : E3 → ℂ) (s : E3) (hs : s ∉ Metric.ball c ρ) :
    boundaryDeriv (openExterior (Metric.ball c ρ)) 0 u s = 0 := by
  unfold boundaryDeriv openExterior
  rw [closure_ball c hρ.ne']
  have : (𝓝[(Metric.closedBall c ρ)ᶜ] s).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_compl, interior_closedBall c hρ.ne']
    exact hs
  simp only [map_zero]
  exact tendsto_const_nhds.limUnder_eq

lemma normalDeriv_zero (c : E3) (ρ : ℝ) (hρ : 0 < ρ) (u : E3 → ℂ) (s : E3)
    (hs : s ∈ frontier (Metric.ball c ρ)) : normalDeriv (Metric.ball c ρ) u s = 0 := by
  unfold normalDeriv
  rw [outerNormal_zero]
  apply bd_zero c ρ hρ
  rw [Metric.isOpen_ball.frontier_eq] at hs
  exact hs.2

lemma lap_eq (f : E3 → ℂ) (x : E3) : Laplacian.laplacian f x =
    ∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [iteratedFDeriv_two_apply]

noncomputable def innC (α : E3) : E3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ α)

lemma innC_apply (α x : E3) : innC α x = ((inner ℝ α x : ℝ) : ℂ) := by simp [innC]

lemma sum_basis (a b : E3) : ∑ i : Fin 3, ((inner ℝ a (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ)
      * ((inner ℝ b (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ) = ((inner ℝ a b : ℝ) : ℂ) := by
  have := OrthonormalBasis.sum_inner_mul_inner (EuclideanSpace.basisFun (Fin 3) ℝ) a b
  rw [← this]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm b]

lemma pw_deriv (k : ℝ) (α x : E3) :
    HasFDerivAt (planeWave k α) ((Complex.I * k * planeWave k α x) • innC α) x := by
  have h1 : HasFDerivAt (fun x => Complex.I * k * innC α x) ((Complex.I * k) • innC α) x :=
    (innC α).hasFDerivAt.const_mul _
  have h2 := h1.cexp
  have : planeWave k α = fun x => Complex.exp (Complex.I * k * innC α x) := by
    ext x; simp [planeWave, innC_apply]
  rw [this]
  refine h2.congr_fderiv ?_
  rw [smul_smul]; congr 1; ring

lemma pw_contDiff (k : ℝ) (α : E3) : ContDiff ℝ 2 (planeWave k α) := by
  have : planeWave k α = fun x => Complex.exp (Complex.I * k * innC α x) := by
    ext x; simp [planeWave, innC_apply]
  rw [this]
  exact (contDiff_const.mul (innC α).contDiff).cexp

lemma pw_lap (k : ℝ) (α x : E3) (hα : α ∈ Metric.sphere (0 : E3) 1) :
    Laplacian.laplacian (planeWave k α) x + ((k : ℂ) ^ 2) * planeWave k α x = 0 := by
  have h1 : fderiv ℝ (planeWave k α) = fun x => (Complex.I * k * planeWave k α x) • innC α := by
    ext1 x; exact (pw_deriv k α x).fderiv
  have h2 : HasFDerivAt (fun x => (Complex.I * k * planeWave k α x) • innC α)
      (((Complex.I * k) • ((Complex.I * k * planeWave k α x) • innC α)).smulRight (innC α)) x := by
    have h := (pw_deriv k α x).const_mul (Complex.I * k)
    exact h.smul_const (innC α)
  rw [lap_eq, h1, h2.fderiv]
  have hs := sum_basis α α
  have hn : (inner ℝ α α : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp at hα; simp [hα]
  rw [hn] at hs
  have : ∀ i : Fin 3, (((Complex.I * k) • ((Complex.I * k * planeWave k α x) • innC α)).smulRight (innC α))
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (Complex.I * k) ^ 2 * planeWave k α x * (((inner ℝ α (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ)
      * ((inner ℝ α (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ)) := by
    intro i
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, innC_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, hs]
  rw [mul_pow, Complex.I_sq]; push_cast; ring

lemma pw_neumann (c : E3) (ρ : ℝ) (hρ : 0 < ρ) (k : ℝ) (α : E3) (hα : α ∈ Metric.sphere (0 : E3) 1) :
    IsScatteringSolution (Metric.ball c ρ) .neumann k α (planeWave k α) := by
  refine ⟨⟨(pw_contDiff k α).contDiffOn, fun x _ => pw_lap k α x hα⟩,
    ⟨(pw_contDiff k α).continuous.continuousOn, fderiv ℝ (planeWave k α),
      ((pw_contDiff k α).continuous_fderiv (by norm_num)).continuousOn, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro s hs; exact normalDeriv_zero c ρ hρ _ s hs
  · simp [SatisfiesRadiation]

lemma pw_amp (k : ℝ) (α : E3) : HasScatteringAmplitude k α (planeWave k α) 0 := by
  intro β _; simp

lemma e0_mem : (EuclideanSpace.single 0 1 : E3) ∈ Metric.sphere (0 : E3) 1 := by simp
/-! ### The function `exp (ik√z)/√z` -/

noncomputable def qq (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)
noncomputable def H0 (k : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * k * qq z) / qq z
noncomputable def H1 (k : ℝ) (z : ℂ) : ℂ := H0 k z * (Complex.I * k * qq z - 1) / (2 * z)
noncomputable def H2 (k : ℝ) (z : ℂ) : ℂ := -(6 * H1 k z + (k : ℂ) ^ 2 * H0 k z) / (4 * z)

lemma qq_ne (z : ℂ) : qq z ≠ 0 := Complex.exp_ne_zero _

lemma qq_mul (z : ℂ) (hz : z ≠ 0) : qq z * qq z = z := by
  unfold qq; rw [← Complex.exp_add, add_halves, Complex.exp_log hz]

lemma qq_re (z : ℂ) (hz : z ∈ Complex.slitPlane) : 0 < (qq z).re := by
  unfold qq
  rw [Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have h : (Complex.log z / 2).im = z.arg / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  rw [h]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have h3 : z.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.1 hz).1
  have h4 := lt_of_le_of_ne h2 h3
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith

lemma qq_deriv (z : ℂ) (hz : z ∈ Complex.slitPlane) : HasDerivAt qq (qq z / (2 * z)) z := by
  have h := ((Complex.hasDerivAt_log hz).div_const 2).cexp
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  refine h.congr_deriv ?_
  unfold qq
  field_simp

lemma H0_deriv (k : ℝ) (z : ℂ) (hz : z ∈ Complex.slitPlane) : HasDerivAt (H0 k) (H1 k z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h := (((qq_deriv z hz).const_mul (Complex.I * k)).cexp).div (qq_deriv z hz) (qq_ne z)
  refine h.congr_deriv ?_
  unfold H1 H0
  have := qq_ne z
  field_simp

lemma H1_deriv (k : ℝ) (z : ℂ) (hz : z ∈ Complex.slitPlane) : HasDerivAt (H1 k) (H2 k z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h := ((H0_deriv k z hz).mul (((qq_deriv z hz).const_mul (Complex.I * k)).sub_const 1)).div
    ((hasDerivAt_id z).const_mul 2) (by simpa using hz0)
  refine h.congr_deriv ?_
  have hq := qq_ne z
  have hm := qq_mul z hz0
  simp only [Pi.mul_apply, id]
  unfold H2 H1
  generalize H0 k z = E at *
  generalize qq z = q at *
  subst hm
  field_simp
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI]
  ring

lemma key_est (σ r τ : ℝ) (s q : ℂ) (hσ : 0 < σ) (hr : 4 * σ ≤ r) (hτ : |τ| ≤ 1) (hs : ‖s‖ = σ)
    (hq : 0 < q.re) (hqq : q * q = (r : ℂ) ^ 2 - 2 * s * (r * τ) + s ^ 2) :
    ‖q - (r - s * τ)‖ ≤ 2 * σ ^ 2 / r ∧ r / 2 ≤ ‖q‖ ∧ ‖q - r‖ ≤ 2 * σ := by
  have hr0 : 0 < r := by linarith
  have hst : ‖s * τ‖ ≤ σ := by
    rw [norm_mul, hs, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg τ]
  have hτ2 : τ ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg τ]
  have h1 : (q - (r - s * τ)) * (q + (r - s * τ)) = s ^ 2 * ((1 - τ ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination hqq
  have h2 : ‖s ^ 2 * ((1 - τ ^ 2 : ℝ) : ℂ)‖ ≤ σ ^ 2 := by
    rw [norm_mul, norm_pow, hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg σ, sq_nonneg τ]
  have h3 : r / 2 ≤ ‖q + (r - s * τ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have := (Complex.abs_re_le_norm (s * τ)).trans hst
    have := (abs_le.1 this).2
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    linarith
  have h4 : ‖q - (r - s * τ)‖ ≤ 2 * σ ^ 2 / r := by
    rw [le_div_iff₀ hr0]
    rw [← h1, norm_mul] at h2
    nlinarith [norm_nonneg (q - (r - s * τ))]
  have h5 : 2 * σ ^ 2 / r ≤ σ / 2 := by
    rw [div_le_iff₀ hr0]; nlinarith
  refine ⟨h4, ?_, ?_⟩
  · have e : (r : ℂ) = q - (q - (r - s * τ)) + s * τ := by ring
    have : ‖(r : ℂ)‖ ≤ ‖q‖ + ‖q - (r - s * τ)‖ + ‖s * τ‖ := by
      conv_lhs => rw [e]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at this
    linarith
  · have e : q - r = (q - (r - s * τ)) - s * τ := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith

lemma exp_est (k σ r : ℝ) (q : ℂ) (hk : 0 < k) (h : ‖q - r‖ ≤ 2 * σ) :
    ‖Complex.exp (Complex.I * k * q)‖ ≤ Real.exp (2 * k * σ) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have e : (Complex.I * k * q).re = - (k * q.im) := by simp [Complex.mul_re, Complex.mul_im]
  have h1 := (Complex.abs_im_le_norm (q - r)).trans h
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
  have := (abs_le.1 h1).1
  rw [e]; nlinarith

lemma rad_est (k σ r τ : ℝ) (s q : ℂ) (hk : 0 < k) (hσ : 0 < σ) (hr : 4 * σ ≤ r) (hτ : |τ| ≤ 1)
    (hs : ‖s‖ = σ)
    (hq : 0 < q.re) (hqq : q * q = (r : ℂ) ^ 2 - 2 * s * (r * τ) + s ^ 2) :
    ‖(r : ℂ) * (Complex.exp (Complex.I * k * q) / q * (Complex.I * k * q - 1) / (2 * (q * q)) *
      (2 * r - 2 * s * τ) - Complex.I * k * (Complex.exp (Complex.I * k * q) / q))‖ ≤
      2 * Real.exp (2 * k * σ) * (k * σ + 8) / r := by
  obtain ⟨h1, h2, h3⟩ := key_est σ r τ s q hσ hr hτ hs hq hqq
  have h4 := exp_est k σ r q hk h3
  have hr0 : 0 < r := by linarith
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have e : (r : ℂ) * (Complex.exp (Complex.I * k * q) / q * (Complex.I * k * q - 1) / (2 * (q * q)) *
      (2 * r - 2 * s * τ) - Complex.I * k * (Complex.exp (Complex.I * k * q) / q)) =
      (r / q) * Complex.exp (Complex.I * k * q) *
        (-(Complex.I * k * ((q - (r - s * τ)) / q)) - (r - s * τ) / (q * q)) := by
    field_simp
    ring
  rw [e, norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have a1 : r / ‖q‖ ≤ 2 := by rw [div_le_iff₀ hqn]; linarith
  have hst : ‖s * τ‖ ≤ σ := by
    rw [norm_mul, hs, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg τ]
  have a2 : ‖(r - s * τ : ℂ)‖ ≤ 2 * r := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; linarith
  have a3 : ‖(-(Complex.I * k * ((q - (r - s * τ)) / q)) - (r - s * τ) / (q * q))‖ ≤
      (k * σ + 8) / r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, norm_div, norm_div, norm_mul, add_div]
    have b1 : ‖q - (r - s * τ)‖ / ‖q‖ ≤ σ / r := by
      rw [div_le_div_iff₀ hqn hr0]
      have : ‖q - (r - s * τ)‖ * r ≤ 2 * σ ^ 2 := (le_div_iff₀ hr0).1 h1
      nlinarith
    have b2 : ‖(r - s * τ : ℂ)‖ / (‖q‖ * ‖q‖) ≤ 8 / r := by
      rw [div_le_div_iff₀ (by positivity) hr0]
      nlinarith [mul_self_le_mul_self (by positivity) h2]
    have := mul_le_mul_of_nonneg_left b1 hk.le
    rw [mul_div_assoc]
    exact add_le_add this b2
  calc r / ‖q‖ * ‖Complex.exp (Complex.I * k * q)‖ * _ ≤
      2 * Real.exp (2 * k * σ) * ((k * σ + 8) / r) := by gcongr
    _ = _ := by ring

/-! ### Parameter integrals -/

lemma smulR_cont {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {S : Set X} (c1 c2 : X → ℂ) (L : X → V →L[ℝ] ℂ) (B : V →L[ℝ] V →L[ℝ] ℂ)
    (h1 : ContinuousOn c1 S) (h2 : ContinuousOn c2 S) (hL : ContinuousOn L S) :
    ContinuousOn (fun p => c1 p • B + (c2 p • L p).smulRight (L p)) S := by
  rw [continuousOn_clm_apply]
  intro a
  rw [continuousOn_clm_apply]
  intro b
  have ha : ContinuousOn (fun p => L p a) S := hL.clm_apply continuousOn_const
  have hb : ContinuousOn (fun p => L p b) S := hL.clm_apply continuousOn_const
  have hc : ContinuousOn (fun _ : X => B a b) S := continuousOn_const
  refine ((h1.mul hc).add ((h2.mul ha).mul hb)).congr fun p _ => ?_
  simp

lemma int_apply2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ → V →L[ℝ] V →L[ℝ] ℂ) (hK : Continuous K) (a b : V) :
    (∫ θ in (0:ℝ)..(2 * Real.pi), K θ) a b = ∫ θ in (0:ℝ)..(2 * Real.pi), K θ a b := by
  rw [ContinuousLinearMap.intervalIntegral_apply (hK.intervalIntegrable _ _),
      ContinuousLinearMap.intervalIntegral_apply]
  exact (hK.clm_apply continuous_const).intervalIntegrable _ _

lemma cont_apply2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ → V →L[ℝ] V →L[ℝ] ℂ) (hK : Continuous K) (a b : V) : Continuous (fun θ => K θ a b) :=
  (hK.clm_apply continuous_const).clm_apply continuous_const

lemma sum3 (c d s : ℂ) (A B C : Fin 3 → ℂ) :
    ∑ i, (2 * c + d * (4 * A i - 8 * s * B i + 4 * s ^ 2 * C i)) =
      6 * c + d * (4 * ∑ i, A i - 8 * s * ∑ i, B i + 4 * s ^ 2 * ∑ i, C i) := by
  simp only [Fin.sum_univ_three]; ring


section param
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slice_cont {F : E3 → ℝ → E} {U : Set E3}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Set.univ)) (x : E3) (hx : x ∈ U) :
    Continuous (F x) := by
  have : Continuous (fun θ : ℝ => (x, θ)) := by fun_prop
  exact hF.comp_continuous this (fun θ => ⟨hx, trivial⟩)

lemma param_cont {F : E3 → ℝ → E} {U : Set E3}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Set.univ)) :
    ContinuousOn (fun x => ∫ θ in (0:ℝ)..(2 * Real.pi), F x θ) U := by
  rw [continuousOn_iff_continuous_restrict]
  have h : Continuous (Function.uncurry (fun (x : U) (θ : ℝ) => F x.1 θ)) := by
    have : Continuous (fun p : U × ℝ => ((p.1 : E3), p.2)) := by fun_prop
    exact hF.comp_continuous this (fun p => ⟨p.1.2, trivial⟩)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 (2 * Real.pi)

lemma param_deriv {F : E3 → ℝ → E} {F' : E3 → ℝ → E3 →L[ℝ] E} {U : Set E3} (hU : IsOpen U)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Set.univ))
    (hF' : ContinuousOn (Function.uncurry F') (U ×ˢ Set.univ))
    (hd : ∀ x ∈ U, ∀ θ, HasFDerivAt (fun x => F x θ) (F' x θ) x) (x : E3) (hx : x ∈ U) :
    HasFDerivAt (fun x => ∫ θ in (0:ℝ)..(2 * Real.pi), F x θ)
      (∫ θ in (0:ℝ)..(2 * Real.pi), F' x θ) x := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hK : IsCompact (Metric.closedBall x ε ×ˢ Set.Icc (0:ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall x ε).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF'.mono (Set.prod_mono hεU (Set.subset_univ _)))
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x hε) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (slice_cont hF y hy).aestronglyMeasurable
  · exact (slice_cont hF x hx).intervalIntegrable _ _
  · exact (slice_cont hF' x hx).aestronglyMeasurable
  · refine Eventually.of_forall fun θ hθ y hy => ?_
    rw [Set.uIoc_of_le h2pi] at hθ
    exact hC (y, θ) ⟨hy, hθ.1.le, hθ.2⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ _ y hy => hd y (hεU hy) θ

end param

/-! ### Superpositions of point sources with complex source points -/

noncomputable def ss (σ θ : ℝ) : ℂ := circleMap 0 σ θ

lemma ss_norm (σ θ : ℝ) (hσ : 0 < σ) : ‖ss σ θ‖ = σ := by simp [ss, abs_of_pos hσ]

lemma ss_cont (σ : ℝ) : Continuous (ss σ) := continuous_circleMap 0 σ

noncomputable def innCL : E3 →L[ℝ] E3 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := innC
    map_add' := by intro a b; ext x; simp [innC_apply, inner_add_left]
    map_smul' := by intro a b; ext x; simp [innC_apply, inner_smul_left] }

lemma innCL_apply (a x : E3) : innCL a x = ((inner ℝ a x : ℝ) : ℂ) := by
  rw [← innC_apply]; rfl

noncomputable def WW (α : E3) (σ : ℝ) (x : E3) (θ : ℝ) : ℂ :=
  ((‖x‖ ^ 2 : ℝ) : ℂ) - 2 * ss σ θ * innCL α x + ss σ θ ^ 2

noncomputable def LL (α : E3) (σ : ℝ) (x : E3) (θ : ℝ) : E3 →L[ℝ] ℂ :=
  (2 : ℂ) • innCL x - (2 * ss σ θ) • innCL α

noncomputable def K0 (k : ℝ) (α : E3) (σ : ℝ) (f : ℝ → ℂ) (x : E3) (θ : ℝ) : ℂ :=
  f θ * H0 k (WW α σ x θ)

noncomputable def K1 (k : ℝ) (α : E3) (σ : ℝ) (f : ℝ → ℂ) (x : E3) (θ : ℝ) : E3 →L[ℝ] ℂ :=
  (f θ * H1 k (WW α σ x θ)) • LL α σ x θ

noncomputable def K2 (k : ℝ) (α : E3) (σ : ℝ) (f : ℝ → ℂ) (x : E3) (θ : ℝ) :
    E3 →L[ℝ] E3 →L[ℝ] ℂ :=
  (f θ * H1 k (WW α σ x θ)) • ((2 : ℂ) • innCL) +
    ((f θ * H2 k (WW α σ x θ)) • LL α σ x θ).smulRight (LL α σ x θ)

def UU (σ : ℝ) : Set E3 := {x | 3 * σ < ‖x‖}

lemma UU_open (σ : ℝ) : IsOpen (UU σ) := isOpen_lt continuous_const continuous_norm

noncomputable def lay (k : ℝ) (α : E3) (σ : ℝ) (f : ℝ → ℂ) (x : E3) : ℂ :=
  ∫ θ in (0:ℝ)..(2 * Real.pi), K0 k α σ f x θ

lemma inn_le (α : E3) (hα : ‖α‖ = 1) (x : E3) : ‖innCL α x‖ ≤ ‖x‖ := by
  rw [innCL_apply, Complex.norm_real]
  simpa [hα] using norm_inner_le_norm (𝕜 := ℝ) α x

lemma WW_mem (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (x : E3) (hx : x ∈ UU σ) (θ : ℝ) :
    WW α σ x θ ∈ Complex.slitPlane := by
  left
  have hx : 3 * σ < ‖x‖ := hx
  have h1 : ‖2 * ss σ θ * innCL α x - ss σ θ ^ 2‖ ≤ 2 * σ * ‖x‖ + σ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, ss_norm σ θ hσ]
    have := inn_le α hα x
    simp only [Complex.norm_ofNat]
    gcongr
  have h2 := (Complex.re_le_norm _).trans h1
  have h3 : (WW α σ x θ).re = ‖x‖ ^ 2 - (2 * ss σ θ * innCL α x - ss σ θ ^ 2).re := by
    rw [show WW α σ x θ = ((‖x‖ ^ 2 : ℝ) : ℂ) - (2 * ss σ θ * innCL α x - ss σ θ ^ 2) by
      unfold WW; ring, Complex.sub_re, Complex.ofReal_re]
  rw [h3]; nlinarith

lemma WW_deriv (α : E3) (σ : ℝ) (x : E3) (θ : ℝ) :
    HasFDerivAt (fun x => WW α σ x θ) (LL α σ x θ) x := by
  have h1 : HasFDerivAt (fun x : E3 => ((‖x‖ ^ 2 : ℝ) : ℂ)) ((2 : ℂ) • innCL x) x := by
    have := Complex.ofRealCLM.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    refine this.congr_fderiv ?_
    ext y
    simp [innCL_apply]
  exact (h1.sub ((innCL α).hasFDerivAt.const_mul (2 * ss σ θ))).add_const _

lemma LL_deriv (α : E3) (σ : ℝ) (x : E3) (θ : ℝ) :
    HasFDerivAt (fun x => LL α σ x θ) ((2 : ℂ) • innCL) x := by
  exact (innCL.hasFDerivAt.const_smul (2 : ℂ)).sub_const _

lemma K0_deriv (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ) (x : E3)
    (hx : x ∈ UU σ) (θ : ℝ) :
    HasFDerivAt (fun x => K0 k α σ f x θ) (K1 k α σ f x θ) x := by
  have h := ((H0_deriv k _ (WW_mem α hα σ hσ x hx θ)).comp_hasFDerivAt x
    (WW_deriv α σ x θ)).const_mul (f θ)
  refine h.congr_fderiv ?_
  unfold K1
  rw [smul_smul]

lemma K1_deriv (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ) (x : E3)
    (hx : x ∈ UU σ) (θ : ℝ) :
    HasFDerivAt (fun x => K1 k α σ f x θ) (K2 k α σ f x θ) x := by
  have h := ((H1_deriv k _ (WW_mem α hα σ hσ x hx θ)).comp_hasFDerivAt x
    (WW_deriv α σ x θ)).const_mul (f θ)
  have h2 := h.smul (LL_deriv α σ x θ)
  refine h2.congr_fderiv ?_
  unfold K2
  rw [mul_smul (f θ) (H2 k _) (LL α σ x θ)]
  rfl

lemma WW_cont (α : E3) (σ : ℝ) : Continuous (Function.uncurry (WW α σ)) := by
  have := ss_cont σ
  unfold Function.uncurry WW
  fun_prop

lemma LL_cont (α : E3) (σ : ℝ) : Continuous (Function.uncurry (LL α σ)) := by
  have := ss_cont σ
  unfold Function.uncurry LL
  fun_prop

lemma H0_cont (k : ℝ) (z : ℂ) (hz : z ∈ Complex.slitPlane) : ContinuousAt (H0 k) z :=
  (H0_deriv k z hz).continuousAt

lemma H1_cont (k : ℝ) (z : ℂ) (hz : z ∈ Complex.slitPlane) : ContinuousAt (H1 k) z :=
  (H1_deriv k z hz).continuousAt

lemma H2_cont (k : ℝ) (z : ℂ) (hz : z ∈ Complex.slitPlane) : ContinuousAt (H2 k) z := by
  have h1 := H0_cont k z hz
  have h2 := H1_cont k z hz
  unfold H2
  refine ContinuousAt.div ?_ ?_ ?_
  · exact ((continuousAt_const.mul h2).add (continuousAt_const.mul h1)).neg
  · fun_prop
  · simpa using Complex.slitPlane_ne_zero hz

lemma comp_W_cont (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ) (hf : Continuous f)
    (h : ℂ → ℂ) (hh : ∀ z ∈ Complex.slitPlane, ContinuousAt h z) :
    ContinuousOn (fun p : E3 × ℝ => f p.2 * h (WW α σ p.1 p.2)) (UU σ ×ˢ Set.univ) := by
  refine ContinuousOn.mul (by fun_prop) ?_
  rintro ⟨x, θ⟩ ⟨hx, _⟩
  refine ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.comp (f := fun p : E3 × ℝ => WW α σ p.1 p.2)
    (hh _ (WW_mem α hα σ hσ x hx θ)) (WW_cont α σ).continuousAt

lemma K0_cont (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ)
    (hf : Continuous f) : ContinuousOn (Function.uncurry (K0 k α σ f)) (UU σ ×ˢ Set.univ) :=
  comp_W_cont α hα σ hσ f hf _ (H0_cont k)

lemma K1_cont (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ)
    (hf : Continuous f) : ContinuousOn (Function.uncurry (K1 k α σ f)) (UU σ ×ˢ Set.univ) :=
  (comp_W_cont α hα σ hσ f hf _ (H1_cont k)).smul (LL_cont α σ).continuousOn

lemma K2_cont (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ)
    (hf : Continuous f) : ContinuousOn (Function.uncurry (K2 k α σ f)) (UU σ ×ˢ Set.univ) := by
  exact smulR_cont (fun p : E3 × ℝ => f p.2 * H1 k (WW α σ p.1 p.2))
    (fun p : E3 × ℝ => f p.2 * H2 k (WW α σ p.1 p.2)) (fun p : E3 × ℝ => LL α σ p.1 p.2)
    ((2 : ℂ) • innCL) (comp_W_cont α hα σ hσ f hf _ (H1_cont k))
    (comp_W_cont α hα σ hσ f hf _ (H2_cont k)) (LL_cont α σ).continuousOn

lemma lay_deriv (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ)
    (hf : Continuous f) (x : E3) (hx : x ∈ UU σ) :
    HasFDerivAt (lay k α σ f) (∫ θ in (0:ℝ)..(2 * Real.pi), K1 k α σ f x θ) x :=
  param_deriv (UU_open σ) (K0_cont k α hα σ hσ f hf) (K1_cont k α hα σ hσ f hf)
    (fun x hx θ => K0_deriv k α hα σ hσ f x hx θ) x hx

lemma lay_deriv2 (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ)
    (hf : Continuous f) (x : E3) (hx : x ∈ UU σ) :
    HasFDerivAt (fderiv ℝ (lay k α σ f)) (∫ θ in (0:ℝ)..(2 * Real.pi), K2 k α σ f x θ) x := by
  have h := param_deriv (UU_open σ) (K1_cont k α hα σ hσ f hf) (K2_cont k α hα σ hσ f hf)
    (fun x hx θ => K1_deriv k α hα σ hσ f x hx θ) x hx
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(UU_open σ).mem_nhds hx] with y hy
  exact (lay_deriv k α hα σ hσ f hf y hy).fderiv

lemma lay_contDiffOn (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ)
    (hf : Continuous f) : ContDiffOn ℝ 2 (lay k α σ f) (UU σ) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen (UU_open σ)]
  refine ⟨fun x hx => (lay_deriv k α hα σ hσ f hf x hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen (UU_open σ)]
  refine ⟨fun x hx => (lay_deriv2 k α hα σ hσ f hf x hx).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.2 ?_⟩
  refine (param_cont (K2_cont k α hα σ hσ f hf)).congr fun x hx => ?_
  exact (lay_deriv2 k α hα σ hσ f hf x hx).fderiv

lemma K2_trace (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ) (x : E3)
    (hx : x ∈ UU σ) (θ : ℝ) :
    ∑ i : Fin 3, K2 k α σ f x θ (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) = -(k : ℂ) ^ 2 * K0 k α σ f x θ := by
  have hW := Complex.slitPlane_ne_zero (WW_mem α hα σ hσ x hx θ)
  have hb : ∀ i : Fin 3, ((inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ) = 1 := by
    intro i; rw [(EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_one]; simp
  have e : ∀ i : Fin 3, K2 k α σ f x θ (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      2 * (f θ * H1 k (WW α σ x θ)) + f θ * H2 k (WW α σ x θ) * (
        4 * (((inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ)
          * ((inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ))
        - 8 * ss σ θ * (((inner ℝ α (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ)
          * ((inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ))
        + 4 * ss σ θ ^ 2 * (((inner ℝ α (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ)
          * ((inner ℝ α (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℝ) : ℂ))) := by
    intro i
    unfold K2 LL
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, innCL_apply, smul_eq_mul, hb]
    ring
  rw [Finset.sum_congr rfl fun i _ => e i, sum3, sum_basis, sum_basis, sum_basis, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hα]
  have hw : (4 : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) - 8 * ss σ θ * ((inner ℝ α x : ℝ) : ℂ) +
      4 * ss σ θ ^ 2 * (((1 : ℝ) ^ 2 : ℝ) : ℂ) = 4 * WW α σ x θ := by
    unfold WW; rw [innCL_apply]; push_cast; ring
  rw [hw]
  unfold K0 H2
  generalize WW α σ x θ = w at *
  field_simp
  ring

lemma lay_helmholtz (k : ℝ) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ)
    (hf : Continuous f) (x : E3) (hx : x ∈ UU σ) :
    Laplacian.laplacian (lay k α σ f) x + ((k : ℂ) ^ 2) * lay k α σ f x = 0 := by
  have hc : Continuous (fun θ => K2 k α σ f x θ) :=
    slice_cont (E := E3 →L[ℝ] E3 →L[ℝ] ℂ) (K2_cont k α hα σ hσ f hf) x hx
  rw [lap_eq, (lay_deriv2 k α hα σ hσ f hf x hx).fderiv]
  have e : ∀ i : Fin 3, (∫ θ in (0:ℝ)..(2 * Real.pi), K2 k α σ f x θ)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      ∫ θ in (0:ℝ)..(2 * Real.pi), K2 k α σ f x θ
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    intro i
    exact int_apply2 (fun θ => K2 k α σ f x θ) hc _ _
  rw [Finset.sum_congr rfl fun i _ => e i, ← intervalIntegral.integral_finset_sum]
  · simp_rw [K2_trace k α hα σ hσ f x hx]
    rw [intervalIntegral.integral_const_mul]
    unfold lay; ring
  · intro i _
    exact (cont_apply2 (fun θ => K2 k α σ f x θ) hc _ _).intervalIntegrable _ _

lemma H_bound (f : ℝ → ℂ) (hf : Continuous f) :
    ∃ M, 0 ≤ M ∧ ∀ θ ∈ Set.uIoc (0:ℝ) (2 * Real.pi), ‖f θ‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun θ hθ => (hC θ (Set.uIoc_subset_uIcc hθ)).trans (le_max_left _ _)⟩

/-- geometry of a point `x = r β` -/
lemma WW_polar (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (β : E3) (hβ : ‖β‖ = 1) (r θ : ℝ) :
    WW α σ (r • β) θ = (r : ℂ) ^ 2 - 2 * ss σ θ * (r * (inner ℝ α β : ℝ)) + ss σ θ ^ 2 := by
  unfold WW
  rw [innCL_apply, inner_smul_right, norm_smul, hβ, mul_one, Real.norm_eq_abs, sq_abs]
  push_cast; ring

lemma lay_radiation (k : ℝ) (hk : 0 < k) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ)
    (hf : Continuous f) : SatisfiesRadiation k (lay k α σ f) := by
  obtain ⟨M, hM0, hM⟩ := H_bound f hf
  set C := M * (2 * Real.exp (2 * k * σ) * (k * σ + 8)) * (2 * Real.pi) with hC
  have hlim : Tendsto (fun x : E3 => C / ‖x‖) (cocompact E3) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_norm_cocompact_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_norm_cocompact_atTop (E := E3)).eventually_ge_atTop (4 * σ)] with x hx
  have hr0 : 0 < ‖x‖ := by linarith
  have hxU : x ∈ UU σ := by show 3 * σ < ‖x‖; linarith
  set β : E3 := ‖x‖⁻¹ • x with hβ
  have hβ1 : ‖β‖ = 1 := by
    rw [hβ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
  have hxβ : x = ‖x‖ • β := by rw [hβ, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  have hτ : |(inner ℝ α β : ℝ)| ≤ 1 := by
    have := abs_real_inner_le_norm α β
    rwa [hα, hβ1, one_mul] at this
  rw [(lay_deriv k α hα σ hσ f hf x hxU).fderiv]
  rw [ContinuousLinearMap.intervalIntegral_apply
    ((slice_cont (K1_cont k α hα σ hσ f hf) x hxU).intervalIntegrable _ _)]
  unfold lay
  have hsub : (∫ θ in (0:ℝ)..(2 * Real.pi), K1 k α σ f x θ β) -
      ∫ θ in (0:ℝ)..(2 * Real.pi), Complex.I * k * K0 k α σ f x θ =
      ∫ θ in (0:ℝ)..(2 * Real.pi), (K1 k α σ f x θ β - Complex.I * k * K0 k α σ f x θ) :=
    (intervalIntegral.integral_sub
    (((slice_cont (K1_cont k α hα σ hσ f hf) x hxU).clm_apply continuous_const).intervalIntegrable _ _)
    ((continuous_const.mul (slice_cont (K0_cont k α hα σ hσ f hf) x hxU)).intervalIntegrable _ _)).symm
  rw [← intervalIntegral.integral_const_mul, hsub, ← intervalIntegral.integral_const_mul]
  have hb : ∀ θ ∈ Set.uIoc (0:ℝ) (2 * Real.pi), ‖(‖x‖ : ℂ) * (K1 k α σ f x θ β -
      Complex.I * k * K0 k α σ f x θ)‖ ≤ M * (2 * Real.exp (2 * k * σ) * (k * σ + 8) / ‖x‖) := by
    intro θ hθ
    have hWm := WW_mem α hα σ hσ x hxU θ
    have hqq := qq_mul _ (Complex.slitPlane_ne_zero hWm)
    have hWp : WW α σ x θ = (‖x‖ : ℂ) ^ 2 - 2 * ss σ θ * (‖x‖ * (inner ℝ α β : ℝ)) + ss σ θ ^ 2 := by
      conv_lhs => rw [hxβ]
      exact WW_polar α hα σ β hβ1 ‖x‖ θ
    have hL : LL α σ x θ β = 2 * ‖x‖ - 2 * ss σ θ * (inner ℝ α β : ℝ) := by
      unfold LL
      have : (inner ℝ x β : ℝ) = ‖x‖ := by
        rw [hβ, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, innCL_apply,
        smul_eq_mul, this]
    have := rad_est k σ ‖x‖ (inner ℝ α β) (ss σ θ) (qq (WW α σ x θ)) hk hσ hx hτ (ss_norm σ θ hσ)
      (qq_re _ hWm) (hqq.trans hWp)
    have e : (‖x‖ : ℂ) * (K1 k α σ f x θ β - Complex.I * k * K0 k α σ f x θ) = f θ * ((‖x‖ : ℂ) *
        (Complex.exp (Complex.I * k * qq (WW α σ x θ)) / qq (WW α σ x θ) *
        (Complex.I * k * qq (WW α σ x θ) - 1) / (2 * (qq (WW α σ x θ) * qq (WW α σ x θ))) *
      (2 * ‖x‖ - 2 * ss σ θ * (inner ℝ α β : ℝ)) - Complex.I * k *
      (Complex.exp (Complex.I * k * qq (WW α σ x θ)) / qq (WW α σ x θ)))) := by
      unfold K1 K0
      rw [ContinuousLinearMap.smul_apply, hL, hqq]
      unfold H1 H0
      rw [smul_eq_mul]; ring
    rw [e, norm_mul]
    exact mul_le_mul (hM θ hθ) this (norm_nonneg _) hM0
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos (by positivity)]
  rw [hC]; ring

lemma lay_amp (k : ℝ) (hk : 0 < k) (α : E3) (hα : ‖α‖ = 1) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → ℂ)
    (hf : Continuous f) (β : E3) (hβ : ‖β‖ = 1) :
    Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (-(Complex.I * k * r)) * lay k α σ f (r • β)) atTop
      (𝓝 (∫ θ in (0:ℝ)..(2 * Real.pi),
        f θ * Complex.exp (-(Complex.I * k * (ss σ θ * (inner ℝ α β : ℝ)))))) := by
  obtain ⟨M, hM0, hM⟩ := H_bound f hf
  have hτ : |(inner ℝ α β : ℝ)| ≤ 1 := by
    have := abs_real_inner_le_norm α β
    rwa [hα, hβ, one_mul] at this
  have hU : ∀ r : ℝ, 4 * σ ≤ r → r • β ∈ UU σ := by
    intro r hr
    show 3 * σ < ‖r • β‖
    rw [norm_smul, hβ, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hest : ∀ r : ℝ, 4 * σ ≤ r → ∀ θ, _ := fun r hr θ =>
    key_est σ r (inner ℝ α β) (ss σ θ) (qq (WW α σ (r • β) θ)) hσ hr hτ (ss_norm σ θ hσ)
      (qq_re _ (WW_mem α hα σ hσ _ (hU r hr) θ))
      ((qq_mul _ (Complex.slitPlane_ne_zero (WW_mem α hα σ hσ _ (hU r hr) θ))).trans
        (WW_polar α hα σ β hβ r θ))
  have hform : ∀ (r θ : ℝ), (r : ℂ) * Complex.exp (-(Complex.I * k * r)) * K0 k α σ f (r • β) θ =
      f θ * ((r / qq (WW α σ (r • β) θ)) *
        Complex.exp (Complex.I * k * (qq (WW α σ (r • β) θ) - r))) := by
    intro r θ
    unfold K0 H0
    rw [mul_sub, sub_eq_add_neg, Complex.exp_add]; ring
  unfold lay
  simp_rw [← intervalIntegral.integral_const_mul, hform]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => M * (2 * Real.exp (2 * k * σ))) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [eventually_ge_atTop (4 * σ)] with r hr
    have : Continuous (fun θ => (r : ℂ) * Complex.exp (-(Complex.I * k * r)) *
        K0 k α σ f (r • β) θ) :=
      continuous_const.mul (slice_cont (K0_cont k α hα σ hσ f hf) (r • β) (hU r hr))
    simp_rw [hform] at this
    exact this.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (4 * σ)] with r hr
    refine Eventually.of_forall fun θ hθ => ?_
    obtain ⟨h1, h2, h3⟩ := hest r hr θ
    have hr0 : 0 < r := by linarith
    have hqn : 0 < ‖qq (WW α σ (r • β) θ)‖ := by linarith
    have h4 := exp_est k σ 0 (qq (WW α σ (r • β) θ) - r) hk (by simpa using h3)
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have a1 : r / ‖qq (WW α σ (r • β) θ)‖ ≤ 2 := by rw [div_le_iff₀ hqn]; linarith
    have := hM θ hθ
    gcongr
  · refine Eventually.of_forall fun θ _ => ?_
    refine Tendsto.const_mul _ ?_
    have hinv : Tendsto (fun r : ℝ => 2 * σ ^ 2 / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have t1 : Tendsto (fun r : ℝ => qq (WW α σ (r • β) θ) - (r - ss σ θ * (inner ℝ α β : ℝ)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hinv
      filter_upwards [eventually_ge_atTop (4 * σ)] with r hr
      exact (hest r hr θ).1
    have t2 : Tendsto (fun r : ℝ => qq (WW α σ (r • β) θ) - r) atTop
        (𝓝 (-(ss σ θ * (inner ℝ α β : ℝ)))) := by
      have := t1.sub_const (ss σ θ * (inner ℝ α β : ℝ))
      rw [zero_sub] at this
      refine this.congr fun r => by ring
    have t3 : Tendsto (fun r : ℝ => ((r : ℂ))⁻¹) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      simpa [Function.comp_def] using this
    have t4 : Tendsto (fun r : ℝ => qq (WW α σ (r • β) θ) / r) atTop (𝓝 1) := by
      have := (t2.mul t3).const_add 1
      rw [mul_zero, add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp; ring
    have t5 : Tendsto (fun r : ℝ => r / qq (WW α σ (r • β) θ)) atTop (𝓝 1) := by
      have := t4.inv₀ one_ne_zero
      simpa [inv_div] using this
    have t6 := (Complex.continuous_exp.tendsto _).comp (t2.const_mul (Complex.I * k))
    have := t5.mul t6
    rw [one_mul] at this
    simp only [Function.comp_def, mul_neg] at this
    exact this

/-! ### Taylor coefficients of `w ↦ exp (ik√(1+w))/√(1+w)` -/

noncomputable def gg (k : ℝ) (w : ℂ) : ℂ := H0 k (1 + w)
noncomputable def cc (k : ℝ) (m : ℕ) : ℂ := (m.factorial : ℂ)⁻¹ * iteratedDeriv m (gg k) 0

lemma sp (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw)

lemma gg_deriv (k : ℝ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (gg k) (H1 k (1 + w)) w := (H0_deriv k _ (sp w hw)).comp_const_add 1 w

lemma gg_analytic (k : ℝ) (n : ℕ) : ∀ w ∈ Metric.ball (0 : ℂ) 1,
    AnalyticAt ℂ (iteratedDeriv n (gg k)) w := by
  induction n with
  | zero =>
    intro w hw
    rw [iteratedDeriv_zero]
    have : DifferentiableOn ℂ (gg k) (Metric.ball (0 : ℂ) 1) := fun z hz =>
      (gg_deriv k z hz).differentiableAt.differentiableWithinAt
    exact this.analyticAt (Metric.isOpen_ball.mem_nhds hw)
  | succ n ih =>
    intro w hw
    rw [iteratedDeriv_succ]
    exact (ih w hw).deriv

lemma gg_d (k : ℝ) (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (iteratedDeriv n (gg k)) (iteratedDeriv (n + 1) (gg k) w) w := by
  rw [iteratedDeriv_succ]
  exact (gg_analytic k n w hw).differentiableAt.hasDerivAt

lemma gg_ode (k : ℝ) (n : ℕ) : ∀ w ∈ Metric.ball (0 : ℂ) 1,
    4 * (1 + w) * iteratedDeriv (n + 2) (gg k) w + (4 * n + 6) * iteratedDeriv (n + 1) (gg k) w +
      (k : ℂ) ^ 2 * iteratedDeriv n (gg k) w = 0 := by
  induction n with
  | zero =>
    intro w hw
    have e1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 1 (gg k) z = H1 k (1 + z) := by
      intro z hz; rw [iteratedDeriv_one]; exact (gg_deriv k z hz).deriv
    have e2 : iteratedDeriv 2 (gg k) w = H2 k (1 + w) := by
      refine (gg_d k 1 w hw).unique ?_
      refine ((H1_deriv k _ (sp w hw)).comp_const_add 1 w).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz using e1 z hz
    have h0 := Complex.slitPlane_ne_zero (sp w hw)
    simp only [zero_add]
    rw [e2, e1 w hw, iteratedDeriv_zero]
    unfold H2 gg
    push_cast
    field_simp
    ring
  | succ n ih =>
    intro w hw
    have h1 : HasDerivAt (fun w => 4 * (1 + w) * iteratedDeriv (n + 2) (gg k) w +
        (4 * n + 6) * iteratedDeriv (n + 1) (gg k) w + (k : ℂ) ^ 2 * iteratedDeriv n (gg k) w)
        ((4 * 1) * iteratedDeriv (n + 2) (gg k) w + 4 * (1 + w) * iteratedDeriv (n + 3) (gg k) w +
        (4 * n + 6) * iteratedDeriv (n + 2) (gg k) w + (k : ℂ) ^ 2 * iteratedDeriv (n + 1) (gg k) w)
        w :=
      (((((hasDerivAt_id w).const_add 1).const_mul 4).mul (gg_d k (n + 2) w hw)).add
        ((gg_d k (n + 1) w hw).const_mul _)).add ((gg_d k n w hw).const_mul _)
    have h2 : HasDerivAt (fun w => 4 * (1 + w) * iteratedDeriv (n + 2) (gg k) w +
        (4 * n + 6) * iteratedDeriv (n + 1) (gg k) w + (k : ℂ) ^ 2 * iteratedDeriv n (gg k) w)
        0 w := by
      refine (hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz using ih z hz
    have := h1.unique h2
    rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring]
    push_cast
    linear_combination this

lemma cc_sum (k : ℝ) (w : ℂ) (hw : ‖w‖ < 1) : HasSum (fun m => cc k m * w ^ m) (H0 k (1 + w)) := by
  have hd : DifferentiableOn ℂ (gg k) (Metric.ball (0 : ℂ) 1) := fun z hz =>
      (gg_deriv k z hz).differentiableAt.differentiableWithinAt
  have h := Complex.hasSum_taylorSeries_on_ball hd (z := w) (by simpa using hw)
  refine HasSum.congr_fun h fun m => ?_
  unfold cc
  simp only [smul_eq_mul, sub_zero]; ring

lemma cc_rec (k : ℝ) (m : ℕ) : 4 * ((m : ℂ) + 2) * (m + 1) * cc k (m + 2) =
    -((4 * m + 6) * (m + 1) * cc k (m + 1) + (k : ℂ) ^ 2 * cc k m) := by
  have h := gg_ode k m 0 (by simp)
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have h2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
  unfold cc
  rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  rw [show (m : ℂ) + 1 + 1 = m + 2 by ring]
  field_simp
  linear_combination h

lemma qq_one : qq 1 = 1 := by simp [qq]

lemma cc_zero (k : ℝ) : cc k 0 = Complex.exp (Complex.I * k) := by
  simp [cc, gg, H0, qq_one]

lemma cc_one (k : ℝ) : cc k 1 = Complex.exp (Complex.I * k) * (Complex.I * k - 1) / 2 := by
  have h := (gg_deriv k 0 (by simp)).deriv
  simp only [cc, iteratedDeriv_one, h]
  simp [H1, H0, qq_one]

lemma norm_expI (k : ℝ) : ‖Complex.exp (Complex.I * k)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I k

lemma cc_bounds (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) (m : ℕ) :
    ‖cc k (m + 1)‖ ≤ ‖cc k m‖ ∧ ‖cc k m‖ ≤ 2 * ‖cc k (m + 1)‖ := by
  induction m with
  | zero =>
    rw [zero_add, cc_zero, cc_one, norm_div, norm_mul, norm_expI]
    have h1 : ‖Complex.I * k - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, norm_one]
      linarith
    have h2 : 1 ≤ ‖Complex.I * k - 1‖ := by
      have := Complex.abs_re_le_norm (Complex.I * k - 1)
      simpa using this
    rw [Complex.norm_ofNat]
    constructor <;> linarith
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have h := cc_rec k m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hk2 : k ^ 2 ≤ 1 := by nlinarith
    have n1 : ‖4 * ((m : ℂ) + 2) * (m + 1) * cc k (m + 2)‖ = 4 * (m + 2) * (m + 1) * ‖cc k (m + 2)‖ := by
      rw [norm_mul]; congr 1
      rw [show (4 * ((m : ℂ) + 2) * (m + 1)) = ((4 * (m + 2) * (m + 1) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have n2 : ‖(4 * (m : ℂ) + 6) * (m + 1) * cc k (m + 1)‖ = (4 * m + 6) * (m + 1) * ‖cc k (m + 1)‖ := by
      rw [norm_mul]; congr 1
      rw [show ((4 * (m : ℂ) + 6) * (m + 1)) = (((4 * m + 6) * (m + 1) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have n3 : ‖(k : ℂ) ^ 2 * cc k m‖ ≤ 2 * ‖cc k (m + 1)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      nlinarith [norm_nonneg (cc k m)]
    have u := norm_add_le ((4 * (m : ℂ) + 6) * (m + 1) * cc k (m + 1)) ((k : ℂ) ^ 2 * cc k m)
    have l := norm_sub_norm_le ((4 * (m : ℂ) + 6) * (m + 1) * cc k (m + 1)) (-((k : ℂ) ^ 2 * cc k m))
    rw [sub_neg_eq_add, norm_neg] at l
    rw [← norm_neg ((4 * (m : ℂ) + 6) * (m + 1) * cc k (m + 1) + _), ← h] at u l
    rw [n1, n2] at u l
    have hb := norm_nonneg (cc k (m + 1))
    rw [show m + 1 + 1 = m + 2 by ring]
    generalize ‖cc k (m + 1)‖ = b at *
    generalize ‖cc k (m + 2)‖ = d at *
    generalize ‖(k : ℂ) ^ 2 * cc k m‖ = e at *
    have hp : (0 : ℝ) < 4 * (m + 2) * (m + 1) := by positivity
    have hmb : 0 ≤ (m : ℝ) * b := by positivity
    have hmmb : 0 ≤ (m : ℝ) * (m * b) := by positivity
    constructor
    · refine le_of_mul_le_mul_left ?_ hp
      nlinarith
    · refine le_of_mul_le_mul_left ?_ hp
      nlinarith

lemma cc_le_one (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) (m : ℕ) : ‖cc k m‖ ≤ 1 := by
  induction m with
  | zero => rw [cc_zero, norm_expI]
  | succ m ih => exact (cc_bounds k hk hk1 m).1.trans ih

lemma cc_low (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) (m : ℕ) : 1 ≤ ‖cc k m‖ * 2 ^ m := by
  induction m with
  | zero => rw [cc_zero, norm_expI]; norm_num
  | succ m ih =>
    have := (cc_bounds k hk hk1 m).2
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    rw [pow_succ]; nlinarith

lemma cc_ne (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) (m : ℕ) : cc k m ≠ 0 := by
  intro h
  have := cc_low k hk hk1 m
  rw [h] at this; norm_num at this

lemma cc_ratio (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) (m j : ℕ) :
    ‖cc k m‖ ≤ 2 ^ j * ‖cc k (m + j)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (cc_bounds k hk hk1 (m + j)).2
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    rw [pow_succ, ← add_assoc]; nlinarith

/-! ### An infinite triangular linear system -/

lemma geo_sum : HasSum (fun j : ℕ => ((1:ℝ) / 4) ^ (j + 1)) (1 / 3) := by
  have := (hasSum_geometric_of_lt_one (r := (1:ℝ)/4) (by norm_num) (by norm_num)).mul_left (1/4)
  have e : (1:ℝ) / 4 * (1 - 1 / 4)⁻¹ = 1 / 3 := by norm_num
  rw [e] at this
  exact HasSum.congr_fun this fun j => by rw [pow_succ]; ring

lemma exists_fix (e : ℕ → ℂ) (g : ℕ → ℕ → ℂ) (he : ∀ N, ‖e N‖ ≤ 1)
    (hg : ∀ N j, ‖g N j‖ ≤ (1 / 4) ^ (j + 1)) :
    ∃ y : ℕ → ℂ, (∀ N, ‖y N‖ ≤ 3 / 2) ∧ (∀ N, ‖y N - e N‖ ≤ 1 / 2) ∧
      ∀ N, y N = e N - ∑' j, y (N + 2 * (j + 1)) * g N j := by
  have hbd : ∀ (y : BoundedContinuousFunction ℕ ℂ) (N j : ℕ),
      ‖y (N + 2 * (j + 1)) * g N j‖ ≤ ‖y‖ * (1 / 4) ^ (j + 1) := by
    intro y N j
    rw [norm_mul]
    exact mul_le_mul (y.norm_coe_le_norm _) (hg N j) (norm_nonneg _) (norm_nonneg _)
  have hsm : ∀ (y : BoundedContinuousFunction ℕ ℂ) (N : ℕ),
      Summable (fun j => y (N + 2 * (j + 1)) * g N j) := fun y N =>
    Summable.of_norm_bounded (geo_sum.mul_left ‖y‖).summable (hbd y N)
  have hts : ∀ (y : BoundedContinuousFunction ℕ ℂ) (N : ℕ),
      ‖∑' j, y (N + 2 * (j + 1)) * g N j‖ ≤ ‖y‖ * (1 / 3) := fun y N =>
    tsum_of_norm_bounded (geo_sum.mul_left ‖y‖) (hbd y N)
  let T : BoundedContinuousFunction ℕ ℂ → BoundedContinuousFunction ℕ ℂ := fun y =>
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun N => e N - ∑' j, y (N + 2 * (j + 1)) * g N j) (1 + ‖y‖ * (1 / 3))
      (fun N => (norm_sub_le _ _).trans (add_le_add (he N) (hts y N)))
  have hT : ∀ y N, T y N = e N - ∑' j, y (N + 2 * (j + 1)) * g N j := fun y N => rfl
  have hc : ContractingWith (1 / 3 : NNReal) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro N
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hT, hT]
    have : (e N - ∑' j, y (N + 2 * (j + 1)) * g N j) - (e N - ∑' j, z (N + 2 * (j + 1)) * g N j) =
        ∑' j, (z - y) (N + 2 * (j + 1)) * g N j := by
      rw [sub_sub_sub_cancel_left, ← (hsm z N).tsum_sub (hsm y N)]
      congr 1; ext j
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply]; ring
    rw [this]
    refine (hts _ N).trans (le_of_eq ?_)
    rw [norm_sub_rev, mul_comm]; norm_num
  obtain ⟨y, hy⟩ : ∃ y, T y = y := ⟨_, hc.fixedPoint_isFixedPt⟩
  have hy1 : ∀ N, y N = e N - ∑' j, y (N + 2 * (j + 1)) * g N j := fun N => by
    rw [← hT, hy]
  have hn : ‖y‖ ≤ 1 + ‖y‖ * (1 / 3) := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro N
    rw [hy1 N]
    exact (norm_sub_le _ _).trans (add_le_add (he N) (hts y N))
  have hn2 : ‖y‖ ≤ 3 / 2 := by linarith
  refine ⟨y, fun N => (y.norm_coe_le_norm N).trans hn2, fun N => ?_, hy1⟩
  have : y N - e N = -∑' j, y (N + 2 * (j + 1)) * g N j := by
    conv_lhs => rw [hy1 N]
    ring
  rw [this, norm_neg]
  exact (hts y N).trans (by linarith)

lemma choose_est (N j : ℕ) :
    (N + j).choose j * (N / 2).factorial ≤ 2 ^ j * (N / 2 + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.add_one_mul_choose_eq (N + j) j
    have h2 : (N + (j + 1)).choose (j + 1) ≤ (N + j + 1) * (N + j).choose j := by
      rw [h1]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : N + j + 1 ≤ 2 * (N / 2 + j + 1) := by omega
    calc (N + (j + 1)).choose (j + 1) * (N / 2).factorial
        ≤ ((N + j + 1) * (N + j).choose j) * (N / 2).factorial := Nat.mul_le_mul_right _ h2
      _ = (N + j + 1) * ((N + j).choose j * (N / 2).factorial) := by ring
      _ ≤ (2 * (N / 2 + j + 1)) * (2 ^ j * (N / 2 + j).factorial) := Nat.mul_le_mul h3 ih
      _ = 2 ^ (j + 1) * (N / 2 + (j + 1)).factorial := by
        rw [← add_assoc, Nat.factorial_succ, pow_succ]; ring

noncomputable def om (N : ℕ) : ℝ := 2 ^ N * ((N / 2).factorial : ℝ)

lemma om_pos (N : ℕ) : 0 < om N := by unfold om; positivity

lemma om_shift (N j : ℕ) : om (N + 2 * j) = 4 ^ j * 2 ^ N * ((N / 2 + j).factorial : ℝ) := by
  unfold om
  rw [show (N + 2 * j) / 2 = N / 2 + j by omega, pow_add, pow_mul, show (2:ℝ) ^ 2 = 4 by norm_num]; ring

lemma fact_decay (n : ℕ) : (1 : ℝ) / ((n / 2).factorial : ℝ) ≤ 8 * Real.exp 64 / 8 ^ n := by
  have h := Real.pow_div_factorial_le_exp (64:ℝ) (by norm_num) (n / 2)
  have h1 : (8 : ℝ) ^ n ≤ 8 * 64 ^ (n / 2) := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hf : (0 : ℝ) < ((n / 2).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hf] at h
  rw [div_le_div_iff₀ hf (by positivity)]
  nlinarith

/-- Solution of the triangular system, with the bounds needed below. -/
lemma exists_coeff (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1 / 2) :
    ∃ a : ℕ → ℂ, (∃ A, 0 ≤ A ∧ ∀ n, ‖a n‖ ≤ A * (1 / 16) ^ n) ∧ (1 / 2 ≤ ‖a 0‖ ∧ ‖a 0‖ ≤ 3 / 2) ∧
      ∀ N, HasSum (fun j => cc k (N + j) * ((N + j).choose N : ℂ) * (-2) ^ N * a (N + 2 * j))
        ((Complex.I * k) ^ N / (N.factorial : ℂ)) := by
  have hk' : k ≤ 1 := by linarith
  have c0 := cc_ne k hk hk'
  have o0 : ∀ N, (om N : ℂ) ≠ 0 := fun N => by exact_mod_cast (om_pos N).ne'
  set e : ℕ → ℂ := fun N => om N * ((Complex.I * k) ^ N / (N.factorial : ℂ)) with he
  set g : ℕ → ℕ → ℂ := fun N j => om N / om (N + 2 * (j + 1)) *
    (cc k (N + (j + 1)) / cc k (N + 2 * (j + 1))) * ((N + (j + 1)).choose N : ℂ) / 4 ^ (j + 1) with hg
  have he1 : ∀ N, ‖e N‖ ≤ 1 := by
    intro N
    rw [he]
    simp only
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk, abs_of_pos (om_pos N),
      Complex.norm_natCast]
    unfold om
    have h1 : (2 * k) ^ N ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h2 : ((N / 2).factorial : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.div_le_self N 2)
    have h3 : (0 : ℝ) < N.factorial := by positivity
    have h4 : (0 : ℝ) ≤ ((N / 2).factorial : ℝ) := by positivity
    rw [← mul_div_assoc, div_le_one h3]
    calc 2 ^ N * ((N / 2).factorial : ℝ) * k ^ N = (2 * k) ^ N * ((N / 2).factorial : ℝ) := by
          rw [mul_pow]; ring
      _ ≤ 1 * ((N / 2).factorial : ℝ) := by gcongr
      _ ≤ _ := by linarith
  have hg1 : ∀ N j, ‖g N j‖ ≤ (1 / 4) ^ (j + 1) := by
    intro N j
    rw [hg]
    simp only
    generalize j + 1 = i
    rw [norm_div, norm_mul, norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (om_pos _), abs_of_pos (om_pos _),
      Complex.norm_natCast, norm_pow, Complex.norm_ofNat, Nat.choose_symm_add, om_shift]
    have r1 : ‖cc k (N + i)‖ / ‖cc k (N + 2 * i)‖ ≤ 2 ^ i := by
      rw [div_le_iff₀ (norm_pos_iff.2 (c0 _)), show N + 2 * i = N + i + i by ring]
      exact cc_ratio k hk hk' _ _
    have r2 : ((N + i).choose i : ℝ) * ((N / 2).factorial : ℝ) ≤ 2 ^ i * ((N / 2 + i).factorial : ℝ) := by
      exact_mod_cast choose_est N i
    have hf : (0 : ℝ) < ((N / 2 + i).factorial : ℝ) := by positivity
    have r3 : om N / (4 ^ i * 2 ^ N * ((N / 2 + i).factorial : ℝ)) * ((N + i).choose i : ℝ) ≤
        2 ^ i / 4 ^ i := by
      unfold om
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0:ℝ) < 2 ^ N * 4 ^ i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left r2 this.le]
    calc _ = (om N / (4 ^ i * 2 ^ N * ((N / 2 + i).factorial : ℝ)) * ((N + i).choose i : ℝ)) *
          (‖cc k (N + i)‖ / ‖cc k (N + 2 * i)‖) / 4 ^ i := by ring
      _ ≤ (2 ^ i / 4 ^ i) * 2 ^ i / 4 ^ i := by gcongr
      _ = (1 / 4) ^ i := by
        rw [div_pow, one_pow]
        have : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
        rw [this]; field_simp
  obtain ⟨y, hy1, hy2, hy3⟩ := exists_fix e g he1 hg1
  refine ⟨fun n => y n / (om n * (cc k n * (-2) ^ n)), ?_, ?_, ?_⟩
  · refine ⟨3 / 2 * (8 * Real.exp 64), by positivity, fun n => ?_⟩
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (om_pos n)]
    have h1 := cc_low k hk hk' n
    calc ‖y n‖ / (om n * (‖cc k n‖ * 2 ^ n)) ≤ (3 / 2) / (om n * 1) := by
          have := om_pos n
          gcongr
          exact hy1 n
      _ = (3 / 2) * (1 / 2) ^ n * (1 / ((n / 2).factorial : ℝ)) := by
          unfold om; rw [div_pow, one_pow]; field_simp
      _ ≤ (3 / 2) * (1 / 2) ^ n * (8 * Real.exp 64 / 8 ^ n) := by
          exact mul_le_mul_of_nonneg_left (fact_decay n) (by positivity)
      _ = _ := by
          have : (1 / 16 : ℝ) ^ n = (1 / 2) ^ n * (1 / 8 ^ n) := by
            rw [show (1 / 16 : ℝ) = 1 / 2 * (1 / 8) by norm_num, mul_pow]; congr 1; simp
          rw [this]; ring
  · have e0 : e 0 = 1 := by simp [he, om]
    have n0 : ‖y 0 / (om 0 * (cc k 0 * (-2) ^ 0))‖ = ‖y 0‖ := by
      rw [cc_zero]; simp [om, norm_expI]
    simp only
    rw [n0]
    refine ⟨?_, hy1 0⟩
    have h1 := hy2 0
    have h2 := norm_sub_norm_le (e 0) (y 0)
    rw [norm_sub_rev, e0, norm_one] at h2
    rw [e0] at h1
    linarith
  · intro N
    have hs : HasSum (fun j => y (N + 2 * (j + 1)) * g N j) (∑' j, y (N + 2 * (j + 1)) * g N j) := by
      refine Summable.hasSum ?_
      refine Summable.of_norm_bounded (geo_sum.mul_left (3 / 2)).summable fun j => ?_
      rw [norm_mul]
      exact mul_le_mul (hy1 _) (hg1 N j) (norm_nonneg _) (by norm_num)
    have h2 := hs.div_const (om N : ℂ)
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, mul_zero, add_zero, Nat.choose_self, Nat.cast_one, mul_one]
    have h3 : (∑' j, y (N + 2 * (j + 1)) * g N j) = e N - y N := by
      have h3 := hy3 N
      linear_combination h3
    have hv : (∑' j, y (N + 2 * (j + 1)) * g N j) / (om N : ℂ) =
        (Complex.I * k) ^ N / (N.factorial : ℂ) -
          cc k N * (-2) ^ N * (y N / (om N * (cc k N * (-2) ^ N))) := by
      rw [h3, he]
      simp only
      have := o0 N
      have := c0 N
      have p2 : ((-2 : ℂ)) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
      have p3 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
      generalize ((-2 : ℂ)) ^ N = m2 at *
      field_simp
    rw [hv] at h2
    refine HasSum.congr_fun h2 fun j => ?_
    rw [hg]
    simp only
    have p1 : ((-2 : ℂ)) ^ (N + 2 * (j + 1)) = (-2) ^ N * 4 ^ (j + 1) := by
      rw [pow_add, pow_mul]; norm_num
    rw [p1]
    have := o0 N
    have := o0 (N + 2 * (j + 1))
    have := c0 (N + 2 * (j + 1))
    have p2 : ((-2 : ℂ)) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
    generalize ((-2 : ℂ)) ^ N = m2 at *
    field_simp

/-! ### The density on the circle -/

noncomputable def FF (a : ℕ → ℂ) (θ : ℝ) : ℂ := ∑' n, a n * (ss (1 / 4) θ ^ n)⁻¹

lemma s4 (θ : ℝ) : ‖ss (1 / 4) θ‖ = 1 / 4 := ss_norm _ _ (by norm_num)

lemma s4_ne (θ : ℝ) : ss (1 / 4) θ ≠ 0 := by
  rw [← norm_pos_iff, s4]; norm_num

lemma FF_term (a : ℕ → ℂ) (A : ℝ) (ha : ∀ n, ‖a n‖ ≤ A * (1 / 16) ^ n) (n : ℕ) (θ : ℝ) :
    ‖a n * (ss (1 / 4) θ ^ n)⁻¹‖ ≤ A * (1 / 4) ^ n := by
  rw [norm_mul, norm_inv, norm_pow, s4]
  calc ‖a n‖ * ((1 / 4) ^ n)⁻¹ ≤ A * (1 / 16) ^ n * ((1 / 4) ^ n)⁻¹ := by gcongr; exact ha n
    _ = _ := by
      rw [show (1 / 16 : ℝ) = 1 / 4 * (1 / 4) by norm_num, mul_pow]
      field_simp

lemma sum4 (A : ℝ) : Summable (fun n : ℕ => A * (1 / 4 : ℝ) ^ n) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A

lemma FF_cont (a : ℕ → ℂ) (A : ℝ) (ha : ∀ n, ‖a n‖ ≤ A * (1 / 16) ^ n) : Continuous (FF a) := by
  refine continuous_tsum (fun n => ?_) (sum4 A) (fun n θ => FF_term a A ha n θ)
  exact continuous_const.mul (((ss_cont _).pow n).inv₀ fun θ => pow_ne_zero _ (s4_ne θ))

lemma orth (p n : ℕ) : ∫ θ in (0:ℝ)..(2 * Real.pi), (ss (1 / 4) θ ^ n)⁻¹ * ss (1 / 4) θ ^ p =
    if n = p then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ θ, (ss (1 / 4) θ ^ n)⁻¹ * ss (1 / 4) θ ^ n = 1 := fun θ =>
      inv_mul_cancel₀ (pow_ne_zero _ (s4_ne θ))
    simp_rw [this]
    simp
  · have hc : ((p : ℂ) - n) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      rw [sub_ne_zero]
      intro h'; exact h (by exact_mod_cast h'.symm)
    have e : ∀ θ : ℝ, (ss (1 / 4) θ ^ n)⁻¹ * ss (1 / 4) θ ^ p =
        (((1 / 4 : ℝ) : ℂ) ^ n)⁻¹ * ((1 / 4 : ℝ) : ℂ) ^ p *
          Complex.exp (((p : ℂ) - n) * Complex.I * θ) := by
      intro θ
      unfold ss
      rw [circleMap_zero, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        mul_inv, ← Complex.exp_neg,
        show ((p : ℂ) - n) * Complex.I * θ = -(n * (θ * Complex.I)) + p * (θ * Complex.I) by ring,
        Complex.exp_add]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    have : Complex.exp (((p : ℂ) - n) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I ((p : ℤ) - n)
      rw [← this]; congr 1; push_cast; ring
    rw [this]; simp

lemma FF_moment (a : ℕ → ℂ) (A : ℝ) (ha : ∀ n, ‖a n‖ ≤ A * (1 / 16) ^ n) (p : ℕ) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), FF a θ * ss (1 / 4) θ ^ p = 2 * Real.pi * a p := by
  have hc : ∀ n, Continuous (fun θ => a n * (ss (1 / 4) θ ^ n)⁻¹ * ss (1 / 4) θ ^ p) := fun n =>
    (continuous_const.mul (((ss_cont _).pow n).inv₀ fun θ => pow_ne_zero _ (s4_ne θ))).mul
      ((ss_cont _).pow p)
  have hs : HasSum (fun n => ∫ θ in (0:ℝ)..(2 * Real.pi), a n * (ss (1 / 4) θ ^ n)⁻¹ * ss (1 / 4) θ ^ p)
      (∫ θ in (0:ℝ)..(2 * Real.pi), FF a θ * ss (1 / 4) θ ^ p) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => A * (1 / 4) ^ n * (1 / 4) ^ p) (fun n => (hc n).aestronglyMeasurable) ?_ ?_
      intervalIntegrable_const ?_
    · intro n
      refine Eventually.of_forall fun θ _ => ?_
      rw [norm_mul, norm_pow, s4]
      gcongr; exact FF_term a A ha n θ
    · exact Eventually.of_forall fun θ _ => (sum4 A).mul_right _
    · refine Eventually.of_forall fun θ _ => ?_
      refine HasSum.mul_right _ ?_
      exact (Summable.of_norm_bounded (sum4 A) (fun n => FF_term a A ha n θ)).hasSum
  have h1 : ∀ n, ∫ θ in (0:ℝ)..(2 * Real.pi), a n * (ss (1 / 4) θ ^ n)⁻¹ * ss (1 / 4) θ ^ p =
      if n = p then 2 * Real.pi * a p else 0 := by
    intro n
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul, orth]
    split_ifs with h
    · rw [h]; ring
    · simp
  simp_rw [h1] at hs
  exact hs.unique (hasSum_ite_eq p _)

lemma boundary_id (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) (a : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (ha : ∀ n, ‖a n‖ ≤ A * (1 / 16) ^ n)
    (hs : ∀ N, HasSum (fun j => cc k (N + j) * ((N + j).choose N : ℂ) * (-2) ^ N * a (N + 2 * j))
        ((Complex.I * k) ^ N / (N.factorial : ℂ))) (t : ℝ) (ht : |t| ≤ 1) :
    ∫ θ in (0:ℝ)..(2 * Real.pi),
      FF a θ * H0 k (1 + (-(2 * ss (1 / 4) θ * t) + ss (1 / 4) θ ^ 2)) =
      2 * Real.pi * Complex.exp (Complex.I * k * t) := by
  have hF := FF_cont a A ha
  have hw : ∀ θ, ‖-(2 * ss (1 / 4) θ * t) + ss (1 / 4) θ ^ 2‖ ≤ 9 / 16 := by
    intro θ
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_pow, s4, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
    linarith
  set G : ℕ × ℕ → ℂ := fun q => cc k (q.1 + q.2) * ((q.1 + q.2).choose q.1 : ℂ) *
    (-2 * t) ^ q.1 * a (q.1 + 2 * q.2) with hG
  obtain ⟨M, hM0, hM⟩ := H_bound (FF a) hF
  have hwc : Continuous (fun θ => -(2 * ss (1 / 4) θ * t) + ss (1 / 4) θ ^ 2) := by
    have := ss_cont (1 / 4)
    fun_prop
  -- integrate the Taylor series
  have h1 : HasSum (fun m => ∫ θ in (0:ℝ)..(2 * Real.pi),
      FF a θ * (cc k m * (-(2 * ss (1 / 4) θ * t) + ss (1 / 4) θ ^ 2) ^ m))
      (∫ θ in (0:ℝ)..(2 * Real.pi),
        FF a θ * H0 k (1 + (-(2 * ss (1 / 4) θ * t) + ss (1 / 4) θ ^ 2))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => M * (9 / 16) ^ m) (fun m => ?_) ?_ ?_ intervalIntegrable_const ?_
    · exact (hF.mul (continuous_const.mul (hwc.pow m))).aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun θ hθ => ?_
      rw [norm_mul, norm_mul, norm_pow]
      have b1 := cc_le_one k hk hk1 m
      have b2 := pow_le_pow_left₀ (norm_nonneg _) (hw θ) m
      calc _ ≤ M * (1 * (9 / 16) ^ m) := by gcongr; exact hM θ hθ
        _ = _ := by ring
    · exact Eventually.of_forall fun θ _ =>
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
    · refine Eventually.of_forall fun θ _ => ?_
      exact (cc_sum k _ ((hw θ).trans_lt (by norm_num))).mul_left _
  -- each term
  have h2 : ∀ m, ∫ θ in (0:ℝ)..(2 * Real.pi),
      FF a θ * (cc k m * (-(2 * ss (1 / 4) θ * t) + ss (1 / 4) θ ^ 2) ^ m) =
      2 * Real.pi * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, G q := by
    intro m
    have e : ∀ θ, FF a θ * (cc k m * (-(2 * ss (1 / 4) θ * t) + ss (1 / 4) θ ^ 2) ^ m) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, cc k m * (m.choose q.1 : ℂ) * (-2 * t) ^ q.1 *
          (FF a θ * ss (1 / 4) θ ^ (q.1 + 2 * q.2)) := by
      intro θ
      rw [(Commute.all _ _).add_pow', Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [nsmul_eq_mul, pow_add, pow_mul,
        show -(2 * ss (1 / 4) θ * t) = (-2 * t) * ss (1 / 4) θ by ring, mul_pow]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_finset_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [intervalIntegral.integral_const_mul, FF_moment a A ha, hG, ← hq]
      ring
    · intro q _
      exact (continuous_const.mul (hF.mul ((ss_cont _).pow _))).intervalIntegrable _ _
  simp_rw [h2] at h1
  -- summability of the double series
  have hGs : Summable G := by
    have hb : Summable (fun q : ℕ × ℕ => A * ((1 / 4 : ℝ) ^ q.1 * (1 / 4 : ℝ) ^ q.2)) :=
      ((summable_geometric_of_lt_one (r := (1:ℝ)/4) (by norm_num) (by norm_num)).mul_of_nonneg
        (summable_geometric_of_lt_one (r := (1:ℝ)/4) (by norm_num) (by norm_num))
        (fun _ => by positivity) (fun _ => by positivity)).mul_left A
    refine Summable.of_norm_bounded hb fun q => ?_
    obtain ⟨N, j⟩ := q
    rw [hG]
    simp only
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have b1 := cc_le_one k hk hk1 (N + j)
    have b2 : ((N + j).choose N : ℝ) ≤ 2 ^ (N + j) := by exact_mod_cast Nat.choose_le_two_pow _ _
    have b3 : (2 * |t|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
    have b4 := ha (N + 2 * j)
    calc _ ≤ 1 * 2 ^ (N + j) * 2 ^ N * (A * (1 / 16) ^ (N + 2 * j)) := by gcongr
      _ = A * ((1 / 4) ^ N * (1 / 128) ^ j) := by
        rw [pow_add, pow_add, pow_mul,
          show (1 / 4 : ℝ) ^ N = 2 ^ N * 2 ^ N * (1 / 16) ^ N by rw [← mul_pow, ← mul_pow]; norm_num,
          show (1 / 128 : ℝ) ^ j = 2 ^ j * ((1 / 16) ^ 2) ^ j by rw [← mul_pow]; norm_num]
        ring
      _ ≤ _ := by gcongr; norm_num
  have h3 : HasSum (fun m => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, G q) (∑' q, G q) := by
    have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hGs.hasSum
    refine HasSum.congr_fun (h.sigma fun m => hasSum_fintype _) fun m => ?_
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => by first | rfl | simp
  have h4 : HasSum (fun N : ℕ => (Complex.I * k * t) ^ N / (N.factorial : ℂ)) (∑' q, G q) := by
    refine hGs.hasSum.prod_fiberwise fun N => ?_
    have := (hs N).mul_right ((t : ℂ) ^ N)
    rw [show (Complex.I * k * t) ^ N / (N.factorial : ℂ) =
      (Complex.I * k) ^ N / (N.factorial : ℂ) * (t : ℂ) ^ N by rw [mul_pow]; ring]
    refine HasSum.congr_fun this fun j => ?_
    rw [hG]
    simp only
    rw [mul_pow]; ring
  have h5 : HasSum (fun N : ℕ => (Complex.I * k * t) ^ N / (N.factorial : ℂ))
      (Complex.exp (Complex.I * k * t)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (Complex.I * k * t)
  rw [h1.unique (h3.mul_left _), h4.unique h5]

/-! ### The Dirichlet scattering solution of a ball -/

lemma qq_scale (ρ : ℝ) (hρ : 0 < ρ) (z : ℂ) (hz : z ≠ 0) : qq ((ρ ^ 2 : ℝ) * z) = ρ * qq z := by
  unfold qq
  rw [Complex.log_ofReal_mul (by positivity) hz, add_div, Complex.exp_add, Real.log_pow]
  congr 1
  rw [show (((2 : ℕ) * Real.log ρ : ℝ) : ℂ) / 2 = ((Real.log ρ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.exp_log hρ]

lemma H0_scale (k ρ : ℝ) (hρ : 0 < ρ) (z : ℂ) (hz : z ≠ 0) :
    H0 k ((ρ ^ 2 : ℝ) * z) = H0 (k * ρ) z / ρ := by
  unfold H0
  rw [qq_scale ρ hρ z hz]
  have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have := qq_ne z
  push_cast
  rw [show Complex.I * k * (ρ * qq z) = Complex.I * (k * ρ) * qq z by ring]
  field_simp

lemma ball_dirichlet (k ρ : ℝ) (hk : 0 < k) (hρ : 0 < ρ) (hkρ : k * ρ ≤ 1 / 2) (α : E3)
    (hα : α ∈ Metric.sphere (0 : E3) 1) :
    ∃ (u : E3 → ℂ) (A : E3 → ℂ), IsScatteringSolution (Metric.ball 0 ρ) .dirichlet k α u ∧
      HasScatteringAmplitude k α u A ∧
      ∀ β ∈ Metric.sphere (0 : E3) 1, inner ℝ α β = 0 → ρ / 2 ≤ ‖A β‖ ∧ ‖A β‖ ≤ 3 / 2 * ρ := by
  have hkρ0 : 0 < k * ρ := by positivity
  have hα1 : ‖α‖ = 1 := by simpa using hα
  obtain ⟨a, ⟨A, hA0, hA⟩, ⟨ha1, ha2⟩, hs⟩ := exists_coeff (k * ρ) hkρ0 hkρ
  have hσ : 0 < ρ / 4 := by positivity
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set f : ℝ → ℂ := fun θ => -(ρ / (2 * Real.pi)) * FF a θ with hf
  have hfc : Continuous f := continuous_const.mul (FF_cont a A hA)
  have hsub : (Metric.ball (0 : E3) ρ)ᶜ ⊆ UU (ρ / 4) := by
    intro x hx
    have : ρ ≤ ‖x‖ := by simpa using hx
    show 3 * (ρ / 4) < ‖x‖; linarith
  have hsub2 : openExterior (Metric.ball (0 : E3) ρ) ⊆ (Metric.ball (0 : E3) ρ)ᶜ :=
    Set.compl_subset_compl.2 subset_closure
  have hv := lay_contDiffOn k α hα1 _ hσ f hfc
  have hcd : ContDiffOn ℝ 2 (fun x => planeWave k α x + lay k α (ρ / 4) f x) (UU (ρ / 4)) :=
    (pw_contDiff k α).contDiffOn.add hv
  refine ⟨fun x => planeWave k α x + lay k α (ρ / 4) f x,
    fun β => ∫ θ in (0:ℝ)..(2 * Real.pi),
        f θ * Complex.exp (-(Complex.I * k * (ss (ρ / 4) θ * (inner ℝ α β : ℝ)))),
    ⟨⟨hcd.mono (hsub2.trans hsub), ?_⟩, ⟨(hcd.mono hsub).continuousOn, _,
      (hcd.continuousOn_fderiv_of_isOpen (UU_open _) (by norm_num)).mono hsub, fun _ _ => rfl⟩,
      ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    have hxU := hsub (hsub2 hx)
    have h1 := pw_lap k α x hα
    have h2 := lay_helmholtz k α hα1 _ hσ f hfc x hxU
    have h3 := ContDiffAt.laplacian_add (pw_contDiff k α).contDiffAt
      (hv.contDiffAt ((UU_open _).mem_nhds hxU))
    have h4 : Laplacian.laplacian (fun x => planeWave k α x + lay k α (ρ / 4) f x) x =
      Laplacian.laplacian (planeWave k α) x + Laplacian.laplacian (lay k α (ρ / 4) f) x := h3
    rw [h4]
    linear_combination h1 + h2
  · intro x hx
    rw [frontier_ball _ hρ.ne', mem_sphere_zero_iff_norm] at hx
    have ht : |(inner ℝ α x : ℝ) / ρ| ≤ 1 := by
      rw [abs_div, abs_of_pos hρ, div_le_one hρ]
      have := abs_real_inner_le_norm α x
      rwa [hα1, hx, one_mul] at this
    have hb := boundary_id (k * ρ) hkρ0 (by linarith) a A hA0 hA hs _ ht
    have e : ∀ θ, K0 k α (ρ / 4) f x θ = -(1 / (2 * Real.pi)) * (FF a θ * H0 (k * ρ)
        (1 + (-(2 * ss (1 / 4) θ * ((inner ℝ α x : ℝ) / ρ : ℝ)) + ss (1 / 4) θ ^ 2))) := by
      intro θ
      have hz : (1 + (-(2 * ss (1 / 4) θ * ((inner ℝ α x : ℝ) / ρ : ℝ)) + ss (1 / 4) θ ^ 2)) ≠ 0 := by
        apply Complex.slitPlane_ne_zero
        apply Complex.mem_slitPlane_of_norm_lt_one
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_neg, norm_mul, norm_mul, norm_pow, s4, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs]
        linarith
      have hss : ss (ρ / 4) θ = ρ * ss (1 / 4) θ := by
        unfold ss; rw [circleMap_zero, circleMap_zero]; push_cast; ring
      have hWW : WW α (ρ / 4) x θ = (ρ ^ 2 : ℝ) *
          (1 + (-(2 * ss (1 / 4) θ * ((inner ℝ α x : ℝ) / ρ : ℝ)) + ss (1 / 4) θ ^ 2)) := by
        unfold WW
        rw [hss, innCL_apply, hx]
        push_cast
        field_simp
        ring
      unfold K0
      rw [hWW, H0_scale k ρ hρ _ hz, hf]
      field_simp
    show planeWave k α x + lay k α (ρ / 4) f x = 0
    unfold lay
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, hb]
    unfold planeWave
    have : Complex.I * ((k * ρ : ℝ) : ℂ) * ((inner ℝ α x / ρ : ℝ) : ℂ) =
        Complex.I * k * ((inner ℝ α x : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [this]
    field_simp
    ring
  · have := lay_radiation k hk α hα1 _ hσ f hfc
    simpa using this
  · intro β hβ
    have := lay_amp k hk α hα1 _ hσ f hfc β (by simpa using hβ)
    simpa using this
  · intro β hβ hαβ
    have h0 := FF_moment a A hA 0
    have : ∫ θ in (0:ℝ)..(2 * Real.pi),
        f θ * Complex.exp (-(Complex.I * k * (ss (ρ / 4) θ * (inner ℝ α β : ℝ)))) = -(ρ * a 0) := by
      rw [hαβ]
      simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
      simp only [pow_zero, mul_one] at h0
      rw [hf]
      simp only
      rw [intervalIntegral.integral_const_mul, h0]
      field_simp
    simp only
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    constructor <;> nlinarith


theorem solution : ¬ (∀ (k : ℝ) (hk : 0 < k) (D₁ D₂ : Set E3)
    (hD₁ : IsObstacle D₁) (hD₂ : IsObstacle D₂) (u₁ u₂ : E3 → E3 → ℂ)
    (hu₁ : ∀ α ∈ Metric.sphere (0 : E3) 1, IsScatteringSolution D₁ .dirichlet k α (u₁ α))
    (hu₂ : ∀ α ∈ Metric.sphere (0 : E3) 1, IsScatteringSolution D₂ .dirichlet k α (u₂ α))
    (A₁ A₂ : E3 → E3 → ℂ)
    (hA₁ : ∀ α ∈ Metric.sphere (0 : E3) 1, HasScatteringAmplitude k α (u₁ α) (fun β => A₁ β α))
    (hA₂ : ∀ α ∈ Metric.sphere (0 : E3) 1, HasScatteringAmplitude k α (u₂ α) (fun β => A₂ β α)),
    ∀ β ∈ Metric.sphere (0 : E3) 1, ∀ α ∈ Metric.sphere (0 : E3) 1,
      4 * (Real.pi : ℂ) * (A₁ β α - A₂ β α) =
        ∫ s, (u₁ α s * boundaryDeriv (openExterior D₂) (outerNormal (D₁ ∪ D₂) s) (u₂ (-β)) s -
            boundaryDeriv (openExterior D₁) (outerNormal (D₁ ∪ D₂) s) (u₁ α) s * u₂ (-β) s)
          ∂(surfaceMeasure (frontier (D₁ ∪ D₂)))) := by
  intro H
  have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ (u A : E3 → E3 → ℂ),
      (∀ α ∈ Metric.sphere (0 : E3) 1,
        IsScatteringSolution (Metric.ball 0 ρ) .dirichlet (1 / 2) α (u α)) ∧
      (∀ α ∈ Metric.sphere (0 : E3) 1, HasScatteringAmplitude (1 / 2) α (u α) (fun β => A β α)) ∧
      ∀ α ∈ Metric.sphere (0 : E3) 1, ∀ β ∈ Metric.sphere (0 : E3) 1, inner ℝ α β = 0 →
        ρ / 2 ≤ ‖A β α‖ ∧ ‖A β α‖ ≤ 3 / 2 * ρ := by
    intro ρ hρ hρ1
    have h : ∀ α : E3, ∃ (u A : E3 → ℂ), α ∈ Metric.sphere (0 : E3) 1 →
        IsScatteringSolution (Metric.ball 0 ρ) .dirichlet (1 / 2) α u ∧
        HasScatteringAmplitude (1 / 2) α u A ∧
        ∀ β ∈ Metric.sphere (0 : E3) 1, inner ℝ α β = 0 → ρ / 2 ≤ ‖A β‖ ∧ ‖A β‖ ≤ 3 / 2 * ρ := by
      intro α
      by_cases hα : α ∈ Metric.sphere (0 : E3) 1
      · obtain ⟨u, A, h⟩ := ball_dirichlet (1 / 2) ρ (by norm_num) hρ (by linarith) α hα
        exact ⟨u, A, fun _ => h⟩
      · exact ⟨0, 0, fun h => absurd h hα⟩
    choose u A h using h
    exact ⟨u, fun β α => A α β, fun α hα => (h α hα).1, fun α hα => (h α hα).2.1,
      fun α hα => (h α hα).2.2⟩
  obtain ⟨u₁, A₁, hu₁, hA₁, hb₁⟩ := key 1 one_pos le_rfl
  obtain ⟨u₂, A₂, hu₂, hA₂, hb₂⟩ := key (1 / 4) (by norm_num) (by norm_num)
  have e1_mem : (EuclideanSpace.single 1 1 : E3) ∈ Metric.sphere (0 : E3) 1 := by simp
  have h := H (1 / 2) (by norm_num) _ _ (isObstacle_ball 0 1 one_pos)
    (isObstacle_ball 0 (1 / 4) (by norm_num)) u₁ u₂ hu₁ hu₂ A₁ A₂ hA₁ hA₂ _ e1_mem _ e0_mem
  have hU : IsOpen (Metric.ball (0 : E3) 1 ∪ Metric.ball (0 : E3) (1 / 4)) :=
    Metric.isOpen_ball.union Metric.isOpen_ball
  have h0 : ∫ s, (u₁ (EuclideanSpace.single 0 1) s * boundaryDeriv
      (openExterior (Metric.ball (0 : E3) (1 / 4)))
      (outerNormal (Metric.ball (0 : E3) 1 ∪ Metric.ball (0 : E3) (1 / 4)) s)
      (u₂ (-EuclideanSpace.single 1 1)) s -
      boundaryDeriv (openExterior (Metric.ball (0 : E3) 1))
      (outerNormal (Metric.ball (0 : E3) 1 ∪ Metric.ball (0 : E3) (1 / 4)) s)
      (u₁ (EuclideanSpace.single 0 1)) s * u₂ (-EuclideanSpace.single 1 1) s)
      ∂(surfaceMeasure (frontier (Metric.ball (0 : E3) 1 ∪ Metric.ball (0 : E3) (1 / 4)))) = 0 := by
    refine integral_eq_zero_of_ae ?_
    unfold surfaceMeasure
    refine Measure.ae_smul_measure ?_ _
    refine ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun s hs => ?_
    rw [hU.frontier_eq] at hs
    have h1 : s ∉ Metric.ball (0 : E3) 1 := fun h => hs.2 (Or.inl h)
    have h2 : s ∉ Metric.ball (0 : E3) (1 / 4) := fun h => hs.2 (Or.inr h)
    simp only [outerNormal_zero]
    rw [bd_zero 0 1 one_pos _ s h1, bd_zero 0 (1 / 4) (by norm_num) _ s h2]
    simp
  rw [h0] at h
  have hpi : (4 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simpa using this
  have heq := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hpi)
  have hin : inner ℝ (EuclideanSpace.single 0 1 : E3) (EuclideanSpace.single 1 1 : E3) = (0 : ℝ) := by
    simp [EuclideanSpace.inner_single_left]
  have b1 := (hb₁ _ e0_mem _ e1_mem hin).1
  have b2 := (hb₂ _ e0_mem _ e1_mem hin).2
  rw [heq] at b1
  linarith
