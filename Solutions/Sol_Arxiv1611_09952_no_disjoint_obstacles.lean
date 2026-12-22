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

theorem solution : ¬ (∀ (k : ℝ) (hk : 0 < k) (α₀ : E3)
    (hα₀ : α₀ ∈ Metric.sphere (0 : E3) 1) (D₁ D₂ : Set E3)
    (hD₁ : IsObstacle D₁) (hD₂ : IsObstacle D₂) (bc₁ bc₂ : BoundaryCondition)
    (hbc₁ : bc₁.Admissible) (hbc₂ : bc₂.Admissible) (u₁ u₂ : E3 → ℂ)
    (hu₁ : IsScatteringSolution D₁ bc₁ k α₀ u₁) (hu₂ : IsScatteringSolution D₂ bc₂ k α₀ u₂)
    (A₁ A₂ : E3 → ℂ) (hA₁ : HasScatteringAmplitude k α₀ u₁ A₁)
    (hA₂ : HasScatteringAmplitude k α₀ u₂ A₂)
    (U : Set E3) (hU : IsOpen U) (hUne : (U ∩ Metric.sphere (0 : E3) 1).Nonempty)
    (hA : ∀ β ∈ U ∩ Metric.sphere (0 : E3) 1, A₁ β = A₂ β),
    ¬ (D₁ ≠ D₂ ∧ closure D₁ ∩ closure D₂ = ∅)) := by
  intro H
  have hd : closure (Metric.ball (0 : E3) 1) ∩
      closure (Metric.ball (EuclideanSpace.single 0 3 : E3) 1) = ∅ := by
    rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero, ← Set.disjoint_iff_inter_eq_empty]
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_comm, dist_zero_right, EuclideanSpace.norm_single]; norm_num
  refine H 1 one_pos _ e0_mem _ _ (isObstacle_ball 0 1 one_pos)
    (isObstacle_ball (EuclideanSpace.single 0 3) 1 one_pos)
    .neumann .neumann trivial trivial _ _ (pw_neumann 0 1 one_pos 1 _ e0_mem)
    (pw_neumann _ 1 one_pos 1 _ e0_mem) 0 0 (pw_amp _ _) (pw_amp _ _) Set.univ isOpen_univ
    ⟨_, trivial, e0_mem⟩ (fun _ _ => rfl) ⟨?_, hd⟩
  intro h
  rw [← h, Set.inter_self] at hd
  have : (0 : E3) ∈ closure (Metric.ball (0 : E3) 1) := subset_closure (Metric.mem_ball_self one_pos)
  rw [hd] at this
  exact this
