import Mathlib
import Definitions.Def_RieszMF_Linear_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal ENNReal FourierTransform Laplacian
open RieszMF.Linear

/-- the quadratic harmonic polynomial `X₀² - X₃²` on `ℝ⁴`. -/
noncomputable def cexG (X : E (3 + 1)) : ℝ := X 0 ^ 2 - X 3 ^ 2

open LineDeriv in
lemma sq_ft {n : ℕ} (i : Fin n) (φ : SchwartzMap (E n) ℂ)
    (hφ : ∀ᶠ x in 𝓝 (0 : E n), φ x = 0) :
    Integrable (fun x : E n => (((x i) ^ 2 : ℝ) : ℂ) * 𝓕 (⇑φ) x) ∧
    ∫ x : E n, (((x i) ^ 2 : ℝ) : ℂ) * 𝓕 (⇑φ) x = 0 := by
  set e : E n := EuclideanSpace.single i 1 with he
  have hin : ∀ x : E n, inner ℝ x e = x i := by
    intro x; simp [he, EuclideanSpace.inner_single_right]
  have htg : Function.HasTemperateGrowth (fun x : E n => inner ℝ x e) := by fun_prop
  set ψ : SchwartzMap (E n) ℂ := ∂_{e} (∂_{e} φ) with hψ
  have h1 : ∀ x, 𝓕 ψ x = (2 * Real.pi * Complex.I) ^ 2 * ((((x i) ^ 2 : ℝ) : ℂ) * 𝓕 (⇑φ) x) := by
    intro x
    rw [hψ, SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_lineDerivOp_eq]
    simp only [map_smul, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg]
    simp only [hin, SchwartzMap.fourier_coe, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  have hc : ((2 * Real.pi * Complex.I) ^ 2 : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h2 : ∀ x : E n, (((x i) ^ 2 : ℝ) : ℂ) * 𝓕 (⇑φ) x
      = ((2 * Real.pi * Complex.I) ^ 2 : ℂ)⁻¹ * 𝓕 ψ x := by
    intro x; rw [h1, inv_mul_cancel_left₀ hc]
  have hz : ∀ χ : SchwartzMap (E n) ℂ, (∀ᶠ x in 𝓝 (0 : E n), χ x = 0) →
      ∀ᶠ x in 𝓝 (0 : E n), (∂_{e} χ) x = 0 := by
    intro χ hχ
    filter_upwards [hχ.eventually_nhds] with x hx
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have : (χ : E n → ℂ) =ᶠ[𝓝 x] fun _ => 0 := hx
    rw [this.fderiv_eq]; simp
  have hψ0 : ψ 0 = 0 := (hz _ (hz _ hφ)).self_of_nhds
  have hint : ∫ x, 𝓕 ψ x = 0 := by
    have h3 : 𝓕⁻ (𝓕 ψ) = ψ := FourierTransform.fourierInv_fourier_eq ψ
    have h4 : (𝓕⁻ (𝓕 ψ)) (0 : E n) = 0 := by rw [h3, hψ0]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h4
    simpa using h4
  simp_rw [h2]
  refine ⟨(SchwartzMap.integrable _).const_mul _, ?_⟩
  rw [integral_const_mul, hint, mul_zero]

lemma cexG_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cexG := by
  unfold cexG; fun_prop

lemma cexG_laplacian (X : E (3 + 1)) : Δ cexG X = 0 := by
  have h1 : fderiv ℝ cexG = fun X : E (3 + 1) =>
      ((2 : ℝ) • ((EuclideanSpace.proj (0 : Fin (3 + 1)) : E (3 + 1) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj (0 : Fin (3 + 1)) : E (3 + 1) →L[ℝ] ℝ))
        - (2 : ℝ) • ((EuclideanSpace.proj (3 : Fin (3 + 1)) : E (3 + 1) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj (3 : Fin (3 + 1)) : E (3 + 1) →L[ℝ] ℝ)) :
          E (3 + 1) →L[ℝ] E (3 + 1) →L[ℝ] ℝ) X := by
    funext Y
    have ha : ∀ i : Fin (3 + 1), HasFDerivAt (fun X : E (3 + 1) => X i)
        (EuclideanSpace.proj i : E (3 + 1) →L[ℝ] ℝ) Y := fun i =>
      (EuclideanSpace.proj i : E (3 + 1) →L[ℝ] ℝ).hasFDerivAt
    have := ((ha 0).pow 2).sub ((ha 3).pow 2)
    refine (this.fderiv).trans ?_
    ext v
    simp
    ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis cexG
    (EuclideanSpace.basisFun (Fin (3 + 1)) ℝ)]
  simp only [iteratedFDeriv_two_apply, h1, ContinuousLinearMap.fderiv]
  simp [Fin.sum_univ_four]

lemma cexG_ext : ExtensionConds (3 + 1) 2 cexG 1 := by
  refine ⟨one_pos, fun X => by simp [cexG], fun X _ _ => (cexG_laplacian X).le,
    cexG_contDiff.contDiffOn, ?_, fun _ => 0, fun _ _ => le_rfl, ?_⟩
  · intro k
    have hc : Continuous (fun X => ‖iteratedFDeriv ℝ k cexG X‖) :=
      (cexG_contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E (3 + 1)) 1).bddAbove_image hc.continuousOn
    refine ⟨C, fun X hX h1 => ?_⟩
    have h2 : ‖iteratedFDeriv ℝ k cexG X‖ ≤ C := hC ⟨X, by simpa using h1.le, rfl⟩
    have h3 : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have h4 : ‖X‖ ^ ((2 : ℝ) + k) ≤ 1 := Real.rpow_le_one h3.le h1.le (by positivity)
    have h5 : 0 < ‖X‖ ^ ((2 : ℝ) + k) := Real.rpow_pos_of_pos h3 _
    rw [le_div_iff₀ h5]
    exact (mul_le_of_le_one_right (norm_nonneg _) h4).trans h2
  · intro φ hφ
    obtain ⟨a0, b0⟩ := sq_ft (0 : Fin (3 + 1)) φ hφ
    obtain ⟨a3, b3⟩ := sq_ft (3 : Fin (3 + 1)) φ hφ
    have he : (fun x => (cexG x : ℂ) * 𝓕 (⇑φ) x) = fun x : E (3 + 1) =>
        (((x 0) ^ 2 : ℝ) : ℂ) * 𝓕 (⇑φ) x - (((x 3) ^ 2 : ℝ) : ℂ) * 𝓕 (⇑φ) x := by
      funext x; simp only [cexG]; push_cast; ring
    refine ⟨by rw [he]; exact a0.sub a3, by simp, ?_⟩
    rw [he, integral_sub a0 a3, b0, b3]; simp

/-- the uniform density on the unit ball of `ℝ³`. -/
noncomputable def cexMu (y : E 3) : ℝ :=
  (closedBall (0 : E 3) 1).indicator (fun _ => ((volume : Measure (E 3)).real (closedBall 0 1))⁻¹) y

lemma vol_pos : 0 < (volume : Measure (E 3)).real (closedBall 0 1) := by
  rw [Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨measure_closedBall_pos _ _ one_pos, measure_closedBall_lt_top⟩

lemma cexMu_nonneg (y : E 3) : 0 ≤ cexMu y :=
  indicator_nonneg (fun _ _ => (inv_pos.mpr vol_pos).le) _

lemma cexMu_integrable : Integrable cexMu volume :=
  (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)

lemma cexMu_int : ∫ y, cexMu y = 1 := by
  unfold cexMu
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    mul_inv_cancel₀ vol_pos.ne']

lemma cexMu_prob : IsProbDensityLinfty cexMu := by
  refine ⟨cexMu_integrable, ?_, Eventually.of_forall cexMu_nonneg, cexMu_int⟩
  refine memLp_top_of_bound cexMu_integrable.aestronglyMeasurable
    (((volume : Measure (E 3)).real (closedBall 0 1))⁻¹) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (cexMu_nonneg y)]
  exact indicator_le_self' (fun _ _ => (inv_pos.mpr vol_pos).le) _

lemma cexMu_supp (y : E 3) (h : cexMu y ≠ 0) : |y 0| ≤ 1 := by
  have : y ∈ closedBall (0 : E 3) 1 := by
    by_contra h'; exact h (indicator_of_notMem h' _)
  have h2 : ‖y‖ ≤ 1 := by simpa using this
  exact (by simpa using PiLp.norm_apply_le y 0 : |y 0| ≤ ‖y‖).trans h2

lemma int1 (T : ℝ) : Integrable (fun y : E 3 => (T - y 0) ^ 2 * cexMu y) volume := by
  refine (cexMu_integrable.const_mul ((|T| + 1) ^ 2)).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Continuous fun y : E 3 => (T - y 0) ^ 2).aestronglyMeasurable.mul
      cexMu_integrable.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (cexMu_nonneg y))]
    by_cases h : cexMu y = 0
    · simp [h]
    · refine mul_le_mul_of_nonneg_right ?_ (cexMu_nonneg y)
      have := cexMu_supp y h
      rw [← sq_abs (T - y 0)]
      gcongr
      exact (abs_sub _ _).trans (by linarith)

lemma int2 : Integrable (fun p : E 3 × E 3 => (p.1 0 - p.2 0) ^ 2 * cexMu p.1 * cexMu p.2)
    (volume.prod volume) := by
  have h0 := cexMu_integrable.mul_prod cexMu_integrable
  refine (h0.const_mul 4).mono' ?_ (Eventually.of_forall fun p => ?_)
  · have := (by fun_prop : Continuous fun p : E 3 × E 3 =>
      (p.1 0 - p.2 0) ^ 2).aestronglyMeasurable (μ := volume.prod volume) |>.mul
      h0.aestronglyMeasurable
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply]; ring
  · rw [mul_assoc, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (cexMu_nonneg _) (cexMu_nonneg _)))]
    by_cases h1 : cexMu p.1 = 0
    · simp [h1]
    by_cases h2 : cexMu p.2 = 0
    · simp [h2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (cexMu_nonneg _) (cexMu_nonneg _))
    have a := abs_le.mp (cexMu_supp _ h1)
    have b := abs_le.mp (cexMu_supp _ h2)
    nlinarith [a.1, a.2, b.1, b.2]

lemma dbl_le : ∫ x' : E 3, ∫ y : E 3, (x' 0 - y 0) ^ 2 * cexMu x' * cexMu y ≤ 4 := by
  have h : ∀ x' : E 3, ∫ y : E 3, (x' 0 - y 0) ^ 2 * cexMu x' * cexMu y ≤ 4 * cexMu x' := by
    intro x'
    by_cases h1 : cexMu x' = 0
    · simp [h1]
    have e : (fun y : E 3 => (x' 0 - y 0) ^ 2 * cexMu x' * cexMu y)
        = fun y => cexMu x' * ((x' 0 - y 0) ^ 2 * cexMu y) := by funext y; ring
    rw [e, integral_const_mul, mul_comm (4 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (cexMu_nonneg _)
    calc ∫ y : E 3, (x' 0 - y 0) ^ 2 * cexMu y ≤ ∫ y : E 3, 4 * cexMu y := by
          refine integral_mono (int1 _) (cexMu_integrable.const_mul 4) fun y => ?_
          by_cases h2 : cexMu y = 0
          · simp [h2]
          refine mul_le_mul_of_nonneg_right ?_ (cexMu_nonneg _)
          have a := abs_le.mp (cexMu_supp _ h1)
          have b := abs_le.mp (cexMu_supp _ h2)
          nlinarith [a.1, a.2, b.1, b.2]
      _ = 4 := by rw [integral_const_mul, cexMu_int, mul_one]
  calc _ ≤ ∫ x', 4 * cexMu x' :=
        integral_mono_of_nonneg (Eventually.of_forall fun x' => integral_nonneg fun y =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (cexMu_nonneg _)) (cexMu_nonneg _))
          (cexMu_integrable.const_mul 4) (Eventually.of_forall h)
    _ = 4 := by rw [integral_const_mul, cexMu_int, mul_one]

lemma sng_ge (T : ℝ) (hT : 1 ≤ T) :
    2 * (T - 1) ^ 2 ≤ ∫ y : E 3, ((T - y 0) ^ 2 + (y 0 - T) ^ 2) * cexMu y := by
  have e : (fun y : E 3 => ((T - y 0) ^ 2 + (y 0 - T) ^ 2) * cexMu y)
      = fun y => 2 * ((T - y 0) ^ 2 * cexMu y) := by funext y; ring
  rw [e, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  calc (T - 1) ^ 2 = ∫ y : E 3, (T - 1) ^ 2 * cexMu y := by
        rw [integral_const_mul, cexMu_int, mul_one]
    _ ≤ _ := by
        refine integral_mono (cexMu_integrable.const_mul _) (int1 _) fun y => ?_
        by_cases h2 : cexMu y = 0
        · simp [h2]
        refine mul_le_mul_of_nonneg_right ?_ (cexMu_nonneg _)
        have b := abs_le.mp (cexMu_supp _ h2)
        nlinarith [b.1, b.2]

theorem solution : ¬ (∀ (d : ℕ) (hd : 3 ≤ d) (s : ℝ) (hs1 : (d : ℝ) - 2 < s) (hs2 : s < d)
    (g : E d → ℝ) (m : ℕ) (hm : 0 < m) (G : E (d + m) → ℝ) (r₀ : ℝ)
    (hgG : ∀ x : E d, x ≠ 0 → g x = G (embed d m x)) (hG : ExtensionConds (d + m) s G r₀),
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ x : Fin N → E d, Pairwise (fun i j => x i ≠ x j) →
      ∀ μ : E d → ℝ, IsProbDensityLinfty μ → OffDiagIntegrable N (fun a b => g (a - b)) x μ →
      ∀ η : Fin N → ℝ, (∀ i, 0 < η i ∧ η i < min (1 / 2) (r₀ / 2)) →
        (1 / (N : ℝ) ^ 2) * ∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖x i - x j‖ ≤ r₀ / 2),
            max (g (x j - x i) - smear G (η i) (embed d m (x j - x i))) 0
          ≤ modEnergy N g x μ
            + ∑ i, η i ^ (-s) * (1 + |Real.log (η i)| * (if s = 0 then 1 else 0)) / (N : ℝ) ^ 2
            + (C / N) * ∑ i, (RieszMF.Linear.lpNorm μ ⊤ * η i ^ ((d : ℝ) - s) + η i ^ 2)) := by
  intro H
  obtain ⟨C, hC, hH⟩ := H 3 le_rfl 2 (by norm_num) (by norm_num) (fun x => x 0 ^ 2) 1 one_pos cexG 1
    (by intro x _; simp [cexG, embed]) cexG_ext
  set K : ℝ := (1 / 4 : ℝ) ^ (-2 : ℝ) + C * (RieszMF.Linear.lpNorm cexMu ⊤ * (1 / 4) ^ (((3 : ℕ) : ℝ) - 2) + (1 / 4) ^ 2)
    with hK
  set T : ℝ := 5 + |K| with hT
  have hT1 : 1 ≤ T := by have := abs_nonneg K; linarith
  have h := hH 1 one_pos (fun _ => EuclideanSpace.single 0 T)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) cexMu cexMu_prob
    (by
      refine ⟨fun i => ⟨by simpa using int1 T, ?_⟩, by simpa using int2⟩
      refine (int1 T).congr (Eventually.of_forall fun y => ?_)
      simp; left; ring)
    (fun _ => 1 / 4) (fun _ => by norm_num)
  have h1 := sng_ge T hT1
  have h2 := dbl_le
  have h3 : modEnergy 1 (fun x : E 3 => x 0 ^ 2) (fun _ => EuclideanSpace.single 0 T) cexMu
      ≤ 4 - 2 * (T - 1) ^ 2 := by
    have : modEnergy 1 (fun x : E 3 => x 0 ^ 2) (fun _ => EuclideanSpace.single 0 T) cexMu
        = - (∫ y : E 3, ((T - y 0) ^ 2 + (y 0 - T) ^ 2) * cexMu y)
          + ∫ x' : E 3, ∫ y : E 3, (x' 0 - y 0) ^ 2 * cexMu x' * cexMu y := by
      simp [modEnergy, RieszMF.Linear.offDiag]
    rw [this]; linarith
  have h4 : 0 ≤ modEnergy 1 (fun x : E 3 => x 0 ^ 2) (fun _ => EuclideanSpace.single 0 T) cexMu
      + K := by
    rw [hK]
    simpa [add_assoc] using h
  have h5 := le_abs_self K
  have h6 := abs_nonneg K
  nlinarith [sq_nonneg (|K|)]
