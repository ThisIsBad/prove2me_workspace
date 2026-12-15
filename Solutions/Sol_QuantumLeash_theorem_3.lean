import Definitions.Def_QuantumLeash_RepeatedTest

set_option autoImplicit false

open scoped ComplexOrder

section Helpers
open scoped ComplexConjugate MatrixOrder
open Matrix
open QuantumLeash QAlgorithms TightPQRepetition.Main

theorem tn_sign {ι : Type} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℂ) (hD : D.IsHermitian) :
    ∃ S : Matrix ι ι ℂ, S.IsHermitian ∧ (1 - S * S).PosSemidef ∧
      WildeQIT.traceNorm D = (Matrix.trace (S * D)).re := by
  classical
  set U : Matrix ι ι ℂ := (hD.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := by
    have := Unitary.coe_star_mul_self hD.eigenvectorUnitary
    simpa [hU] using this
  have hUU' : U * star U = 1 := by
    have := Unitary.coe_mul_star_self hD.eigenvectorUnitary
    simpa [hU] using this
  have hspec : D = U * diagonal (fun i => ((hD.eigenvalues i : ℝ) : ℂ)) * star U := by
    have := hD.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, hU, Function.comp_def] using this
  set l : ι → ℝ := hD.eigenvalues
  let s : ι → ℝ := fun i => if 0 ≤ l i then 1 else -1
  let B : Matrix ι ι ℂ := U * diagonal (fun i => ((|l i| : ℝ) : ℂ)) * star U
  let S : Matrix ι ι ℂ := U * diagonal (fun i => ((s i : ℝ) : ℂ)) * star U
  have hcong : ∀ f g : ι → ℂ, (U * diagonal f * star U) * (U * diagonal g * star U)
      = U * diagonal (fun i => f i * g i) * star U := by
    intro f g
    calc (U * diagonal f * star U) * (U * diagonal g * star U)
        = U * diagonal f * (star U * U) * diagonal g * star U := by simp only [mul_assoc]
      _ = _ := by
        rw [hUU, mul_one, mul_assoc U, diagonal_mul_diagonal]
  have hpsd : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) →
      (U * diagonal (fun i => ((f i : ℝ) : ℂ)) * star U).PosSemidef := by
    intro f hf
    have h1 : (diagonal (fun i => ((f i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast hf i
    simpa [Matrix.star_eq_conjTranspose] using h1.mul_mul_conjTranspose_same U
  have hSD : S * D = B := by
    rw [hspec]
    simp only [S, B]
    have hf : (fun i => ((s i : ℝ) : ℂ) * ((l i : ℝ) : ℂ)) = fun i => ((|l i| : ℝ) : ℂ) := by
      funext i
      by_cases h : 0 ≤ l i
      · simp [s, h, abs_of_nonneg h]
      · have : l i < 0 := lt_of_not_ge h
        simp [s, h, abs_of_neg this]
    rw [hcong, hf]
  have hBB : B * B = Dᴴ * D := by
    rw [hD.eq]
    conv_rhs => rw [hspec]
    simp only [B]
    have hf : (fun i => ((|l i| : ℝ) : ℂ) * ((|l i| : ℝ) : ℂ)) = fun i => ((l i : ℝ) : ℂ) * ((l i : ℝ) : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
    rw [hcong, hcong, hf]
  have hBpos : 0 ≤ B := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact hpsd _ fun i => abs_nonneg _
  have hsq : CFC.sqrt (Dᴴ * D) = B := by
    rw [CFC.sqrt_eq_iff _ _ (by rw [Matrix.nonneg_iff_posSemidef]; exact Matrix.posSemidef_conjTranspose_mul_self D) hBpos]
    exact hBB
  refine ⟨S, ?_, ?_, ?_⟩
  · simp only [S]
    rw [Matrix.IsHermitian]
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      Matrix.mul_assoc]
    congr 3
    funext i
    simp
  · have h1 : 1 - S * S = U * diagonal (fun i => ((1 - s i * s i : ℝ) : ℂ)) * star U := by
      simp only [S]
      rw [hcong]
      have : (fun i => ((1 - s i * s i : ℝ) : ℂ)) = fun i => 1 - ((s i : ℝ) : ℂ) * ((s i : ℝ) : ℂ) := by
        funext i; push_cast; ring
      rw [this, show (fun i : ι => (1 : ℂ) - ((s i : ℝ) : ℂ) * ((s i : ℝ) : ℂ)) =
        fun i => (1 : ℂ) - ((s i : ℝ) : ℂ) * ((s i : ℝ) : ℂ) from rfl]
      rw [show (diagonal fun i : ι => (1 : ℂ) - ((s i : ℝ) : ℂ) * ((s i : ℝ) : ℂ)) =
        1 - diagonal (fun i => ((s i : ℝ) : ℂ) * ((s i : ℝ) : ℂ)) by
          rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU']
    rw [h1]
    apply hpsd
    intro i
    have : s i * s i = 1 := by
      by_cases h : 0 ≤ l i <;> simp [s, h]
    rw [this]; simp
  · unfold WildeQIT.traceNorm
    rw [hsq, hSD]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem vec_ineq (T : E →ₗ[ℂ] E) (hsym : ∀ x y : E, inner ℂ (T x) y = inner ℂ x (T y))
    (hb : ∀ y : E, ‖T y‖ ≤ ‖y‖) (a h : E) (hh : ‖h‖ = 1) :
    (inner ℂ a (T a)).re - ‖a‖ ^ 2 * (inner ℂ h (T h)).re ≤
      2 * ‖a‖ * Real.sqrt (‖a‖ ^ 2 - ‖inner ℂ h a‖ ^ 2) := by
  set m := ‖a‖ with hm
  set α : ℂ := inner ℂ h a with hα
  -- phase-rotated h
  obtain ⟨h', hh'n, hh'a, hh'T⟩ : ∃ h' : E, ‖h'‖ = 1 ∧ inner ℂ h' a = ((‖α‖ : ℝ) : ℂ) ∧
      (inner ℂ h' (T h')).re = (inner ℂ h (T h)).re := by
    by_cases h0 : α = 0
    · refine ⟨h, hh, ?_, rfl⟩
      rw [← hα, h0]; simp
    · have hn : ‖α‖ ≠ 0 := norm_ne_zero_iff.2 h0
      set v : ℂ := α / ((‖α‖ : ℝ) : ℂ) with hv
      have hvn : ‖v‖ = 1 := by
        rw [hv, norm_div]; simp [hn]
      refine ⟨v • h, ?_, ?_, ?_⟩
      · rw [norm_smul, hvn, hh]; simp
      · rw [inner_smul_left, ← hα, hv]
        have : (starRingEnd ℂ) (α / ((‖α‖ : ℝ) : ℂ)) * α = ((‖α‖ : ℝ) : ℂ) := by
          rw [map_div₀, Complex.conj_ofReal]
          have h1 : (starRingEnd ℂ) α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul']; push_cast; ring
          have h2 : ((‖α‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
          field_simp
          rw [h1]; push_cast; ring
        exact this
      · rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
        have : (starRingEnd ℂ) v * v = 1 := by
          rw [Complex.conj_mul', hvn]; simp
        rw [this]; simp
  set c : ℝ := ‖α‖ with hc
  have hcm : c ≤ m := by
    have := norm_inner_le_norm (𝕜 := ℂ) h a
    rw [hh, one_mul] at this
    exact this
  have hc0 : 0 ≤ c := norm_nonneg _
  have hah' : inner ℂ a h' = ((c : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hh'a]; simp
  set x : E := a - ((m : ℝ) : ℂ) • h' with hx
  set y : E := a + ((m : ℝ) : ℂ) • h' with hy
  have hre : (inner ℂ x (T y)).re = (inner ℂ a (T a)).re - m ^ 2 * (inner ℂ h' (T h')).re := by
    have e1 : inner ℂ x (T y) = inner ℂ a (T a) + ((m : ℝ) : ℂ) * inner ℂ a (T h')
        - ((m : ℝ) : ℂ) * inner ℂ h' (T a) - ((m : ℝ) : ℂ) * ((m : ℝ) : ℂ) * inner ℂ h' (T h') := by
      simp only [hx, hy, map_add, map_smul, inner_sub_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]
      ring
    have e2 : inner ℂ h' (T a) = (starRingEnd ℂ) (inner ℂ a (T h')) := by
      rw [← hsym, ← inner_conj_symm]
    rw [e1, e2]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring_nf
    rw [show ((m : ℂ) ^ 2).im = 0 by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _]
    ring
  have hxn : ‖x‖ ^ 2 = 2 * m ^ 2 - 2 * m * c := by
    have : ‖x‖ ^ 2 = ‖a‖ ^ 2 - 2 * (inner ℂ a (((m : ℝ) : ℂ) • h')).re + ‖((m : ℝ) : ℂ) • h'‖ ^ 2 := by
      rw [hx]; exact norm_sub_sq (𝕜 := ℂ) a _
    rw [this, inner_smul_right, hah']
    have : ‖((m : ℝ) : ℂ) • h'‖ = m := by
      rw [norm_smul, hh'n]; simp [hm]
    rw [this]; simp; ring
  have hyn : ‖y‖ ^ 2 = 2 * m ^ 2 + 2 * m * c := by
    have : ‖y‖ ^ 2 = ‖a‖ ^ 2 + 2 * (inner ℂ a (((m : ℝ) : ℂ) • h')).re + ‖((m : ℝ) : ℂ) • h'‖ ^ 2 := by
      rw [hy]; exact norm_add_sq (𝕜 := ℂ) a _
    rw [this, inner_smul_right, hah']
    have : ‖((m : ℝ) : ℂ) • h'‖ = m := by
      rw [norm_smul, hh'n]; simp [hm]
    rw [this]; simp; ring
  have hprod : ‖x‖ * ‖y‖ = 2 * m * Real.sqrt (m ^ 2 - c ^ 2) := by
    have hnn : 0 ≤ m ^ 2 - c ^ 2 := by nlinarith
    have h1 : (‖x‖ * ‖y‖) ^ 2 = (2 * m * Real.sqrt (m ^ 2 - c ^ 2)) ^ 2 := by
      rw [mul_pow, hxn, hyn, mul_pow, Real.sq_sqrt hnn]; ring
    have h2 : 0 ≤ ‖x‖ * ‖y‖ := by positivity
    have h3 : 0 ≤ 2 * m * Real.sqrt (m ^ 2 - c ^ 2) := by positivity
    exact (pow_left_inj₀ h2 h3 (by norm_num)).1 h1
  calc (inner ℂ a (T a)).re - ‖a‖ ^ 2 * (inner ℂ h (T h)).re
      = (inner ℂ x (T y)).re := by rw [hre, hh'T]
    _ ≤ ‖inner ℂ x (T y)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖T y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * ‖y‖ := by gcongr; exact hb y
    _ = 2 * ‖a‖ * Real.sqrt (‖a‖ ^ 2 - ‖inner ℂ h a‖ ^ 2) := hprod
end
section A
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem act_eq (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : act A x = Matrix.toEuclideanLin A x := rfl

theorem act_mul (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : act (A * B) x = act A (act B x) := by
  simp [act_eq, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]

theorem act_add (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : act (A + B) x = act A x + act B x := by
  simp [act_eq]

theorem act_sub (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : act (A - B) x = act A x - act B x := by
  simp [act_eq]

theorem act_one (x : EuclideanSpace ℂ ι) : act (1 : Matrix ι ι ℂ) x = x := by
  simp [act_eq]

theorem act_zero (x : EuclideanSpace ℂ ι) : act (0 : Matrix ι ι ℂ) x = 0 := by
  simp [act_eq]

theorem act_smul (c : ℂ) (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : act (c • A) x = c • act A x := by
  simp [act_eq]

theorem act_sum {κ : Type} (s : Finset κ) (A : κ → Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (∑ k ∈ s, A k) x = ∑ k ∈ s, act (A k) x := by
  simp [act_eq]

theorem inner_act_left (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (act A x) y = inner ℂ x (act Aᴴ y) := by
  simp only [act_eq]
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem act_ext (A B : Matrix ι ι ℂ) (h : ∀ x, act A x = act B x) : A = B := by
  ext i j
  have := congrArg (fun v => v i) (h (EuclideanSpace.single j 1))
  simpa [act_eq, Matrix.toEuclideanLin_apply, Matrix.mulVec_single] using this

/-- orthogonal projections: norm splitting -/
theorem proj_norm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAA : A * A = A) (v : EuclideanSpace ℂ ι) :
    ‖act A v‖ ^ 2 = (inner ℂ v (act A v)).re := by
  have : inner ℂ v (act A v) = inner ℂ (act A v) (act A v) := by
    conv_lhs => rw [← hAA, act_mul]
    rw [inner_act_left A v, hA.eq]
  rw [this]
  simp [inner_self_eq_norm_sq_to_K]
  norm_cast

theorem proj_split {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAA : A * A = A) (v : EuclideanSpace ℂ ι) :
    ‖act (1 - A) v‖ ^ 2 = ‖v‖ ^ 2 - ‖act A v‖ ^ 2 := by
  have h1 : (1 - A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq]
  have h2 : (1 - A) * (1 - A) = 1 - A := by
    have : (1 - A) * (1 - A) = 1 - A - A + A * A := by noncomm_ring
    rw [this, hAA]; abel
  have e1 := proj_norm hA hAA v
  have e2 := proj_norm h1 h2 v
  have e3 : ‖v‖ ^ 2 = (inner ℂ v v).re := by
    simp [inner_self_eq_norm_sq_to_K]; norm_cast
  have : inner ℂ v (act (1 - A) v) = inner ℂ v v - inner ℂ v (act A v) := by
    rw [act_sub, act_one, inner_sub_right]
  rw [e2, this, e1, e3]; simp
end A


section B
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem G_Pj_right {M : ℕ} (Pj : Fin M → Matrix ι ι ℂ) (G : Matrix ι ι ℂ)
    (hP : ∀ j, (Pj j).IsHermitian ∧ Pj j * Pj j = Pj j) (hG : IsKerProj (∑ j, Pj j) G) (j : Fin M) :
    Pj j * G = 0 := by
  have hHG : (∑ j, Pj j) * G = 0 := by
    apply act_ext
    intro x
    rw [act_mul, act_zero]
    have := (hG.2.2 (WithLp.ofLp (act G x))).2 (by
      have h2 : G * G = G := hG.2.1
      have : act G (act G x) = act G x := by rw [← act_mul, h2]
      simpa [act] using congrArg WithLp.ofLp this)
    simpa [act] using congrArg (WithLp.toLp 2) this
  apply act_ext
  intro x
  rw [act_zero, act_mul]
  set y := act G x with hy
  have hsum : ∑ i, ‖act (Pj i) y‖ ^ 2 = 0 := by
    have : ∑ i, (inner ℂ y (act (Pj i) y)).re = 0 := by
      have h0 : act ((∑ j, Pj j) * G) x = 0 := by rw [hHG, act_zero]
      rw [act_mul, act_sum] at h0
      have : inner ℂ y (∑ i, act (Pj i) y) = 0 := by rw [h0]; simp
      rw [inner_sum] at this
      have := congrArg Complex.re this
      simpa [Complex.re_sum] using this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => proj_norm (hP i).1 (hP i).2 y
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hsum j (Finset.mem_univ _)
  have h0 : ‖act (Pj j) y‖ = 0 := by simpa using this
  simpa using h0

theorem G_Pj_left {M : ℕ} (Pj : Fin M → Matrix ι ι ℂ) (G : Matrix ι ι ℂ)
    (hP : ∀ j, (Pj j).IsHermitian ∧ Pj j * Pj j = Pj j) (hG : IsKerProj (∑ j, Pj j) G) (j : Fin M) :
    G * Pj j = 0 := by
  have := congrArg Matrix.conjTranspose (G_Pj_right Pj G hP hG j)
  rw [Matrix.conjTranspose_mul, hG.1.eq, (hP j).1.eq] at this
  simpa using this

theorem list_prod_left (G : Matrix ι ι ℂ) (L : List (Matrix ι ι ℂ)) (h : ∀ A ∈ L, G * A = G) :
    G * L.prod = G := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, ← Matrix.mul_assoc, h a (by simp), ih (fun A hA => h A (by simp [hA]))]

theorem list_prod_right (G : Matrix ι ι ℂ) (L : List (Matrix ι ι ℂ)) (h : ∀ A ∈ L, A * G = G) :
    L.prod * G = G := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, Matrix.mul_assoc, ih (fun A hA => h A (by simp [hA])), h a (by simp)]

theorem rtK_G_left {M r : ℕ} (Pj : Fin M → Matrix ι ι ℂ) (G : Matrix ι ι ℂ)
    (hP : ∀ j, (Pj j).IsHermitian ∧ Pj j * Pj j = Pj j) (hG : IsKerProj (∑ j, Pj j) G)
    (j : Fin r → Fin M) : G * rtK Pj j = G := by
  unfold rtK orderedProd
  apply list_prod_left
  intro A hA
  simp only [List.mem_reverse, List.mem_ofFn] at hA
  obtain ⟨i, rfl⟩ := hA
  rw [Matrix.mul_sub, G_Pj_left Pj G hP hG, Matrix.mul_one, sub_zero]

theorem rtK_G_right {M r : ℕ} (Pj : Fin M → Matrix ι ι ℂ) (G : Matrix ι ι ℂ)
    (hP : ∀ j, (Pj j).IsHermitian ∧ Pj j * Pj j = Pj j) (hG : IsKerProj (∑ j, Pj j) G)
    (j : Fin r → Fin M) : rtK Pj j * G = G := by
  unfold rtK orderedProd
  apply list_prod_right
  intro A hA
  simp only [List.mem_reverse, List.mem_ofFn] at hA
  obtain ⟨i, rfl⟩ := hA
  rw [Matrix.sub_mul, G_Pj_right Pj G hP hG, Matrix.one_mul, sub_zero]

theorem rtK_succ {M r : ℕ} (Pj : Fin M → Matrix ι ι ℂ) (i : Fin M) (j : Fin r → Fin M) :
    rtK Pj (Fin.cons i j : Fin (r + 1) → Fin M) = rtK Pj j * (1 - Pj i) := by
  unfold rtK orderedProd
  rw [List.ofFn_succ]
  simp [Fin.cons_succ]

theorem rtK_zero {M : ℕ} (Pj : Fin M → Matrix ι ι ℂ) (j : Fin 0 → Fin M) : rtK Pj j = 1 := by
  simp [rtK, orderedProd]

/-- the average of the squared norms -/
noncomputable def fr {M : ℕ} (Pj : Fin M → Matrix ι ι ℂ) (r : ℕ) (v : EuclideanSpace ℂ ι) : ℝ :=
  ((M : ℝ) ^ r)⁻¹ * ∑ j : Fin r → Fin M, ‖act (rtK Pj j) v‖ ^ 2

theorem pAcc_eq {M : ℕ} (Pj : Fin M → Matrix ι ι ℂ) (r : ℕ) (ψ : EuclideanSpace ℂ ι) :
    pAcc Pj r ψ = fr Pj r ψ := rfl

theorem fr_zero {M : ℕ} (Pj : Fin M → Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : fr Pj 0 v = ‖v‖ ^ 2 := by
  simp [fr, rtK_zero, act_one]

theorem fr_succ {M : ℕ} (hM : 1 ≤ M) (Pj : Fin M → Matrix ι ι ℂ) (r : ℕ) (v : EuclideanSpace ℂ ι) :
    fr Pj (r + 1) v = (M : ℝ)⁻¹ * ∑ i : Fin M, fr Pj r (act (1 - Pj i) v) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  unfold fr
  have : ∑ j : Fin (r + 1) → Fin M, ‖act (rtK Pj j) v‖ ^ 2 =
      ∑ i : Fin M, ∑ j' : Fin r → Fin M, ‖act (rtK Pj j') (act (1 - Pj i) v)‖ ^ 2 := by
    rw [← (Fin.consEquiv (fun _ => Fin M)).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => ?_
    simp [Fin.consEquiv, rtK_succ, act_mul]
  rw [this]
  simp only [← Finset.mul_sum]
  rw [pow_succ, mul_inv]
  ring
end B


section C
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem psd_inner {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v : EuclideanSpace ℂ ι) :
    0 ≤ (inner ℂ v (act A v)).re := by
  have := hA.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h2 : (WithLp.ofLp (act A v)) ⬝ᵥ star (WithLp.ofLp v) = star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v) := by
    rw [dotProduct_comm]; rfl
  rw [h2]
  exact Complex.nonneg_iff.1 this |>.1

theorem fr_bounds {M : ℕ} (hM : 1 ≤ M) (Pj : Fin M → Matrix ι ι ℂ) (G : Matrix ι ι ℂ) (γ : ℝ)
    (hP : ∀ j, (Pj j).IsHermitian ∧ Pj j * Pj j = Pj j) (hG : IsKerProj (∑ j, Pj j) G)
    (hγ0 : 0 < γ) (hγM : γ ≤ M) (hpsd : ((∑ j, Pj j) - (γ : ℂ) • (1 - G)).PosSemidef) :
    ∀ (r : ℕ) (v : EuclideanSpace ℂ ι), ‖act G v‖ ^ 2 ≤ fr Pj r v ∧
      fr Pj r v ≤ (1 - γ / M) ^ r * ‖v‖ ^ 2 + (1 - (1 - γ / M) ^ r) * ‖act G v‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hG1 : G.IsHermitian := hG.1
  have hG2 : G * G = G := hG.2.1
  have hε0 : 0 ≤ 1 - γ / M := by
    rw [sub_nonneg, div_le_one hM0]; exact hγM
  have hGP : ∀ i v, act G (act (1 - Pj i) v) = act G v := by
    intro i v
    rw [← act_mul, Matrix.mul_sub, G_Pj_left Pj G hP hG, Matrix.mul_one, sub_zero]
  -- one-step estimate
  have hstep : ∀ v : EuclideanSpace ℂ ι,
      ∑ i, ‖act (1 - Pj i) v‖ ^ 2 ≤ M * ‖v‖ ^ 2 - γ * (‖v‖ ^ 2 - ‖act G v‖ ^ 2) := by
    intro v
    have h1 : ∑ i, ‖act (1 - Pj i) v‖ ^ 2 = M * ‖v‖ ^ 2 - ∑ i, ‖act (Pj i) v‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ => proj_split (hP i).1 (hP i).2 v]
      simp [Finset.sum_sub_distrib]
    have h2 : ∑ i, ‖act (Pj i) v‖ ^ 2 = (inner ℂ v (act (∑ j, Pj j) v)).re := by
      rw [act_sum, inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => proj_norm (hP i).1 (hP i).2 v
    have h3 := psd_inner hpsd v
    rw [act_sub, act_smul, inner_sub_right, inner_smul_right, act_sub, act_one, inner_sub_right] at h3
    have hGn := proj_norm hG1 hG2 v
    have e3 : ‖v‖ ^ 2 = (inner ℂ v v).re := by
      simp [inner_self_eq_norm_sq_to_K]; norm_cast
    have h6 : (inner ℂ v (act (∑ j, Pj j) v) - (γ : ℂ) * (inner ℂ v v - inner ℂ v (act G v))).re =
        (inner ℂ v (act (∑ j, Pj j) v)).re - γ * ((inner ℂ v v).re - (inner ℂ v (act G v)).re) := by
      rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.sub_re]
    rw [h6] at h3
    rw [h1, h2]
    rw [e3, hGn]
    nlinarith
  intro r
  induction r with
  | zero =>
    intro v
    rw [fr_zero]
    have := proj_split hG1 hG2 v
    simp only [pow_zero, one_mul, sub_self, zero_mul, add_zero]
    exact ⟨by nlinarith [sq_nonneg ‖act (1 - G) v‖], le_refl _⟩
  | succ r ih =>
    intro v
    rw [fr_succ hM]
    set ε : ℝ := 1 - γ / M with hε
    have hlow : ∀ i, ‖act G v‖ ^ 2 ≤ fr Pj r (act (1 - Pj i) v) := by
      intro i
      have := (ih (act (1 - Pj i) v)).1
      rwa [hGP] at this
    have hup : ∀ i, fr Pj r (act (1 - Pj i) v) ≤ ε ^ r * ‖act (1 - Pj i) v‖ ^ 2 +
        (1 - ε ^ r) * ‖act G v‖ ^ 2 := by
      intro i
      have := (ih (act (1 - Pj i) v)).2
      rwa [hGP] at this
    have hεr : 0 ≤ ε ^ r := pow_nonneg hε0 r
    have hMinv : 0 < (M : ℝ)⁻¹ := inv_pos.2 hM0
    constructor
    · have : ∑ i : Fin M, ‖act G v‖ ^ 2 ≤ ∑ i, fr Pj r (act (1 - Pj i) v) :=
        Finset.sum_le_sum fun i _ => hlow i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have : (M : ℝ)⁻¹ * (M * ‖act G v‖ ^ 2) ≤ (M : ℝ)⁻¹ * ∑ i, fr Pj r (act (1 - Pj i) v) :=
        mul_le_mul_of_nonneg_left this hMinv.le
      rwa [← mul_assoc, inv_mul_cancel₀ hM0.ne', one_mul] at this
    · have h1 : ∑ i : Fin M, fr Pj r (act (1 - Pj i) v) ≤ ∑ i : Fin M, (ε ^ r * ‖act (1 - Pj i) v‖ ^ 2 +
          (1 - ε ^ r) * ‖act G v‖ ^ 2) := Finset.sum_le_sum fun i _ => hup i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      have h3 : (M : ℝ)⁻¹ * ∑ i, fr Pj r (act (1 - Pj i) v) ≤
          (M : ℝ)⁻¹ * (ε ^ r * ∑ i, ‖act (1 - Pj i) v‖ ^ 2 + M * ((1 - ε ^ r) * ‖act G v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hMinv.le
      have h4 : (M : ℝ)⁻¹ * (ε ^ r * ∑ i, ‖act (1 - Pj i) v‖ ^ 2 + M * ((1 - ε ^ r) * ‖act G v‖ ^ 2)) ≤
          (M : ℝ)⁻¹ * (ε ^ r * (M * ‖v‖ ^ 2 - γ * (‖v‖ ^ 2 - ‖act G v‖ ^ 2)) +
            M * ((1 - ε ^ r) * ‖act G v‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hMinv.le
        have := mul_le_mul_of_nonneg_left (hstep v) hεr
        linarith
      refine h3.trans (h4.trans (le_of_eq ?_))
      have hγε : γ = M * (1 - ε) := by
        rw [hε]; field_simp; ring
      rw [hγε, pow_succ]
      field_simp
      ring
end C


section D
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_mul_proj (S : Matrix ι ι ℂ) (a : EuclideanSpace ℂ ι) :
    Matrix.trace (S * proj a) = inner ℂ a (act S a) := by
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem proj_herm (a : EuclideanSpace ℂ ι) : (proj a).IsHermitian := by
  unfold proj
  rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star]

theorem main_c {J : Type} [Fintype J] (hJ : 0 < Fintype.card J) (a : J → EuclideanSpace ℂ ι)
    (h : EuclideanSpace ℂ ι) (hh : ‖h‖ = 1) (g : ℝ)
    (hg : ∀ j, ‖inner ℂ h (a j)‖ ^ 2 = g)
    (p : ℝ) (hp : p = ((Fintype.card J : ℝ))⁻¹ * ∑ j, ‖a j‖ ^ 2) (hp0 : 0 < p) :
    (1 / 2 : ℝ) * WildeQIT.traceNorm (((p : ℂ))⁻¹ • ((Fintype.card J : ℂ))⁻¹ • ∑ j, proj (a j) - proj h) ≤
      Real.sqrt ((p - g) / p) := by
  set ρ : Matrix ι ι ℂ := ((p : ℂ))⁻¹ • ((Fintype.card J : ℂ))⁻¹ • ∑ j, proj (a j) with hρ
  have hN : (0 : ℝ) < Fintype.card J := by exact_mod_cast hJ
  have hDH : (ρ - proj h).IsHermitian := by
    have h1 : ρ.IsHermitian := by
      rw [hρ]
      have hs : (∑ j, proj (a j)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun j _ => proj_herm (a j)
      have hr1 : ((p : ℂ))⁻¹ • ((Fintype.card J : ℂ))⁻¹ • ∑ j, proj (a j) =
          (((p : ℝ)⁻¹ * (Fintype.card J : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, proj (a j) := by
        rw [smul_smul]; push_cast; rfl
      rw [hr1]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hs.eq]; simp
    exact h1.sub (proj_herm h)
  obtain ⟨S, hS, hS1, hTN⟩ := tn_sign _ hDH
  rw [hTN]
  -- the operator T
  have hsym : ∀ x y : EuclideanSpace ℂ ι, inner ℂ (Matrix.toEuclideanLin S x) y =
      inner ℂ x (Matrix.toEuclideanLin S y) := by
    intro x y
    have := inner_act_left S x y
    rw [hS.eq] at this
    exact this
  have hb : ∀ y : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin S y‖ ≤ ‖y‖ := by
    intro y
    have h1 : ‖act S y‖ ^ 2 = (inner ℂ y (act (S * S) y)).re := by
      have : inner ℂ (act S y) (act S y) = inner ℂ y (act (S * S) y) := by
        rw [inner_act_left, hS.eq, act_mul]
      rw [← this]
      simp [inner_self_eq_norm_sq_to_K]; norm_cast
    have h2 := psd_inner hS1 y
    rw [act_sub, act_one, inner_sub_right, Complex.sub_re] at h2
    have e3 : ‖y‖ ^ 2 = (inner ℂ y y).re := by
      simp [inner_self_eq_norm_sq_to_K]; norm_cast
    have : ‖act S y‖ ^ 2 ≤ ‖y‖ ^ 2 := by rw [h1, e3]; linarith
    exact le_of_sq_le_sq (by simpa [act_eq] using this) (norm_nonneg _) 
  have hvi : ∀ j, (inner ℂ (a j) (act S (a j))).re - ‖a j‖ ^ 2 * (inner ℂ h (act S h)).re ≤
      2 * ‖a j‖ * Real.sqrt (‖a j‖ ^ 2 - g) := by
    intro j
    have := vec_ineq (Matrix.toEuclideanLin S) hsym hb (a j) h hh
    rw [hg j] at this
    simpa [act_eq] using this
  set Nn : ℝ := (Fintype.card J : ℝ) with hNn
  set Wh : ℝ := (inner ℂ h (act S h)).re with hWh
  have htr : (Matrix.trace (S * (ρ - proj h))).re =
      p⁻¹ * Nn⁻¹ * ∑ j, (inner ℂ (a j) (act S (a j))).re - Wh := by
    rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_proj, Complex.sub_re]
    have : S * ρ = (((p⁻¹ * Nn⁻¹ : ℝ)) : ℂ) • ∑ j, S * proj (a j) := by
      rw [hρ, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sum, smul_smul]
      push_cast; rfl
    rw [this, Matrix.trace_smul, Matrix.trace_sum]
    simp only [trace_mul_proj, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
    rfl
  have hnj : ∀ j, g ≤ ‖a j‖ ^ 2 := by
    intro j
    rw [← hg j]
    have := norm_inner_le_norm (𝕜 := ℂ) h (a j)
    rw [hh, one_mul] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hsumn : ∑ j, ‖a j‖ ^ 2 = Nn * p := by
    rw [hp, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  have hcs : ∑ j, 2 * ‖a j‖ * Real.sqrt (‖a j‖ ^ 2 - g) ≤ 2 * (Nn * Real.sqrt (p * (p - g))) := by
    have h1 : ∀ j, 2 * ‖a j‖ * Real.sqrt (‖a j‖ ^ 2 - g) =
        2 * (Real.sqrt (‖a j‖ ^ 2) * Real.sqrt (‖a j‖ ^ 2 - g)) := by
      intro j; rw [Real.sqrt_sq (norm_nonneg _)]; ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    have h2 := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset J) (f := fun j => ‖a j‖ ^ 2)
      (g := fun j => ‖a j‖ ^ 2 - g) (fun j => by positivity) (fun j => sub_nonneg.2 (hnj j))
    rw [Finset.sum_sub_distrib, hsumn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : Real.sqrt (Nn * p) * Real.sqrt (Nn * p - Nn * g) = Nn * Real.sqrt (p * (p - g)) := by
      rw [← Real.sqrt_mul (by positivity), ← mul_sub,
        show Nn * p * (Nn * (p - g)) = Nn ^ 2 * (p * (p - g)) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hN.le]
    rw [h3] at h2
    linarith
  have hfin : (Matrix.trace (S * (ρ - proj h))).re ≤ 2 * Real.sqrt ((p - g) / p) := by
    rw [htr]
    have h1 : ∑ j, (inner ℂ (a j) (act S (a j))).re - Nn * p * Wh ≤
        2 * (Nn * Real.sqrt (p * (p - g))) := by
      have := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hvi j)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumn] at this
      linarith
    have h2 : p⁻¹ * Nn⁻¹ * ∑ j, (inner ℂ (a j) (act S (a j))).re - Wh =
        p⁻¹ * Nn⁻¹ * (∑ j, (inner ℂ (a j) (act S (a j))).re - Nn * p * Wh) := by
      field_simp
    rw [h2]
    have h3 : Real.sqrt (p * (p - g)) = p * Real.sqrt ((p - g) / p) := by
      rw [show p * (p - g) = p ^ 2 * ((p - g) / p) by field_simp, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hp0.le]
    calc p⁻¹ * Nn⁻¹ * (∑ j, (inner ℂ (a j) (act S (a j))).re - Nn * p * Wh)
        ≤ p⁻¹ * Nn⁻¹ * (2 * (Nn * Real.sqrt (p * (p - g)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Real.sqrt ((p - g) / p) := by
          rw [h3]; field_simp
  linarith
end D


section E
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem traceNorm_nonneg (D : Matrix ι ι ℂ) : 0 ≤ WildeQIT.traceNorm D := by
  unfold WildeQIT.traceNorm
  have h : 0 ≤ CFC.sqrt (Dᴴ * D) := CFC.sqrt_nonneg _
  rw [Matrix.nonneg_iff_posSemidef] at h
  exact (Complex.nonneg_iff.1 h.trace_nonneg).1

theorem proj_inner {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAA : A * A = A) (v : EuclideanSpace ℂ ι) :
    inner ℂ v (act A v) = inner ℂ (act A v) (act A v) := by
  conv_lhs => rw [← hAA, act_mul]
  rw [inner_act_left A v, hA.eq]

theorem part1 {M : ℕ} (hM : 1 ≤ M) (Pj : Fin M → Matrix ι ι ℂ) (G : Matrix ι ι ℂ) (γ : ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℂ ι)
    (hP : ∀ j, (Pj j).IsHermitian ∧ Pj j * Pj j = Pj j) (hG : IsKerProj (∑ j, Pj j) G)
    (hγ0 : 0 < γ) (hγM : γ ≤ M) (hpsd : ((∑ j, Pj j) - (γ : ℂ) • (1 - G)).PosSemidef)
    (hψ : IsState ψ) :
    pAcc Pj r ψ - ‖act G ψ‖ ^ 2 ≤ (1 - γ / M) ^ r ∧
      (1 - γ / M) ^ r ≤ Real.exp (-(γ * r / M)) ∧
      (act G ψ ≠ 0 →
        (1 / 2 : ℝ) * WildeQIT.traceNorm (rhoAcc Pj r ψ - proj (‖act G ψ‖⁻¹ • act G ψ)) ≤
          Real.sqrt (Real.exp (-(γ * r / M)) / pAcc Pj r ψ)) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hψ1 : ‖ψ‖ = 1 := hψ
  have hb := fr_bounds hM Pj G γ hP hG hγ0 hγM hpsd r ψ
  have hε0 : 0 ≤ 1 - γ / M := by
    rw [sub_nonneg, div_le_one hM0]; exact hγM
  have hg0 : 0 ≤ ‖act G ψ‖ ^ 2 := by positivity
  have hA : pAcc Pj r ψ - ‖act G ψ‖ ^ 2 ≤ (1 - γ / M) ^ r := by
    have := hb.2
    rw [hψ1] at this
    rw [pAcc_eq]
    nlinarith [pow_nonneg hε0 r]
  have hB : (1 - γ / M) ^ r ≤ Real.exp (-(γ * r / M)) := by
    have h1 : 1 - γ / M ≤ Real.exp (-(γ / M)) := by
      have := Real.add_one_le_exp (-(γ / M)); linarith
    calc (1 - γ / M) ^ r ≤ (Real.exp (-(γ / M))) ^ r := pow_le_pow_left₀ hε0 h1 r
      _ = Real.exp (-(γ * r / M)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  refine ⟨hA, hB, fun hGψ => ?_⟩
  have hn0 : 0 < ‖act G ψ‖ := norm_pos_iff.2 hGψ
  have hp0 : 0 < pAcc Pj r ψ := by
    have := hb.1
    rw [← pAcc_eq] at this
    have : 0 < ‖act G ψ‖ ^ 2 := by positivity
    linarith [hb.1, pAcc_eq Pj r ψ]
  have hcard : (Fintype.card (Fin r → Fin M) : ℝ) = (M : ℝ) ^ r := by simp
  have hcardC : (Fintype.card (Fin r → Fin M) : ℂ) = (M : ℂ) ^ r := by simp
  have hmain := main_c (J := Fin r → Fin M) (by simp; positivity) (fun j => act (rtK Pj j) ψ)
    (‖act G ψ‖⁻¹ • act G ψ) (by rw [norm_smul]; simp [hn0.ne']) (‖act G ψ‖ ^ 2) (by
      intro j
      have h1 : inner ℂ (‖act G ψ‖⁻¹ • act G ψ) (act (rtK Pj j) ψ) = ((‖act G ψ‖ : ℝ) : ℂ) := by
        have h2 : inner ℂ (act G ψ) (act (rtK Pj j) ψ) = ((‖act G ψ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_act_left, hG.1.eq, ← act_mul, rtK_G_left Pj G hP hG, proj_inner hG.1 hG.2.1]
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have e : (‖act G ψ‖⁻¹ • act G ψ : EuclideanSpace ℂ ι) =
            ((‖act G ψ‖⁻¹ : ℝ) : ℂ) • act G ψ := (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
        rw [e, inner_smul_left, h2]
        have : (‖act G ψ‖ : ℝ) ≠ 0 := hn0.ne'
        have hc : (starRingEnd ℂ) ((‖act G ψ‖⁻¹ : ℝ) : ℂ) = ((‖act G ψ‖⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
        rw [hc]
        push_cast
        field_simp
      rw [h1]; simp)
    (pAcc Pj r ψ) (by unfold pAcc; rw [hcard]) hp0
  rw [hcardC] at hmain
  refine hmain.trans ?_
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (hA.trans hB) hp0.le
end E


theorem poly_bound (P : Polynomial ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℕ, ((P.eval n : ℕ) : ℝ) ≤ C * ((n : ℝ) + 1) ^ d := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ), P.natDegree, by positivity, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ P.natDegree := by
    have := Finset.mem_range.1 hi; omega
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc (n : ℝ) ^ i ≤ ((n : ℝ) + 1) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
    _ ≤ ((n : ℝ) + 1) ^ P.natDegree := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hi'

theorem ev_aux (c : ℝ) (hc : 0 < c) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * ((n : ℝ) + 1) ^ k * Real.exp (-(c * n)) < 1 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) c hc
  have ht2 := ht.comp tendsto_natCast_atTop_atTop
  have hpos : (0 : ℝ) < 1 / (C * 2 ^ k + 1) := by positivity
  have hev := (ht2.eventually (gt_mem_nhds hpos))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  simp only [Function.comp, Real.rpow_natCast] at h1
  have h2 : ((n : ℝ) + 1) ^ k ≤ 2 ^ k * (n : ℝ) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have he : 0 ≤ Real.exp (-(c * n)) := (Real.exp_pos _).le
  have h3 : -(c * n) = -c * n := by ring
  rw [h3] at he ⊢
  calc C * ((n : ℝ) + 1) ^ k * Real.exp (-c * n) ≤ C * (2 ^ k * (n : ℝ) ^ k) * Real.exp (-c * n) := by
        gcongr
    _ = (C * 2 ^ k) * ((n : ℝ) ^ k * Real.exp (-c * n)) := by ring
    _ ≤ (C * 2 ^ k) * (1 / (C * 2 ^ k + 1)) := by
        apply mul_le_mul_of_nonneg_left h1.le (by positivity)
    _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; linarith


theorem act_real_smul {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (r : ℝ) (x : EuclideanSpace ℂ ι) :
    act A (r • x) = r • act A x := by
  have e1 : (r • x : EuclideanSpace ℂ ι) = (r : ℂ) • x := (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  have e2 : (r • act A x : EuclideanSpace ℂ ι) = (r : ℂ) • act A x :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  rw [e1, e2]
  unfold act
  ext i
  simp [Matrix.mulVec_smul]

theorem norm_state {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (hG2 : G * G = G)
    (x : EuclideanSpace ℂ ι) (hx : act G x ≠ 0) :
    IsState (‖act G x‖⁻¹ • act G x) ∧ act G (‖act G x‖⁻¹ • act G x) = ‖act G x‖⁻¹ • act G x := by
  have hn0 : 0 < ‖act G x‖ := norm_pos_iff.2 hx
  refine ⟨?_, ?_⟩
  · unfold IsState
    rw [norm_smul]; simp [hn0.ne']
  · rw [act_real_smul, ← act_mul, hG2]

theorem part2
    (ι : ℕ → Type) [∀ l, Fintype (ι l)] [∀ l, DecidableEq (ι l)] (M T : ℕ → ℕ)
    (Pj : (l : ℕ) → Fin (M l) → Matrix (ι l) (ι l) ℂ) (G : (l : ℕ) → Matrix (ι l) (ι l) ℂ) (c : ℝ)
    (ψ : (l : ℕ) → EuclideanSpace ℂ (ι l)) (p : ℕ → ℕ)
    (hc : 0 < c) (hM : ∀ l, 1 ≤ M l) (hP : ∀ l j, (Pj l j).IsHermitian ∧ Pj l j * Pj l j = Pj l j)
    (hG : ∀ l, IsKerProj (∑ j, Pj l j) (G l)) (hG0 : ∀ l, G l ≠ 0)
    (hγM : ∀ l, c / ((T l : ℝ) + 1) ^ 2 ≤ M l)
    (hpsd : ∀ l, ((∑ j, Pj l j) - ((c / ((T l : ℝ) + 1) ^ 2 : ℝ) : ℂ) • (1 - G l)).PosSemidef)
    (hψ : ∀ l, IsState (ψ l)) (hpoly : PolyBound p) (hp0 : ∀ l, 0 < p l)
    (hlow : ∃ l0 : ℕ, ∀ l, l0 ≤ l → 1 / (p l : ℝ) ≤ pAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l)) :
    ∃ h : (l : ℕ) → EuclideanSpace ℂ (ι l), (∀ l, IsState (h l) ∧ act (G l) (h l) = h l) ∧
      Negligible fun l => (1 / 2 : ℝ) *
        WildeQIT.traceNorm (rhoAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l) - proj (h l)) := by
  classical
  -- fallback states
  have hh0 : ∀ l, ∃ h0 : EuclideanSpace ℂ (ι l), IsState h0 ∧ act (G l) h0 = h0 := by
    intro l
    have : ∃ x, act (G l) x ≠ 0 := by
      by_contra hcon
      apply hG0 l
      apply act_ext
      intro x
      rw [act_zero]
      by_contra hne
      exact hcon ⟨x, hne⟩
    obtain ⟨x, hx⟩ := this
    exact ⟨_, norm_state (G l) (hG l).2.1 x hx⟩
  choose h0 h0s using hh0
  let h : (l : ℕ) → EuclideanSpace ℂ (ι l) := fun l =>
    if act (G l) (ψ l) ≠ 0 then ‖act (G l) (ψ l)‖⁻¹ • act (G l) (ψ l) else h0 l
  have hhs : ∀ l, IsState (h l) ∧ act (G l) (h l) = h l := by
    intro l
    by_cases hx : act (G l) (ψ l) ≠ 0
    · simp only [h, if_pos hx]; exact norm_state (G l) (hG l).2.1 _ hx
    · simp only [h, if_neg hx]; exact h0s l
  refine ⟨h, hhs, ?_, ?_⟩
  · intro l
    have := traceNorm_nonneg (rhoAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l) - proj (h l))
    positivity
  · intro c'
    obtain ⟨l0, hl0⟩ := hlow
    obtain ⟨P, hP'⟩ := hpoly
    obtain ⟨C, d, hC0, hC⟩ := poly_bound P
    obtain ⟨N, hN⟩ := ev_aux c hc C hC0 (d + 2 * c')
    refine ⟨max N l0, fun l hl => ?_⟩
    have hlN : N ≤ l := le_trans (le_max_left _ _) hl
    have hll0 : l0 ≤ l := le_trans (le_max_right _ _) hl
    have hev := hN l hlN
    -- parameters
    have hMl : (0 : ℝ) < M l := by exact_mod_cast hM l
    have hT : (0 : ℝ) < ((T l : ℝ) + 1) ^ 2 := by positivity
    have hγ0 : 0 < c / ((T l : ℝ) + 1) ^ 2 := div_pos hc hT
    have hexp : (c / ((T l : ℝ) + 1) ^ 2) * ((M l * (T l + 1) ^ 2 * l : ℕ) : ℝ) / (M l : ℝ) = c * l := by
      push_cast
      field_simp
    have h1 := part1 (hM l) (Pj l) (G l) (c / ((T l : ℝ) + 1) ^ 2) (M l * (T l + 1) ^ 2 * l) (ψ l)
      (hP l) (hG l) hγ0 (hγM l) (hpsd l) (hψ l)
    rw [hexp] at h1
    obtain ⟨h1a, h1b, h1c⟩ := h1
    set E : ℝ := Real.exp (-(c * l)) with hE
    set pa := pAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l) with hpa
    have hpl : (0 : ℝ) < p l := by exact_mod_cast hp0 l
    have hpa_low : 1 / (p l : ℝ) ≤ pa := hl0 l hll0
    have hpa0 : 0 < pa := lt_of_lt_of_le (by positivity) hpa_low
    set B : ℝ := (p l : ℝ) * E with hB
    have hBle : B * ((l : ℝ) + 1) ^ (2 * c') < 1 := by
      have hpl' : (p l : ℝ) ≤ C * ((l : ℝ) + 1) ^ d :=
        le_trans (by exact_mod_cast hP' l) (hC l)
      calc B * ((l : ℝ) + 1) ^ (2 * c') = (p l : ℝ) * ((l : ℝ) + 1) ^ (2 * c') * E := by rw [hB]; ring
        _ ≤ (C * ((l : ℝ) + 1) ^ d) * ((l : ℝ) + 1) ^ (2 * c') * E := by gcongr
        _ = C * ((l : ℝ) + 1) ^ (d + 2 * c') * Real.exp (-(c * l)) := by rw [pow_add]; ring
        _ < 1 := hev
    have hB0 : 0 ≤ B := by positivity
    have hone : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ (2 * c') := one_le_pow₀ (by linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)])
    have hB1 : B < 1 := by nlinarith
    -- Gψ ≠ 0
    have hGψ : act (G l) (ψ l) ≠ 0 := by
      intro hz
      rw [hz] at h1a
      simp at h1a
      have : 1 / (p l : ℝ) ≤ E := hpa_low.trans (h1a.trans h1b)
      have : 1 ≤ B := by
        rw [hB]
        calc (1 : ℝ) = (p l : ℝ) * (1 / (p l : ℝ)) := by field_simp
          _ ≤ (p l : ℝ) * E := by gcongr
      linarith
    have hfl : (h l) = ‖act (G l) (ψ l)‖⁻¹ • act (G l) (ψ l) := by simp only [h, if_pos hGψ]
    have h2 := h1c hGψ
    rw [← hfl] at h2
    have h3 : E / pa ≤ B := by
      rw [div_le_iff₀ hpa0, hB]
      have : 1 ≤ pa * p l := by
        have := mul_le_mul_of_nonneg_right hpa_low hpl.le
        rwa [one_div, inv_mul_cancel₀ hpl.ne'] at this
      have hE0 : 0 ≤ E := (Real.exp_pos _).le
      nlinarith
    set f : ℝ := (1 / 2 : ℝ) * WildeQIT.traceNorm (rhoAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l) - proj (h l)) with hf
    have hf0 : 0 ≤ f := by
      have := traceNorm_nonneg (rhoAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l) - proj (h l))
      positivity
    have hf2 : f ^ 2 ≤ B := by
      have hs := h2.trans (Real.sqrt_le_sqrt h3)
      calc f ^ 2 ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ hf0 hs 2
        _ = B := Real.sq_sqrt hB0
    have hpos : (0 : ℝ) < ((l : ℝ) + 1) ^ c' := by positivity
    rw [lt_div_iff₀ hpos]
    have : (f * ((l : ℝ) + 1) ^ c') ^ 2 < 1 := by
      calc (f * ((l : ℝ) + 1) ^ c') ^ 2 = f ^ 2 * ((l : ℝ) + 1) ^ (2 * c') := by rw [mul_pow, ← pow_mul, mul_comm c']
        _ ≤ B * ((l : ℝ) + 1) ^ (2 * c') := by gcongr
        _ < 1 := hBle
    nlinarith [sq_nonneg (f * ((l : ℝ) + 1) ^ c' - 1), mul_nonneg hf0 hpos.le]

end Helpers

open QuantumLeash QAlgorithms TightPQRepetition.Main

theorem solution :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) (Pj : Fin M → Mat ι) (G : Mat ι) (γ : ℝ)
        (r : ℕ) (ψ : EuclideanSpace ℂ ι),
        1 ≤ M → (∀ j, (Pj j).IsHermitian ∧ Pj j * Pj j = Pj j) → IsKerProj (∑ j, Pj j) G →
        0 < γ → γ ≤ M → ((∑ j, Pj j) - (γ : ℂ) • (1 - G)).PosSemidef → IsState ψ →
        pAcc Pj r ψ - ‖act G ψ‖ ^ 2 ≤ (1 - γ / M) ^ r ∧
        (1 - γ / M) ^ r ≤ Real.exp (-(γ * r / M)) ∧
        (act G ψ ≠ 0 →
          (1 / 2 : ℝ) * WildeQIT.traceNorm (rhoAcc Pj r ψ - proj (‖act G ψ‖⁻¹ • act G ψ)) ≤
            Real.sqrt (Real.exp (-(γ * r / M)) / pAcc Pj r ψ))) ∧
    (∀ (ι : ℕ → Type) [∀ l, Fintype (ι l)] [∀ l, DecidableEq (ι l)] (M T : ℕ → ℕ)
        (Pj : (l : ℕ) → Fin (M l) → Mat (ι l)) (G : (l : ℕ) → Mat (ι l)) (c : ℝ)
        (ψ : (l : ℕ) → EuclideanSpace ℂ (ι l)) (p : ℕ → ℕ),
        0 < c → (∀ l, 1 ≤ M l) → (∀ l j, (Pj l j).IsHermitian ∧ Pj l j * Pj l j = Pj l j) →
        (∀ l, IsKerProj (∑ j, Pj l j) (G l)) → (∀ l, G l ≠ 0) →
        (∀ l, c / ((T l : ℝ) + 1) ^ 2 ≤ M l) →
        (∀ l, ((∑ j, Pj l j) - ((c / ((T l : ℝ) + 1) ^ 2 : ℝ) : ℂ) • (1 - G l)).PosSemidef) →
        (∀ l, IsState (ψ l)) → PolyBound p → (∀ l, 0 < p l) →
        (∃ l0 : ℕ, ∀ l, l0 ≤ l → 1 / (p l : ℝ) ≤ pAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l)) →
        ∃ h : (l : ℕ) → EuclideanSpace ℂ (ι l), (∀ l, IsState (h l) ∧ act (G l) (h l) = h l) ∧
          Negligible fun l => (1 / 2 : ℝ) *
            WildeQIT.traceNorm (rhoAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l) - proj (h l))) := by
  refine ⟨?_, ?_⟩
  · intro ι _ _ M Pj G γ r ψ hM hP hG hγ0 hγM hpsd hψ
    exact part1 hM Pj G γ r ψ hP hG hγ0 hγM hpsd hψ
  · intro ι _ _ M T Pj G c ψ p hc hM hP hG hG0 hγM hpsd hψ hpoly hp0 hlow
    exact part2 ι M T Pj G c ψ p hc hM hP hG hG0 hγM hpsd hψ hpoly hp0 hlow
