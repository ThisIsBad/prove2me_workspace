import Mathlib
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_DeFinettiSDP_Hierarchy_Conditional
import Definitions.Def_WildeQIT_IsDensityOperator

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
open WildeQIT (IsDensityOperator traceNorm)
open DeFinettiSDP.Hierarchy

/-! ### Part 1: Basic spectral, trace, and PSD helpers -/

lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2

lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2

lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem

lemma posSemidef_eq_sqrt_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]

lemma posSemidef_diagonal_ofReal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  have h : Matrix.diagonal (fun i => (d i : ℂ)) =
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))ᴴ *
        Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd i)]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma posSemidef_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ =
      (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ)ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma posSemidef_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ) =
      (CFC.sqrt D * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma conj_mul_self_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hr, by simp⟩

lemma posSemidef_dotProduct_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (v : n → ℂ) :
    0 ≤ star v ⬝ᵥ (M *ᵥ v) := by
  have h := hM.2 (Finsupp.equivFunOnFinite.symm v)
  have heq : (Finsupp.equivFunOnFinite.symm v).sum
      (fun i xi => (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * M i j * xj) =
      star v ⬝ᵥ (M *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change star (v i) * M i j * v j = star (v i) * (M i j * v j)
    ring
  rwa [← heq]

lemma posSemidef_of_dotProduct_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hH : M.IsHermitian) (h : ∀ v : n → ℂ, 0 ≤ star v ⬝ᵥ (M *ᵥ v)) :
    M.PosSemidef := by
  refine ⟨hH, fun x => ?_⟩
  have heq : x.sum (fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (x : n → ℂ) ⬝ᵥ (M *ᵥ (x : n → ℂ)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact h x

lemma posSemidef_diag_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) : 0 ≤ (M i i).re := by
  have h := hM.2 (Finsupp.single i 1)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [star_one, one_mul, mul_one] at h
  exact (Complex.le_def.mp h).1

lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]

lemma trace_mul_posSemidef_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hA
  have h2 := posSemidef_eq_sqrt_conjTranspose_mul hB
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have htr : Matrix.trace (A * B) = Matrix.trace ((T * Sᴴ)ᴴ * (T * Sᴴ)) := by
    rw [h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Matrix.trace (Sᴴ * S * (Tᴴ * T))
        = Matrix.trace (Sᴴ * (S * (Tᴴ * T))) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((S * (Tᴴ * T)) * Sᴴ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * Tᴴ * (T * Sᴴ)) := by simp only [Matrix.mul_assoc]
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self (T * Sᴴ)
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => posSemidef_diag_re_nonneg hpsd i

lemma traceNorm_eq_sum_abs_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  let U := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let P : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hspec : A = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := spectral_decomp hA
  have hP_psd : P.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal (fun i => |hA.eigenvalues i|)
      (fun i => abs_nonneg _))
  have hP_sq : P * P = Aᴴ * A := by
    rw [hA.eq, hspec]
    dsimp only [P, D]
    calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.mul_one,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, abs_mul_abs_self]
          · simp [Matrix.diagonal_apply_ne _ hij]
      _ = ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hsqrt : CFC.sqrt (Aᴴ * A) = P := by
    have hP0 : (0 : Matrix n n ℂ) ≤ P := Matrix.nonneg_iff_posSemidef.mpr hP_psd
    have hM0 : (0 : Matrix n n ℂ) ≤ Aᴴ * A :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
    exact (CFC.sqrt_eq_iff (Aᴴ * A) P hM0 hP0).mpr hP_sq
  unfold traceNorm
  rw [hsqrt, trace_conj_unitary, Matrix.trace_diagonal, Complex.re_sum]
  simp

/-! ### Trace-norm toolkit -/

lemma sum_norm_sq_eq {n : Type} [Fintype n] (v : n → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, conj_mul_self_eq_norm_sq]
  push_cast; rfl

lemma sum_norm_sq_mulVec {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (v : n → ℂ) :
    ((∑ i, ‖(M *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [sum_norm_sq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

lemma contr_of_isometry {n : Type} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : Sᴴ * S = 1) (v : n → ℂ) :
    ∑ i, ‖(S *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have h := sum_norm_sq_mulVec S v
  rw [hS, Matrix.one_mulVec, ← sum_norm_sq_eq] at h
  exact_mod_cast h

lemma re_sum_mul_le {n : Type} [Fintype n] (x y : n → ℂ) :
    (∑ i, x i * y i).re ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
  calc (∑ i, x i * y i).re ≤ ‖∑ i, x i * y i‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖x i * y i‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖y i‖ := by simp
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma traceNorm_eq_sum_sqrt {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    traceNorm M = ∑ i, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i) := by
  set hQ := Matrix.posSemidef_conjTranspose_mul_self M
  set U := hQ.isHermitian.eigenvectorUnitary
  set μ := hQ.isHermitian.eigenvalues
  have hμ : ∀ i, 0 ≤ μ i := hQ.eigenvalues_nonneg
  have hspec : Mᴴ * M = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (μ i : ℂ)) *
    (U : Matrix n n ℂ)ᴴ := spectral_decomp hQ.isHermitian
  let P : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hP_psd : P.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal _ (fun i => Real.sqrt_nonneg _))
  have hP_sq : P * P = Mᴴ * M := by
    rw [hspec]
    dsimp only [P]
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 3; ext i
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ i)]
  have hsqrt : CFC.sqrt (Mᴴ * M) = P :=
    (CFC.sqrt_eq_iff (Mᴴ * M) P (Matrix.nonneg_iff_posSemidef.mpr hQ)
      (Matrix.nonneg_iff_posSemidef.mpr hP_psd)).mpr hP_sq
  unfold traceNorm
  rw [hsqrt, trace_conj_unitary, Matrix.trace_diagonal, Complex.re_sum]
  simp

/-- Hölder: `Re Tr(G M) ≤ c ‖M‖₁` when `‖G v‖ ≤ c ‖v‖`. -/
lemma re_trace_mul_le {n : Type} [Fintype n] [DecidableEq n] (G M : Matrix n n ℂ) (c : ℝ)
    (hc : 0 ≤ c)
    (hG : ∀ v : n → ℂ, ∑ i, ‖(G *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖v i‖ ^ 2) :
    (Matrix.trace (G * M)).re ≤ c * traceNorm M := by
  rw [traceNorm_eq_sum_sqrt, Finset.mul_sum]
  set hQ := Matrix.posSemidef_conjTranspose_mul_self M
  set U := hQ.isHermitian.eigenvectorUnitary with hU
  set μ := hQ.isHermitian.eigenvalues with hμdef
  let u : n → n → ℂ := fun i a => (U : Matrix n n ℂ) a i
  have hu1 : ∀ i, ∑ a, ‖u i a‖ ^ 2 = 1 := by
    intro i
    have h := congrFun (congrFun (unitary_conjTranspose_mul U) i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, conj_mul_self_eq_norm_sq] at h
    exact_mod_cast h
  have hMu : ∀ i, ∑ a, ‖(M *ᵥ u i) a‖ ^ 2 = μ i := by
    intro i
    have h := sum_norm_sq_mulVec M (u i)
    have h2 : (Mᴴ * M) *ᵥ (u i) = (μ i : ℂ) • u i := by
      have := hQ.isHermitian.mulVec_eigenvectorBasis i
      ext a
      have h3 := congrFun this a
      simpa [u, hU, hμdef, Matrix.IsHermitian.eigenvectorUnitary_apply] using h3
    rw [h2, dotProduct_smul, ← sum_norm_sq_eq, hu1, smul_eq_mul, Complex.ofReal_one, mul_one] at h
    exact_mod_cast h
  have htr : Matrix.trace (G * M) = ∑ i, ∑ a, star (u i a) * (G *ᵥ (M *ᵥ u i)) a := by
    have : Matrix.trace (G * M) =
        Matrix.trace ((U : Matrix n n ℂ)ᴴ * ((G * M) * (U : Matrix n n ℂ))) := by
      rw [Matrix.trace_mul_comm (U : Matrix n n ℂ)ᴴ, Matrix.mul_assoc (G * M),
        unitary_mul_conjTranspose, Matrix.mul_one]
    rw [this, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [htr, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (re_sum_mul_le _ _).trans ?_
  have h1 : ∑ a, ‖star (u i a)‖ ^ 2 = 1 := by simpa using hu1 i
  rw [h1, Real.sqrt_one, one_mul]
  calc Real.sqrt (∑ a, ‖(G *ᵥ (M *ᵥ u i)) a‖ ^ 2) ≤ Real.sqrt (c ^ 2 * μ i) := by
        apply Real.sqrt_le_sqrt; rw [← hMu i]; exact hG _
    _ = c * Real.sqrt (μ i) := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma re_trace_isometry_le {n : Type} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : Sᴴ * S = 1) (M : Matrix n n ℂ) :
    (Matrix.trace (S * M)).re ≤ traceNorm M := by
  have := re_trace_mul_le S M 1 zero_le_one (fun v => by rw [contr_of_isometry hS]; simp)
  simpa using this

/-- The sign of a Hermitian matrix attains the trace norm. -/
lemma exists_sign {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ S : Matrix n n ℂ, Sᴴ = S ∧ Sᴴ * S = 1 ∧ (Matrix.trace (S * A)).re = traceNorm A := by
  let U := hA.eigenvectorUnitary
  let s : n → ℝ := fun i => if 0 ≤ hA.eigenvalues i then 1 else -1
  let S : Matrix n n ℂ := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) *
    (U : Matrix n n ℂ)ᴴ
  have hSh : Sᴴ = S := by
    dsimp only [S]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3; ext i; simp
  have hmul : ∀ e : n → ℂ, S * ((U : Matrix n n ℂ) * Matrix.diagonal e * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ) * e i) * (U : Matrix n n ℂ)ᴴ := by
    intro e
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (s i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal e) * (U : Matrix n n ℂ)ᴴ := by
          dsimp only [S]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  refine ⟨S, hSh, ?_, ?_⟩
  · rw [hSh]
    have h := hmul (fun i => (s i : ℂ))
    change S * S = _ at h
    rw [h]
    have : (fun i => (s i : ℂ) * (s i : ℂ)) = fun _ => 1 := by
      ext i; dsimp only [s]; split_ifs <;> simp
    rw [this, Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose]
  · rw [traceNorm_eq_sum_abs_eigenvalues hA]
    conv_lhs => rw [spectral_decomp hA]
    rw [hmul, trace_conj_unitary, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    dsimp only [s]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring

lemma traceNorm_nonneg {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    0 ≤ traceNorm M := by
  rw [traceNorm_eq_sum_sqrt]; exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

lemma traceNorm_add_le {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨S, _, hS, h⟩ := exists_sign (hA.add hB)
  rw [← h, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (re_trace_isometry_le hS A) (re_trace_isometry_le hS B)

lemma isHermitian_sum {ι n : Type} [Fintype n] (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl hf

lemma traceNorm_sum_le {ι n : Type} [Fintype n] [DecidableEq n] (s : Finset ι)
    (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  obtain ⟨S, _, hS, h⟩ := exists_sign (isHermitian_sum s f hf)
  rw [← h, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => re_trace_isometry_le hS _

lemma trace_im_zero {n : Type} [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (Matrix.trace A).im = 0 := by
  have h : star (Matrix.trace A) = Matrix.trace A := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  exact Complex.conj_eq_iff_im.mp h

lemma traceNorm_sub_le {n : Type} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    traceNorm (P - Q) ≤ P.trace.re + Q.trace.re := by
  obtain ⟨S, hSh, hS, h⟩ := exists_sign (hP.isHermitian.sub hQ.isHermitian)
  have hp1 : ((1 - S)).PosSemidef := by
    have : (1 - S) = ((1/2 : ℝ) : ℂ) • ((1 - S)ᴴ * (1 - S)) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hS, hSh]
      simp only [Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    rw [this]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (ofReal_nonneg_complex (by norm_num))
  have hp2 : ((1 + S)).PosSemidef := by
    have : (1 + S) = ((1/2 : ℝ) : ℂ) • ((1 + S)ᴴ * (1 + S)) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, hS, hSh]
      simp only [Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    rw [this]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (ofReal_nonneg_complex (by norm_num))
  have e1 := trace_mul_posSemidef_re_nonneg hp1 hP
  have e2 := trace_mul_posSemidef_re_nonneg hp2 hQ
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at e1
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re] at e2
  rw [← h, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- Jordan decomposition. -/
lemma exists_jordan {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    ∃ P Q : Matrix n n ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ A = P - Q ∧
      P.trace.re + Q.trace.re = traceNorm A := by
  let U := hA.eigenvectorUnitary
  refine ⟨(U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((max (hA.eigenvalues i) 0 : ℝ) : ℂ)) *
      (U : Matrix n n ℂ)ᴴ,
    (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((max (-hA.eigenvalues i) 0 : ℝ) : ℂ)) *
      (U : Matrix n n ℂ)ᴴ,
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal _ fun i => le_max_right _ _),
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal _ fun i => le_max_right _ _), ?_, ?_⟩
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    conv_lhs => rw [spectral_decomp hA]
    congr 3; ext i
    rw [← Complex.ofReal_sub]
    congr 1
    rcases le_total 0 (hA.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [trace_conj_unitary, trace_conj_unitary, Matrix.trace_diagonal, Matrix.trace_diagonal,
      Complex.re_sum, Complex.re_sum, traceNorm_eq_sum_abs_eigenvalues hA,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_re]
    rcases le_total 0 (hA.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

/-- Trace norm of a block diagonal matrix. -/
lemma traceNorm_blockDiagonal_ge {n o : Type} [Fintype n] [DecidableEq n] [Fintype o]
    [DecidableEq o] (X : o → Matrix n n ℂ) (hX : ∀ z, (X z).IsHermitian) :
    ∑ z, traceNorm (X z) ≤ traceNorm (Matrix.blockDiagonal X) := by
  choose S hSh hS h using fun z => exists_sign (hX z)
  have h1 : (Matrix.blockDiagonal S)ᴴ * Matrix.blockDiagonal S = 1 := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    simp_rw [hS]
    exact Matrix.blockDiagonal_one
  have h2 := re_trace_isometry_le h1 (Matrix.blockDiagonal X)
  rw [← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal, Complex.re_sum] at h2
  simpa only [h] using h2

lemma posSemidef_blockDiagonal {n o : Type} [Fintype n] [DecidableEq n] [Fintype o]
    [DecidableEq o] (X : o → Matrix n n ℂ) (hX : ∀ z, (X z).PosSemidef) :
    (Matrix.blockDiagonal X).PosSemidef := by
  have : Matrix.blockDiagonal X = (Matrix.blockDiagonal fun z => CFC.sqrt (X z))ᴴ *
      Matrix.blockDiagonal fun z => CFC.sqrt (X z) := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    congr 1; ext1 z
    exact posSemidef_eq_sqrt_conjTranspose_mul (hX z)
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma traceNorm_blockDiagonal_le {n o : Type} [Fintype n] [DecidableEq n] [Fintype o]
    [DecidableEq o] (X : o → Matrix n n ℂ) (hX : ∀ z, (X z).IsHermitian) :
    traceNorm (Matrix.blockDiagonal X) ≤ ∑ z, traceNorm (X z) := by
  choose P Q hP hQ h1 h2 using fun z => exists_jordan (hX z)
  have : Matrix.blockDiagonal X = Matrix.blockDiagonal P - Matrix.blockDiagonal Q := by
    rw [← Matrix.blockDiagonal_sub]; congr 1; ext1 z; exact h1 z
  rw [this]
  refine (traceNorm_sub_le (posSemidef_blockDiagonal P hP) (posSemidef_blockDiagonal Q hQ)).trans ?_
  rw [Matrix.trace_blockDiagonal, Matrix.trace_blockDiagonal, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun z _ => (h2 z).le

lemma traceNorm_smul_real {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    traceNorm ((c : ℂ) • A) ≤ c * traceNorm A := by
  have hH : ((c : ℂ) • A).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, hA.eq]; simp
  obtain ⟨S, _, hS, h⟩ := exists_sign hH
  rw [← h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (re_trace_isometry_le hS A) hc

/-! ### Entropy and the quantum Pinsker inequality -/

lemma log_quad (u : ℝ) (hu : 0 < u) :
    3 * (u - 1) ^ 2 ≤ 2 * (u + 2) * (u * Real.log u - u + 1) := by
  let ψ : ℝ → ℝ := fun x => (x + 1) * Real.log x - 2 * (x - 1)
  let φ : ℝ → ℝ := fun x => 2 * (x + 2) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
  have hψ' : ∀ x : ℝ, 0 < x → HasDerivAt ψ (Real.log x + x⁻¹ - 1) x := by
    intro x hx
    have h := (((hasDerivAt_id x).add_const 1).mul (Real.hasDerivAt_log hx.ne')).sub
      (((hasDerivAt_id x).sub_const 1).const_mul 2)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hφ' : ∀ x : ℝ, 0 < x → HasDerivAt φ (4 * ψ x) x := by
    intro x hx
    have h1 := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne'))
    have h2 := (h1.sub (hasDerivAt_id x)).add_const 1
    have h3 := (((hasDerivAt_id x).add_const 2).const_mul 2).mul h2
    have h4 := ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 3)
    have h := h3.sub h4
    refine h.congr_deriv ?_
    simp only [ψ, id, Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring
  have hψmono : MonotoneOn ψ (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (hψ' x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun x hx => (hψ' x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro x hx
      rw [(hψ' x hx).deriv]
      have := Real.one_sub_inv_le_log_of_pos hx
      linarith
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hmain : 0 ≤ φ u := by
    rcases le_total 1 u with h | h
    · have hm : MonotoneOn φ (Set.Icc 1 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 u)
        · exact fun x hx => (hφ' x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          exact fun x hx => (hφ' x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro x hx
          have hx0 : 0 < x := by linarith [hx.1]
          rw [(hφ' x hx0).deriv]
          have := hψmono (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hx0) hx.1.le
          linarith
      have := hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      linarith
    · have hm : AntitoneOn φ (Set.Icc u 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u 1)
        · exact fun x hx => (hφ' x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          exact fun x hx => (hφ' x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro x hx
          have hx0 : 0 < x := by linarith [hx.1]
          rw [(hφ' x hx0).deriv]
          have := hψmono (Set.mem_Ioi.mpr hx0) (Set.mem_Ioi.mpr one_pos) hx.2.le
          linarith
      have := hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      linarith
  simp only [φ] at hmain
  linarith

lemma log_quad' (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    3 * (p - q) ^ 2 ≤ 2 * (p + 2 * q) * (p * Real.log p - p * Real.log q - p + q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp; nlinarith [sq_nonneg q]
  · have h := log_quad (p / q) (by positivity)
    rw [Real.log_div hp.ne' hq.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg q)
    have e1 : q ^ 2 * (3 * (p / q - 1) ^ 2) = 3 * (p - q) ^ 2 := by field_simp
    have e2 : q ^ 2 * (2 * (p / q + 2) * (p / q * (Real.log p - Real.log q) - p / q + 1)) =
        2 * (p + 2 * q) * (p * Real.log p - p * Real.log q - p + q) := by field_simp
    rw [e1, e2] at h2
    exact h2

lemma unitary_col_sum {n : Type} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ}
    (hT : Tᴴ * T = 1) (j : n) : ∑ i, ‖T i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hT j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def, conj_mul_self_eq_norm_sq] at h
  exact_mod_cast h

lemma unitary_row_sum {n : Type} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ}
    (hT : Tᴴ * T = 1) (i : n) : ∑ j, ‖T i j‖ ^ 2 = 1 := by
  have h2 : T * Tᴴ = 1 := mul_eq_one_comm.mp hT
  have h := congrFun (congrFun h2 i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def] at h
  have h3 : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, conj_mul_self_eq_norm_sq]
  simp only [h3] at h
  exact_mod_cast h

/-- Quantum Pinsker inequality, in spectral form. -/
lemma pinsker {n : Type} [Fintype n] [DecidableEq n] (U V S : Matrix n n ℂ) (a b : n → ℝ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hS : Sᴴ * S = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1)
    (hsupp : ∀ i j, b j = 0 → a i * ‖(Uᴴ * V) i j‖ ^ 2 = 0) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t = (Matrix.trace (S * (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ -
      V * Matrix.diagonal (fun i => (b i : ℂ)) * Vᴴ))).re) :
    1 / 2 * t ^ 2 ≤ ∑ i, a i * Real.log (a i) -
      ∑ j, (∑ i, a i * ‖(Uᴴ * V) i j‖ ^ 2) * Real.log (b j) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  set W := Uᴴ * V with hW
  set T := Vᴴ * S * U with hT
  have hWu : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU', Matrix.mul_one, hV]
  have hTu : Tᴴ * T = 1 := by
    rw [hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * (Sᴴ * V) * (Vᴴ * S * U) = Uᴴ * (Sᴴ * (V * Vᴴ) * S) * U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV', Matrix.mul_one, hS, Matrix.mul_one, hU]
  have htr : Matrix.trace (S * (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ -
      V * Matrix.diagonal (fun i => (b i : ℂ)) * Vᴴ)) =
      ∑ x : n × n, T x.2 x.1 * (((a x.1 - b x.2 : ℝ) : ℂ) * W x.1 x.2) := by
    have e1 : Matrix.trace (S * (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ -
        V * Matrix.diagonal (fun i => (b i : ℂ)) * Vᴴ)) =
        Matrix.trace (T * (Matrix.diagonal (fun i => (a i : ℂ)) * W -
          W * Matrix.diagonal (fun i => (b i : ℂ)))) := by
      have : T * (Matrix.diagonal (fun i => (a i : ℂ)) * W - W * Matrix.diagonal (fun i => (b i : ℂ)))
          = Vᴴ * (S * (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ -
              (U * Uᴴ) * V * Matrix.diagonal (fun i => (b i : ℂ))* Vᴴ)) * V := by
        rw [hT, hW]
        calc _ = Vᴴ * S * U * (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * V) -
              Uᴴ * V * Matrix.diagonal (fun i => (b i : ℂ)) * (Vᴴ * V)) := by
              rw [hV, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [this, hU', Matrix.one_mul, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hV', Matrix.one_mul]
    rw [e1, Matrix.trace, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast; ring
  let D : n × n → ℝ := fun x => ‖W x.1 x.2‖ ^ 2 *
    (a x.1 * Real.log (a x.1) - a x.1 * Real.log (b x.2) - a x.1 + b x.2)
  let X : n × n → ℝ := fun x => ‖T x.2 x.1‖ * Real.sqrt ((a x.1 + 2 * b x.2) / 3)
  let Y : n × n → ℝ := fun x => ‖W x.1 x.2‖ * (|a x.1 - b x.2| / Real.sqrt ((a x.1 + 2 * b x.2) / 3))
  have h1 : t ≤ ∑ x, X x * Y x := by
    rw [ht, htr]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [X, Y]
    rcases (by linarith [ha x.1, hb x.2] : 0 ≤ a x.1 + 2 * b x.2).eq_or_lt with h | h
    · have h1 : a x.1 = 0 := by linarith [ha x.1, hb x.2]
      have h2 : b x.2 = 0 := by linarith [ha x.1, hb x.2]
      rw [h1, h2]; simp
    · have : Real.sqrt ((a x.1 + 2 * b x.2) / 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [mul_mul_mul_comm, mul_div_cancel₀ _ this]; exact le_of_eq (by ring)
  have h2 : ∑ x, X x ^ 2 = 1 := by
    have : ∀ x : n × n, X x ^ 2 = ‖T x.2 x.1‖ ^ 2 * a x.1 / 3 + 2 * (‖T x.2 x.1‖ ^ 2 * b x.2) / 3 := by
      intro x
      dsimp only [X]
      rw [mul_pow, Real.sq_sqrt (by linarith [ha x.1, hb x.2])]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    simp only [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [unitary_col_sum hTu, unitary_row_sum hTu, one_mul, ha1, hb1]
    norm_num
  have h3 : ∑ x, Y x ^ 2 ≤ 2 * ∑ x, D x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    dsimp only [Y, D]
    rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt (by linarith [ha x.1, hb x.2])]
    rcases (hb x.2).eq_or_lt with h | h
    · have h0 := hsupp x.1 x.2 h.symm
      rw [← h]
      rcases mul_eq_zero.mp h0 with h' | h'
      · rw [h']; simp
      · rw [h']; simp
    · have h4 := log_quad' (a x.1) (b x.2) (ha _) h
      have hpos : 0 < (a x.1 + 2 * b x.2) / 3 := by linarith [ha x.1]
      have h5 : (a x.1 - b x.2) ^ 2 / ((a x.1 + 2 * b x.2) / 3) ≤
          2 * (a x.1 * Real.log (a x.1) - a x.1 * Real.log (b x.2) - a x.1 + b x.2) := by
        rw [div_le_iff₀ hpos]; linarith
      calc _ ≤ ‖W x.1 x.2‖ ^ 2 * (2 * (a x.1 * Real.log (a x.1) - a x.1 * Real.log (b x.2)
              - a x.1 + b x.2)) := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
        _ = _ := by ring
  have h4 : ∑ x, D x = ∑ i, a i * Real.log (a i) -
      ∑ j, (∑ i, a i * ‖W i j‖ ^ 2) * Real.log (b j) := by
    have e : ∀ x : n × n, D x = ‖W x.1 x.2‖ ^ 2 * (a x.1 * Real.log (a x.1) - a x.1)
        - (a x.1 * ‖W x.1 x.2‖ ^ 2) * Real.log (b x.2) + ‖W x.1 x.2‖ ^ 2 * b x.2 := by
      intro x; dsimp only [D]; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    simp only [← Finset.sum_mul]
    simp only [unitary_col_sum hWu, unitary_row_sum hWu, one_mul, Finset.sum_sub_distrib, ha1, hb1]
    ring
  have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X Y
  have h6 : t ^ 2 ≤ (∑ x, X x * Y x) ^ 2 := pow_le_pow_left₀ ht0 h1 2
  rw [h2, one_mul] at h5
  rw [← h4]
  linarith

/-- von Neumann entropy in nats (junk value `0` on non-Hermitian matrices). -/
noncomputable def Hent {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  open Classical in
  if h : A.IsHermitian then - ∑ i, h.eigenvalues i * Real.log (h.eigenvalues i) else 0

lemma density_eig {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : IsDensityOperator A) : ∑ i, hA.1.isHermitian.eigenvalues i = 1 := by
  have h := hA.1.isHermitian.trace_eq_sum_eigenvalues
  have h2 := h.symm.trans hA.2
  exact Complex.ofReal_injective (by push_cast; exact h2)

lemma Hent_nonneg {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : IsDensityOperator A) : 0 ≤ Hent A := by
  rw [Hent, dif_pos hA.1.isHermitian, neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  have h0 := hA.1.eigenvalues_nonneg i
  refine mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 ?_)
  rw [← density_eig hA]
  exact Finset.single_le_sum (fun j _ => hA.1.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma Hent_le {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : IsDensityOperator A) : Hent A ≤ Real.log (Fintype.card n) := by
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := density_eig hA
    simp at this
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [Hent, dif_pos hA.1.isHermitian]
  set a := hA.1.isHermitian.eigenvalues
  have h : ∀ i, -(a i * Real.log (a i)) ≤ a i * Real.log (Fintype.card n) +
      (1 / (Fintype.card n : ℝ) - a i) := by
    intro i
    have h0 : 0 ≤ a i := hA.1.eigenvalues_nonneg i
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (Fintype.card n * a i) by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
        Real.log_mul hc.ne' h.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have h3 : a i * (1 / (Fintype.card n * a i) - 1) = 1 / (Fintype.card n : ℝ) - a i := by
        field_simp
      rw [h3] at h2
      linarith
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, density_eig hA]
  simp

lemma diag_conj_eq {n : Type} [Fintype n] [DecidableEq n] (U V : Matrix n n ℂ) (a : n → ℝ) (j : n) :
    ((Vᴴ * (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) * V) j j) =
      ((∑ i, a i * ‖(Uᴴ * V) i j‖ ^ 2 : ℝ) : ℂ) := by
  have : Vᴴ * (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) * V =
      (Uᴴ * V)ᴴ * (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * V)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [this, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply, Complex.star_def]
  have := conj_mul_self_eq_norm_sq ((Uᴴ * V) i j)
  push_cast at this
  rw [← this]; ring

/-- Strong concavity of the entropy with respect to the trace norm (Holevo + Pinsker). -/
lemma holevo {n o : Type} [Fintype n] [DecidableEq n] [Fintype o] (p : o → ℝ)
    (R : o → Matrix n n ℂ) (Rb : Matrix n n ℂ) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hR : ∀ z, p z ≠ 0 → IsDensityOperator (R z)) (hRb : IsDensityOperator Rb)
    (hsum : Rb = ∑ z, (p z : ℂ) • R z) :
    1 / 2 * ∑ z, p z * traceNorm (R z - Rb) ^ 2 ≤ Hent Rb - ∑ z, p z * Hent (R z) := by
  set V := (hRb.1.isHermitian.eigenvectorUnitary : Matrix n n ℂ) with hVdef
  set b := hRb.1.isHermitian.eigenvalues with hbdef
  have hV : Vᴴ * V = 1 := unitary_conjTranspose_mul _
  have hspecb : Rb = V * Matrix.diagonal (fun i => (b i : ℂ)) * Vᴴ := spectral_decomp _
  let q : o → n → ℝ := fun z j => ((Vᴴ * R z * V) j j).re
  have hq0 : ∀ z, p z ≠ 0 → ∀ j, 0 ≤ q z j := fun z hz j => by
    have := (hR z hz).1.conjTranspose_mul_mul_same V
    exact posSemidef_diag_re_nonneg this j
  have hqb : ∀ j, ∑ z, p z * q z j = b j := by
    intro j
    have h1 : Vᴴ * Rb * V = Matrix.diagonal (fun i => (b i : ℂ)) := by
      calc _ = (Vᴴ * V) * Matrix.diagonal (fun i => (b i : ℂ)) * (Vᴴ * V) := by
            conv_lhs => rw [hspecb]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    have h2 := congrArg (fun M => (M j j).re) h1
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at h2
    rw [← h2, hsum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  have key : ∀ z, p z * (1 / 2 * traceNorm (R z - Rb) ^ 2) ≤
      p z * (- Hent (R z) - ∑ j, q z j * Real.log (b j)) := by
    intro z
    by_cases hz : p z = 0
    · rw [hz]; simp
    refine mul_le_mul_of_nonneg_left ?_ (hp z)
    have hRz := hR z hz
    set U := (hRz.1.isHermitian.eigenvectorUnitary : Matrix n n ℂ) with hUdef
    set a := hRz.1.isHermitian.eigenvalues with hadef
    have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul _
    have hspeca : R z = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ := spectral_decomp _
    have hqz : ∀ j, q z j = ∑ i, a i * ‖(Uᴴ * V) i j‖ ^ 2 := by
      intro j
      have := diag_conj_eq U V a j
      rw [← hspeca] at this
      dsimp only [q]
      rw [this, Complex.ofReal_re]
    obtain ⟨S, _, hS, hSt⟩ := exists_sign (hRz.1.isHermitian.sub hRb.1.isHermitian)
    have ha0 : ∀ i, 0 ≤ a i := hRz.1.eigenvalues_nonneg
    have hb0 : ∀ i, 0 ≤ b i := hRb.1.eigenvalues_nonneg
    have := pinsker U V S a b hU hV hS ha0 hb0 (density_eig hRz) (density_eig hRb) ?_
      (traceNorm (R z - Rb)) (traceNorm_nonneg _) (by rw [← hspeca, ← hspecb, hSt])
    · refine this.trans (le_of_eq ?_)
      rw [Hent, dif_pos hRz.1.isHermitian, neg_neg]
      simp_rw [hqz]
      rfl
    · intro i j hbj
      have h1 := hqb j
      rw [hbj] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ => by
        by_cases hz' : p z' = 0
        · rw [hz']; simp
        · exact mul_nonneg (hp z') (hq0 z' hz' j))).mp h1 z (Finset.mem_univ z)
      have h3 : q z j = 0 := (mul_eq_zero.mp h2).resolve_left hz
      rw [hqz j] at h3
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (ha0 i) (sq_nonneg _))).mp h3 i (Finset.mem_univ i)
  have hs := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => key z
  have e1 : ∑ z, p z * (1 / 2 * traceNorm (R z - Rb) ^ 2) =
      1 / 2 * ∑ z, p z * traceNorm (R z - Rb) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  have e2 : ∑ z, p z * (- Hent (R z) - ∑ j, q z j * Real.log (b j)) =
      Hent Rb - ∑ z, p z * Hent (R z) := by
    have h1 : Hent Rb = - ∑ j, b j * Real.log (b j) := by rw [Hent, dif_pos hRb.1.isHermitian]
    have h2 : ∑ j, b j * Real.log (b j) = ∑ z, p z * ∑ j, q z j * Real.log (b j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hqb j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h1, h2]
    simp_rw [mul_sub, mul_neg]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  rw [e1, e2] at hs
  exact hs

/-! ### Classical-quantum marginals and the chain rule -/

section CQ
variable {dA t N : ℕ} {ρ : (Fin N → Fin t) → Matrix (Fin dA) (Fin dA) ℂ}

lemma margZ_psd (hpos : ∀ z, (ρ z).PosSemidef) (j : ℕ) (w : Fin j → Fin t) :
    (margZ ρ j w).PosSemidef := by
  unfold margZ
  exact Matrix.posSemidef_sum _ fun z _ => hpos z

lemma margZ_succ {m : ℕ} (hm : m < N) (w : Fin m → Fin t) :
    margZ ρ m w = ∑ z', margZ ρ (m + 1) (Fin.snoc (α := fun _ => Fin t) w z') := by
  unfold margZ
  rw [← Finset.sum_fiberwise _ (fun z : Fin N → Fin t => z ⟨m, hm⟩)]
  refine Finset.sum_congr rfl fun z' _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases h : i.val < m
    · rw [h1 i h]; simp [Fin.snoc, h]
    · have : i = ⟨m, hm⟩ := Fin.ext (by simp; omega)
      subst this
      rw [h2]; simp [Fin.snoc]
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [h i (by omega)]; simp [Fin.snoc, hi]
    · rw [h ⟨m, hm⟩ (by simp)]; simp [Fin.snoc]

lemma pZ_nonneg (hpos : ∀ z, (ρ z).PosSemidef) (j : ℕ) (w : Fin j → Fin t) : 0 ≤ pZ ρ j w := by
  have h := (margZ_psd hpos j w).trace_nonneg
  exact (Complex.le_def.mp h).1

lemma pZ_coe (hpos : ∀ z, (ρ z).PosSemidef) (j : ℕ) (w : Fin j → Fin t) :
    ((pZ ρ j w : ℝ) : ℂ) = (margZ ρ j w).trace := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im, trace_im_zero (margZ_psd hpos j w).isHermitian]

lemma pZ_succ {m : ℕ} (hm : m < N) (w : Fin m → Fin t) :
    pZ ρ m w = ∑ z', pZ ρ (m + 1) (Fin.snoc (α := fun _ => Fin t) w z') := by
  unfold pZ
  rw [margZ_succ hm w, Matrix.trace_sum, Complex.re_sum]

lemma margZ_eq_zero (hpos : ∀ z, (ρ z).PosSemidef) {j : ℕ} {w : Fin j → Fin t}
    (h : pZ ρ j w = 0) : margZ ρ j w = 0 := by
  rw [← (margZ_psd hpos j w).trace_eq_zero_iff, ← pZ_coe hpos, h, Complex.ofReal_zero]

lemma sum_snoc {m : ℕ} (f : (Fin (m + 1) → Fin t) → ℝ) :
    ∑ w, f w = ∑ w : Fin m → Fin t, ∑ z', f (Fin.snoc (α := fun _ => Fin t) w z') := by
  rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) => Fin t)).sum_comp, Fintype.sum_prod_type_right]
  rfl

lemma pZ_sum (htr : ∑ z, Matrix.trace (ρ z) = 1) (m : ℕ) (hm : m ≤ N) :
    ∑ w : Fin m → Fin t, pZ ρ m w = 1 := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    unfold pZ margZ
    rw [Finset.filter_true_of_mem (by intro z _ i h; exact absurd h (Nat.not_lt_zero _)),
      Matrix.trace_sum, htr, Complex.one_re]
  | succ k ih =>
    rw [sum_snoc, ← ih (by omega)]
    exact Finset.sum_congr rfl fun w _ => (pZ_succ (by omega) w).symm

/-- Normalized conditional state. -/
noncomputable def cst (ρ : (Fin N → Fin t) → Matrix (Fin dA) (Fin dA) ℂ) (j : ℕ)
    (w : Fin j → Fin t) : Matrix (Fin dA) (Fin dA) ℂ := (((pZ ρ j w)⁻¹ : ℝ) : ℂ) • margZ ρ j w

lemma cst_herm (hpos : ∀ z, (ρ z).PosSemidef) (j : ℕ) (w : Fin j → Fin t) :
    (cst ρ j w).IsHermitian := by
  unfold cst Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, (margZ_psd hpos j w).isHermitian.eq]; simp

lemma cst_density (hpos : ∀ z, (ρ z).PosSemidef) {j : ℕ} {w : Fin j → Fin t}
    (h : pZ ρ j w ≠ 0) : IsDensityOperator (cst ρ j w) := by
  refine ⟨(margZ_psd hpos j w).smul (ofReal_nonneg_complex (inv_nonneg.mpr (pZ_nonneg hpos j w))), ?_⟩
  unfold cst
  rw [Matrix.trace_smul, ← pZ_coe hpos, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ h,
    Complex.ofReal_one]

/-- Averaged conditional entropy after `m` outcomes. -/
noncomputable def hAvg (ρ : (Fin N → Fin t) → Matrix (Fin dA) (Fin dA) ℂ) (m : ℕ) : ℝ :=
  ∑ w : Fin m → Fin t, pZ ρ m w * Hent (cst ρ m w)

lemma sq_mean_le {o : Type} [Fintype o] (q x : o → ℝ) (hq : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) :
    (∑ z, q z * x z) ^ 2 ≤ ∑ z, q z * x z ^ 2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ∑ z, q z * x z := ⟨_, rfl⟩
  rw [← hμ]
  have h : 0 ≤ ∑ z, q z * (x z - μ) ^ 2 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hq z) (sq_nonneg _)
  have e : ∑ z, q z * (x z - μ) ^ 2 = ∑ z, q z * x z ^ 2 - 2 * μ * ∑ z, q z * x z +
      μ ^ 2 * ∑ z, q z := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e, ← hμ, hq1] at h
  nlinarith

lemma step_w (hpos : ∀ z, (ρ z).PosSemidef) {m : ℕ} (hm : m < N) (w : Fin m → Fin t) :
    pZ ρ m w * traceNorm (condAZ ρ m w - prodAZ ρ m w) ^ 2 ≤
      2 * (pZ ρ m w * Hent (cst ρ m w) -
        ∑ z', pZ ρ (m + 1) (Fin.snoc (α := fun _ => Fin t) w z') *
          Hent (cst ρ (m + 1) (Fin.snoc (α := fun _ => Fin t) w z'))) := by
  set p := pZ ρ m w with hp
  let W : Fin t → Fin (m + 1) → Fin t := fun z' => Fin.snoc (α := fun _ => Fin t) w z'
  have hsum : p = ∑ z', pZ ρ (m + 1) (W z') := pZ_succ hm w
  have hnn : ∀ z', 0 ≤ pZ ρ (m + 1) (W z') := fun z' => pZ_nonneg hpos _ _
  by_cases h0 : p = 0
  · have h1 : ∀ z', pZ ρ (m + 1) (W z') = 0 := by
      intro z'
      rw [h0] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hnn z).mp hsum.symm z' (Finset.mem_univ _)
    rw [h0]
    have : ∑ z', pZ ρ (m + 1) (W z') * Hent (cst ρ (m + 1) (W z')) = 0 :=
      Finset.sum_eq_zero fun z' _ => by rw [h1, zero_mul]
    change _ ≤ 2 * (0 * _ - ∑ z', pZ ρ (m + 1) (W z') * Hent (cst ρ (m + 1) (W z')))
    rw [this]; simp
  · have hp0 : 0 < p := lt_of_le_of_ne (pZ_nonneg hpos m w) (Ne.symm h0)
    let q : Fin t → ℝ := fun z' => pZ ρ (m + 1) (W z') / p
    have hq : ∀ z', 0 ≤ q z' := fun z' => div_nonneg (hnn z') hp0.le
    have hq1 : ∑ z', q z' = 1 := by
      simp only [q]; rw [← Finset.sum_div, ← hsum, div_self h0]
    have hblock : ∀ z', (((p⁻¹ : ℝ) : ℂ)) • margZ ρ (m + 1) (W z') =
        (q z' : ℂ) • cst ρ (m + 1) (W z') := by
      intro z'
      by_cases hz : pZ ρ (m + 1) (W z') = 0
      · rw [margZ_eq_zero hpos hz]; simp [cst, margZ_eq_zero hpos hz]
      · unfold cst
        rw [smul_smul, ← Complex.ofReal_mul]
        congr 2
        simp only [q]; field_simp
    have hdiff : condAZ ρ m w - prodAZ ρ m w =
        Matrix.blockDiagonal fun z' => (q z' : ℂ) • (cst ρ (m + 1) (W z') - cst ρ m w) := by
      unfold condAZ prodAZ
      rw [← Matrix.blockDiagonal_sub]
      congr 1; ext1 z'
      rw [Pi.sub_apply, smul_sub, ← hblock]
      congr 1
      · simp [W, hp]
      · simp [cst, q, W, hp]
    have hH : ∀ z', (cst ρ (m + 1) (W z') - cst ρ m w).IsHermitian := fun z' =>
      (cst_herm hpos _ _).sub (cst_herm hpos _ _)
    have h1 : traceNorm (condAZ ρ m w - prodAZ ρ m w) ≤
        ∑ z', q z' * traceNorm (cst ρ (m + 1) (W z') - cst ρ m w) := by
      rw [hdiff]
      refine (traceNorm_blockDiagonal_le _ fun z' => ?_).trans
        (Finset.sum_le_sum fun z' _ => traceNorm_smul_real (hH z') (hq z'))
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, (hH z').eq]; simp
    have h2 : traceNorm (condAZ ρ m w - prodAZ ρ m w) ^ 2 ≤
        ∑ z', q z' * traceNorm (cst ρ (m + 1) (W z') - cst ρ m w) ^ 2 :=
      (pow_le_pow_left₀ (traceNorm_nonneg _) h1 2).trans (sq_mean_le q _ hq hq1)
    have h3 := holevo q (fun z' => cst ρ (m + 1) (W z')) (cst ρ m w) hq hq1
      (fun z' hz' => cst_density hpos (fun h => hz' (by simp only [q]; rw [h, zero_div])))
      (cst_density hpos h0) (by
        rw [← Finset.sum_congr rfl fun z' _ => hblock z', ← Finset.smul_sum, ← margZ_succ hm w]
        rfl)
    have h4 : p * ∑ z', q z' * Hent (cst ρ (m + 1) (W z')) =
        ∑ z', pZ ρ (m + 1) (W z') * Hent (cst ρ (m + 1) (W z')) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ => ?_
      simp only [q]; field_simp
    change _ ≤ 2 * (p * _ - ∑ z', pZ ρ (m + 1) (W z') * Hent (cst ρ (m + 1) (W z')))
    rw [← h4, ← mul_sub]
    calc _ ≤ p * (2 * (Hent (cst ρ m w) - ∑ z', q z' * Hent (cst ρ (m + 1) (W z')))) :=
          mul_le_mul_of_nonneg_left (by linarith) hp0.le
      _ = _ := by ring

lemma step_avg (hpos : ∀ z, (ρ z).PosSemidef) {m : ℕ} (hm : m < N) :
    ∑ w : Fin m → Fin t, pZ ρ m w * traceNorm (condAZ ρ m w - prodAZ ρ m w) ^ 2 ≤
      2 * (hAvg ρ m - hAvg ρ (m + 1)) := by
  refine (Finset.sum_le_sum fun w _ => step_w hpos hm w).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  unfold hAvg
  rw [sum_snoc]

lemma hAvg_nonneg (hpos : ∀ z, (ρ z).PosSemidef) (m : ℕ) : 0 ≤ hAvg ρ m := by
  refine Finset.sum_nonneg fun w _ => ?_
  by_cases h : pZ ρ m w = 0
  · rw [h, zero_mul]
  · exact mul_nonneg (pZ_nonneg hpos m w) (Hent_nonneg (cst_density hpos h))

lemma hAvg_le (hpos : ∀ z, (ρ z).PosSemidef) (htr : ∑ z, Matrix.trace (ρ z) = 1) (m : ℕ)
    (hm : m ≤ N) : hAvg ρ m ≤ Real.log dA := by
  have h1 : hAvg ρ m ≤ ∑ w : Fin m → Fin t, pZ ρ m w * Real.log dA := by
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h : pZ ρ m w = 0
    · rw [h, zero_mul, zero_mul]
    · have := Hent_le (cst_density hpos h)
      rw [Fintype.card_fin] at this
      exact mul_le_mul_of_nonneg_left this (pZ_nonneg hpos m w)
  rwa [← Finset.sum_mul, pZ_sum htr m hm, one_mul] at h1

end CQ

theorem solution {dA t n : ℕ} (ρ : (Fin (n + 1) → Fin t) → Matrix (Fin dA) (Fin dA) ℂ)
    (hpos : ∀ z, (ρ z).PosSemidef) (htr : ∑ z, Matrix.trace (ρ z) = 1)
    (hsym : ∀ (π : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → Fin t), ρ (z ∘ π) = ρ z) :
    ∃ m : ℕ, m ≤ n ∧
      ∑ w : Fin m → Fin t, pZ ρ m w * (WildeQIT.traceNorm (condAZ ρ m w - prodAZ ρ m w)) ^ 2 ≤
        2 * Real.log 2 * Real.logb 2 (dA : ℝ) / ((n : ℝ) + 1) := by
  have hC : 2 * Real.log 2 * Real.logb 2 (dA : ℝ) = 2 * Real.log dA := by
    rw [Real.logb]
    have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
  rw [hC]
  have hs : ∑ m ∈ Finset.range (n + 1), ∑ w : Fin m → Fin t,
      pZ ρ m w * (WildeQIT.traceNorm (condAZ ρ m w - prodAZ ρ m w)) ^ 2 ≤
      ∑ m ∈ Finset.range (n + 1), 2 * Real.log dA / ((n : ℝ) + 1) := by
    refine (Finset.sum_le_sum fun m hm => step_avg hpos (Finset.mem_range.mp hm)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0 := hAvg_le hpos htr 0 (Nat.zero_le _)
    have h1 := hAvg_nonneg hpos (n + 1)
    have h2 : ((n + 1 : ℕ) : ℝ) * (2 * Real.log dA / ((n : ℝ) + 1)) = 2 * Real.log dA := by
      push_cast; field_simp
    rw [h2]; linarith
  obtain ⟨m, hm, h⟩ := Finset.exists_le_of_sum_le ⟨0, by simp⟩ hs
  exact ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), h⟩
