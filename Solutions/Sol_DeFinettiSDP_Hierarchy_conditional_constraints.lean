import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_DeFinettiSDP_Hierarchy_Systems
import Definitions.Def_DeFinettiSDP_Hierarchy_Conditional
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_DeFinettiSDP_Hierarchy_Distortion
import Definitions.Def_WildeQIT_partialTrace

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
open WildeQIT (IsDensityOperator traceNorm partialTraceLeft partialTraceRight)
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

/-! ### Slices, measurements and the inversion formula of a two-design -/

/-- `Tr_B[(1 ⊗ E) ξ]`. -/
def slB {α β : Type} [Fintype β] (E : Matrix β β ℂ) (ξ : Matrix (α × β) (α × β) ℂ) :
    Matrix α α ℂ :=
  Matrix.of fun a a' => ∑ b, ∑ b', E b' b * ξ (a, b) (a', b')

lemma measB_eq_blockDiagonal {α : Type} [Fintype α] {dB t : ℕ}
    (M : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (ξ : Matrix (α × Fin dB) (α × Fin dB) ℂ) :
    measB M ξ = Matrix.blockDiagonal fun z => slB (M z) ξ := by
  ext ⟨a, z⟩ ⟨a', z'⟩
  simp only [measB, slB, Matrix.of_apply, Matrix.blockDiagonal_apply]

lemma slB_herm {α β : Type} [Fintype β] {E : Matrix β β ℂ} {ξ : Matrix (α × β) (α × β) ℂ}
    (hE : E.IsHermitian) (hξ : ξ.IsHermitian) : (slB E ξ).IsHermitian := by
  ext a a'
  rw [Matrix.conjTranspose_apply]
  simp only [slB, Matrix.of_apply, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [hE.apply, hξ.apply]

lemma traceNorm_measB {α : Type} [Fintype α] [DecidableEq α] {dB t : ℕ}
    {M : Fin t → Matrix (Fin dB) (Fin dB) ℂ} {ξ : Matrix (α × Fin dB) (α × Fin dB) ℂ}
    (hM : ∀ z, (M z).IsHermitian) (hξ : ξ.IsHermitian) :
    traceNorm (measB M ξ) = ∑ z, traceNorm (slB (M z) ξ) := by
  rw [measB_eq_blockDiagonal]
  exact le_antisymm (traceNorm_blockDiagonal_le _ fun z => slB_herm (hM z) hξ)
    (traceNorm_blockDiagonal_ge _ fun z => slB_herm (hM z) hξ)

lemma traceNorm_kron_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} {B₁ B₂ : Matrix n n ℂ} (hA : A.IsHermitian) (h1 : B₁.PosSemidef)
    (h2 : B₂.PosSemidef) :
    traceNorm (A ⊗ₖ (B₁ - B₂)) ≤ traceNorm A * (B₁.trace.re + B₂.trace.re) := by
  obtain ⟨P, Q, hP, hQ, hPQ, htr⟩ := exists_jordan hA
  have e : A ⊗ₖ (B₁ - B₂) = (P ⊗ₖ B₁ + Q ⊗ₖ B₂) - (P ⊗ₖ B₂ + Q ⊗ₖ B₁) := by
    rw [hPQ]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [e]
  refine (traceNorm_sub_le ((hP.kronecker h1).add (hQ.kronecker h2))
    ((hP.kronecker h2).add (hQ.kronecker h1))).trans (le_of_eq ?_)
  have hr : ∀ {k : Type} [Fintype k] {X : Matrix k k ℂ}, X.PosSemidef → X.trace.im = 0 :=
    fun hX => trace_im_zero hX.isHermitian
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker,
    Matrix.trace_kronecker, Matrix.trace_kronecker, ← htr]
  simp only [Complex.add_re, Complex.mul_re, hr hP, hr hQ]
  ring

section Design
variable {d t : ℕ} {P : Fin t → Matrix (Fin d) (Fin d) ℂ}

lemma des_dpos (ht : 0 < t) (hP : IsStateTwoDesign P) : 1 ≤ d := by
  obtain ⟨ψ, h, _⟩ := hP.1 ⟨0, ht⟩
  rcases Nat.eq_zero_or_pos d with rfl | h'
  · simp at h
  · exact h'

lemma des_trace (hP : IsStateTwoDesign P) (z : Fin t) : (P z).trace = 1 := by
  obtain ⟨ψ, h, h2⟩ := hP.1 z
  rw [h2, Matrix.trace_vecMulVec, dotProduct_comm, ← sum_norm_sq_eq, h]
  simp

lemma des_psd (hP : IsStateTwoDesign P) (z : Fin t) : (P z).PosSemidef := by
  obtain ⟨ψ, h, h2⟩ := hP.1 z
  rw [h2]
  exact Matrix.posSemidef_vecMulVec_self_star ψ

lemma des_sub_psd (hP : IsStateTwoDesign P) (z : Fin t) : (1 - P z).PosSemidef := by
  obtain ⟨ψ, h, h2⟩ := hP.1 z
  have hid : P z * P z = P z := by
    have h3 : star ψ ⬝ᵥ ψ = 1 := by rw [← sum_norm_sq_eq, h]; simp
    rw [h2, Matrix.vecMulVec_mul_vecMulVec, h3, one_smul]
  have hH : (P z)ᴴ = P z := (des_psd hP z).isHermitian.eq
  have : 1 - P z = (1 - P z)ᴴ * (1 - P z) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hid]
    simp
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma des_pair (ht : 0 < t) (hP : IsStateTwoDesign P) (i j k l : Fin d) :
    ∑ z, P z i k * P z j l = (t : ℂ) / ((d : ℂ) * ((d : ℂ) + 1)) *
      ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := by
  have h := congrFun (congrFun hP.2 (i, j)) (k, l)
  rw [Matrix.smul_apply, Matrix.sum_apply] at h
  simp only [Matrix.kroneckerMap_apply, Psym, swapMat, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul] at h
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  calc _ = (t : ℂ) * (1 / (t : ℂ) * ∑ z, P z i k * P z j l) := by field_simp
    _ = _ := by rw [h]; ring

lemma des_sum (ht : 0 < t) (hP : IsStateTwoDesign P) (i k : Fin d) :
    ∑ z, P z i k = (t : ℂ) / d * (if i = k then 1 else 0) := by
  have hd := des_dpos ht hP
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdc1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have h1 : ∑ z, P z i k = ∑ j, ∑ z, P z i k * P z j j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
    have := des_trace hP z
    rw [Matrix.trace] at this
    simp only [Matrix.diag_apply] at this
    rw [this, mul_one]
  rw [h1]
  simp only [des_pair ht hP, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h2 : ∑ j : Fin d, (if i = k ∧ True then (1 : ℂ) else 0) = d * if i = k then 1 else 0 := by
    simp
  have h3 : ∑ j : Fin d, (if i = j ∧ j = k then (1 : ℂ) else 0) = if i = k then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb h.1.symm)]
    · simp
  rw [h2, h3]
  field_simp

lemma des_povm (ht : 0 < t) (hP : IsStateTwoDesign P) : IsPOVM (designMeas P) := by
  have hd := des_dpos ht hP
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨fun z => ?_, ?_⟩
  · have := (des_psd hP z).smul (ofReal_nonneg_complex (show (0 : ℝ) ≤ (d : ℝ) / t by positivity))
    simpa [designMeas] using this
  · ext i k
    simp only [designMeas]
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [des_sum ht hP, Matrix.one_apply]
    field_simp

lemma des_inversion (ht : 0 < t) (hP : IsStateTwoDesign P) {α : Type} [Fintype α]
    (ξ : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ξ = ∑ z, slB (designMeas P z) ξ ⊗ₖ ((d : ℂ) • P z - (1 - P z)) := by
  have hd := des_dpos ht hP
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdc1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.kroneckerMap_apply, slB, designMeas, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  have h1 : ∀ z, (∑ b, ∑ b', (d : ℂ) / t * P z b' b * ξ (a, b) (a', b')) *
      ((d : ℂ) * P z c c' - ((1 : Matrix (Fin d) (Fin d) ℂ) c c' - P z c c')) =
      ∑ b, ∑ b', ξ (a, b) (a', b') * ((d : ℂ) / t * ((d : ℂ) + 1) * (P z b' b * P z c c') -
        (d : ℂ) / t * (1 : Matrix (Fin d) (Fin d) ℂ) c c' * P z b' b) := by
    intro z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b' _ => ?_
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ b b' : Fin d, ∑ z, ξ (a, b) (a', b') * ((d : ℂ) / t * ((d : ℂ) + 1) *
      (P z b' b * P z c c') - (d : ℂ) / t * (1 : Matrix (Fin d) (Fin d) ℂ) c c' * P z b' b) =
      if b = c then (if b' = c' then ξ (a, b) (a', b') else 0) else 0 := by
    intro b b'
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      des_pair ht hP, des_sum ht hP, Matrix.one_apply]
    have e1 : (d : ℂ) / t * ((d : ℂ) + 1) * ((t : ℂ) / ((d : ℂ) * ((d : ℂ) + 1)) *
        ((if b' = b ∧ c = c' then 1 else 0) + (if b' = c' ∧ c = b then 1 else 0))) =
        ((if b' = b ∧ c = c' then 1 else 0) + (if b' = c' ∧ c = b then 1 else 0)) := by
      field_simp
    have e2 : (d : ℂ) / t * (if c = c' then 1 else 0) * ((t : ℂ) / d * (if b' = b then 1 else 0)) =
        if b' = b ∧ c = c' then 1 else 0 := by
      by_cases h1 : c = c' <;> by_cases h2 : b' = b <;> simp [h1, h2]
      field_simp
    rw [e1, e2, add_sub_cancel_left]
    by_cases h1 : b = c <;> by_cases h2 : b' = c' <;> simp [h1, h2, eq_comm]
    intro h; exact absurd h.symm h1
  have h3 : ∀ b : Fin d, ∑ z, ∑ b', ξ (a, b) (a', b') * ((d : ℂ) / t * ((d : ℂ) + 1) *
      (P z b' b * P z c c') - (d : ℂ) / t * (1 : Matrix (Fin d) (Fin d) ℂ) c c' * P z b' b) =
      if b = c then ξ (a, b) (a', c') else 0 := by
    intro b
    rw [Finset.sum_comm]
    simp only [h2]
    split_ifs <;> simp
  simp only [h3]
  simp

end Design

theorem lemma_D_1' {dB t : ℕ} (P : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (ht : 0 < t)
    (hP : IsStateTwoDesign P) :
    ∀ (dA : ℕ) (ξ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ), ξ.IsHermitian →
      WildeQIT.traceNorm ξ / ((dB : ℝ) ^ 2 * ((dB : ℝ) + 1)) ≤
        WildeQIT.traceNorm (measB (designMeas P) ξ) := by
  intro dA ξ hξ
  have hd := des_dpos ht hP
  have hd1 : (1 : ℝ) ≤ dB := by exact_mod_cast hd
  have hM := des_povm ht hP
  have hS : ∀ z, (slB (designMeas P z) ξ).IsHermitian := fun z => slB_herm (hM.1 z).isHermitian hξ
  have hPz : ∀ z, ((dB : ℂ) • P z).PosSemidef := fun z => by
    have := (des_psd hP z).smul (ofReal_nonneg_complex (show (0 : ℝ) ≤ (dB : ℝ) by positivity))
    simpa using this
  have h1 : traceNorm ξ ≤ ∑ z, traceNorm (slB (designMeas P z) ξ) * (2 * dB - 1) := by
    conv_lhs => rw [des_inversion ht hP ξ]
    refine (traceNorm_sum_le _ _ fun z _ => ?_).trans (Finset.sum_le_sum fun z _ => ?_)
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_kronecker, (hS z).eq,
        ((hPz z).isHermitian.sub (des_sub_psd hP z).isHermitian).eq]
    · refine (traceNorm_kron_le (hS z) (hPz z) (des_sub_psd hP z)).trans (le_of_eq ?_)
      rw [Matrix.trace_smul, Matrix.trace_sub, des_trace hP, Matrix.trace_one, Fintype.card_fin]
      simp
      left; ring
  rw [← Finset.sum_mul, ← traceNorm_measB (fun z => (hM.1 z).isHermitian) hξ] at h1
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (traceNorm_nonneg _))
  nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hd1), sq_nonneg ((dB : ℝ) - 1),
    mul_nonneg (sq_nonneg (dB : ℝ)) (sub_nonneg.mpr hd1)]

/-! ### Product effects on `B^N` and slices -/

lemma slB_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {E : Matrix β β ℂ} {ξ : Matrix (α × β) (α × β) ℂ}
    (hE : E.PosSemidef) (hξ : ξ.PosSemidef) : (slB E ξ).PosSemidef := by
  have hL := posSemidef_eq_sqrt_conjTranspose_mul hE
  set L := CFC.sqrt E
  have : slB E ξ = ∑ y, (Matrix.of fun (p : α × β) (a : α) => if p.1 = a then star (L y p.2) else 0)ᴴ *
      ξ * (Matrix.of fun (p : α × β) (a : α) => if p.1 = a then star (L y p.2) else 0) := by
    ext a a'
    rw [Matrix.sum_apply]
    simp only [slB, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
      Fintype.sum_prod_type, apply_ite star, star_star, star_zero, ite_mul, mul_ite, zero_mul,
      mul_zero]
    have hE' : ∀ b b', E b' b = ∑ y, star (L y b') * L y b := by
      intro b b'
      conv_lhs => rw [hL]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [hE', Finset.sum_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    have e1 : ∀ b, ∑ b', ∑ y, star (L y b') * L y b * ξ (a, b) (a', b') =
        ∑ y, ∑ b', star (L y b') * L y b * ξ (a, b) (a', b') := fun b => Finset.sum_comm
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun b' _ => ?_
    ring
  rw [this]
  exact Matrix.posSemidef_sum _ fun y _ => hξ.conjTranspose_mul_mul_same _

lemma slB_sum_left {α β ι : Type} [Fintype β] (s : Finset ι) (E : ι → Matrix β β ℂ)
    (ξ : Matrix (α × β) (α × β) ℂ) : slB (∑ i ∈ s, E i) ξ = ∑ i ∈ s, slB (E i) ξ := by
  ext a a'
  rw [Matrix.sum_apply]
  simp only [slB, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b' _ => Finset.sum_comm]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_comm]

lemma slB_one {α β : Type} [Fintype β] [DecidableEq β] (ξ : Matrix (α × β) (α × β) ℂ) :
    slB 1 ξ = partialTraceRight ξ := by
  ext a a'
  simp [slB, partialTraceRight, Matrix.one_apply]

/-- Tensor product of effects on the `N` copies of `B`. -/
def piK {d N : ℕ} (E : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Matrix.of fun x' x => ∏ s, E s (x' s) (x s)

lemma piK_one {d N : ℕ} : piK (fun _ : Fin N => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext x' x
  simp only [piK, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x' = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

lemma piK_psd {d N : ℕ} {E : Fin N → Matrix (Fin d) (Fin d) ℂ} (hE : ∀ s, (E s).PosSemidef) :
    (piK E).PosSemidef := by
  have : piK E = (piK fun s => CFC.sqrt (E s))ᴴ * piK fun s => CFC.sqrt (E s) := by
    ext x' x
    simp only [piK, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun s y => star (CFC.sqrt (E s) y (x' s)) * CFC.sqrt (E s) y (x s))]
    refine Finset.prod_congr rfl fun s _ => ?_
    conv_lhs => rw [posSemidef_eq_sqrt_conjTranspose_mul (hE s)]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Effects `M (w r)` on the first `j` copies, identity on the others. -/
def eff {d t : ℕ} (N : ℕ) (M : Fin t → Matrix (Fin d) (Fin d) ℂ) (j : ℕ) (w : Fin j → Fin t) :
    Fin N → Matrix (Fin d) (Fin d) ℂ :=
  fun s => if h : s.val < j then M (w ⟨s.val, h⟩) else 1

lemma eff_psd {d t N : ℕ} {M : Fin t → Matrix (Fin d) (Fin d) ℂ} (hM : IsPOVM M) (j : ℕ)
    (w : Fin j → Fin t) (s : Fin N) : (eff N M j w s).PosSemidef := by
  unfold eff
  split_ifs
  · exact hM.1 _
  · exact Matrix.PosSemidef.one

lemma prod_split {N j : ℕ} (hj : j ≤ N) (f : Fin j → ℂ) (g : Fin N → ℂ) :
    ∏ s : Fin N, (if h : s.val < j then f ⟨s.val, h⟩ else g s) =
      (∏ r, f r) * ∏ s : Fin N, (if s.val < j then 1 else g s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp

lemma piK_eff {d t N : ℕ} (M : Fin t → Matrix (Fin d) (Fin d) ℂ) {j : ℕ} (hj : j ≤ N)
    (w : Fin j → Fin t) (x' x : Fin N → Fin d) :
    piK (eff N M j w) x' x = if (∀ s : Fin N, j ≤ s.val → x s = x' s) then
      ∏ r : Fin j, M (w r) (x' ⟨r.val, by omega⟩) (x ⟨r.val, by omega⟩) else 0 := by
  have h1 : piK (eff N M j w) x' x = ∏ s : Fin N, (if h : s.val < j then
      (fun r : Fin j => M (w r) (x' ⟨r.val, by omega⟩) (x ⟨r.val, by omega⟩)) ⟨s.val, h⟩ else
        (1 : Matrix (Fin d) (Fin d) ℂ) (x' s) (x s)) := by
    simp only [piK, Matrix.of_apply]
    refine Finset.prod_congr rfl fun s _ => ?_
    unfold eff
    split_ifs <;> rfl
  refine h1.trans ((prod_split hj (fun r : Fin j => M (w r) (x' ⟨r.val, by omega⟩)
    (x ⟨r.val, by omega⟩)) (fun s => (1 : Matrix (Fin d) (Fin d) ℂ) (x' s) (x s))).trans ?_)
  split_ifs with h
  · rw [Finset.prod_eq_one (s := Finset.univ) (f := fun s : Fin N => if s.val < j then (1 : ℂ) else
      (1 : Matrix (Fin d) (Fin d) ℂ) (x' s) (x s)), mul_one]
    intro s _
    split_ifs with hs
    · rfl
    · rw [h s (by omega), Matrix.one_apply_eq]
  · push Not at h
    obtain ⟨s, hs, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ s), mul_zero]
    rw [if_neg (by omega), Matrix.one_apply_ne (Ne.symm hne)]

lemma piK_eff_sum {d t N : ℕ} {M : Fin t → Matrix (Fin d) (Fin d) ℂ} (hM : IsPOVM M) {j : ℕ}
    (hj : j ≤ N) : ∑ w : Fin j → Fin t, piK (eff N M j w) = 1 := by
  ext x' x
  rw [Matrix.sum_apply]
  simp only [piK_eff M hj]
  have h2 := piK_eff (fun _ : Fin 1 => (1 : Matrix (Fin d) (Fin d) ℂ)) hj (fun _ => 0) x' x
  have h3 : eff N (fun _ : Fin 1 => (1 : Matrix (Fin d) (Fin d) ℂ)) j (fun _ => 0) = fun _ => 1 := by
    ext1 s; unfold eff; split_ifs <;> rfl
  rw [h3, piK_one] at h2
  rw [h2]
  split_ifs with h
  · rw [← Fintype.prod_sum (fun (r : Fin j) z => M z (x' ⟨r.val, by omega⟩) (x ⟨r.val, by omega⟩))]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← hM.2, Matrix.sum_apply]
  · simp

lemma margZ_eff {d t N dA : ℕ} {M : Fin t → Matrix (Fin d) (Fin d) ℂ} (hM : IsPOVM M)
    (ρ : Matrix (Fin dA × (Fin N → Fin d)) (Fin dA × (Fin N → Fin d)) ℂ) (j : ℕ)
    (w : Fin j → Fin t) :
    margZ (fun z : Fin N → Fin t => slB (piK fun s => M (z s)) ρ) j w =
      slB (piK (eff N M j w)) ρ := by
  unfold margZ
  rw [← slB_sum_left]
  congr 1
  ext x' x
  rw [Matrix.sum_apply]
  simp only [piK, Matrix.of_apply]
  have hS : (Finset.univ.filter fun z : Fin N → Fin t => ∀ (i : Fin N) (h : i.val < j),
      z i = w ⟨i.val, h⟩) = Fintype.piFinset fun i : Fin N =>
        if h : i.val < j then {w ⟨i.val, h⟩} else Finset.univ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [hS, ← Finset.prod_univ_sum (fun i : Fin N =>
        if h : i.val < j then {w ⟨i.val, h⟩} else Finset.univ) (fun s z => M z (x' s) (x s))]
  refine Finset.prod_congr rfl fun s _ => ?_
  unfold eff
  split_ifs with h
  · simp
  · rw [← hM.2, Matrix.sum_apply]

/-- `ρ` regrouped as an operator on `(A ⊗ B_m) ⊗ (other copies)`. -/
def rg {dA d n : ℕ} (m : Fin (n + 1))
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ) :
    Matrix ((Fin dA × Fin d) × (Fin n → Fin d)) ((Fin dA × Fin d) × (Fin n → Fin d)) ℂ :=
  ρ.submatrix (fun p => (p.1.1, m.insertNth (α := fun _ => Fin d) p.1.2 p.2))
    (fun p => (p.1.1, m.insertNth (α := fun _ => Fin d) p.1.2 p.2))

lemma sum_insertNth {d n : ℕ} (m : Fin (n + 1)) (f : (Fin (n + 1) → Fin d) → ℂ) :
    ∑ x, f x = ∑ b, ∑ y : Fin n → Fin d, f (m.insertNth (α := fun _ => Fin d) b y) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (n + 1) => Fin d) m) f,
    Fintype.sum_prod_type]
  rfl

lemma slB_piK_split {dA d n : ℕ} (m : Fin (n + 1)) (E : Fin (n + 1) → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ) :
    slB (piK E) ρ = slB (E m) (slB (piK fun s => E (m.succAbove s)) (rg m ρ)) := by
  ext a a'
  simp only [slB, piK, rg, Matrix.of_apply, Matrix.submatrix_apply]
  rw [sum_insertNth m]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_insertNth m]
  refine Finset.sum_congr rfl fun b' _ => ?_
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Fin.prod_univ_succAbove _ m]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

lemma rg_sym {dA d n : ℕ}
    {ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ}
    (hsym : ∀ π : Equiv.Perm (Fin (n + 1)), permB π ρ = ρ) (m m' : Fin (n + 1)) :
    rg m ρ = rg m' ρ := by
  let π : Equiv.Perm (Fin (n + 1)) := (finSuccEquiv' m).trans (finSuccEquiv' m').symm
  have h : ∀ (b : Fin d) (y : Fin n → Fin d), (m'.insertNth (α := fun _ => Fin d) b y) ∘ π =
      m.insertNth (α := fun _ => Fin d) b y := by
    intro b y
    ext1 s
    rcases Fin.eq_self_or_eq_succAbove m s with rfl | ⟨r, rfl⟩
    · simp [π]
    · simp [π]
  conv_rhs => rw [← hsym π]
  ext ⟨⟨a, b⟩, y⟩ ⟨⟨a', b'⟩, y'⟩
  simp only [rg, permB, Matrix.submatrix_apply, h]

lemma eff_succAbove {d t n : ℕ} (M : Fin t → Matrix (Fin d) (Fin d) ℂ) (m : Fin (n + 1))
    (w : Fin m.val → Fin t) :
    (fun s => eff (n + 1) M m.val w (m.succAbove s)) = eff n M m.val w := by
  ext1 s
  unfold eff
  by_cases h : s.val < m.val
  · have : (m.succAbove s) = s.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def])
    simp [this, h]
  · have : (m.succAbove s) = s.succ := Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)
    have h2 : ¬ (s.val + 1 < m.val) := by omega
    simp [this, h, h2]

lemma eff_snoc_succAbove {d t n : ℕ} (M : Fin t → Matrix (Fin d) (Fin d) ℂ) (m : Fin (n + 1))
    (w : Fin m.val → Fin t) (z : Fin t) :
    (fun s => eff (n + 1) M (m.val + 1) (Fin.snoc (α := fun _ => Fin t) w z) (m.succAbove s)) =
      eff n M m.val w := by
  ext1 s
  unfold eff
  by_cases h : s.val < m.val
  · have : (m.succAbove s) = s.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def])
    have h2 : s.val < m.val + 1 := by omega
    simp [this, h, h2, Fin.snoc]
  · have : (m.succAbove s) = s.succ := Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)
    simp [this, h]

/-- The unnormalized conditional state on `A ⊗ B_{m+1}`. -/
def tau {dA d t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ)
    (M : Fin t → Matrix (Fin d) (Fin d) ℂ) (m : Fin (n + 1)) (w : Fin m.val → Fin t) :
    Matrix (Fin dA × Fin d) (Fin dA × Fin d) ℂ :=
  slB (piK (eff n M m.val w)) (rg m ρ)

lemma slB_eff_eq_tau {dA d t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ)
    (M : Fin t → Matrix (Fin d) (Fin d) ℂ) (m : Fin (n + 1)) (w : Fin m.val → Fin t) :
    slB (piK (eff (n + 1) M m.val w)) ρ = slB 1 (tau ρ M m w) := by
  rw [slB_piK_split m, eff_succAbove]
  have : eff (n + 1) M m.val w m = 1 := by simp [eff]
  rw [this]; rfl

lemma slB_eff_snoc_eq_tau {dA d t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ)
    (M : Fin t → Matrix (Fin d) (Fin d) ℂ) (m : Fin (n + 1)) (w : Fin m.val → Fin t) (z : Fin t) :
    slB (piK (eff (n + 1) M (m.val + 1) (Fin.snoc (α := fun _ => Fin t) w z))) ρ =
      slB (M z) (tau ρ M m w) := by
  rw [slB_piK_split m, eff_snoc_succAbove]
  have : eff (n + 1) M (m.val + 1) (Fin.snoc (α := fun _ => Fin t) w z) m = M z := by
    simp [eff, Fin.snoc]
  rw [this]; rfl

/-! ### The linear constraints for conditional states -/

lemma constraint_A {dA cA d N : ℕ}
    {ρ : Matrix (Fin dA × (Fin N → Fin d)) (Fin dA × (Fin N → Fin d)) ℂ}
    {Λ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin cA) (Fin cA) ℂ}
    {X : Matrix (Fin cA) (Fin cA) ℂ} (hΛ : applyFirst Λ ρ = X ⊗ₖ trA ρ)
    (K : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    Λ (slB K ρ) = (slB K ρ).trace • X := by
  have h1 : slB K ρ = ∑ x, ∑ x', K x' x • Matrix.of fun a a' => ρ (a, x) (a', x') := by
    ext a a'
    simp [slB, Matrix.sum_apply]
  have h2 : ∀ x x', Λ (Matrix.of fun a a' => ρ (a, x) (a', x')) = trA ρ x x' • X := by
    intro x x'
    ext c c'
    have := congrFun (congrFun hΛ (c, x)) (c', x')
    simp only [applyFirst, Matrix.of_apply, Matrix.kroneckerMap_apply] at this
    rw [this, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have h3 : (slB K ρ).trace = ∑ x, ∑ x', K x' x * trA ρ x x' := by
    simp only [Matrix.trace, Matrix.diag_apply, slB, Matrix.of_apply, trA, partialTraceLeft,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [h3, h1]
  simp only [map_sum, map_smul, h2, Finset.sum_smul, smul_smul]

lemma constraint_B {dA cB d n : ℕ}
    {ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ}
    {Γ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin cB) (Fin cB) ℂ}
    {Y : Matrix (Fin cB) (Fin cB) ℂ}
    (hsym : ∀ π : Equiv.Perm (Fin (n + 1)), permB π ρ = ρ)
    (hΓ : applyLast Γ (splitLast (trA ρ)) = trLast (trA ρ) ⊗ₖ Y)
    (K : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (m : Fin (n + 1)) :
    Γ (partialTraceLeft (slB K (rg m ρ))) = (slB K (rg m ρ)).trace • Y := by
  rw [rg_sym hsym m (Fin.last n)]
  have hV : ∀ (b b' : Fin d) (y y' : Fin n → Fin d),
      ∑ a, rg (Fin.last n) ρ ((a, b), y) ((a, b'), y') = splitLast (trA ρ) (y, b) (y', b') := by
    intro b b' y y'
    simp only [rg, Matrix.submatrix_apply, Fin.insertNth_last', splitLast, trA, partialTraceLeft,
      Matrix.of_apply]
    rfl
  have h1 : partialTraceLeft (slB K (rg (Fin.last n) ρ)) =
      ∑ y, ∑ y', K y' y • Matrix.of fun b b' => splitLast (trA ρ) (y, b) (y', b') := by
    ext b b'
    simp only [partialTraceLeft, slB, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, ← hV, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have h2 : ∀ y y', Γ (Matrix.of fun b b' => splitLast (trA ρ) (y, b) (y', b')) =
      trLast (trA ρ) y y' • Y := by
    intro y y'
    ext c c'
    have := congrFun (congrFun hΓ (y, c)) (y', c')
    simp only [applyLast, Matrix.of_apply, Matrix.kroneckerMap_apply] at this
    rw [this, Matrix.smul_apply, smul_eq_mul]
  have h4 : (slB K (rg (Fin.last n) ρ)).trace =
      (partialTraceLeft (slB K (rg (Fin.last n) ρ))).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeft, Matrix.of_apply]
    rw [Fintype.sum_prod_type_right]
  have h3 : (slB K (rg (Fin.last n) ρ)).trace = ∑ y, ∑ y', K y' y * trLast (trA ρ) y y' := by
    rw [h4, h1]
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rfl
  rw [h3, h1]
  simp only [map_sum, map_smul, h2, Finset.sum_smul, smul_smul]

lemma trace_slB_one {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (ξ : Matrix (α × β) (α × β) ℂ) : (slB 1 ξ).trace = ξ.trace := by
  rw [slB_one]
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

lemma condAtilde_eq {dA d t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ)
    (M : Fin t → Matrix (Fin d) (Fin d) ℂ) (m : Fin (n + 1)) (w : Fin m → Fin t) :
    condAtilde ρ M m w = slB (piK (eff (n + 1) M m.val w)) ρ := by
  ext a a'
  simp only [condAtilde, slB, Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [piK_eff M m.isLt.le w x' x, ite_mul, zero_mul]
  rfl

lemma condBtilde_eq {dA d t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ)
    (M : Fin t → Matrix (Fin d) (Fin d) ℂ) (m : Fin (n + 1)) (w : Fin m → Fin t) :
    condBtilde ρ M m w = partialTraceLeft (tau ρ M m w) := by
  ext b b'
  simp only [condBtilde, partialTraceLeft, tau, slB, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have key : ∀ (b1 b1' : Fin d) (y y' : Fin n → Fin d),
      (if (m.insertNth (α := fun _ => Fin d) b1 y m = b ∧
          m.insertNth (α := fun _ => Fin d) b1' y' m = b' ∧
          ∀ s : Fin (n + 1), m < s → m.insertNth (α := fun _ => Fin d) b1 y s =
            m.insertNth (α := fun _ => Fin d) b1' y' s) then
        (∏ r : Fin m, M (w r) (m.insertNth (α := fun _ => Fin d) b1' y' (measPos m r))
          (m.insertNth (α := fun _ => Fin d) b1 y (measPos m r))) *
          ρ (a, m.insertNth (α := fun _ => Fin d) b1 y) (a, m.insertNth (α := fun _ => Fin d) b1' y')
      else 0) = if b1 = b then (if b1' = b' then piK (eff n M m.val w) y' y *
          rg m ρ ((a, b), y) ((a, b'), y') else 0) else 0 := by
    intro b1 b1' y y'
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    by_cases h1 : b1 = b
    swap
    · rw [if_neg (fun h => h1 h.1), if_neg h1]
    by_cases h2 : b1' = b'
    swap
    · rw [if_neg (fun h => h2 h.2.1), if_pos h1, if_neg h2]
    subst h1 h2
    rw [if_pos rfl, if_pos rfl, piK_eff M (Nat.lt_succ_iff.mp m.isLt)]
    have hiff : (b1 = b1 ∧ b1' = b1' ∧ ∀ s : Fin (n + 1), m < s →
        m.insertNth (α := fun _ => Fin d) b1 y s = m.insertNth (α := fun _ => Fin d) b1' y' s) ↔
        ∀ s : Fin n, m.val ≤ s.val → y s = y' s := by
      simp only [true_and]
      constructor
      · intro h s hs
        have e : m.succAbove s = s.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)
        have := h (m.succAbove s) (by rw [e, Fin.lt_def, Fin.val_succ]; omega)
        rwa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at this
      · intro h s hs
        rcases Fin.eq_self_or_eq_succAbove m s with rfl | ⟨r, rfl⟩
        · exact absurd hs (lt_irrefl _)
        · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          refine h r ?_
          by_contra hc
          have e : m.succAbove r = r.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc]; omega)
          rw [e, Fin.lt_def, Fin.val_castSucc] at hs
          omega
    rw [if_congr hiff rfl rfl, ite_mul, zero_mul]
    refine if_congr Iff.rfl ?_ rfl
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ => ?_) rfl
    have e : measPos m r = m.succAbove ⟨r.val, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact r.isLt)]
      rfl
    rw [e, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  rw [sum_insertNth m]
  have h2 : ∀ b1 y, ∑ x' : Fin (n + 1) → Fin d,
      (if (m.insertNth (α := fun _ => Fin d) b1 y m = b ∧ x' m = b' ∧
          ∀ s : Fin (n + 1), m < s → m.insertNth (α := fun _ => Fin d) b1 y s = x' s) then
        (∏ r : Fin m, M (w r) (x' (measPos m r))
          (m.insertNth (α := fun _ => Fin d) b1 y (measPos m r))) *
          ρ (a, m.insertNth (α := fun _ => Fin d) b1 y) (a, x')
      else 0) = if b1 = b then ∑ y', piK (eff n M m.val w) y' y *
          rg m ρ ((a, b), y) ((a, b'), y') else 0 := by
    intro b1 y
    rw [sum_insertNth m]
    simp only [key]
    split_ifs with h
    · rw [Finset.sum_eq_single b' (fun c _ hc => by simp [hc]) (by simp)]
      simp
    · simp
  simp only [h2]
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
  simp

theorem solution {dA dB cA cB t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ)
    (Λ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin cA) (Fin cA) ℂ)
    (Γ : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Matrix (Fin cB) (Fin cB) ℂ)
    (X : Matrix (Fin cA) (Fin cA) ℂ) (Y : Matrix (Fin cB) (Fin cB) ℂ)
    (hsym : ∀ π : Equiv.Perm (Fin (n + 1)), permB π ρ = ρ)
    (hΛ : applyFirst Λ ρ = X ⊗ₖ trA ρ)
    (hΓ : applyLast Γ (splitLast (trA ρ)) = trLast (trA ρ) ⊗ₖ Y)
    (M : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (hM : IsPOVM M)
    (m : Fin (n + 1)) (w : Fin m → Fin t) (hw : 0 < pMeas ρ M m w) :
    Λ (condA ρ M m w) = X ∧ Γ (condB ρ M m w) = Y := by
  have hpsd : (condAtilde ρ M m w).PosSemidef := by
    rw [condAtilde_eq]; exact slB_psd (piK_psd (eff_psd hM _ _)) hρ.1
  have htr : (condAtilde ρ M m w).trace = ((pMeas ρ M m w : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, trace_im_zero hpsd.isHermitian])
  have hp : ((pMeas ρ M m w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  constructor
  · unfold condA
    rw [map_smul, condAtilde_eq, constraint_A hΛ, ← condAtilde_eq, htr, smul_smul,
      inv_mul_cancel₀ hp, one_smul]
  · unfold condB
    rw [map_smul, condBtilde_eq]
    unfold tau
    rw [constraint_B hsym hΓ]
    have : (slB (piK (eff n M m.val w)) (rg m ρ)).trace = ((pMeas ρ M m w : ℝ) : ℂ) := by
      rw [← htr, condAtilde_eq, slB_eff_eq_tau, trace_slB_one]; rfl
    rw [this, smul_smul, inv_mul_cancel₀ hp, one_smul]
