import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_DeFinettiSDP_Hierarchy_Systems
import Definitions.Def_DeFinettiSDP_Hierarchy_Distortion
import Definitions.Def_DeFinettiSDP_Hierarchy_Conditional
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

/-! ### Two-designs from phase vectors and a basis -/

abbrev PhT := rootsOfUnity 4 ℂ

noncomputable instance : Fintype PhT := Fintype.ofFinite _

noncomputable def phI : PhT := rootsOfUnity.mkOfPowEq Complex.I Complex.I_pow_four

lemma phI_coe : ((phI : ℂˣ) : ℂ) = Complex.I := rootsOfUnity.coe_mkOfPowEq _

noncomputable def phV {d : ℕ} (θ : Fin d → PhT) (i : Fin d) : ℂ := ((θ i : ℂˣ) : ℂ)

lemma phV_mul_star {d : ℕ} (θ : Fin d → PhT) (i : Fin d) : phV θ i * star (phV θ i) = 1 := by
  have h : ‖phV θ i‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity (θ i).2
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

lemma phV_shift {d : ℕ} (a : Fin d) (θ : Fin d → PhT) (i : Fin d) :
    phV (Pi.mulSingle a phI * θ) i = (if i = a then Complex.I else 1) * phV θ i := by
  unfold phV
  rw [Pi.mul_apply]
  by_cases h : i = a
  · subst h
    rw [Pi.mulSingle_eq_same, if_pos rfl, ← phI_coe]
    simp
  · rw [Pi.mulSingle_eq_of_ne h, if_neg h, one_mul, one_mul]

lemma phase_shift_zero {d : ℕ} (a i j k l : Fin d)
    (h : (if i = a then Complex.I else 1) * (if j = a then Complex.I else 1) *
      star (if k = a then Complex.I else 1) * star (if l = a then Complex.I else 1) ≠ 1) :
    ∑ θ : Fin d → PhT, phV θ i * phV θ j * star (phV θ k) * star (phV θ l) = 0 := by
  set c := (if i = a then Complex.I else 1) * (if j = a then Complex.I else 1) *
      star (if k = a then Complex.I else 1) * star (if l = a then Complex.I else 1) with hc
  set S := ∑ θ : Fin d → PhT, phV θ i * phV θ j * star (phV θ k) * star (phV θ l) with hS
  have h1 : S = c * S := by
    conv_lhs => rw [hS]
    rw [← Equiv.sum_comp (Equiv.mulLeft (Pi.mulSingle a phI : Fin d → PhT)), hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Equiv.coe_mulLeft, phV_shift, phV_shift, phV_shift, phV_shift, star_mul', star_mul', hc]
    ring
  have h2 : (c - 1) * S = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h)

lemma phase_sum {d : ℕ} (i j k l : Fin d) :
    ∑ θ : Fin d → PhT, phV θ i * phV θ j * star (phV θ k) * star (phV θ l) =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (Fintype.card (Fin d → PhT) : ℂ) else 0 := by
  have hI : (Complex.I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hI2 : (-1 : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  split_ifs with h
  · have : ∀ θ : Fin d → PhT, phV θ i * phV θ j * star (phV θ k) * star (phV θ l) = 1 := by
      intro θ
      have hi := phV_mul_star θ i
      have hj := phV_mul_star θ j
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · calc _ = (phV θ i * star (phV θ i)) * (phV θ j * star (phV θ j)) := by ring
          _ = 1 := by rw [hi, hj, one_mul]
      · calc _ = (phV θ i * star (phV θ i)) * (phV θ j * star (phV θ j)) := by ring
          _ = 1 := by rw [hi, hj, one_mul]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [not_or] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hik : i = k
    · have hjl : l ≠ j := fun e => h1 ⟨hik, e.symm⟩
      subst hik
      apply phase_shift_zero j
      rw [if_pos rfl, if_neg hjl]
      by_cases hij : i = j
      · rw [if_pos hij]; simpa using hI
      · rw [if_neg hij]; simpa using hI
    · by_cases hil : i = l
      · have hjk : k ≠ j := fun e => h2 ⟨hil, e.symm⟩
        subst hil
        apply phase_shift_zero j
        rw [if_pos rfl, if_neg hjk]
        by_cases hij : i = j
        · rw [if_pos hij]; simpa using hI
        · rw [if_neg hij]; simpa using hI
      · apply phase_shift_zero i
        rw [if_pos rfl, if_neg (Ne.symm hik), if_neg (Ne.symm hil)]
        by_cases hij : j = i
        · rw [if_pos hij]; simpa using hI2
        · rw [if_neg hij]; simpa using hI

noncomputable def dPsi {d : ℕ} : (Fin d → PhT) × (Fin d ⊕ Fin d × Fin d) → Fin d → ℂ
  | (_, Sum.inl a) => fun i => if i = a then 1 else 0
  | (θ, Sum.inr _) => fun i => ((Real.sqrt d)⁻¹ : ℝ) * phV θ i

lemma dPsi_norm {d : ℕ} (hd : 1 ≤ d) (κ : (Fin d → PhT) × (Fin d ⊕ Fin d × Fin d)) :
    ∑ i, ‖dPsi κ i‖ ^ 2 = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rcases κ with ⟨θ, a | b⟩
  · simp only [dPsi]
    rw [Finset.sum_eq_single a] <;> simp +contextual
  · simp only [dPsi]
    have : ∀ i, ‖(((Real.sqrt d)⁻¹ : ℝ) : ℂ) * phV θ i‖ ^ 2 = (d : ℝ)⁻¹ := by
      intro i
      have h : ‖phV θ i‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity (θ i).2
      rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hd0.le]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hd0.ne'

lemma dPsi_sum {d : ℕ} (hd : 1 ≤ d) (i j k l : Fin d) :
    ∑ κ : (Fin d → PhT) × (Fin d ⊕ Fin d × Fin d),
      dPsi κ i * star (dPsi κ k) * (dPsi κ j * star (dPsi κ l)) =
      (Fintype.card (Fin d → PhT) : ℂ) *
        ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  rw [Fintype.sum_prod_type]
  have h1 : ∀ θ : Fin d → PhT, ∑ y : Fin d ⊕ Fin d × Fin d,
      dPsi (θ, y) i * star (dPsi (θ, y) k) * (dPsi (θ, y) j * star (dPsi (θ, y) l)) =
      (if i = k ∧ i = j ∧ i = l then 1 else 0) +
        phV θ i * phV θ j * star (phV θ k) * star (phV θ l) := by
    intro θ
    rw [Fintype.sum_sum_type]
    congr 1
    · simp only [dPsi]
      rw [Finset.sum_eq_single i]
      · by_cases h1 : i = k <;> by_cases h2 : i = j <;> by_cases h3 : i = l <;>
          simp [h1, h2, h3, eq_comm] <;> simp_all [eq_comm]
      · intro b _ hb
        rw [if_neg (Ne.symm hb)]; simp
      · simp
    · simp only [dPsi, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      have h2 : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd0.le]; push_cast; rfl
      calc _ = ((d : ℂ) * (d : ℂ)) * ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)) *
            ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)) *
            (phV θ i * phV θ j * (starRingEnd ℂ) (phV θ k) * (starRingEnd ℂ) (phV θ l)) := by
              push_cast; ring
        _ = _ := by
              rw [h2]; field_simp
  simp only [h1]
  rw [Finset.sum_add_distrib, phase_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> by_cases hil : i = l <;> by_cases hjk : j = k <;>
    simp_all <;> try ring
  all_goals exact fun h => hjk h.symm

theorem two_design_exists' :
    ∀ d : ℕ, 1 ≤ d → ∃ (t : ℕ) (P : Fin t → Matrix (Fin d) (Fin d) ℂ),
      0 < t ∧ DeFinettiSDP.Hierarchy.IsStateTwoDesign P := by
  intro d hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdc1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  let K := (Fin d → PhT) × (Fin d ⊕ Fin d × Fin d)
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  have hN : 0 < Fintype.card (Fin d → PhT) := Fintype.card_pos
  have hNc : (Fintype.card (Fin d → PhT) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcard : Fintype.card K = Fintype.card (Fin d → PhT) * (d + d * d) := by
    simp only [K, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  refine ⟨Fintype.card K, fun z => Matrix.vecMulVec (dPsi (e.symm z)) (star (dPsi (e.symm z))),
    ?_, fun z => ⟨_, dPsi_norm hd _, rfl⟩, ?_⟩
  · rw [hcard]; exact Nat.mul_pos hN (by omega)
  · rw [e.symm.sum_comp (fun κ => Matrix.vecMulVec (dPsi κ) (star (dPsi κ)) ⊗ₖ
      Matrix.vecMulVec (dPsi κ) (star (dPsi κ)))]
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [dPsi_sum hd, hcard]
    simp only [DeFinettiSDP.Hierarchy.Psym, DeFinettiSDP.Hierarchy.swapMat, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul]
    push_cast
    have : (d : ℂ) + d * d ≠ 0 := by
      rw [show (d : ℂ) + d * d = d * (d + 1) by ring]; exact mul_ne_zero hdc hdc1
    field_simp
    ring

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

/-! ### The bound on the distortion with side information -/

lemma distortion_des_le {dB t : ℕ} {P : Fin t → Matrix (Fin dB) (Fin dB) ℂ} (ht : 0 < t)
    (hP : IsStateTwoDesign P) :
    distortion (designMeas P) ≤ (dB : ENNReal) ^ 2 * ((dB : ENNReal) + 1) := by
  have hd := des_dpos ht hP
  have hd1 : (1 : ℝ) ≤ dB := by exact_mod_cast hd
  have hc : (dB : ENNReal) ^ 2 * ((dB : ENNReal) + 1) =
      ENNReal.ofReal ((dB : ℝ) ^ 2 * ((dB : ℝ) + 1)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  unfold distortion
  refine iSup_le fun dA => iSup_le fun ξ => iSup_le fun hξ => iSup_le fun _ => iSup_le fun _ => ?_
  refine ENNReal.div_le_of_le_mul ?_
  rw [hc, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := lemma_D_1' P ht hP dA ξ hξ
  rw [div_le_iff₀ (by positivity)] at h
  linarith

theorem fBside_le' : ∀ dB : ℕ, 1 ≤ dB →
    fBside dB ≤ (dB : ENNReal) ^ 2 * ((dB : ENNReal) + 1) := by
  intro dB hd
  obtain ⟨t, P, ht, hP⟩ := two_design_exists' dB hd
  refine le_trans ?_ (distortion_des_le ht hP)
  unfold fBside
  exact iInf_le_of_le t (iInf_le_of_le (designMeas P) (iInf_le_of_le (des_povm ht hP) le_rfl))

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

lemma lemma_2_1_core {dA t n : ℕ} (ρ : (Fin (n + 1) → Fin t) → Matrix (Fin dA) (Fin dA) ℂ)
    (hpos : ∀ z, (ρ z).PosSemidef) (htr : ∑ z, Matrix.trace (ρ z) = 1)
    :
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

theorem lemma_2_1' {dA t n : ℕ} (ρ : (Fin (n + 1) → Fin t) → Matrix (Fin dA) (Fin dA) ℂ)
    (hpos : ∀ z, (ρ z).PosSemidef) (htr : ∑ z, Matrix.trace (ρ z) = 1)
    (_hsym : ∀ (π : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → Fin t), ρ (z ∘ π) = ρ z) :
    ∃ m : ℕ, m ≤ n ∧
      ∑ w : Fin m → Fin t, pZ ρ m w * (WildeQIT.traceNorm (condAZ ρ m w - prodAZ ρ m w)) ^ 2 ≤
        2 * Real.log 2 * Real.logb 2 (dA : ℝ) / ((n : ℝ) + 1) :=
  lemma_2_1_core ρ hpos htr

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

theorem conditional_constraints' {dA dB cA cB t n : ℕ}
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

/-! ### Compactness -/

lemma isCompact_convexHull_fd {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  set d := Module.finrank ℝ E
  let Φ : (Fin (d+1) → ℝ) × (Fin (d+1) → E) → E := fun p => ∑ i, p.1 i • p.2 i
  have hΦ : Continuous Φ := by
    unfold Φ
    fun_prop
  have hD : IsCompact (stdSimplex ℝ (Fin (d+1)) ×ˢ Set.pi Set.univ (fun _ : Fin (d+1) => s)) :=
    (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi (fun _ => hs))
  suffices h : convexHull ℝ s =
      Φ '' (stdSimplex ℝ (Fin (d+1)) ×ˢ Set.pi Set.univ (fun _ : Fin (d+1) => s)) by
    rw [h]; exact hD.image hΦ
  apply Set.Subset.antisymm
  · intro x hx
    rw [convexHull_eq_union] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨t, hts, hai, hxt⟩ := hx
    have hcard : Fintype.card t ≤ Fintype.card (Fin (d+1)) := by
      have h1 := hai.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) ≤ d :=
        Submodule.finrank_le _
      simp only [Fintype.card_fin]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    let e' : E → Fin (d+1) := fun y => if h : y ∈ t then e ⟨y, h⟩ else 0
    have he' : Set.InjOn e' t := by
      intro a ha b hb hab
      have ha' : a ∈ t := ha
      have hb' : b ∈ t := hb
      simp only [e', dif_pos ha', dif_pos hb'] at hab
      exact congrArg Subtype.val (e.injective hab)
    rw [Finset.mem_convexHull'] at hxt
    obtain ⟨w, hw0, hw1, hwx⟩ := hxt
    let P : Fin (d+1) → E := fun j => if j ∈ e' '' t then Function.invFunOn e' t j else y₀
    let W : Fin (d+1) → ℝ := fun j => if j ∈ e' '' t then w (Function.invFunOn e' t j) else 0
    have hinv : ∀ y ∈ t, Function.invFunOn e' t (e' y) = y := fun y hy =>
      he'.leftInvOn_invFunOn (by exact hy)
    have hmemim : ∀ y ∈ t, e' y ∈ e' '' (t : Set E) := fun y hy => Set.mem_image_of_mem e' hy
    refine ⟨(W, P), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro j
      simp only [W]
      split_ifs with hj
      · exact hw0 _ (Function.invFunOn_mem hj)
      · exact le_rfl
    · rw [← hw1]; symm
      apply Finset.sum_of_injOn e' he' (by intro a _; simp)
      · intro j _ hj; simp only [W, if_neg hj]
      · intro y hy; simp only [W, if_pos (hmemim y hy), hinv y hy]
    · intro j _
      simp only [P]
      split_ifs with hj
      · exact hts (Function.invFunOn_mem hj)
      · exact hy₀
    · show ∑ i, W i • P i = x
      rw [← hwx]; symm
      apply Finset.sum_of_injOn e' he' (by intro a _; simp)
      · intro j _ hj; simp only [W, if_neg hj, zero_smul]
      · intro y hy; simp only [W, P, if_pos (hmemim y hy), hinv y hy]
  · rintro _ ⟨⟨w, p⟩, ⟨⟨hw0, hw1⟩, hp⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw0 i) hw1
      (fun i _ => subset_convexHull ℝ s (hp i (Set.mem_univ i)))

lemma isCompact_density (d : ℕ) :
    IsCompact {σ : Matrix (Fin d) (Fin d) ℂ | IsDensityOperator σ} := by
  let S : Set (Matrix (Fin d) (Fin d) ℂ) := {T | ∑ j, ∑ i, ‖T i j‖ ^ 2 = 1}
  have htr : ∀ T : Matrix (Fin d) (Fin d) ℂ,
      (Tᴴ * T).trace = ((∑ j, ∑ i, ‖T i j‖ ^ 2 : ℝ) : ℂ) := by
    intro T
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, conj_mul_self_eq_norm_sq]
    push_cast; rfl
  have hSc : IsCompact S := by
    have h1 : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.pi Set.univ fun _ : Fin d =>
        Metric.closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    refine IsCompact.of_isClosed_subset h1 ?_ ?_
    · refine isClosed_eq ?_ continuous_const
      exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
        ((continuous_id.matrix_elem i j).norm.pow 2)
    · intro T hT i _ j _
      rw [mem_closedBall_zero_iff]
      have h2 : ‖T i j‖ ^ 2 ≤ 1 := by
        have hT' : ∑ j, ∑ i, ‖T i j‖ ^ 2 = 1 := hT
        rw [← hT']
        refine (Finset.single_le_sum (f := fun i => ‖T i j‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)).trans ?_
        exact Finset.single_le_sum (f := fun j => ∑ i, ‖T i j‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [norm_nonneg (T i j)]
  have himg : {σ : Matrix (Fin d) (Fin d) ℂ | IsDensityOperator σ} = (fun T => Tᴴ * T) '' S := by
    ext σ
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := posSemidef_eq_sqrt_conjTranspose_mul h1
      refine ⟨CFC.sqrt σ, ?_, h3.symm⟩
      have h4 := htr (CFC.sqrt σ)
      rw [← h3, h2] at h4
      change ∑ j, ∑ i, ‖CFC.sqrt σ i j‖ ^ 2 = 1
      exact_mod_cast h4.symm
    · rintro ⟨T, hT, rfl⟩
      refine ⟨Matrix.posSemidef_conjTranspose_mul_self T, ?_⟩
      have hT' : ∑ j, ∑ i, ‖T i j‖ ^ 2 = 1 := hT
      change (Tᴴ * T).trace = 1
      rw [htr, hT', Complex.ofReal_one]
  rw [himg]
  exact hSc.image (by fun_prop)

/-- States satisfying a linear constraint. -/
def cSt {d c : ℕ} (Λ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ)
    (X : Matrix (Fin c) (Fin c) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {σ | IsDensityOperator σ ∧ Λ σ = X}

lemma isCompact_cSt {d c : ℕ} (Λ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ)
    (X : Matrix (Fin c) (Fin c) ℂ) : IsCompact (cSt Λ X) := by
  have hc : Continuous Λ := LinearMap.continuous_of_finiteDimensional Λ
  have : cSt Λ X = {σ | IsDensityOperator σ} ∩ {σ | Λ σ = X} := rfl
  rw [this]
  exact (isCompact_density d).inter_right (isClosed_eq hc continuous_const)

/-- Feasible product states. -/
def pSt {dA dB cA cB : ℕ} (Λ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin cA) (Fin cA) ℂ)
    (Γ : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Matrix (Fin cB) (Fin cB) ℂ)
    (X : Matrix (Fin cA) (Fin cA) ℂ) (Y : Matrix (Fin cB) (Fin cB) ℂ) :
    Set (Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :=
  (fun p : Matrix (Fin dA) (Fin dA) ℂ × Matrix (Fin dB) (Fin dB) ℂ => p.1 ⊗ₖ p.2) ''
    (cSt Λ X ×ˢ cSt Γ Y)

lemma isCompact_hull_pSt {dA dB cA cB : ℕ}
    (Λ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin cA) (Fin cA) ℂ)
    (Γ : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Matrix (Fin cB) (Fin cB) ℂ)
    (X : Matrix (Fin cA) (Fin cA) ℂ) (Y : Matrix (Fin cB) (Fin cB) ℂ) :
    IsCompact (convexHull ℝ (pSt Λ Γ X Y)) := by
  apply isCompact_convexHull_fd
  refine ((isCompact_cSt Λ X).prod (isCompact_cSt Γ Y)).image ?_
  refine continuous_matrix fun i j => ?_
  exact (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)

lemma herm_hull_pSt {dA dB cA cB : ℕ}
    {Λ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin cA) (Fin cA) ℂ}
    {Γ : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Matrix (Fin cB) (Fin cB) ℂ}
    {X : Matrix (Fin cA) (Fin cA) ℂ} {Y : Matrix (Fin cB) (Fin cB) ℂ}
    {κ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (h : κ ∈ convexHull ℝ (pSt Λ Γ X Y)) :
    κ.IsHermitian := by
  have hc : Convex ℝ {κ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ | κ.IsHermitian} := by
    intro x hx y hy a b _ _ _
    change (a • x + b • y)ᴴ = a • x + b • y
    have hx' : xᴴ = x := hx
    have hy' : yᴴ = y := hy
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hx', hy']
    simp
  refine convexHull_min ?_ hc h
  rintro _ ⟨⟨σ, ω⟩, ⟨hσ, hω⟩, rfl⟩
  change (σ ⊗ₖ ω)ᴴ = σ ⊗ₖ ω
  rw [Matrix.conjTranspose_kronecker, hσ.1.1.isHermitian.eq, hω.1.1.isHermitian.eq]

lemma traceNorm_lsc {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {s : Set (Matrix n n ℂ)} (hs : ∀ κ ∈ s, κ.IsHermitian) :
    LowerSemicontinuousOn (fun κ => traceNorm (A - κ)) s := by
  intro x hx y hy
  obtain ⟨S, _, hS, h⟩ := exists_sign (hA.sub (hs x hx))
  have hcont : Continuous fun κ : Matrix n n ℂ => (Matrix.trace (S * (A - κ))).re := by
    refine Complex.continuous_re.comp ?_
    exact (continuous_const.matrix_mul (continuous_const.sub continuous_id)).matrix_trace
  have h1 : ∀ᶠ κ in 𝓝 x, y < (Matrix.trace (S * (A - κ))).re := by
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    change y < (Matrix.trace (S * (A - x))).re
    rw [h]; exact hy
  exact (h1.filter_mono nhdsWithin_le_nhds).mono fun κ hκ =>
    lt_of_lt_of_le hκ (re_trace_isometry_le hS _)

/-! ### The approximating mixture for a fixed measurement -/

lemma trace_pTL {α β : Type} [Fintype α] [Fintype β] (ξ : Matrix (α × β) (α × β) ℂ) :
    (partialTraceLeft ξ).trace = ξ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeft, Matrix.of_apply]
  rw [Fintype.sum_prod_type_right]

lemma trace_pTR {α β : Type} [Fintype α] [Fintype β] (ξ : Matrix (α × β) (α × β) ℂ) :
    (partialTraceRight ξ).trace = ξ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

lemma pTL_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ξ : Matrix (α × β) (α × β) ℂ} (h : ξ.PosSemidef) : (partialTraceLeft ξ).PosSemidef := by
  have : partialTraceLeft ξ = ∑ a, ξ.submatrix (fun b => (a, b)) (fun b => (a, b)) := by
    ext b b'; simp [partialTraceLeft, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun a _ => h.submatrix _

lemma pTR_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ξ : Matrix (α × β) (α × β) ℂ} (h : ξ.PosSemidef) : (partialTraceRight ξ).PosSemidef := by
  have : partialTraceRight ξ = ∑ b, ξ.submatrix (fun a => (a, b)) (fun a => (a, b)) := by
    ext b b'; simp [partialTraceRight, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun a _ => h.submatrix _

lemma slB_trace_pTL {α β : Type} [Fintype α] [Fintype β] (E : Matrix β β ℂ)
    (ξ : Matrix (α × β) (α × β) ℂ) :
    (slB E ξ).trace = ∑ b, ∑ b', E b' b * partialTraceLeft ξ b b' := by
  simp only [Matrix.trace, Matrix.diag_apply, slB, partialTraceLeft, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- `τ/p − σ ⊗ ω` for the normalized marginals `σ`, `ω` of `τ/p`. -/
noncomputable def xiOf {α β : Type} [Fintype α] [Fintype β]
    (τ : Matrix (α × β) (α × β) ℂ) (p : ℂ) : Matrix (α × β) (α × β) ℂ :=
  p⁻¹ • τ - (p⁻¹ • partialTraceRight τ) ⊗ₖ (p⁻¹ • partialTraceLeft τ)

lemma slB_xiOf {α β : Type} [Fintype α] [Fintype β] (τ : Matrix (α × β) (α × β) ℂ) (p : ℂ)
    (E : Matrix β β ℂ) :
    slB E (xiOf τ p) = p⁻¹ • slB E τ - (p⁻¹ * (slB E τ).trace) • (p⁻¹ • partialTraceRight τ) := by
  ext a a'
  rw [slB_trace_pTL]
  simp only [xiOf, slB, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

lemma pTR_xiOf {α β : Type} [Fintype α] [Fintype β] {τ : Matrix (α × β) (α × β) ℂ} {p : ℂ}
    (hp : p ≠ 0) (h : τ.trace = p) : partialTraceRight (xiOf τ p) = 0 := by
  classical
  rw [← slB_one, slB_xiOf, slB_one, trace_pTR, h, inv_mul_cancel₀ hp, one_smul, sub_self]

lemma pTL_xiOf {α β : Type} [Fintype α] [Fintype β] {τ : Matrix (α × β) (α × β) ℂ} {p : ℂ}
    (hp : p ≠ 0) (h : τ.trace = p) : partialTraceLeft (xiOf τ p) = 0 := by
  ext b b'
  have h1 : partialTraceLeft (xiOf τ p) b b' =
      p⁻¹ * partialTraceLeft τ b b' - (p⁻¹ * (partialTraceRight τ).trace) *
        (p⁻¹ * partialTraceLeft τ b b') := by
    simp only [xiOf, partialTraceLeft, partialTraceRight, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h1, trace_pTR, h, inv_mul_cancel₀ hp, one_mul, sub_self]
  rfl

lemma smul_real_herm {n : Type} [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, hA.eq]; simp

lemma xiOf_herm {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {τ : Matrix (α × β) (α × β) ℂ} (hτ : τ.PosSemidef) (p : ℝ) :
    (xiOf τ (p : ℂ)).IsHermitian := by
  unfold xiOf
  rw [← Complex.ofReal_inv]
  refine (smul_real_herm hτ.isHermitian _).sub ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_kronecker, (smul_real_herm (pTR_psd hτ).isHermitian _).eq,
    (smul_real_herm (pTL_psd hτ).isHermitian _).eq]

lemma rg_zero_pTR {dA d n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin d)) (Fin dA × (Fin (n + 1) → Fin d)) ℂ) :
    partialTraceRight (rg 0 ρ) = keepAB1 ρ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceRight, rg, keepAB1, Matrix.of_apply, Matrix.submatrix_apply,
    Fin.insertNth_zero']
  rfl

lemma density_smul_of_trace {n : Type} [Fintype n] {A : Matrix n n ℂ} (hA : A.PosSemidef) {p : ℝ}
    (hp : 0 < p) (h : A.trace = (p : ℂ)) : IsDensityOperator (((p : ℂ))⁻¹ • A) := by
  refine ⟨?_, ?_⟩
  · rw [← Complex.ofReal_inv]
    exact hA.smul (ofReal_nonneg_complex (inv_nonneg.mpr hp.le))
  · rw [Matrix.trace_smul, h, smul_eq_mul, inv_mul_cancel₀ (by exact_mod_cast hp.ne')]

section Main
variable {dA dB cA cB n : ℕ}
  {ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ}
  {Λ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin cA) (Fin cA) ℂ}
  {Γ : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Matrix (Fin cB) (Fin cB) ℂ}
  {X : Matrix (Fin cA) (Fin cA) ℂ} {Y : Matrix (Fin cB) (Fin cB) ℂ}

lemma core_mixture (hρ : IsDensityOperator ρ)
    (hsym : ∀ π : Equiv.Perm (Fin (n + 1)), permB π ρ = ρ)
    (hΛ : applyFirst Λ ρ = X ⊗ₖ trA ρ)
    (hΓ : applyLast Γ (splitLast (trA ρ)) = trLast (trA ρ) ⊗ₖ Y)
    {t : ℕ} {M : Fin t → Matrix (Fin dB) (Fin dB) ℂ} (hM : IsPOVM M) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (σ : ι → Matrix (Fin dA) (Fin dA) ℂ)
      (ω : ι → Matrix (Fin dB) (Fin dB) ℂ) (ξ : ι → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, p i ≠ 0 → σ i ∈ cSt Λ X ∧ ω i ∈ cSt Γ Y ∧ (ξ i).IsHermitian ∧
        partialTraceRight (ξ i) = 0 ∧ partialTraceLeft (ξ i) = 0) ∧
      keepAB1 ρ - ∑ i, (p i : ℂ) • (σ i ⊗ₖ ω i) = ∑ i, (p i : ℂ) • ξ i ∧
      ∑ i, p i * traceNorm (measB M (ξ i)) ≤
        Real.sqrt (2 * Real.log 2 * Real.logb 2 (dA : ℝ) / ((n : ℝ) + 1)) := by
  let ρZ : (Fin (n + 1) → Fin t) → Matrix (Fin dA) (Fin dA) ℂ :=
    fun z => slB (piK fun s => M (z s)) ρ
  have hpos : ∀ z, (ρZ z).PosSemidef := fun z => slB_psd (piK_psd fun s => hM.1 _) hρ.1
  have htr : ∑ z, Matrix.trace (ρZ z) = 1 := by
    have h1 : margZ ρZ 0 (fun i => i.elim0) = ∑ z, ρZ z := by
      unfold margZ
      rw [Finset.filter_true_of_mem (by intro z _ i h; exact absurd h (Nat.not_lt_zero _))]
    rw [← Matrix.trace_sum, ← h1, margZ_eff hM]
    have h2 : eff (n + 1) M 0 (fun i => i.elim0) = fun _ => 1 := by
      ext1 s; simp [eff]
    rw [h2, piK_one, trace_slB_one, hρ.2]
  obtain ⟨m, hm, hbound⟩ := lemma_2_1_core ρZ hpos htr
  let m' : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  let τ : (Fin m → Fin t) → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ := fun w => tau ρ M m' w
  let p : (Fin m → Fin t) → ℝ := fun w => pZ ρZ m w
  have hτ : ∀ w, (τ w).PosSemidef := fun w =>
    slB_psd (piK_psd (eff_psd hM _ _)) (hρ.1.submatrix _)
  have hmarg : ∀ w, margZ ρZ m w = partialTraceRight (τ w) := fun w => by
    rw [margZ_eff hM, ← slB_one]
    exact slB_eff_eq_tau ρ M m' w
  have hmarg2 : ∀ w z, margZ ρZ (m + 1) (Fin.snoc (α := fun _ => Fin t) w z) =
      slB (M z) (τ w) := fun w z => by
    rw [margZ_eff hM]
    exact slB_eff_snoc_eq_tau ρ M m' w z
  have hp0 : ∀ w, 0 ≤ p w := fun w => pZ_nonneg hpos m w
  have hp1 : ∑ w, p w = 1 := pZ_sum htr m (by omega)
  have hτtr : ∀ w, (τ w).trace = (p w : ℂ) := fun w => by
    rw [pZ_coe hpos, hmarg, trace_pTR]
  refine ⟨Fin m → Fin t, inferInstance, p, fun w => ((p w : ℂ))⁻¹ • partialTraceRight (τ w),
    fun w => ((p w : ℂ))⁻¹ • partialTraceLeft (τ w), fun w => xiOf (τ w) (p w), hp0, hp1,
    ?_, ?_, ?_⟩
  · intro w hw
    have hw0 : 0 < p w := lt_of_le_of_ne (hp0 w) (Ne.symm hw)
    have hwc : (p w : ℂ) ≠ 0 := by exact_mod_cast hw
    refine ⟨⟨density_smul_of_trace (pTR_psd (hτ w)) hw0 (by rw [trace_pTR, hτtr]), ?_⟩,
      ⟨density_smul_of_trace (pTL_psd (hτ w)) hw0 (by rw [trace_pTL, hτtr]), ?_⟩,
      xiOf_herm (hτ w) _, pTR_xiOf hwc (hτtr w), pTL_xiOf hwc (hτtr w)⟩
    · have h1 : partialTraceRight (τ w) = slB (piK (eff (n + 1) M m w)) ρ := by
        rw [← slB_one]; exact (slB_eff_eq_tau ρ M m' w).symm
      rw [map_smul, h1, constraint_A hΛ, ← h1, trace_pTR, hτtr, smul_smul, inv_mul_cancel₀ hwc,
        one_smul]
    · have h1 : Γ (partialTraceLeft (τ w)) = (τ w).trace • Y := constraint_B hsym hΓ _ m'
      rw [map_smul, h1, hτtr, smul_smul, inv_mul_cancel₀ hwc, one_smul]
  · have h1 : ∀ w, (p w : ℂ) • xiOf (τ w) (p w) = τ w - (p w : ℂ) •
        ((((p w : ℂ))⁻¹ • partialTraceRight (τ w)) ⊗ₖ (((p w : ℂ))⁻¹ • partialTraceLeft (τ w))) := by
      intro w
      unfold xiOf
      rw [smul_sub]
      congr 1
      by_cases hw : p w = 0
      · have : τ w = 0 := by
          rw [← (hτ w).trace_eq_zero_iff, hτtr, hw, Complex.ofReal_zero]
        rw [this]; simp
      · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hw), one_smul]
    simp only [h1]
    rw [Finset.sum_sub_distrib]
    congr 1
    have h2 : ∑ w, τ w = slB (∑ w, piK (eff n M m w)) (rg m' ρ) := by
      rw [slB_sum_left]; rfl
    rw [h2, piK_eff_sum hM hm, rg_sym hsym m' 0, slB_one, rg_zero_pTR]
  · have hmeas : ∀ w, p w ≠ 0 → measB M (xiOf (τ w) (p w)) = condAZ ρZ m w - prodAZ ρZ m w := by
      intro w hw
      rw [measB_eq_blockDiagonal]
      unfold condAZ prodAZ
      rw [← Matrix.blockDiagonal_sub]
      congr 1; ext1 z
      rw [Pi.sub_apply, slB_xiOf, hmarg2, hmarg, Complex.ofReal_div,
        pZ_coe hpos (m + 1) (Fin.snoc (α := fun _ => Fin t) w z), hmarg2]
      congr 2
      rw [div_eq_inv_mul]
    let N : (Fin m → Fin t) → ℝ := fun w => traceNorm (condAZ ρZ m w - prodAZ ρZ m w)
    have h1 : ∑ w, p w * traceNorm (measB M (xiOf (τ w) (p w))) = ∑ w, p w * N w := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : p w = 0
      · rw [hw, zero_mul, zero_mul]
      · rw [hmeas w hw]
    rw [h1]
    exact Real.le_sqrt_of_sq_le ((sq_mean_le p N hp0 hp1).trans hbound)

/-- Comparison of a minimizer with the mixture of a fixed measurement. -/
lemma claim_min (hρ : IsDensityOperator ρ)
    (hsym : ∀ π : Equiv.Perm (Fin (n + 1)), permB π ρ = ρ)
    (hΛ : applyFirst Λ ρ = X ⊗ₖ trA ρ)
    (hΓ : applyLast Γ (splitLast (trA ρ)) = trLast (trA ρ) ⊗ₖ Y)
    {κ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hκ : ∀ κ' ∈ convexHull ℝ (pSt Λ Γ X Y),
      traceNorm (keepAB1 ρ - κ) ≤ traceNorm (keepAB1 ρ - κ'))
    {t : ℕ} {M : Fin t → Matrix (Fin dB) (Fin dB) ℂ} (hM : IsPOVM M) {D : ℝ} (hD : 0 ≤ D)
    (hbd : ∀ ξ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ, ξ.IsHermitian →
      partialTraceRight ξ = 0 → partialTraceLeft ξ = 0 → traceNorm ξ ≤ D * traceNorm (measB M ξ)) :
    traceNorm (keepAB1 ρ - κ) ≤
      D * Real.sqrt (2 * Real.log 2 * Real.logb 2 (dA : ℝ) / ((n : ℝ) + 1)) := by
  obtain ⟨ι, _, p, σ, ω, ξ, hp0, hp1, hcond, hsum, hle⟩ := core_mixture hρ hsym hΛ hΓ hM
  have hmem : ∑ i, (p i : ℂ) • (σ i ⊗ₖ ω i) ∈ convexHull ℝ (pSt Λ Γ X Y) := by
    have h1 : ∑ i, (p i : ℂ) • (σ i ⊗ₖ ω i) =
        ∑ i ∈ Finset.univ.filter (fun i => p i ≠ 0), p i • (σ i ⊗ₖ ω i) := by
      rw [Finset.sum_filter_of_ne]
      · refine Finset.sum_congr rfl fun i _ => ?_
        ext a b; simp
      · intro i _ h hpi
        exact h (by rw [hpi, zero_smul])
    rw [h1]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hp0 i) ?_ fun i hi => ?_
    · rw [Finset.sum_filter_ne_zero, hp1]
    · have := hcond i (Finset.mem_filter.mp hi).2
      exact subset_convexHull ℝ _ ⟨(σ i, ω i), ⟨this.1, this.2.1⟩, rfl⟩
  refine (hκ _ hmem).trans ?_
  rw [hsum]
  refine (traceNorm_sum_le _ _ fun i _ => ?_).trans ?_
  · by_cases hi : p i = 0
    · rw [hi, Complex.ofReal_zero, zero_smul]; exact Matrix.isHermitian_zero
    · exact smul_real_herm (hcond i hi).2.2.1 _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hD)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : p i = 0
    · rw [hi, Complex.ofReal_zero, zero_smul]
      have : traceNorm (0 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) ≤ 0 := by
        have := traceNorm_sub_le (n := Fin dA × Fin dB) (Matrix.PosSemidef.zero (R := ℂ))
          (Matrix.PosSemidef.zero (R := ℂ))
        simpa using this
      simpa using this
    · obtain ⟨_, _, hH, h1, h2⟩ := hcond i hi
      calc _ ≤ p i * traceNorm (ξ i) := traceNorm_smul_real hH (hp0 i)
        _ ≤ p i * (D * traceNorm (measB M (ξ i))) :=
            mul_le_mul_of_nonneg_left (hbd _ hH h1 h2) (hp0 i)
        _ = _ := by ring

end Main

/-! ### Measuring `A` as well, and the final assembly -/

lemma trace_kron_mul {dA dB : ℕ} (E : Matrix (Fin dA) (Fin dA) ℂ) (F : Matrix (Fin dB) (Fin dB) ℂ)
    (ξ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    ((E ⊗ₖ F) * ξ).trace = (E * slB F ξ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, slB, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring

lemma posSemidef_diagonal_complex {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := by
  have h : d = fun i => (((d i).re : ℝ) : ℂ) := by
    ext1 i
    have := Complex.le_def.mp (hd i)
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im, ← this.2, Complex.zero_im]
  rw [h]
  exact posSemidef_diagonal_ofReal _ fun i => (Complex.le_def.mp (hd i)).1

lemma trace_mul_posSemidef_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ Matrix.trace (A * B) := by
  have h : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.isHermitian.eq,
      hB.isHermitian.eq, Matrix.trace_mul_comm]
  refine Complex.le_def.mpr ⟨trace_mul_posSemidef_re_nonneg hA hB, ?_⟩
  exact (Complex.conj_eq_iff_im.mp h).symm

lemma traceNorm_measAB_le {dA dB tA tB : ℕ} {MA : Fin tA → Matrix (Fin dA) (Fin dA) ℂ}
    {MB : Fin tB → Matrix (Fin dB) (Fin dB) ℂ} (hA : IsPOVM MA) (hB : IsPOVM MB)
    {ξ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hξ : ξ.IsHermitian) :
    traceNorm (measAB MA MB ξ) ≤ traceNorm (measB MB ξ) := by
  rw [traceNorm_measB (fun z => (hB.1 z).isHermitian) hξ]
  choose P Q hP hQ hPQ htr using fun y => exists_jordan (slB_herm (hB.1 y).isHermitian hξ)
  have e : measAB MA MB ξ = Matrix.diagonal (fun xy : Fin tA × Fin tB => (MA xy.1 * P xy.2).trace) -
      Matrix.diagonal (fun xy : Fin tA × Fin tB => (MA xy.1 * Q xy.2).trace) := by
    unfold measAB
    rw [Matrix.diagonal_sub]
    congr 1; ext1 xy
    rw [trace_kron_mul, hPQ, Matrix.mul_sub, Matrix.trace_sub]
  rw [e]
  refine (traceNorm_sub_le
    (posSemidef_diagonal_complex _ fun xy => trace_mul_posSemidef_nonneg (hA.1 _) (hP _))
    (posSemidef_diagonal_complex _ fun xy => trace_mul_posSemidef_nonneg (hA.1 _) (hQ _))).trans
    (le_of_eq ?_)
  have hsum : ∀ R : Fin tB → Matrix (Fin dA) (Fin dA) ℂ,
      ∑ xy : Fin tA × Fin tB, (MA xy.1 * R xy.2).trace = ∑ y, (R y).trace := by
    intro R
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    change ∑ i, (MA i * R y).trace = _
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hA.2, Matrix.one_mul]
  rw [Matrix.trace_diagonal, Matrix.trace_diagonal, hsum, hsum, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => htr y

lemma ratio_bound {S : ENNReal} (hS : S ≠ ⊤) {x y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z)
    (h : ENNReal.ofReal x / ENNReal.ofReal y ≤ S) : x ≤ S.toReal * z := by
  rw [ENNReal.div_le_iff_le_mul (Or.inr hS) (Or.inl ENNReal.ofReal_ne_top)] at h
  rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  have h1 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hy)).mp h
  exact h1.trans (mul_le_mul_of_nonneg_left hyz ENNReal.toReal_nonneg)

theorem solution {dA dB cA cB : ℕ} (n : ℕ)
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ)
    (Λ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin cA) (Fin cA) ℂ)
    (Γ : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Matrix (Fin cB) (Fin cB) ℂ)
    (X : Matrix (Fin cA) (Fin cA) ℂ) (Y : Matrix (Fin cB) (Fin cB) ℂ)
    (hsym : ∀ π : Equiv.Perm (Fin (n + 1)), permB π ρ = ρ)
    (hΛ : applyFirst Λ ρ = X ⊗ₖ trA ρ)
    (hΓ : applyLast Γ (splitLast (trA ρ)) = trLast (trA ρ) ⊗ₖ Y) :
    ∃ (N : ℕ) (p : Fin N → ℝ) (σ : Fin N → Matrix (Fin dA) (Fin dA) ℂ)
      (ω : Fin N → Matrix (Fin dB) (Fin dB) ℂ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, WildeQIT.IsDensityOperator (σ i) ∧ Λ (σ i) = X) ∧
      (∀ i, WildeQIT.IsDensityOperator (ω i) ∧ Γ (ω i) = Y) ∧
      ENNReal.ofReal (WildeQIT.traceNorm (keepAB1 ρ - ∑ i, (p i : ℂ) • (σ i ⊗ₖ ω i))) ≤
        min (fAB dA dB) (fBside dB) *
          ENNReal.ofReal (Real.sqrt (2 * Real.log 2 * Real.logb 2 (dA : ℝ) / ((n : ℝ) + 1))) := by
  -- the dimension of `B` is positive
  have hdB : 1 ≤ dB := by
    rcases Nat.eq_zero_or_pos dB with rfl | h
    · exfalso
      have h1 := hρ.2
      have : IsEmpty (Fin dA × (Fin (n + 1) → Fin 0)) := ⟨fun p => (p.2 0).elim0⟩
      rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    · exact h
  obtain ⟨t₀, P, ht₀, hP⟩ := two_design_exists' dB hdB
  have hM₀ := des_povm ht₀ hP
  have hAB : (keepAB1 ρ).IsHermitian := by
    rw [← rg_zero_pTR]
    exact (pTR_psd (hρ.1.submatrix _)).isHermitian
  -- the set of mixtures is nonempty and compact
  have hne : (convexHull ℝ (pSt Λ Γ X Y)).Nonempty := by
    obtain ⟨ι, _, p, σ, ω, ξ, hp0, hp1, hcond, -, -⟩ := core_mixture hρ hsym hΛ hΓ hM₀
    have : ∃ i, p i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hp1
    obtain ⟨i, hi⟩ := this
    exact ⟨_, subset_convexHull ℝ _ ⟨(σ i, ω i), ⟨(hcond i hi).1, (hcond i hi).2.1⟩, rfl⟩⟩
  obtain ⟨κ, hκ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne (isCompact_hull_pSt Λ Γ X Y)
    (traceNorm_lsc hAB fun κ h => herm_hull_pSt h)
  have hmin' : ∀ κ' ∈ convexHull ℝ (pSt Λ Γ X Y),
      traceNorm (keepAB1 ρ - κ) ≤ traceNorm (keepAB1 ρ - κ') := isMinOn_iff.mp hmin
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hκ
  choose q hq hqz using hz
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hκeq : ∑ i, ((w (e.symm i) : ℝ) : ℂ) • ((q (e.symm i)).1 ⊗ₖ (q (e.symm i)).2) = κ := by
    rw [e.symm.sum_comp (fun j => ((w j : ℝ) : ℂ) • ((q j).1 ⊗ₖ (q j).2)), ← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hqz j]
    ext a b; simp
  refine ⟨Fintype.card ι, fun i => w (e.symm i), fun i => (q (e.symm i)).1,
    fun i => (q (e.symm i)).2, fun i => hw0 _, ?_, fun i => (hq _).1, fun i => (hq _).2, ?_⟩
  · rw [e.symm.sum_comp w, hw1]
  rw [hκeq]
  set c := Real.sqrt (2 * Real.log 2 * Real.logb 2 (dA : ℝ) / ((n : ℝ) + 1)) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  -- a bound for each measurement on `B`
  have key : ∀ {t : ℕ} {M : Fin t → Matrix (Fin dB) (Fin dB) ℂ}, IsPOVM M → ∀ S : ENNReal, S ≠ ⊤ →
      (∀ ξ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ, ξ.IsHermitian →
        partialTraceRight ξ = 0 → partialTraceLeft ξ = 0 →
        traceNorm ξ ≤ S.toReal * traceNorm (measB M ξ)) →
      ENNReal.ofReal (traceNorm (keepAB1 ρ - κ)) ≤ S * ENNReal.ofReal c := by
    intro t M hM S hS hb
    have h := claim_min hρ hsym hΛ hΓ hmin' hM ENNReal.toReal_nonneg hb
    calc _ ≤ ENNReal.ofReal (S.toReal * c) := ENNReal.ofReal_le_ofReal h
      _ = S * ENNReal.ofReal c := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hS]
  have hdist : ∀ {t : ℕ} {M : Fin t → Matrix (Fin dB) (Fin dB) ℂ}, IsPOVM M →
      distortion M ≠ ⊤ →
      ENNReal.ofReal (traceNorm (keepAB1 ρ - κ)) ≤ distortion M * ENNReal.ofReal c := by
    intro t M hM hS
    refine key hM _ hS fun ξ h1 h2 h3 => ratio_bound hS (traceNorm_nonneg _) le_rfl ?_
    unfold distortion
    exact le_iSup_of_le dA (le_iSup_of_le ξ (le_iSup_of_le h1 (le_iSup_of_le h2
      (le_iSup_of_le h3 le_rfl))))
  by_cases hcz : c = 0
  · have hfin : distortion (designMeas P) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (distortion_des_le ht₀ hP)
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
    have h := hdist hM₀ hfin
    rw [hcz, ENNReal.ofReal_zero, mul_zero] at h ⊢
    exact h
  · have hC0 : ENNReal.ofReal c ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact lt_of_le_of_ne hc0 (Ne.symm hcz)
    rw [← ENNReal.div_le_iff hC0 ENNReal.ofReal_ne_top]
    refine le_min ?_ ?_
    · unfold fAB
      refine le_iInf fun tA => le_iInf fun tB => le_iInf fun MA => le_iInf fun MB =>
        le_iInf fun hA => le_iInf fun hB => ?_
      set S := ⨆ (ξ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (_ : ξ.IsHermitian)
        (_ : WildeQIT.partialTraceRight ξ = 0) (_ : WildeQIT.partialTraceLeft ξ = 0),
        ENNReal.ofReal (WildeQIT.traceNorm ξ) /
          ENNReal.ofReal (WildeQIT.traceNorm (measAB MA MB ξ)) with hSdef
      by_cases hS : S = ⊤
      · rw [hS]; exact le_top
      · rw [ENNReal.div_le_iff hC0 ENNReal.ofReal_ne_top]
        refine key hB _ hS fun ξ h1 h2 h3 =>
          ratio_bound hS (traceNorm_nonneg _) (traceNorm_measAB_le hA hB h1) ?_
        rw [hSdef]
        exact le_iSup_of_le ξ (le_iSup_of_le h1 (le_iSup_of_le h2 (le_iSup_of_le h3 le_rfl)))
    · unfold fBside
      refine le_iInf fun t => le_iInf fun M => le_iInf fun hM => ?_
      by_cases hS : distortion M = ⊤
      · rw [hS]; exact le_top
      · rw [ENNReal.div_le_iff hC0 ENNReal.ofReal_ne_top]
        exact hdist hM hS
