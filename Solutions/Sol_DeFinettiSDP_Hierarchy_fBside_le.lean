import Mathlib
import Definitions.Def_DeFinettiSDP_Hierarchy_Distortion
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_DeFinettiSDP_Hierarchy_Systems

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

theorem solution : ∀ dB : ℕ, 1 ≤ dB →
    fBside dB ≤ (dB : ENNReal) ^ 2 * ((dB : ENNReal) + 1) := by
  intro dB hd
  obtain ⟨t, P, ht, hP⟩ := two_design_exists' dB hd
  refine le_trans ?_ (distortion_des_le ht hP)
  unfold fBside
  exact iInf_le_of_le t (iInf_le_of_le (designMeas P) (iInf_le_of_le (des_povm ht hP) le_rfl))
