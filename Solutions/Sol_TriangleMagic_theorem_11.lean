import Mathlib
import Definitions.Def_TriangleMagic_Witness
import Definitions.Def_TriangleMagic_RandomState
import Definitions.Def_TriangleMagic_TriangleCriterion

section
set_option autoImplicit false

open scoped Kronecker ComplexOrder Pointwise
open MeasureTheory TriangleMagic


lemma exp_le_one_add {x : ℝ} (hx : -(1/2) ≤ x) : Real.exp (x - x^2) ≤ 1 + x := by
  have hpos : 0 < 1 + x := by linarith
  rw [← Real.le_log_iff_exp_le hpos]
  rcases le_or_gt 0 x with h | h
  · refine le_trans ?_ (Real.le_log_one_add_of_nonneg h)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg h h, mul_nonneg h (mul_nonneg h h)]
  · set y := -x with hy
    have h1 := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [abs_lt]; constructor <;> linarith) 4
    have hya : |y| = y := abs_of_pos (by linarith)
    rw [hya] at h1
    have h2 := (abs_le.mp h1).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
    norm_num at h2
    have h3 : y ^ 5 / (1 - y) ≤ 2 * y^5 := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 < y^5 := by have : 0 < y := by linarith
                           positivity
      nlinarith
    have hxy : x = -y := by simp [hy]
    have hy0 : 0 < y := by linarith
    have hy1 : y ≤ 1/2 := by linarith
    have e1 : (1:ℝ) + x = 1 - y := by rw [hxy]; ring
    rw [e1, hxy]
    have a3 : y^3 ≤ y^2 * (1/2) := by nlinarith [sq_nonneg y]
    have a4 : y^4 ≤ y^2 * (1/4) := by nlinarith [sq_nonneg y, mul_pos hy0 hy0]
    have a5 : y^5 ≤ y^2 * (1/8) := by nlinarith [sq_nonneg y, mul_pos hy0 hy0, pow_pos hy0 3]
    nlinarith

lemma det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ) (hW : W.IsHermitian)
    (t : ℝ) (ht : t^2 * purity W ≤ 1/4) :
    (∃ B : Matrix ι ι ℂ, B.conjTranspose * B = 1 + (t:ℂ) • W) ∧
    Real.exp (t * W.trace.re - t^2 * purity W) ≤ ‖(1 + (t:ℂ) • W).det‖ := by
  set A := 1 + (t:ℂ) • W with hA
  have hAh : A.IsHermitian := by
    refine Matrix.IsHermitian.add Matrix.isHermitian_one ?_
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hW.eq]; simp
  have htr : ∑ i, hAh.eigenvalues i = Fintype.card ι + t * W.trace.re := by
    have := hAh.trace_eq_sum_eigenvalues
    have h2 := congrArg Complex.re this
    simp [hA, Matrix.trace_add, Matrix.trace_smul] at h2
    linarith
  have hsq : ∑ i, (hAh.eigenvalues i)^2 = (A * A).trace.re := by
    have h := hAh.spectral_theorem
    set U := hAh.eigenvectorUnitary
    set Dg : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues) with hDg
    have h' : A = (U : Matrix ι ι ℂ) * Dg * star (U : Matrix ι ι ℂ) := by
      simpa [Unitary.conjStarAlgAut_apply] using h
    have hU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
    have : A * A = (U : Matrix ι ι ℂ) * (Dg * Dg) * star (U : Matrix ι ι ℂ) := by
      calc A * A = ((U : Matrix ι ι ℂ) * Dg * star (U : Matrix ι ι ℂ)) * ((U : Matrix ι ι ℂ) * Dg * star (U : Matrix ι ι ℂ)) := by rw [← h']
        _ = (U : Matrix ι ι ℂ) * Dg * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) * Dg * star (U : Matrix ι ι ℂ) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_cycle, hU, Matrix.one_mul, hDg, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    simp [pow_two]
  have hsq' : ∑ i, (hAh.eigenvalues i - 1)^2 = t^2 * purity W := by
    have e : ∑ i, (hAh.eigenvalues i - 1)^2 = ∑ i, (hAh.eigenvalues i)^2 - 2 * ∑ i, hAh.eigenvalues i + Fintype.card ι := by
      have : ∀ i, (hAh.eigenvalues i - 1)^2 = (hAh.eigenvalues i)^2 - 2 * hAh.eigenvalues i + 1 := fun i => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [e, hsq, htr]
    have e2 : A * A = 1 + (2 * (t:ℂ)) • W + ((t:ℂ)^2) • (W * W) := by
      simp only [hA, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [e2]
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, purity, ovl]
    have : ((t:ℂ)^2) = ((t^2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    have : (2 * (t:ℂ)) = ((2 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.natCast_re]
    ring
  have hge : ∀ i, -(1/2) ≤ hAh.eigenvalues i - 1 := by
    intro i
    have : (hAh.eigenvalues i - 1)^2 ≤ 1/4 := by
      rw [← hsq'] at ht
      exact le_trans (Finset.single_le_sum (f := fun i => (hAh.eigenvalues i - 1)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) ht
    nlinarith
  refine ⟨?_, ?_⟩
  · have h := hAh.spectral_theorem
    set U := hAh.eigenvectorUnitary
    refine ⟨Matrix.diagonal (fun i => ((Real.sqrt (hAh.eigenvalues i) : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ), ?_⟩
    have h' : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues) * star (U : Matrix ι ι ℂ) := by
      simpa [Unitary.conjStarAlgAut_apply] using h
    rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal, ← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc]
    conv_rhs => rw [h']
    congr 2
    congr 1
    funext i
    have := hge i
    simp only [Pi.star_apply, Function.comp, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    rfl
  rw [hAh.det_eq_prod_eigenvalues, norm_prod]
  have : t * W.trace.re - t^2 * purity W = ∑ i, ((hAh.eigenvalues i - 1) - (hAh.eigenvalues i - 1)^2) := by
    rw [Finset.sum_sub_distrib, hsq', Finset.sum_sub_distrib, htr]; simp
  rw [this, Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  refine (exp_le_one_add (hge i)).trans ?_
  have : 1 + (hAh.eigenvalues i - 1) = hAh.eigenvalues i := by ring
  rw [this]
  simpa using le_abs_self (hAh.eigenvalues i)

lemma haar_bound {D : ℕ} (hD : 0 < D) (C : Matrix (Fin D) (Fin D) ℂ) (hC : C.det ≠ 0)
    (A : Set (DesignTest.PureVec D))
    (hA : ∀ s ∈ A, ‖Matrix.toEuclideanLin C (s : EuclideanSpace ℂ (Fin D))‖ < 1) 
    (hm : MeasurableSet A) :
    DesignTest.haarState D A ≤ ENNReal.ofReal (‖C.det‖ ^ 2)⁻¹ := by
  haveI : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  set E := EuclideanSpace ℂ (Fin D)
  set μ : Measure E := Measure.addHaar
  unfold DesignTest.haarState
  rw [Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' _ hm, Measure.toSphere_apply_univ]
  set f : E →ₗ[ℝ] E := (Matrix.toEuclideanLin C).restrictScalars ℝ with hf
  have hdet : LinearMap.det f = ‖C.det‖ ^ 2 := by
    have h1 : LinearMap.det f = Algebra.norm ℝ (LinearMap.det (Matrix.toEuclideanLin C)) :=
      LinearMap.det_restrictScalars
    have h2 : LinearMap.det (Matrix.toEuclideanLin C) = C.det := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [h1, h2, Algebra.norm_complex_eq]
    simp [Complex.normSq_eq_norm_sq]
  have hdne : LinearMap.det f ≠ 0 := by
    rw [hdet]; positivity
  have hsub : (Set.Ioo (0:ℝ) 1 • ((↑) '' A : Set E)) ⊆ f ⁻¹' (Metric.ball 0 1) := by
    rintro x ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul]
    have := hA s hs
    have h0 : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2
    have h3 : ‖f (s:E)‖ < 1 := this
    nlinarith [norm_nonneg r, norm_nonneg (f (s:E))]
  have hle := measure_mono (μ := μ) hsub
  rw [Measure.addHaar_preimage_linearMap μ hdne, hdet] at hle
  have hb0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hbt : μ (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hd0 : ((Module.finrank ℝ E : ℕ) : ENNReal) ≠ 0 := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos
    exact_mod_cast this.ne'
  have hdt : ((Module.finrank ℝ E : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  calc _ ≤ ((Module.finrank ℝ E : ℕ) : ENNReal) * (ENNReal.ofReal |(‖C.det‖ ^ 2)⁻¹| * μ (Metric.ball 0 1)) := by gcongr
    _ = _ := by rw [abs_of_nonneg (by positivity)]; ring

lemma ovl_reduced {n k : ℕ} (W : Mat n) (s : EuclideanSpace ℂ (Fin (2 ^ n * k))) :
    ovl W (reducedState s) = ∑ a : Fin k,
      (star (fun y => s (prodBasisEquiv n k (y, a))) ⬝ᵥ (W.mulVec fun y => s (prodBasisEquiv n k (y, a)))).re := by
  unfold ovl reducedState WildeQIT.partialTraceRight proj
  rw [← Complex.re_sum]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm' (s := (Finset.univ : Finset (Fin k))) (t := fun _ => Finset.univ) (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma norm_sq_eq {n k : ℕ} (s : EuclideanSpace ℂ (Fin (2 ^ n * k))) :
    ‖s‖ ^ 2 = ∑ a : Fin k, (star (fun y => s (prodBasisEquiv n k (y, a))) ⬝ᵥ (fun y => s (prodBasisEquiv n k (y, a)))).re := by
  rw [EuclideanSpace.norm_sq_eq, ← (prodBasisEquiv n k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma key (n k : ℕ) (hk : 1 ≤ k) (W : Mat n) (hW : W.IsHermitian) (t : ℝ) (ht0 : 0 < t)
    (ht : t^2 * purity W ≤ 1/4) :
    piProb n k {ρ | ovl W ρ < 0} ≤
      ENNReal.ofReal (Real.exp (-((k:ℝ) * (t * W.trace.re - t^2 * purity W)))) := by
  obtain ⟨⟨B, hB⟩, hdet⟩ := det_bound W hW t ht
  set e := prodBasisEquiv n k
  set C : Matrix (Fin (2^n*k)) (Fin (2^n*k)) ℂ := Matrix.reindex e e (B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) with hC
  have hCdet : C.det = B.det ^ k := by
    rw [hC, Matrix.det_reindex_self, Matrix.det_kronecker]; simp
  have hBd : ‖B.det‖ ^ 2 = ‖(1 + (t:ℂ) • W).det‖ := by
    rw [← hB, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, pow_two]
  have hpos : 0 < ‖B.det‖ ^ 2 := by rw [hBd]; exact lt_of_lt_of_le (Real.exp_pos _) hdet
  have hBne : B.det ≠ 0 := by
    intro h; rw [h] at hpos; simp at hpos
  have hCv : ∀ (s : EuclideanSpace ℂ (Fin (2^n*k))) (a : Fin k), 
      (fun x => (Matrix.toEuclideanLin C s) (e (x, a))) = B.mulVec (fun y => s (e (y, a))) := by
    intro s a
    funext x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [hC, Matrix.one_apply]
  have hnorm : ∀ s : EuclideanSpace ℂ (Fin (2^n*k)),
      ‖Matrix.toEuclideanLin C s‖^2 = ‖s‖^2 + t * ovl W (reducedState s) := by
    intro s
    rw [norm_sq_eq, norm_sq_eq, ovl_reduced, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCv s a]
    set v := fun y => s (e (y, a))
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hB, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
      Complex.re_ofReal_mul]
  refine (haar_bound (by positivity) C (by rw [hCdet]; exact pow_ne_zero _ hBne) _ ?_ ?_).trans ?_
  · intro s hs
    have h1 : ovl W (reducedState (s : EuclideanSpace ℂ (Fin (2^n*k)))) < 0 := hs
    have h2 := hnorm s
    have h3 : ‖(s : EuclideanSpace ℂ (Fin (2^n*k)))‖ = 1 := by simpa using s.2
    rw [h3] at h2
    have : ‖Matrix.toEuclideanLin C (s : EuclideanSpace ℂ (Fin (2^n*k)))‖^2 < 1 := by nlinarith
    nlinarith [norm_nonneg (Matrix.toEuclideanLin C (s : EuclideanSpace ℂ (Fin (2^n*k))))]
  · have hc : Continuous fun s : DesignTest.PureVec (2^n*k) => ovl W (reducedState (s : EuclideanSpace ℂ (Fin (2^n*k)))) := by
      simp only [ovl_reduced, dotProduct, Matrix.mulVec, Pi.star_apply]
      fun_prop
    exact (isOpen_lt hc continuous_const).measurableSet
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [hCdet, norm_pow, ← pow_mul, mul_comm k 2, pow_mul, hBd, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hdet k
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Kronecker ComplexOrder
open TriangleMagic QThermalClassical QThermalClassical.Supplement

namespace PA

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def pph (a b : Fin 4) : ℕ :=
  if a = 0 ∨ b = 0 ∨ a = b then 0
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1 else 3

def pw (a b : Fin 4) : Fin 4 := 
  if a = 0 then b else if b = 0 then a else if a = b then 0 else
    if a ≠ 1 ∧ b ≠ 1 then 1 else if a ≠ 2 ∧ b ≠ 2 then 2 else 3

lemma pauli1_mul (a b : Fin 4) : pauli1 a * pauli1 b = (Complex.I ^ pph a b) • pauli1 (pw a b) := by
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, pph, pw, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply, pow_succ])

lemma pauli1_herm (a : Fin 4) : (pauli1 a).conjTranspose = pauli1 a := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.conjTranspose_apply])

lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace]

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp fun q => M q * N q := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp [tensorOp, Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]
  simp

lemma tensorOp_trace (M : Q → Matrix Bool Bool ℂ) : (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]

lemma pauliOp_mul (P P' : PauliWord Q) : pauliOp P * pauliOp P' =
    (Complex.I ^ (∑ q, pph (P q) (P' q))) • pauliOp (fun q => pw (P q) (P' q)) := by
  unfold pauliOp
  rw [tensorOp_mul]
  simp only [pauli1_mul]
  rw [tensorOp_smul, Finset.prod_pow_eq_pow_sum]

lemma pauliOp_one : pauliOp (fun _ : Q => (0 : Fin 4)) = 1 := by
  unfold pauliOp
  simp only [pauli1, if_true]
  exact tensorOp_one

lemma pauliOp_sq (P : PauliWord Q) : pauliOp P * pauliOp P = 1 := by
  rw [pauliOp_mul]
  have h1 : ∀ a, pph a a = 0 := by decide
  have h2 : ∀ a, pw a a = 0 := by decide
  simp [h1, h2, pauliOp_one]

lemma pauliOp_herm (P : PauliWord Q) : (pauliOp P).conjTranspose = pauliOp P := by
  ext a b
  simp only [pauliOp, tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  conv_rhs => rw [← pauli1_herm]
  rfl

lemma pauliOp_trace (P : PauliWord Q) (hP : P ≠ fun _ => 0) : (pauliOp P).trace = 0 := by
  unfold pauliOp
  rw [tensorOp_trace]
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hP
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  rw [pauli1_trace, if_neg hq]

lemma I_pow_mod (k : ℕ) : ∃ j : Fin 4, Complex.I ^ k = Complex.I ^ (j : ℕ) :=
  ⟨⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, (Complex.I_pow_eq_pow_mod k)⟩

lemma mem_pg (k : ℕ) (P : PauliWord Q) : (Complex.I ^ k) • pauliOp P ∈ pauliGroup Q := by
  obtain ⟨j, hj⟩ := I_pow_mod k
  exact ⟨j, P, by rw [hj]⟩

lemma pg_mul {g h : Op Q} (hg : g ∈ pauliGroup Q) (hh : h ∈ pauliGroup Q) : g * h ∈ pauliGroup Q := by
  obtain ⟨j, P, rfl⟩ := hg
  obtain ⟨k, P', rfl⟩ := hh
  rw [Matrix.smul_mul, Matrix.mul_smul, pauliOp_mul, smul_smul, smul_smul, ← pow_add, ← pow_add]
  exact mem_pg _ _

lemma pg_one : (1 : Op Q) ∈ pauliGroup Q := by
  have := mem_pg (Q := Q) 0 (fun _ => 0)
  simpa [pauliOp_one] using this

lemma pg_neg {g : Op Q} (hg : g ∈ pauliGroup Q) : -g ∈ pauliGroup Q := by
  obtain ⟨j, P, rfl⟩ := hg
  have := mem_pg (Q := Q) (j + 2) P
  rw [pow_add, Complex.I_sq] at this
  simpa using this

lemma pg_smulI {g : Op Q} (hg : g ∈ pauliGroup Q) (k : ℕ) : (Complex.I^k) • g ∈ pauliGroup Q := by
  obtain ⟨j, P, rfl⟩ := hg
  rw [smul_smul, ← pow_add]
  exact mem_pg _ P

lemma one_ne_neg_one : (1 : Op Q) ≠ -1 := by
  intro h
  have := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  simp at this
  norm_num at this

/-- square of an element -/
lemma pg_sq {g : Op Q} (hg : g ∈ pauliGroup Q) : (g * g = 1 ∧ g.conjTranspose = g) ∨ (g * g = -1 ∧ g.conjTranspose = -g) := by
  obtain ⟨j, P, rfl⟩ := hg
  rw [Matrix.smul_mul, Matrix.mul_smul, pauliOp_sq, smul_smul, Matrix.conjTranspose_smul, pauliOp_herm]
  fin_cases j <;> simp [pow_succ]

lemma pg_trace {g : Op Q} (hg : g ∈ pauliGroup Q) (h1 : ∀ k : ℕ, g ≠ (Complex.I^k) • 1) : g.trace = 0 := by
  obtain ⟨j, P, rfl⟩ := hg
  by_cases hP : P = fun _ => 0
  · subst hP
    rw [pauliOp_one] at h1
    exact absurd rfl (h1 j)
  · rw [Matrix.trace_smul, pauliOp_trace P hP, smul_zero]

/-- stabilizer group predicate (without cardinality) -/
structure IsSG (S : Set (Op Q)) : Prop where
  sub : S ⊆ pauliGroup Q
  one : (1 : Op Q) ∈ S
  mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S
  comm : ∀ g ∈ S, ∀ h ∈ S, Commute g h
  neg : (-1 : Op Q) ∉ S

lemma IsSG.sq {S : Set (Op Q)} (h : IsSG S) {g : Op Q} (hg : g ∈ S) : g * g = 1 := by
  rcases pg_sq (h.sub hg) with h1 | h1
  · exact h1.1
  · exact absurd (h1.1 ▸ h.mul g hg g hg) h.neg

lemma IsSG.herm {S : Set (Op Q)} (h : IsSG S) {g : Op Q} (hg : g ∈ S) : g.conjTranspose = g := by
  rcases pg_sq (h.sub hg) with h1 | h1
  · exact h1.2
  · exact absurd (h1.1 ▸ h.mul g hg g hg) h.neg

lemma IsSG.trace {S : Set (Op Q)} (h : IsSG S) {g : Op Q} (hg : g ∈ S) (h1 : g ≠ 1) : g.trace = 0 := by
  refine pg_trace (h.sub hg) fun k hk => ?_
  have h2 := h.sq hg
  obtain ⟨j, hj⟩ := I_pow_mod k
  rw [hj] at hk
  rw [hk, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at h2
  have hn := h.neg
  fin_cases j
  · simp at hk; exact h1 hk
  · simp at h2; exact one_ne_neg_one h2.symm
  · simp at hk; exact hn (hk ▸ hg)
  · simp [pow_succ] at h2; exact one_ne_neg_one h2.symm

lemma pg_finite : (pauliGroup Q).Finite := by
  refine (Set.finite_range (fun p : Fin 4 × PauliWord Q => (Complex.I ^ (p.1 : ℕ)) • pauliOp p.2)).subset ?_
  rintro M ⟨j, P, rfl⟩
  exact ⟨(j, P), rfl⟩

lemma IsSG.finite {S : Set (Op Q)} (h : IsSG S) : S.Finite := pg_finite.subset h.sub

lemma proj_mul_proj {ι : Type} [Fintype ι] (ψ : ι → ℂ) (h : ∑ a, ‖ψ a‖^2 = 1) : proj ψ * proj ψ = proj ψ := by
  unfold proj
  rw [Matrix.vecMulVec_mul_vecMulVec]
  have : star ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    exact_mod_cast h
  rw [this, one_smul]

lemma proj_trace {ι : Type} [Fintype ι] (ψ : ι → ℂ) (h : ∑ a, ‖ψ a‖^2 = 1) : (proj ψ).trace = 1 := by
  unfold proj
  rw [Matrix.trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj']
  exact_mod_cast h

lemma proj_herm {ι : Type} (ψ : ι → ℂ) : (proj ψ).conjTranspose = proj ψ := by
  ext; simp [proj, Matrix.vecMulVec_apply, mul_comm]

/-- The projector on a stabilizer state is the normalised group sum. -/
lemma proj_eq_sum (ψ : (Q → Bool) → ℂ) (hψ : ∑ a, ‖ψ a‖^2 = 1) (S : Set (Op Q)) (hS : IsSG S)
    (hc : S.ncard = 2 ^ Fintype.card Q) (hst : ∀ g ∈ S, Matrix.mulVec g ψ = ψ) :
    proj ψ = ((2:ℂ) ^ Fintype.card Q)⁻¹ • ∑ g ∈ hS.finite.toFinset, g := by
  classical
  set T := hS.finite.toFinset with hT
  have hmem : ∀ g, g ∈ T ↔ g ∈ S := fun g => by simp [hT]
  have hcT : (T.card : ℂ) = (2:ℂ) ^ Fintype.card Q := by
    rw [hT, ← Set.ncard_eq_toFinset_card S hS.finite, hc]; push_cast; rfl
  have hne : ((2:ℂ) ^ Fintype.card Q) ≠ 0 := by positivity
  set c := ((2:ℂ) ^ Fintype.card Q)⁻¹ with hcdef
  have hcc : c * (2:ℂ) ^ Fintype.card Q = 1 := inv_mul_cancel₀ hne
  set Sg := ∑ g ∈ T, g with hSgd
  have hgS : ∀ g ∈ T, g * Sg = Sg := by
    intro g hg
    rw [hSgd, Finset.mul_sum]
    refine Finset.sum_bij' (fun x _ => g * x) (fun x _ => g * x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; exact (hmem _).2 (hS.mul _ ((hmem _).1 hg) _ ((hmem _).1 hx))
    · intro x hx; exact (hmem _).2 (hS.mul _ ((hmem _).1 hg) _ ((hmem _).1 hx))
    · intro x _; rw [← Matrix.mul_assoc, hS.sq ((hmem _).1 hg), Matrix.one_mul]
    · intro x _; rw [← Matrix.mul_assoc, hS.sq ((hmem _).1 hg), Matrix.one_mul]
    · intro x _; rfl
  have hSS : Sg * Sg = ((2:ℂ) ^ Fintype.card Q) • Sg := by
    conv_lhs => rw [hSgd, Finset.sum_mul]
    rw [Finset.sum_congr rfl hgS, Finset.sum_const, ← hcT, Nat.cast_smul_eq_nsmul]
  set Pr := c • Sg with hPrd
  have hPP : Pr * Pr = Pr := by
    rw [hPrd, Matrix.smul_mul, Matrix.mul_smul, hSS, smul_smul c ((2:ℂ) ^ Fintype.card Q), hcc, one_smul]
  have hSh : Sg.conjTranspose = Sg := by
    rw [hSgd, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun g hg => hS.herm ((hmem _).1 hg)
  have hPh : Pr.conjTranspose = Pr := by
    rw [hPrd, Matrix.conjTranspose_smul, hSh]; simp [hcdef]
  have hPt : Pr.trace = 1 := by
    rw [hPrd, Matrix.trace_smul, hSgd, Matrix.trace_sum, Finset.sum_eq_single 1]
    · rw [Matrix.trace_one]; simp [hcdef, hne]
    · intro g hg h1; exact hS.trace ((hmem _).1 hg) h1
    · intro h; exact absurd ((hmem _).2 hS.one) h
  have hPψ : Pr.mulVec ψ = ψ := by
    rw [hPrd, Matrix.smul_mulVec, hSgd, Matrix.sum_mulVec, Finset.sum_congr rfl fun g hg => hst g ((hmem _).1 hg),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, hcT, smul_smul, hcc, one_smul]
  have h1 : Pr * proj ψ = proj ψ := by
    unfold proj; rw [Matrix.mul_vecMulVec, hPψ]
  have h2 : proj ψ * Pr = proj ψ := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, proj_herm, hPh] at this
  have h3 : (Pr - proj ψ).conjTranspose * (Pr - proj ψ) = Pr - proj ψ := by
    rw [Matrix.conjTranspose_sub, proj_herm, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, h1, h2,
      proj_mul_proj ψ hψ]; abel
  have h4 : ((Pr - proj ψ).conjTranspose * (Pr - proj ψ)).trace = 0 := by
    rw [h3, Matrix.trace_sub, hPt, proj_trace ψ hψ, sub_self]
  have h5 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h4
  exact (sub_eq_zero.mp h5).symm

def pidx (p : Fin 4 × PauliWord Q) : Op Q := (Complex.I ^ (p.1 : ℕ)) • pauliOp p.2

lemma exists_gen {S : Set (Op Q)} (hS : IsSG S) (hc : S.ncard = 2 ^ Fintype.card Q) :
    ∀ j ≤ Fintype.card Q, ∃ w : Fin j → Fin 4 × PauliWord Q,
      ((Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Op Q)) : Set (Op Q)) ⊆ S ∧
      2 ^ j ≤ ((Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Op Q)) : Set (Op Q)).ncard := by
  intro j
  let SM : Submonoid (Op Q) := { carrier := S, mul_mem' := fun ha hb => hS.mul _ ha _ hb, one_mem' := hS.one }
  induction j with
  | zero =>
    intro _
    refine ⟨Fin.elim0, ?_, ?_⟩
    · have : Set.range (pidx (Q := Q) ∘ (Fin.elim0 : Fin 0 → Fin 4 × PauliWord Q)) = ∅ := Set.range_eq_empty _
      rw [this, Submonoid.closure_empty]
      intro x hx
      have : x = 1 := hx
      rw [this]; exact hS.one
    · have : Set.range (pidx (Q := Q) ∘ (Fin.elim0 : Fin 0 → Fin 4 × PauliWord Q)) = ∅ := Set.range_eq_empty _
      rw [this, Submonoid.closure_empty]
      simp
  | succ j ih =>
    intro hj
    obtain ⟨w, hw1, hw2⟩ := ih (by omega)
    set H := (Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Op Q)) with hH
    have key : ∀ g ∈ S, ∃ p, pidx p = g := by
      intro g hg
      obtain ⟨j, P, rfl⟩ := hS.sub hg
      exact ⟨(j, P), rfl⟩
    have hsubS : ∀ p, pidx p ∈ S → ((Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) : Submonoid (Op Q)) : Set (Op Q)) ⊆ S := by
      intro p hp
      change Submonoid.closure _ ≤ SM
      rw [Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hp
      · simp only [Function.comp, Fin.cons_succ]
        exact hw1 (Submonoid.subset_closure ⟨i, rfl⟩)
    have hsubH : ∀ p, H ≤ Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) := by
      intro p
      refine Submonoid.closure_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, by simp⟩
    by_cases hHS : S ⊆ (H : Set (Op Q))
    · obtain ⟨p, hp⟩ := key 1 hS.one
      refine ⟨Fin.cons p w, hsubS p (hp ▸ hS.one), ?_⟩
      calc 2^(j+1) ≤ 2 ^ Fintype.card Q := Nat.pow_le_pow_right (by norm_num) hj
        _ = S.ncard := hc.symm
        _ ≤ _ := Set.ncard_le_ncard (hHS.trans (hsubH p)) (hS.finite.subset (hsubS p (hp ▸ hS.one)))
    · obtain ⟨g, hgS, hgH⟩ := Set.not_subset.mp hHS
      obtain ⟨p, hp⟩ := key g hgS
      have hpS : pidx p ∈ S := hp ▸ hgS
      refine ⟨Fin.cons p w, hsubS p hpS, ?_⟩
      have hHf : (H : Set (Op Q)).Finite := hS.finite.subset hw1
      have hgin : g ∈ Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) :=
        Submonoid.subset_closure ⟨0, by simp [hp]⟩
      have hinj : Function.Injective (fun x : Op Q => g * x) := by
        intro x y hxy
        have := congrArg (fun z => g * z) hxy
        simpa [← Matrix.mul_assoc, hS.sq hgS] using this
      have hun : (H : Set (Op Q)) ∪ (fun x => g * x) '' (H : Set (Op Q)) ⊆
          (Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) : Submonoid (Op Q)) := by
        refine Set.union_subset (hsubH p) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact Submonoid.mul_mem _ hgin (hsubH p hx)
      have hdis : Disjoint (H : Set (Op Q)) ((fun x => g * x) '' (H : Set (Op Q))) := by
        rw [Set.disjoint_left]
        rintro x hx ⟨y, hy, rfl⟩
        apply hgH
        have : g = (g * y) * y := by rw [Matrix.mul_assoc, hS.sq (hw1 hy), Matrix.mul_one]
        rw [this]
        exact Submonoid.mul_mem _ hx hy
      have := Set.ncard_le_ncard hun (hS.finite.subset (hsubS p hpS))
      rw [Set.ncard_union_eq hdis hHf (hHf.image _), Set.ncard_image_of_injective _ hinj] at this
      rw [pow_succ]
      have hw2' : 2 ^ j ≤ (H : Set (Op Q)).ncard := hw2
      omega

lemma isSG_of_stab {S : Set (Op Q)} (h2 : S ⊆ pauliGroup Q) (h3 : (1 : Op Q) ∈ S) 
    (h4 : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) (h5 : ∀ g ∈ S, ∀ h ∈ S, Commute g h) (h6 : (-1 : Op Q) ∉ S) : IsSG S :=
  ⟨h2, h3, h4, h5, h6⟩

open Classical in
noncomputable def genProj (n : ℕ) (w : Fin n → Fin 4 × PauliWord (Fin n)) : Mat n :=
  ((2:ℂ) ^ n)⁻¹ • ∑ᶠ g ∈ ((Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Mat n)) : Set (Mat n)), g

lemma stabProj_sub (n : ℕ) : stabProj n ⊆ Set.range (genProj n) := by
  rintro _ ⟨ψ, ⟨h1, S, h2, h3, h4, h5, h6, h7, h8⟩, rfl⟩
  have hS := isSG_of_stab h2 h3 h4 h5 h6
  obtain ⟨w, hw1, hw2⟩ := exists_gen hS h7 n (by simp)
  have hcn : S.ncard = 2 ^ n := by rw [h7, Fintype.card_fin]
  rw [← hcn] at hw2
  have he := Set.eq_of_subset_of_ncard_le hw1 hw2 hS.finite
  have h9 := proj_eq_sum ψ h1 S hS h7 h8
  rw [Fintype.card_fin] at h9
  refine ⟨w, ?_⟩
  rw [h9, genProj, he, finsum_mem_eq_finite_toFinset_sum _ hS.finite]

lemma stabProj_finite (n : ℕ) : (stabProj n).Finite := (Set.finite_range _).subset (stabProj_sub n)

lemma stabProj_card (n : ℕ) (hn : 1 ≤ n) : (stabProj n).ncard ≤ 2 ^ (4 * n ^ 2) := by
  classical
  refine (Set.ncard_le_ncard (stabProj_sub n) (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  have h4 : 4 = 2^2 := by norm_num
  calc (4 * 4^n)^n = 2^((2+2*n)*n) := by
        rw [pow_mul]; congr 1; rw [pow_add, pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end PA
end

set_option autoImplicit false

open scoped Kronecker ComplexOrder
open MeasureTheory TriangleMagic QThermalClassical QThermalClassical.Supplement

lemma triple_bound {n k : ℕ} (hk : 1 ≤ k) (A B C : Mat n)
    (hA : A ∈ stabProj n) (hB : B ∈ stabProj n) (hC : C ∈ stabProj n)
    (h1 : ovl A B = 1/2) (h2 : ovl B C = 1/2) (h3 : ovl A C = 1/2) :
    piProb n k {ρ | ovl (B + C - A) ρ < 0} ≤ ENNReal.ofReal (Real.exp (-((1/8) * (k:ℝ)))) := by
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  obtain ⟨c, hc, rfl⟩ := hC
  have hh : (proj b + proj c - proj a).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, PA.proj_herm, PA.proj_herm, PA.proj_herm]
  have ht : (proj b + proj c - proj a).trace.re = 1 := by
    rw [Matrix.trace_sub, Matrix.trace_add, PA.proj_trace a ha.1, PA.proj_trace b hb.1, PA.proj_trace c hc.1]
    simp
  have hsymm : ∀ X Y : Mat n, ovl X Y = ovl Y X := fun X Y => by unfold ovl; rw [Matrix.trace_mul_comm]
  have hself : ∀ x : Ket n, IsStabilizerState x → ovl (proj x) (proj x) = 1 := fun x hx => by
    unfold ovl; rw [PA.proj_mul_proj x hx.1, PA.proj_trace x hx.1]; simp
  have hadd : ∀ X Y Z : Mat n, ovl (X + Y) Z = ovl X Z + ovl Y Z := fun X Y Z => by simp [ovl, Matrix.add_mul]
  have hsub : ∀ X Y Z : Mat n, ovl (X - Y) Z = ovl X Z - ovl Y Z := fun X Y Z => by simp [ovl, Matrix.sub_mul]
  have hp : purity (proj b + proj c - proj a) = 2 := by
    unfold purity
    rw [hsub, hadd, hsymm (proj b), hsymm (proj c), hsymm (proj a)]
    simp only [hsub, hadd]
    rw [hself a ha, hself b hb, hself c hc, hsymm (proj c) (proj b), hsymm (proj b) (proj a), hsymm (proj c) (proj a), h1, h2, h3]
    norm_num
  refine (key n k hk _ hh (1/4) (by norm_num) (by rw [hp]; norm_num)).trans ?_
  rw [ht, hp]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  linarith

lemma main11 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    piProb n k {ρ | TriangleDetected ρ} ≤
      ENNReal.ofReal (Real.exp (12 * (n:ℝ)^2 - (1/8) * (k:ℝ))) := by
  classical
  set F := (PA.stabProj_finite n).toFinset with hF
  have hmem : ∀ A, A ∈ F ↔ A ∈ stabProj n := fun A => by simp [hF]
  set T := (F ×ˢ F ×ˢ F).filter (fun p => ovl p.1 p.2.1 = 1/2 ∧ ovl p.2.1 p.2.2 = 1/2 ∧ ovl p.1 p.2.2 = 1/2) with hT
  have hev : ∀ p ∈ T, piProb n k {ρ | ovl (p.2.1 + p.2.2 - p.1) ρ < 0} ≤ ENNReal.ofReal (Real.exp (-((1/8) * (k:ℝ)))) := by
    intro p hp
    rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_product, hmem, hmem, hmem] at hp
    obtain ⟨⟨a, b, c⟩, d, e, f⟩ := hp
    exact triple_bound hk _ _ _ a b c d e f
  have hsub : {Ψ : DesignTest.PureVec (2^n*k) | reducedState (Ψ : EuclideanSpace ℂ (Fin (2 ^ n * k))) ∈ {ρ | TriangleDetected ρ}} ⊆
      ⋃ p ∈ T, {Ψ | reducedState (Ψ : EuclideanSpace ℂ (Fin (2 ^ n * k))) ∈ {ρ | ovl (p.2.1 + p.2.2 - p.1) ρ < 0}} := by
    intro Ψ hΨ
    obtain ⟨a, b, c, ⟨ha, hb, hc, h1, h2, h3⟩, h4⟩ := hΨ
    simp only [Set.mem_iUnion]
    refine ⟨(proj a, proj b, proj c), ?_, ?_⟩
    · rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_product, hmem, hmem, hmem]
      exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩⟩, h1, h2, h3⟩
    · change ovl (proj b + proj c - proj a) (reducedState (Ψ : EuclideanSpace ℂ (Fin (2 ^ n * k)))) < 0
      have hsymm : ∀ X Y : Mat n, ovl X Y = ovl Y X := fun X Y => by unfold ovl; rw [Matrix.trace_mul_comm]
      rw [hsymm]
      have : ∀ X Y Z W : Mat n, ovl W (X + Y - Z) = ovl W X + ovl W Y - ovl W Z := fun X Y Z W => by
        simp [ovl, Matrix.mul_add, Matrix.mul_sub]
      rw [this]; linarith
  have hcard : (T.card : ℝ) ≤ Real.exp (12 * (n:ℝ)^2) := by
    have h1 : T.card ≤ F.card * (F.card * F.card) := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_product]
    have h2 : F.card ≤ 2 ^ (4 * n^2) := by
      rw [hF, ← Set.ncard_eq_toFinset_card _ (PA.stabProj_finite n)]; exact PA.stabProj_card n hn
    have h3 : T.card ≤ 2 ^ (12 * n^2) := by
      calc T.card ≤ F.card * (F.card * F.card) := h1
        _ ≤ 2 ^ (4 * n^2) * (2 ^ (4 * n^2) * 2 ^ (4 * n^2)) := by gcongr
        _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
    calc (T.card : ℝ) ≤ (2:ℝ) ^ (12 * n^2) := by exact_mod_cast h3
      _ ≤ (Real.exp 1) ^ (12 * n^2) := by
          refine pow_le_pow_left₀ (by norm_num) ?_ _
          have := Real.add_one_le_exp (1:ℝ); linarith
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  unfold piProb at hev ⊢
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hev).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

--FINAL
theorem solution :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      piProb n k {ρ | TriangleDetected ρ} ≤
        ENNReal.ofReal (Real.exp (c₁ * (n : ℝ) ^ 2 - c₂ * (k : ℝ))) :=
  ⟨12, 1/8, by norm_num, by norm_num, fun n k hn hk => main11 n k hn hk⟩
