import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open QAlgorithms.Papers.Independent.Intake100.P53

open scoped ComplexConjugate Matrix

namespace P53Fin

open Polynomial Matrix

open scoped ComplexOrder

lemma sum_eig {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (A : Matrix n n ℂ)
    (hH : A.IsHermitian) (mu : κ → ℝ)
    (h : A.charpoly = ∏ k, (X - C (mu k : ℂ))) (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = ∑ k, g (mu k) := by
  have h2 := hH.roots_charpoly_eq_eigenvalues
  have hr : A.charpoly.roots = Multiset.map (fun k => (mu k : ℂ)) Finset.univ.val := by
    have h0 := Polynomial.roots_multiset_prod_X_sub_C (Multiset.map (fun k => (mu k : ℂ)) Finset.univ.val)
    rw [Multiset.map_map] at h0
    rw [h]
    exact h0
  rw [hr] at h2
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) h2
  simp only [Multiset.map_map] at h3
  exact h3.symm

lemma trace_cfc_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  have : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.coe_star_mul_self _
  rw [this, one_mul, trace_diagonal]
  rfl

lemma vn_charpoly {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (A : Matrix n n ℂ)
    (hH : A.IsHermitian) (mu : κ → ℝ)
    (h : A.charpoly = ∏ k, (X - C (mu k : ℂ))) :
    QAlgorithms.vnEntropy A = -(∑ k, mu k * Real.logb 2 (mu k)) := by
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_eq A hH, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [sum_eig A hH mu h (fun x => x * Real.logb 2 x)]

lemma quad_factor (s d : ℝ) (h : d ≤ s ^ 2) :
    (X ^ 2 - C (s : ℂ) * X + C ((d / 4 : ℝ) : ℂ) : ℂ[X]) =
      (X - C (blockRoot s d 0 : ℂ)) * (X - C (blockRoot s d 1 : ℂ)) := by
  have h1 : (blockRoot s d 0 : ℂ) + blockRoot s d 1 = s := by
    rw [← Complex.ofReal_add]; congr 1; simp [blockRoot]; ring
  have h2 : (blockRoot s d 0 : ℂ) * blockRoot s d 1 = ((d / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; simp [blockRoot]
    have := Real.sq_sqrt (sub_nonneg.mpr h)
    linear_combination (-1 / 4) * this
  rw [← h1, ← h2, C_add, C_mul]; ring

lemma charpoly_bool (B : Matrix Bool Bool ℂ) (s d : ℝ) (h : d ≤ s ^ 2)
    (ht : B false false + B true true = s)
    (hd : B false false * B true true - B false true * B true false = ((d / 4 : ℝ) : ℂ)) :
    B.charpoly = (X - C (blockRoot s d 0 : ℂ)) * (X - C (blockRoot s d 1 : ℂ)) := by
  rw [← quad_factor s d h, ← charpoly_reindex finTwoEquiv.symm B, charpoly_fin_two]
  rw [det_fin_two, trace_fin_two]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm]
  rw [show finTwoEquiv 0 = false from rfl, show finTwoEquiv 1 = true from rfl, ht, hd]

lemma pd_apply (p : ℝ) (i a b : Bool) : QAlgorithms.pureDensity (factorVector p i) a b =
    ((((if a then (if i then -Real.sqrt (1 - p) else Real.sqrt (1 - p)) else Real.sqrt p) *
     (if b then (if i then -Real.sqrt (1 - p) else Real.sqrt (1 - p)) else Real.sqrt p) : ℝ)) : ℂ) := by
  cases a <;> cases b <;> cases i <;> simp [QAlgorithms.pureDensity, factorVector]

lemma pd_posSemidef {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    (QAlgorithms.pureDensity v).PosSemidef := by
  have : QAlgorithms.pureDensity v = vecMulVec v (star (v : n → ℂ)) := by
    ext a b; simp [QAlgorithms.pureDensity, vecMulVec]
  rw [this]; exact posSemidef_vecMulVec_self_star _

lemma pd_trace (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Bool) :
    (QAlgorithms.pureDensity (factorVector p i)).trace = 1 := by
  have a := Real.mul_self_sqrt h0
  have b := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  simp only [trace, diag, Fintype.sum_bool, pd_apply]
  rw [← Complex.ofReal_add, ← Complex.ofReal_one]; congr 1
  cases i <;> simp <;> linarith

lemma dyad_dm (M : BinaryProductModel) (i j : Bool) :
    (productDyad M i j).PosSemidef ∧ (productDyad M i j).trace = 1 := by
  refine ⟨(pd_posSemidef _).kronecker (pd_posSemidef _), ?_⟩
  unfold productDyad Matrix.kronecker
  rw [Matrix.trace_kronecker, pd_trace _ (by linarith [M.p_lower]) M.p_upper,
    pd_trace _ (by linarith [M.q_lower]) M.q_upper, one_mul]

lemma psd_smul {n : Type*} [Fintype n] {A : Matrix n n ℂ} (h : A.PosSemidef) (r : ℝ) (hr : 0 ≤ r) :
    ((r : ℂ) • A).PosSemidef := by
  apply h.smul
  exact_mod_cast hr

lemma mix_dm {A B : Matrix (Bool × Bool) (Bool × Bool) ℂ} (hA : A.PosSemidef ∧ A.trace = 1)
    (hB : B.PosSemidef ∧ B.trace = 1) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    QAlgorithms.IsDensityMatrix (((1 - e : ℝ) : ℂ) • A + (e : ℂ) • B) := by
  refine ⟨(psd_smul hA.1 _ (by linarith)).add (psd_smul hB.1 _ h0), ?_⟩
  rw [trace_add, trace_smul, trace_smul, hA.2, hB.2]; simp

lemma four_e (e : ℝ) : 4 * e * (1 - e) ≤ 1 := by nlinarith [sq_nonneg (2 * e - 1)]

/-- the two-dimensional conditional block -/
def blk (q e : ℝ) (i : Bool) : Matrix Bool Bool ℂ :=
  ((1 - e : ℝ) : ℂ) • QAlgorithms.pureDensity (factorVector q i) +
    (e : ℂ) • QAlgorithms.pureDensity (factorVector q (!i))

lemma blk_charpoly (q e : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1) (i : Bool) :
    (blk q e i).charpoly = ∏ k : Fin 2, (X - C (conditionalSpectrum q e k : ℂ)) := by
  rw [Fin.prod_univ_two]
  have a := Real.mul_self_sqrt h0
  have b := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  apply charpoly_bool
  · have := four_e e
    have := four_e q
    have : 0 ≤ 4 * e * (1 - e) := by nlinarith
    have : 0 ≤ 4 * q * (1 - q) := by nlinarith
    nlinarith
  · simp only [blk, Matrix.add_apply, Matrix.smul_apply, pd_apply, smul_eq_mul]
    norm_cast
    cases i <;> simp <;> linear_combination a + b
  · simp only [blk, Matrix.add_apply, Matrix.smul_apply, pd_apply, smul_eq_mul]
    norm_cast
    generalize Real.sqrt q = x at *
    generalize Real.sqrt (1 - q) = y at *
    have : x * x * (y * y) = q * (1 - q) := by rw [a, b]
    cases i <;> simp <;> linear_combination (4 * e * (1 - e)) * this

lemma kron_left (v : Bool → ℂ) (hv : ∑ k, v k * conj (v k) = 1) (B : Matrix Bool Bool ℂ)
    (A : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hA : ∀ x y, A x y = v x.1 * conj (v y.1) * B x.2 y.2) :
    A.charpoly = X ^ 2 * B.charpoly := by
  let L : Matrix (Bool × Bool) Bool ℂ := fun x b => if x.2 = b then v x.1 else 0
  let R : Matrix Bool (Bool × Bool) ℂ := fun b x => conj (v x.1) * B b x.2
  have h1 : A = L * R := by
    ext x y
    rw [hA, Matrix.mul_apply]
    simp [L, R, mul_assoc]
  have h2 : R * L = B := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [L, R]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [show (∑ k, conj (v k) * B x y * v k) = (∑ k, v k * conj (v k)) * B x y by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [hv, one_mul]
  rw [h1, charpoly_mul_comm_of_le L R (by simp), h2]; simp

lemma fv_norm (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Bool) :
    ∑ k, factorVector p i k * conj (factorVector p i k) = 1 := by
  have := pd_trace p h0 h1 i
  simpa [trace, QAlgorithms.pureDensity] using this

lemma dr_charpoly (M : BinaryProductModel) (i : Bool) :
    (productDR M i).charpoly = X ^ 2 * ∏ k : Fin 2, (X - C (conditionalSpectrum M.q M.e k : ℂ)) := by
  rw [← blk_charpoly M.q M.e (by linarith [M.q_lower]) M.q_upper M.e_lower (by linarith [M.e_upper]) i]
  apply kron_left _ (fv_norm M.p (by linarith [M.p_lower]) M.p_upper i)
  intro x y
  simp only [productDR, productDyad, blk, Matrix.add_apply, Matrix.smul_apply, kronecker,
    kroneckerMap_apply, smul_eq_mul]
  simp only [QAlgorithms.pureDensity, Matrix.of_apply]
  ring

lemma rr_charpoly (M : BinaryProductModel) (j : Bool) :
    (productRR M j).charpoly = X ^ 2 * ∏ k : Fin 2, (X - C (conditionalSpectrum M.p M.e k : ℂ)) := by
  rw [← blk_charpoly M.p M.e (by linarith [M.p_lower]) M.p_upper M.e_lower (by linarith [M.e_upper]) j]
  rw [← charpoly_reindex (Equiv.prodComm Bool Bool)]
  apply kron_left _ (fv_norm M.q (by linarith [M.q_lower]) M.q_upper j)
  intro x y
  simp only [reindex_apply, submatrix_apply, productRR, productDyad, blk, Matrix.add_apply,
    Matrix.smul_apply, kronecker, kroneckerMap_apply, smul_eq_mul, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  simp only [QAlgorithms.pureDensity, Matrix.of_apply]
  ring

/-- the common sign change on both factors -/
def ZZ : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  diagonal fun x => if x.1 = x.2 then 1 else -1

lemma ZZ_unitary : ZZ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ZZ, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext x
  by_cases h : x.1 = x.2 <;> simp [h]

lemma ZZ_dyad (M : BinaryProductModel) (i j : Bool) :
    ZZ * productDyad M i j * ZZᴴ = productDyad M (!i) (!j) := by
  ext x y
  rw [ZZ, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [productDyad, kronecker, kroneckerMap_apply, pd_apply]
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> cases i <;> cases j <;> simp

lemma vn_cond (A : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hA : A.IsHermitian) (q e : ℝ)
    (h : A.charpoly = X ^ 2 * ∏ k : Fin 2, (X - C (conditionalSpectrum q e k : ℂ))) :
    QAlgorithms.vnEntropy A =
      -(∑ k : Fin 2, conditionalSpectrum q e k * Real.logb 2 (conditionalSpectrum q e k)) := by
  rw [vn_charpoly A hA (![0, 0, conditionalSpectrum q e 0, conditionalSpectrum q e 1])
    (by rw [h]; simp [Fin.prod_univ_succ]; ring)]
  simp [Fin.sum_univ_succ]

end P53Fin

attribute [local instance] Classical.propDecidable

namespace P53Fin
open Polynomial Matrix

def parityEquiv : Bool ⊕ Bool ≃ Bool × Bool where
  toFun := Sum.elim (fun k => (k, !k)) (fun k => (k, k))
  invFun x := if x.1 = x.2 then Sum.inr x.1 else Sum.inl x.1
  left_inv := by rintro (k | k) <;> cases k <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

def oddB (M : BinaryProductModel) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => productMixture M (a, !a) (b, !b)
def evenB (M : BinaryProductModel) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => productMixture M (a, a) (b, b)

lemma mix_entry (M : BinaryProductModel) (x y : Bool × Bool) : productMixture M x y =
    ((1 / 2 : ℝ) : ℂ) *
    (((1 - M.e : ℝ) : ℂ) * (QAlgorithms.pureDensity (factorVector M.p false) x.1 y.1 *
        QAlgorithms.pureDensity (factorVector M.q false) x.2 y.2 +
      QAlgorithms.pureDensity (factorVector M.p true) x.1 y.1 *
        QAlgorithms.pureDensity (factorVector M.q true) x.2 y.2) +
      (M.e : ℂ) * (QAlgorithms.pureDensity (factorVector M.p false) x.1 y.1 *
        QAlgorithms.pureDensity (factorVector M.q true) x.2 y.2 +
      QAlgorithms.pureDensity (factorVector M.p true) x.1 y.1 *
        QAlgorithms.pureDensity (factorVector M.q false) x.2 y.2)) := rfl

lemma mix_blocks (M : BinaryProductModel) :
    reindex parityEquiv.symm parityEquiv.symm (productMixture M) =
      fromBlocks (oddB M) 0 0 (evenB M) := by
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · cases x <;> cases y <;>
      simp [reindex_apply, parityEquiv, mix_entry, pd_apply] <;> ring
  · cases x <;> cases y <;>
      simp [reindex_apply, parityEquiv, mix_entry, pd_apply] <;> ring
  · rfl

lemma d_le (p q e s : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hs : 4 * (p * (1 - p) * (q * (1 - q))) ≤ s ^ 2) :
    16 * e * (1 - e) * p * (1 - p) * q * (1 - q) ≤ s ^ 2 := by
  have h1 := four_e e
  have h2 : 0 ≤ p * (1 - p) * (q * (1 - q)) :=
    mul_nonneg (mul_nonneg hp (by linarith)) (mul_nonneg hq (by linarith))
  nlinarith

lemma mix_charpoly (M : BinaryProductModel) : (productMixture M).charpoly =
      ∏ k : Fin 4, (X - C (mixtureSpectrum M k : ℂ)) := by
  have p0 : 0 ≤ M.p := by linarith [M.p_lower]
  have q0 : 0 ≤ M.q := by linarith [M.q_lower]
  have a := Real.mul_self_sqrt p0
  have b := Real.mul_self_sqrt (sub_nonneg.mpr M.p_upper)
  have c := Real.mul_self_sqrt q0
  have d := Real.mul_self_sqrt (sub_nonneg.mpr M.q_upper)
  have hab : Real.sqrt M.p * Real.sqrt M.p * (Real.sqrt (1 - M.p) * Real.sqrt (1 - M.p)) *
     (Real.sqrt M.q * Real.sqrt M.q * (Real.sqrt (1 - M.q) * Real.sqrt (1 - M.q))) =
      M.p * (1 - M.p) * (M.q * (1 - M.q)) := by rw [a, b, c, d]
  rw [← charpoly_reindex parityEquiv.symm, mix_blocks, charpoly_fromBlocks_zero₁₂,
    charpoly_bool (oddB M) (M.p * (1 - M.q) + (1 - M.p) * M.q)
      (16 * M.e * (1 - M.e) * M.p * (1 - M.p) * M.q * (1 - M.q)),
    charpoly_bool (evenB M) (M.p * M.q + (1 - M.p) * (1 - M.q))
      (16 * M.e * (1 - M.e) * M.p * (1 - M.p) * M.q * (1 - M.q))]
  · simp only [Fin.prod_univ_succ, mixtureSpectrum]
    simp [mul_assoc]
  · apply d_le _ _ _ _ p0 M.p_upper q0 M.q_upper
    nlinarith [sq_nonneg (M.p * M.q - (1 - M.p) * (1 - M.q))]
  · simp only [evenB, Matrix.of_apply, mix_entry, pd_apply]
    norm_cast
    simp
    generalize Real.sqrt M.p = x at *
    generalize Real.sqrt (1 - M.p) = y at *
    generalize Real.sqrt M.q = z at *
    generalize Real.sqrt (1 - M.q) = w at *
    linear_combination (z * z) * a + M.p * c + (w * w) * b + (1 - M.p) * d
  · simp only [evenB, Matrix.of_apply, mix_entry, pd_apply]
    norm_cast
    simp
    generalize Real.sqrt M.p = x at *
    generalize Real.sqrt (1 - M.p) = y at *
    generalize Real.sqrt M.q = z at *
    generalize Real.sqrt (1 - M.q) = w at *
    linear_combination (4 * M.e * (1 - M.e)) * hab
  · apply d_le _ _ _ _ p0 M.p_upper q0 M.q_upper
    nlinarith [sq_nonneg (M.p * (1 - M.q) - (1 - M.p) * M.q)]
  · simp only [oddB, Matrix.of_apply, mix_entry, pd_apply]
    norm_cast
    simp
    generalize Real.sqrt M.p = x at *
    generalize Real.sqrt (1 - M.p) = y at *
    generalize Real.sqrt M.q = z at *
    generalize Real.sqrt (1 - M.q) = w at *
    linear_combination (w * w) * a + M.p * d + (z * z) * b + (1 - M.p) * c
  · simp only [oddB, Matrix.of_apply, mix_entry, pd_apply]
    norm_cast
    simp
    generalize Real.sqrt M.p = x at *
    generalize Real.sqrt (1 - M.p) = y at *
    generalize Real.sqrt M.q = z at *
    generalize Real.sqrt (1 - M.q) = w at *
    linear_combination (4 * M.e * (1 - M.e)) * hab

lemma blockRoot_nonneg (s d : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (k : Fin 2) : 0 ≤ blockRoot s d k := by
  have h : Real.sqrt (s ^ 2 - d) ≤ s := by
    rw [Real.sqrt_le_left hs]; linarith
  have h0 := Real.sqrt_nonneg (s ^ 2 - d)
  unfold blockRoot
  split_ifs <;> linarith

lemma mix_isdm (M : BinaryProductModel) : QAlgorithms.IsDensityMatrix (productMixture M) := by
  have h : productMixture M = ((1 - (1/2) : ℝ) : ℂ) • productDR M false +
      ((1 / 2 : ℝ) : ℂ) • productDR M true := by
    ext x y
    simp only [productMixture, productDR, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Bool.not_false, Bool.not_true]
    push_cast; ring
  rw [h]
  have hd : ∀ i, QAlgorithms.IsDensityMatrix (productDR M i) := fun i =>
    mix_dm (dyad_dm M _ _) (dyad_dm M _ _) _ M.e_lower (by linarith [M.e_upper])
  exact mix_dm (hd _) (hd _) _ (by norm_num) (by norm_num)

end P53Fin

theorem solution (M : BinaryProductModel) :
    QAlgorithms.IsDensityMatrix (productMixture M) ∧
    (productMixture M).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (mixtureSpectrum M k : ℂ)) ∧
    (∀ k, 0 ≤ mixtureSpectrum M k) ∧ (∑ k, mixtureSpectrum M k) = 1 ∧
    QAlgorithms.vnEntropy (productMixture M) =
      -(∑ k : Fin 4, mixtureSpectrum M k * Real.logb 2 (mixtureSpectrum M k)) := by
  have hc := P53Fin.mix_charpoly M
  have p0 : 0 ≤ M.p := by linarith [M.p_lower]
  have q0 : 0 ≤ M.q := by linarith [M.q_lower]
  have p1 : 0 ≤ 1 - M.p := by linarith [M.p_upper]
  have q1 : 0 ≤ 1 - M.q := by linarith [M.q_upper]
  have e0 := M.e_lower
  have e1 : 0 ≤ 1 - M.e := by linarith [M.e_upper]
  refine ⟨P53Fin.mix_isdm M, by convert hc, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp only [mixtureSpectrum] <;>
      exact P53Fin.blockRoot_nonneg _ _ (by positivity) (by positivity) _
  · simp [Fin.sum_univ_succ, mixtureSpectrum, blockRoot]; ring
  · have := P53Fin.vn_charpoly _ (P53Fin.mix_isdm M).1.1 _ hc
    convert this

end
