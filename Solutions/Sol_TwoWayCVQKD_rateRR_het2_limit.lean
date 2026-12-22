import Mathlib
import Definitions.Def_TwoWayCVQKD_rateRR
import Definitions.Def_TwoWayCVQKD_condCov
import Definitions.Def_TwoWayCVQKD_twoWaySourceCov
import Definitions.Def_TwoWayCVQKD_twoWayEve
import Definitions.Def_TwoWayCVQKD_twoWayHetBob
import Definitions.Def_GaussianGLOCC_sympSpec
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P49
import Definitions.Def_TwoWayCVQKD_rateDR
import Definitions.Def_TwoWayCVQKD_oneWayBobCM
import Definitions.Def_TwoWayCVQKD_oneWayEveCM
import Definitions.Def_TwoWayCVQKD_twoWayBobCM
import Definitions.Def_TwoWayCVQKD_twoWayEveCM
import Definitions.Def_TwoWayCVQKD_muCoef
import Definitions.Def_TwoWayCVQKD_thetaCoef
section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy thermalEntropy)
open GaussianGLOCC (sympSpec sigma)
open TwoWayCVQKD Filter
open scoped Topology Polynomial

namespace Sx

/-- the sorted doubled list -/
lemma sorted_double {n : ℕ} (ν : Fin n → ℝ) (hν : Monotone ν) (s : Multiset ℝ)
    (hs : s = (Finset.univ.val : Multiset (Fin n × Fin 2)).map (fun p => ν p.1)) (k : Fin n) :
    (s.sort (· ≤ ·)).getD (2 * k.val) 0 = ν k := by
  have h1 : s = ((List.ofFn (fun j : Fin (n * 2) => ν (finProdFinEquiv.symm j).1) : List ℝ) : Multiset ℝ) := by
    rw [hs]
    have : (Finset.univ.val : Multiset (Fin n × Fin 2)) =
        (Finset.univ.val : Multiset (Fin (n*2))).map finProdFinEquiv.symm := by
      have := congrArg Finset.val (Finset.map_univ_equiv (finProdFinEquiv (m := n) (n := 2)).symm)
      rw [Finset.map_val] at this
      exact this.symm
    rw [this, Multiset.map_map]
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    rfl
  have h2 : (List.ofFn (fun j : Fin (n * 2) => ν (finProdFinEquiv.symm j).1)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    apply hν
    rw [Fin.le_def]
    simp only [finProdFinEquiv, Equiv.coe_fn_symm_mk, Fin.divNat]
    exact Nat.div_le_div_right (le_of_lt hij)
  have h3 : s.sort (· ≤ ·) = List.ofFn (fun j : Fin (n * 2) => ν (finProdFinEquiv.symm j).1) := by
    rw [h1, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by simpa using h2)
  rw [h3]
  have hk : 2 * k.val < n * 2 := by omega
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp only [List.getElem_ofFn]
  congr 1
  ext
  simp [finProdFinEquiv, Fin.divNat]

/-- determinant of the characteristic matrix of the symplectic product -/
lemma char_eval {n : ℕ} (M : Cov n) (h01 : ∀ i j, M (i,0) (j,1) = 0) (h10 : ∀ i j, M (i,1) (j,0) = 0)
    (x : ℂ) (hx : x ≠ 0) :
    ((sigma n * M).map (fun x : ℝ => (x : ℂ))).charpoly.eval x =
      ((((Matrix.of fun i j => M (i,0) (j,0)) * (Matrix.of fun i j => M (i,1) (j,1)) :
        Matrix (Fin n) (Fin n) ℝ).map (fun x : ℝ => (x : ℂ))).charpoly).eval (-(x^2)) * (-1)^n := by
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M (i,0) (j,0) with hA
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M (i,1) (j,1) with hB
  let e : Fin n × Fin 2 ≃ Fin n ⊕ Fin n :=
    { toFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      invFun := fun s => Sum.elim (fun i => (i,0)) (fun i => (i,1)) s
      left_inv := by rintro ⟨i, j⟩; fin_cases j <;> simp
      right_inv := by rintro (i | i) <;> simp }
  have hM : ((sigma n * M).map (fun x : ℝ => (x : ℂ))).submatrix e.symm e.symm =
      Matrix.fromBlocks 0 (-(B.map (fun x : ℝ => (x : ℂ)))) (A.map (fun x : ℝ => (x : ℂ))) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [e, Matrix.mul_apply, sigma, interleavedSymplecticForm, Fintype.sum_prod_type, h01, h10, hA, hB, ite_mul, Finset.sum_ite_eq]
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, ← Matrix.det_submatrix_equiv_self e.symm]
  have : (Matrix.scalar (Fin n × Fin 2) x - (sigma n * M).map (fun x : ℝ => (x : ℂ))).submatrix e.symm e.symm
      = Matrix.fromBlocks (x • 1) (B.map (fun x : ℝ => (x : ℂ))) (-(A.map (fun x : ℝ => (x : ℂ)))) (x • 1) := by
    rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, hM]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [e, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [this]
  haveI : Invertible (x • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    ⟨x⁻¹ • 1, by simp [smul_smul, hx], by simp [smul_smul, hx]⟩
  rw [Matrix.det_fromBlocks₁₁]
  have hi : ⅟(x • (1 : Matrix (Fin n) (Fin n) ℂ)) = x⁻¹ • 1 := by
    apply invOf_eq_right_inv; simp [smul_smul, hx]
  rw [hi]
  have e1 : (Matrix.scalar (Fin n) (-(x^2)) - (A * B).map (fun x : ℝ => (x : ℂ))) =
      (-x) • (x • 1 - -(A.map (fun x : ℝ => (x : ℂ))) * x⁻¹ • 1 * (B.map (fun x : ℝ => (x : ℂ)))) := by
    have h2 : (A * B).map (fun x : ℝ => (x : ℂ)) = A.map (fun x : ℝ => (x : ℂ)) * B.map (fun x : ℝ => (x : ℂ)) := by
      ext i j; simp [Matrix.mul_apply]
    rw [h2]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, mul_add, ]
    field_simp
    split_ifs <;> ring
  rw [e1, Matrix.det_smul, Matrix.det_smul, Matrix.det_one]
  simp only [Fintype.card_fin, mul_one]
  rw [neg_pow x n]
  have : ((-1:ℂ)^n) * (-1)^n = 1 := by rw [← mul_pow]; simp
  linear_combination (-(x ^ n * (x • (1:Matrix (Fin n) (Fin n) ℂ) - -A.map (fun x : ℝ => (x : ℂ)) * x⁻¹ • 1 * B.map (fun x : ℝ => (x : ℂ))).det)) * this

/-- product of two real positive semidefinite matrices: nonnegative spectrum, sorted -/
lemma prod_spec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ d : Fin n → ℝ, Monotone d ∧ (∀ i, 0 ≤ d i) ∧ (A * B).charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin n) (Fin n) ℝ, A = C.conjTranspose * C := by
    open scoped MatrixOrder in
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
    exact ⟨C, by rw [hC, Matrix.star_eq_conjTranspose]⟩
  subst hC
  have h1 : (C.conjTranspose * C * B).charpoly = (C * B * C.conjTranspose).charpoly := by
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm]
  have h2 : (C * B * C.conjTranspose).PosSemidef := hB.mul_mul_conjTranspose_same C
  let d0 := h2.isHermitian.eigenvalues
  refine ⟨d0 ∘ Tuple.sort d0, Tuple.monotone_sort d0, fun i => h2.eigenvalues_nonneg _, ?_⟩
  rw [h1, h2.isHermitian.charpoly_eq]
  exact (Equiv.prod_comp (Tuple.sort d0) (fun i => (Polynomial.X - Polynomial.C (d0 i)))).symm

lemma spec {n : ℕ} (M : Cov n) (hM : M.PosSemidef) (h01 : ∀ i j, M (i,0) (j,1) = 0) (h10 : ∀ i j, M (i,1) (j,0) = 0) :
    Monotone (sympSpec M) ∧ (∀ i, 0 ≤ sympSpec M i) ∧
    ∀ y : ℝ, ∏ i, (y + sympSpec M i ^ 2) =
      (y • (1 : Matrix (Fin n) (Fin n) ℝ) + (Matrix.of fun i j => M (i,0) (j,0)) * (Matrix.of fun i j => M (i,1) (j,1))).det := by
  have hA : (Matrix.of fun i j => M (i,0) (j,0) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := hM.submatrix (fun i => (i,0))
  have hB : (Matrix.of fun i j => M (i,1) (j,1) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := hM.submatrix (fun i => (i,1))
  obtain ⟨d, hd, hd0, hdp⟩ := prod_spec _ _ hA hB
  have hchar : ((sigma n * M).map (fun x : ℝ => (x : ℂ))).charpoly =
      ∏ i, ((Polynomial.X - Polynomial.C (Complex.I * (Real.sqrt (d i) : ℂ))) *
        (Polynomial.X - Polynomial.C (-(Complex.I * (Real.sqrt (d i) : ℂ))))) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := {x : ℂ | x ≠ 0})
    · intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [char_eval M h01 h10 x hx]
      have : ((((Matrix.of fun i j => M (i,0) (j,0)) * (Matrix.of fun i j => M (i,1) (j,1)) :
        Matrix (Fin n) (Fin n) ℝ).map (fun x : ℝ => (x : ℂ))).charpoly) =
         ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
        have := Matrix.charpoly_map ((Matrix.of fun i j => M (i,0) (j,0)) * (Matrix.of fun i j => M (i,1) (j,1)) :
          Matrix (Fin n) (Fin n) ℝ) Complex.ofRealHom
        rw [hdp] at this
        rw [show (fun x : ℝ => (x:ℂ)) = (Complex.ofRealHom : ℝ → ℂ) from rfl, this, Polynomial.map_prod]
        simp
      rw [this, Polynomial.eval_prod, Polynomial.eval_prod]
      have h1 : ((-1:ℂ))^n = ∏ i : Fin n, (-1:ℂ) := by simp
      rw [h1, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
      have h3 : ((Real.sqrt (d i) : ℝ) : ℂ)^2 = (d i : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hd0 i)]
      linear_combination (-1 : ℂ) * h3 + ((Real.sqrt (d i) : ℝ) : ℂ)^2 * Complex.I_sq
    · exact Set.Finite.infinite_compl (Set.finite_singleton (0:ℂ))
  have hs : sympSpec M = fun i => Real.sqrt (d i) := by
    funext k
    unfold sympSpec
    refine sorted_double (fun i => Real.sqrt (d i)) (fun i j hij => Real.sqrt_le_sqrt (hd hij)) _ ?_ k
    rw [hchar]
    rw [Polynomial.roots_prod]
    · have : ∀ i : Fin n, ((Polynomial.X - Polynomial.C (Complex.I * (Real.sqrt (d i) : ℂ))) *
        (Polynomial.X - Polynomial.C (-(Complex.I * (Real.sqrt (d i) : ℂ))))).roots =
         {Complex.I * (Real.sqrt (d i) : ℂ)} + {-(Complex.I * (Real.sqrt (d i) : ℂ))} := by
        intro i
        rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
          Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp only [this]
      rw [Multiset.map_bind]
      have h5 : (Finset.univ.val : Multiset (Fin n × Fin 2)) =
          (Finset.univ.val : Multiset (Fin n)).bind (fun i => (Finset.univ.val : Multiset (Fin 2)).map (fun j => (i, j))) := rfl
      rw [h5, Multiset.map_bind]
      apply Multiset.bind_congr
      intro i _
      have : (Finset.univ.val : Multiset (Fin 2)) = {0, 1} := rfl
      rw [this]
      simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [hs]
  refine ⟨fun i j hij => Real.sqrt_le_sqrt (hd hij), fun i => Real.sqrt_nonneg _, fun y => ?_⟩
  simp only [Real.sq_sqrt (hd0 _)]
  have h := congrArg (Polynomial.eval (-y)) hdp
  rw [Matrix.eval_charpoly, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  have h6 : (Matrix.scalar (Fin n) (-y) - (Matrix.of fun i j => M (i,0) (j,0)) * (Matrix.of fun i j => M (i,1) (j,1))) =
    -(y • (1 : Matrix (Fin n) (Fin n) ℝ) + (Matrix.of fun i j => M (i,0) (j,0)) * (Matrix.of fun i j => M (i,1) (j,1))) := by
    ext i j
    simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [h6, Matrix.det_neg] at h
  have h7 : ∏ i, (-y - d i) = (-1)^n * ∏ i, (y + d i) := by
    have h1 : ((-1:ℝ))^n = ∏ i : Fin n, (-1:ℝ) := by simp
    rw [h1, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by ring)
  rw [h7, Fintype.card_fin] at h
  exact (mul_left_cancel₀ (pow_ne_zero n (by norm_num)) h).symm

end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy thermalEntropy)
open GaussianGLOCC (sympSpec sigma)
open TwoWayCVQKD Filter
open scoped Topology Polynomial

namespace Sx

lemma mset_eq {n : ℕ} (ρ σ : Fin n → ℝ) (h : ∀ y : ℝ, ∏ i, (1 + y * ρ i) = ∏ i, (1 + y * σ i)) :
    (Finset.univ.val : Multiset (Fin n)).map ρ = (Finset.univ.val : Multiset (Fin n)).map σ := by
  have hp : ∏ i, (Polynomial.X - Polynomial.C (ρ i)) = ∏ i, (Polynomial.X - Polynomial.C (σ i)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := {x : ℝ | x ≠ 0})
    · intro x hx
      have hx' : x ≠ 0 := hx
      show Polynomial.eval x _ = Polynomial.eval x _
      rw [Polynomial.eval_prod, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have key : ∀ τ : Fin n → ℝ, ∏ i, (x - τ i) = x ^ n * ∏ i, (1 + (-x⁻¹) * τ i) := by
        intro τ
        have h1 : x^n = ∏ i : Fin n, x := by simp
        rw [h1, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        field_simp
        ring
      rw [key, key, h]
    · exact Set.Finite.infinite_compl (Set.finite_singleton (0:ℝ))
  have := congrArg Polynomial.roots hp
  have key : ∀ τ : Fin n → ℝ, (∏ i, (Polynomial.X - Polynomial.C (τ i))).roots = (Finset.univ.val : Multiset (Fin n)).map τ := by
    intro τ
    have h1 := Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ.val : Multiset (Fin n)).map τ)
    rw [Multiset.map_map] at h1
    exact h1
  rwa [key, key] at this

lemma sum_eq {n : ℕ} (ρ σ : Fin n → ℝ) (h : ∀ y : ℝ, ∏ i, (1 + y * ρ i) = ∏ i, (1 + y * σ i))
    (f : ℝ → ℝ) : ∑ i, f (ρ i) = ∑ i, f (σ i) := by
  have := congrArg (fun s => (Multiset.map f s).sum) (mset_eq ρ σ h)
  simp only [Multiset.map_map] at this
  exact this

lemma anti_eq {n : ℕ} (ρ σ : Fin n → ℝ) (hρ : Antitone ρ) (hσ : Antitone σ)
    (h : ∀ y : ℝ, ∏ i, (1 + y * ρ i) = ∏ i, (1 + y * σ i)) : ρ = σ := by
  have h1 := mset_eq ρ σ h
  have h2 : (List.ofFn ρ).Perm (List.ofFn σ) := by
    rw [← Multiset.coe_eq_coe]
    simpa [List.ofFn_eq_map] using h1
  apply List.ofFn_injective
  refine h2.eq_of_pairwise (le := (· ≥ ·)) ?_ ?_ ?_
  · intro a b _ _ h1 h2; exact le_antisymm h2 h1
  · rw [List.pairwise_ofFn]; intro i j hij; exact hρ hij.le
  · rw [List.pairwise_ofFn]; intro i j hij; exact hσ hij.le

lemma conv {n : ℕ} (r : ℝ → Fin n → ℝ) (P : ℝ → ℝ)
    (h1 : ∀ᶠ V in atTop, Antitone (r V)) (h2 : ∀ᶠ V in atTop, ∀ i, 0 ≤ r V i)
    (h3 : ∀ y, Tendsto (fun V => ∏ i, (1 + y * r V i)) atTop (𝓝 (P y))) :
    ∃ ρ : Fin n → ℝ, Antitone ρ ∧ (∀ i, 0 ≤ ρ i) ∧ (∀ y, ∏ i, (1 + y * ρ i) = P y) ∧
      Tendsto r atTop (𝓝 ρ) := by
  have hS : IsCompact (Set.Icc (0 : Fin n → ℝ) (fun _ => P 1 + 1)) := isCompact_Icc
  have hmem : ∀ᶠ V in atTop, r V ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => P 1 + 1) := by
    filter_upwards [h2, (h3 1).eventually (gt_mem_nhds (lt_add_one (P 1)))] with V hV hV1
    refine ⟨fun i => hV i, fun i => ?_⟩
    have : 1 + 1 * r V i ≤ ∏ i, (1 + 1 * r V i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      apply le_mul_of_one_le_right (by linarith [hV i])
      calc (1:ℝ) = ∏ j ∈ Finset.univ.erase i, (1:ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun j _ => by linarith [hV j])
    show r V i ≤ P 1 + 1
    linarith [hV i]
  have hcl : ∀ ρ, MapClusterPt ρ atTop r → Antitone ρ ∧ (∀ i, 0 ≤ ρ i) ∧ (∀ y, ∏ i, (1 + y * ρ i) = P y) := by
    intro ρ hρ
    obtain ⟨U, hU, hUr⟩ := mapClusterPt_iff_ultrafilter.mp hρ
    have hi : ∀ i, Tendsto (fun V => r V i) U (𝓝 (ρ i)) := fun i => (tendsto_pi_nhds.mp hUr) i
    refine ⟨fun i j hij => ?_, fun i => ?_, fun y => ?_⟩
    · exact le_of_tendsto_of_tendsto (hi j) (hi i) ((h1.filter_mono hU).mono (fun V hV => hV hij))
    · exact ge_of_tendsto (hi i) ((h2.filter_mono hU).mono (fun V hV => hV i))
    · refine tendsto_nhds_unique ?_ ((h3 y).mono_left hU)
      exact tendsto_finsetProd _ (fun i _ => ((hi i).const_mul y).const_add 1)
  obtain ⟨ρ, -, hρ⟩ := hS.exists_mapClusterPt (f := atTop) (u := r) (by rw [le_principal_iff]; exact hmem)
  obtain ⟨a, b, c⟩ := hcl ρ hρ
  refine ⟨ρ, a, b, c, ?_⟩
  refine hS.tendsto_nhds_of_unique_mapClusterPt hmem (fun σ _ hσ => ?_)
  obtain ⟨a', b', c'⟩ := hcl σ hσ
  exact anti_eq σ ρ a' a (fun y => by rw [c, c'])

/-- entropy with the logarithm removed, as a function of the inverse symplectic eigenvalue -/
noncomputable def Fh (s : ℝ) : ℝ := (1 + s) * Real.log (1 + s) - (1 - s) * Real.log (1 - s)
noncomputable def H (s : ℝ) : ℝ := dslope Fh 0 s / 2 - Real.log 2

lemma Fh_deriv : HasDerivAt Fh 2 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id 0).const_add 1
  have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := (hasDerivAt_id 0).const_sub 1
  have h3 := h1.mul (h1.log (by norm_num))
  have h4 := h2.mul (h2.log (by norm_num))
  convert! h3.sub h4 using 1
  norm_num

lemma Fh_cont : Continuous Fh := by
  unfold Fh
  exact (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

lemma H_cont : Continuous H := by
  unfold H
  refine Continuous.sub (Continuous.div_const ?_ _) continuous_const
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs; exact continuousAt_dslope_same.mpr Fh_deriv.differentiableAt
  · exact (continuousAt_dslope_of_ne hs).mpr Fh_cont.continuousAt

lemma H_zero : H 0 = 1 - Real.log 2 := by
  unfold H; rw [dslope_same, Fh_deriv.deriv]; norm_num

lemma ent_eq (ν : ℝ) (hν : 0 < ν) : symplecticEntropy ν = Real.log ν + H ν⁻¹ := by
  have hs : ν⁻¹ ≠ 0 := by positivity
  unfold H symplecticEntropy thermalEntropy
  rw [dslope_of_ne _ hs, slope_def_field]
  have h0 : Fh 0 = 0 := by simp [Fh]
  rw [h0]
  unfold Fh
  have e1 : Real.log ((ν - 1)/2 + 1) = Real.log ν + Real.log (1 + ν⁻¹) - Real.log 2 := by
    rw [← Real.log_mul hν.ne' (by positivity), ← Real.log_div (by positivity) (by norm_num)]
    congr 1; field_simp; ring
  have e2 : (ν - 1)/2 * Real.log ((ν - 1)/2) = (ν-1)/2 * (Real.log ν + Real.log (1 - ν⁻¹) - Real.log 2) := by
    by_cases h1 : ν = 1
    · subst h1; norm_num
    · have h2 : 1 - ν⁻¹ ≠ 0 := by
        intro h; apply h1; field_simp at h; linarith
      rw [← Real.log_mul hν.ne' h2, ← Real.log_div (mul_ne_zero hν.ne' h2) (by norm_num)]
      congr 2; field_simp
  rw [e1, e2]
  field_simp
  ring

lemma tendsto_inv_mat {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (Al : Matrix (Fin n) (Fin n) ℝ)
    (h : Tendsto A atTop (𝓝 Al)) (hd : Al.det ≠ 0) : Tendsto (fun V => (A V)⁻¹) atTop (𝓝 Al⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : Tendsto (fun V => (A V).det) atTop (𝓝 Al.det) := (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp h
  have h2 : Tendsto (fun V => (A V).adjugate) atTop (𝓝 Al.adjugate) := (Continuous.matrix_adjugate continuous_id).continuousAt.tendsto.comp h
  exact (h1.inv₀ hd).smul h2

/-- position block and momentum block -/
def qB {n : ℕ} (M : Cov n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M (i,0) (j,0)
def pB {n : ℕ} (M : Cov n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M (i,1) (j,1)

lemma inv_congr {n : ℕ} (P A : Matrix (Fin n) (Fin n) ℝ) (hP : P.det ≠ 0) :
    A⁻¹ = P.transpose * (P * A * P.transpose)⁻¹ * P := by
  have h1 : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have h2 : IsUnit P.transpose.det := by rwa [Matrix.det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.mul_one]

lemma master {n : ℕ} (M : ℝ → Cov n) (P Q : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Pl Ql Al Bl : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ᶠ V in atTop, (M V).PosSemidef)
    (h01 : ∀ᶠ V in atTop, ∀ i j, M V (i,0) (j,1) = 0) (h10 : ∀ᶠ V in atTop, ∀ i j, M V (i,1) (j,0) = 0)
    (hP : Tendsto P atTop (𝓝 Pl)) (hQ : Tendsto Q atTop (𝓝 Ql))
    (hPd : ∀ᶠ V in atTop, (P V).det ≠ 0) (hQd : ∀ᶠ V in atTop, (Q V).det ≠ 0)
    (hA : Tendsto (fun V => P V * qB (M V) * (P V).transpose) atTop (𝓝 Al))
    (hB : Tendsto (fun V => Q V * pB (M V) * (Q V).transpose) atTop (𝓝 Bl))
    (hAd : 0 < Al.det) (hBd : 0 < Bl.det) :
    ∃ ρ : Fin n → ℝ, Antitone ρ ∧ (∀ i, 0 ≤ ρ i) ∧
      (∀ y : ℝ, ∏ i, (1 + y * ρ i) =
        (1 + y • ((Ql.transpose * Bl⁻¹ * Ql) * (Pl.transpose * Al⁻¹ * Pl))).det) ∧
      (∀ᶠ V in atTop, ∀ i, 0 < sympSpec (M V) i) ∧
      Tendsto (fun V i => (sympSpec (M V) i ^ 2)⁻¹) atTop (𝓝 ρ) ∧
      (∀ᶠ V in atTop, (∏ i, sympSpec (M V) i ^ 2) * ((P V).det ^ 2 * (Q V).det ^ 2) =
        (P V * qB (M V) * (P V).transpose).det * (Q V * pB (M V) * (Q V).transpose).det) ∧
      Tendsto (fun V => gaussEntropy (M V) + Real.log |(P V).det| + Real.log |(Q V).det|) atTop
        (𝓝 (1 / 2 * Real.log (Al.det * Bl.det) + ∑ i, H (Real.sqrt (ρ i)))) := by
  have hdA : Tendsto (fun V => (P V * qB (M V) * (P V).transpose).det) atTop (𝓝 Al.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hA
  have hdB : Tendsto (fun V => (Q V * pB (M V) * (Q V).transpose).det) atTop (𝓝 Bl.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hB
  have hprod : ∀ᶠ V in atTop, (∏ i, sympSpec (M V) i ^ 2) * ((P V).det ^ 2 * (Q V).det ^ 2) =
        (P V * qB (M V) * (P V).transpose).det * (Q V * pB (M V) * (Q V).transpose).det := by
    filter_upwards [hM, h01, h10] with V a b c
    have := (spec (M V) a b c).2.2 0
    simp only [zero_add, zero_smul] at this
    rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose]
    unfold qB pB
    ring
  have hpos : ∀ᶠ V in atTop, ∀ i, 0 < sympSpec (M V) i := by
    filter_upwards [hM, h01, h10, hprod, hdA.eventually (lt_mem_nhds hAd), hdB.eventually (lt_mem_nhds hBd)] with V a b c d e f i
    have h0 := (spec (M V) a b c).2.1 i
    refine lt_of_le_of_ne h0 (fun h => ?_)
    have : ∏ i, sympSpec (M V) i ^ 2 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← h]; simp)
    rw [this, zero_mul] at d
    exact (mul_pos e f).ne d
  have hAi := tendsto_inv_mat _ _ hA hAd.ne'
  have hBi := tendsto_inv_mat _ _ hB hBd.ne'
  have hPt : Tendsto (fun V => (P V).transpose) atTop (𝓝 Pl.transpose) := (Continuous.matrix_transpose continuous_id).continuousAt.tendsto.comp hP
  have hQt : Tendsto (fun V => (Q V).transpose) atTop (𝓝 Ql.transpose) := (Continuous.matrix_transpose continuous_id).continuousAt.tendsto.comp hQ
  have hX := ((hQt.mul hBi).mul hQ).mul ((hPt.mul hAi).mul hP)
  obtain ⟨ρ, a, b, c, d⟩ := conv (fun V i => (sympSpec (M V) i ^ 2)⁻¹)
    (fun y => (1 + y • ((Ql.transpose * Bl⁻¹ * Ql) * (Pl.transpose * Al⁻¹ * Pl))).det)
    (by
      filter_upwards [hM, h01, h10, hpos] with V a b c d i j hij
      have := (spec (M V) a b c).1 hij
      have h1 := d i
      exact inv_anti₀ (by positivity) (by gcongr))
    (Eventually.of_forall (fun V i => by positivity))
    (by
      intro y
      have h1 := (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp ((hX.const_smul y).const_add 1)
      refine h1.congr' ?_
      filter_upwards [hM, h01, h10, hpos, hPd, hQd] with V a b c d e f
      have h2 := (spec (M V) a b c).2.2
      simp only [Function.comp, id]
      rw [← inv_congr _ _ e, ← inv_congr _ _ f, ← Matrix.mul_inv_rev]
      have h3 := h2 0
      simp only [zero_add, zero_smul] at h3
      have h4 : (qB (M V) * pB (M V)).det ≠ 0 := by
        have : ∏ i, sympSpec (M V) i ^ 2 ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by have := d i; positivity)
        rw [h3] at this; exact this
      have h5 : (1 + y • (qB (M V) * pB (M V))⁻¹) * (qB (M V) * pB (M V)) = y • (1 : Matrix (Fin n) (Fin n) ℝ) + (qB (M V) * pB (M V)) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h4), add_comm]
      have h6 := congrArg Matrix.det h5
      rw [Matrix.det_mul] at h6
      have h7 := h2 y
      have h8 : ∏ i, (y + sympSpec (M V) i ^ 2) = (∏ i, (1 + y * (sympSpec (M V) i ^ 2)⁻¹)) * ∏ i, sympSpec (M V) i ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have := (d i).ne'
        field_simp
        ring
      apply mul_right_cancel₀ h4
      rw [h6]
      change _ = (∏ i, (1 + y * (sympSpec (M V) i ^ 2)⁻¹)) * ((Matrix.of fun i j => M V (i,0) (j,0)) * (Matrix.of fun i j => M V (i,1) (j,1))).det
      rw [← h3, ← h8, h7]
      rfl)
  refine ⟨ρ, a, b, c, hpos, d, hprod, ?_⟩
  have hH : Tendsto (fun V => ∑ i, H (Real.sqrt ((sympSpec (M V) i ^ 2)⁻¹))) atTop (𝓝 (∑ i, H (Real.sqrt (ρ i)))) :=
    tendsto_finsetSum _ (fun i _ => (H_cont.comp Real.continuous_sqrt).continuousAt.tendsto.comp ((tendsto_pi_nhds.mp d) i))
  have hL := ((hdA.mul hdB).log (mul_pos hAd hBd).ne').const_mul (1/2)
  refine (hL.add hH).congr' ?_
  filter_upwards [hpos, hprod, hPd, hQd] with V a b c d
  rw [← b]
  have h1 : ∏ i, sympSpec (M V) i ^ 2 ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by have := a i; positivity)
  rw [Real.log_mul h1 (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_prod (fun i _ => by have := a i; positivity)]
  unfold gaussEntropy
  have h2 : ∀ i, symplecticEntropy (sympSpec (M V) i) = 1/2 * Real.log (sympSpec (M V) i ^ 2) + H (Real.sqrt ((sympSpec (M V) i ^ 2)⁻¹)) := by
    intro i
    rw [ent_eq _ (a i), Real.sqrt_inv, Real.sqrt_sq (a i).le, Real.log_pow]
    push_cast; ring
  simp only [h2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Real.log_pow, Real.log_pow, Real.log_abs, Real.log_abs]
  push_cast; ring

end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open TwoWayCVQKD Filter
open scoped Topology

namespace Sx

section Bf
variable {S : Type*} [Fintype S] (Sg : Matrix S S ℝ)
/-- covariance form -/
def Bf (x y : S → ℝ) : ℝ := x ⬝ᵥ (Sg.mulVec y)
lemma cc_apply {ι κ : Type*} (x : ι → S → ℝ) (y : κ → S → ℝ) (i : ι) (j : κ) : crossCov Sg x y i j = Bf Sg (x i) (y j) := rfl
lemma Bf_al (x y z : S → ℝ) : Bf Sg (x + y) z = Bf Sg x z + Bf Sg y z := by simp [Bf, add_dotProduct]
lemma Bf_ar (x y z : S → ℝ) : Bf Sg x (y + z) = Bf Sg x y + Bf Sg x z := by simp [Bf, Matrix.mulVec_add, dotProduct_add]
lemma Bf_sl (x y z : S → ℝ) : Bf Sg (x - y) z = Bf Sg x z - Bf Sg y z := by simp [Bf, sub_dotProduct]
lemma Bf_sr (x y z : S → ℝ) : Bf Sg x (y - z) = Bf Sg x y - Bf Sg x z := by simp [Bf, Matrix.mulVec_sub, dotProduct_sub]
lemma Bf_ml (a : ℝ) (y z : S → ℝ) : Bf Sg (a • y) z = a * Bf Sg y z := by simp [Bf]
lemma Bf_mr (a : ℝ) (y z : S → ℝ) : Bf Sg y (a • z) = a * Bf Sg y z := by simp [Bf, Matrix.mulVec_smul]
lemma Bf_e [DecidableEq S] (i j : S) : Bf Sg (Pi.single i 1) (Pi.single j 1) = Sg i j := by simp [Bf]
end Bf

lemma cond_apply {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Sg : Matrix S S ℝ) (x : ι → S → ℝ) (y : κ → S → ℝ) (a : ℝ) (h : crossCov Sg y y = a • 1) (i j : ι) :
    condCov Sg x y i j = Bf Sg (x i) (x j) - a⁻¹ * ∑ k, Bf Sg (x i) (y k) * Bf Sg (y k) (x j) := by
  have hi : (crossCov Sg y y)⁻¹ = a⁻¹ • 1 := by
    rw [h]
    by_cases ha : a = 0
    · subst ha; simp
    · apply Matrix.inv_eq_right_inv; simp [smul_smul, ha]
  unfold condCov
  rw [hi, Matrix.sub_apply, cc_apply]
  congr 1
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
  rfl

lemma cc_psd {S ι : Type*} [Fintype S] [Fintype ι] (Sg : Matrix S S ℝ) (h : Sg.PosSemidef) (x : ι → S → ℝ) :
    (crossCov Sg x x).PosSemidef := by
  have : crossCov Sg x x = (Matrix.of x) * Sg * (Matrix.of x).conjTranspose := by
    ext i j
    rw [Matrix.mul_assoc]
    simp [crossCov, Matrix.mul_apply, dotProduct, Matrix.mulVec]
  rw [this]
  exact h.mul_mul_conjTranspose_same _

lemma cond_psd {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Sg : Matrix S S ℝ) (hS : Sg.PosSemidef) (x : ι → S → ℝ) (y : κ → S → ℝ) (a : ℝ) (ha : 0 < a)
    (h : crossCov Sg y y = a • 1) : (condCov Sg x y).PosSemidef := by
  have hpd : (crossCov Sg y y).PosDef := by
    rw [h]; exact Matrix.PosDef.one.smul ha
  have hs : ∀ u v, Bf Sg u v = Bf Sg v u := by
    intro u v
    have ht : Sg.transpose = Sg := by have := hS.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    unfold Bf
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, dotProduct_comm]
  have h1 := cc_psd Sg hS (Sum.elim x y)
  have h2 : crossCov Sg (Sum.elim x y) (Sum.elim x y) =
      Matrix.fromBlocks (crossCov Sg x x) (crossCov Sg x y) (crossCov Sg x y).conjTranspose (crossCov Sg y y) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [cc_apply]
    exact hs _ _
  rw [h2] at h1
  have hu : IsUnit (crossCov Sg y y).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  letI := Matrix.invertibleOfIsUnitDet _ hu
  have h3 := (Matrix.PosDef.fromBlocks₂₂ (crossCov Sg x x) (crossCov Sg x y) hpd).mp h1
  have h4 : crossCov Sg y x = (crossCov Sg x y).conjTranspose := by
    ext i j; simp [cc_apply]; exact hs _ _
  unfold condCov
  rw [h4]
  exact h3

lemma epr_psd (V : ℝ) (hV : 1 ≤ V) : (eprCov V).PosSemidef := by
  have hk : 0 ≤ Real.sqrt (V^2-1) := Real.sqrt_nonneg _
  have hkV : 0 ≤ V - Real.sqrt (V^2-1) := by
    rw [sub_nonneg, Real.sqrt_le_iff]; constructor <;> nlinarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [eprCov, modeBlocks, zMat, Matrix.conjTranspose_apply]
  · intro x
    have : star x ⬝ᵥ (eprCov V).mulVec x = (V - Real.sqrt (V^2-1)) * (x (0,0)^2 + x (0,1)^2 + x (1,0)^2+x (1,1)^2) + Real.sqrt (V^2-1) * ((x (0,0) + x (1,0))^2 + (x (0,1) - x (1,1))^2) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, eprCov, modeBlocks, zMat]
      simp
      ring
    rw [this]
    positivity

lemma diag_psd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (D : Matrix n n ℝ) (hA : A.PosSemidef) (hD : D.PosSemidef) : (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.IsHermitian.fromBlocks hA.1 (by simp) hD.1
  · intro x
    have h1 := hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 := hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    have : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D).mulVec x = star (x ∘ Sum.inl) ⬝ᵥ A.mulVec (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ D.mulVec (x ∘ Sum.inr) := by
      rw [Matrix.fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [this]; exact add_nonneg h1 h2

lemma one_src_psd (V W : ℝ) (hV : 1 ≤ V) (hW : 1 ≤ W) : (oneWaySourceCov V W).PosSemidef :=
  diag_psd _ _ (Matrix.PosSemidef.one.smul (by linarith)) (diag_psd _ _ Matrix.PosSemidef.one
    (diag_psd _ _ (epr_psd W hW) Matrix.PosSemidef.one))

lemma two_src_psd (x V W : ℝ) (hx : 0 ≤ x) (hV : 1 ≤ V) (hW : 1 ≤ W) : (twoWaySourceCov x V W).PosSemidef :=
  diag_psd _ _ (Matrix.PosSemidef.one.smul hx) (diag_psd _ _ (epr_psd V hV)
    (diag_psd _ _ (epr_psd W hW) (diag_psd _ _ (epr_psd W hW) (diag_psd _ _ Matrix.PosSemidef.one Matrix.PosSemidef.one))))

end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx
lemma sm_phi (T W : ℝ) (hT0 : 0 ≤ T) : phiCoef T W = Real.sqrt T * Real.sqrt (W^2-1) := by
  unfold phiCoef; exact Real.sqrt_mul hT0 _
lemma sm_mu (T W V : ℝ) (hT1 : T ≤ 1) : muCoef T W V = (W - V) * (Real.sqrt (1-T) * Real.sqrt T) := by
  unfold muCoef; rw [Real.sqrt_mul (by linarith)]
lemma sm_th (T W : ℝ) (hT1 : T ≤ 1) : thetaCoef T W = Real.sqrt (1-T) * Real.sqrt (W^2-1) := by
  unfold thetaCoef; rw [Real.sqrt_mul (by linarith)]

/-- Kronecker delta and quadrature sign -/
def dl (k l : Fin 2) : ℝ := if k = l then 1 else 0
def zt (k : Fin 2) : ℝ := if k = 0 then 1 else -1

lemma epr00 (V : ℝ) (k l : Fin 2) : eprCov V (0,k) (0,l) = V * dl k l := by
  fin_cases k <;> fin_cases l <;> simp [eprCov, modeBlocks, dl]
lemma epr11 (V : ℝ) (k l : Fin 2) : eprCov V (1,k) (1,l) = V * dl k l := by
  fin_cases k <;> fin_cases l <;> simp [eprCov, modeBlocks, dl]
lemma epr01 (V : ℝ) (k l : Fin 2) : eprCov V (0,k) (1,l) = Real.sqrt (V^2-1) * (zt k * dl k l) := by
  fin_cases k <;> fin_cases l <;> simp [eprCov, modeBlocks, dl, zt, zMat]
lemma epr10 (V : ℝ) (k l : Fin 2) : eprCov V (1,k) (0,l) = Real.sqrt (V^2-1) * (zt k * dl k l) := by
  fin_cases k <;> fin_cases l <;> simp [eprCov, modeBlocks, dl, zt, zMat]
lemma one1 (k l : Fin 2) : (1 : Matrix (QuadratureIndex 1) (QuadratureIndex 1) ℝ) (0,k) (0,l) = dl k l := by
  simp [Matrix.one_apply, dl]
lemma one2 (k l : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) ℝ) k l = dl k l := by
  simp [Matrix.one_apply, dl]
lemma dl_comm (k l : Fin 2) : dl k l = dl l k := by simp [dl, eq_comm]
lemma zt_dl (k l : Fin 2) : zt l * dl k l = zt k * dl k l := by
  by_cases h : k = l
  · subst h; rfl
  · simp [dl, h]

section oneway
variable (T V W : ℝ)
lemma oE0 (k : Fin 2) : oneWayEve T (0,k) = Real.sqrt T • Pi.single (Sum.inr (Sum.inr (Sum.inl (0, k)))) 1 -
   Real.sqrt (1-T) • (Pi.single (Sum.inl k) 1 + Pi.single (Sum.inr (Sum.inl (0, k))) 1) := rfl
lemma oE1 (k : Fin 2) : oneWayEve T (1,k) = Pi.single (Sum.inr (Sum.inr (Sum.inl (1, k)))) 1 := rfl
lemma oBe (k : Fin 2) : oneWayBob T (0,k) = Real.sqrt T • (Pi.single (Sum.inl k) 1 + Pi.single (Sum.inr (Sum.inl (0, k))) 1) +
  Real.sqrt (1-T) • Pi.single (Sum.inr (Sum.inr (Sum.inl (0, k)))) 1 := rfl
lemma oAe (k : Fin 2) : (aliceVar k : OneWaySrc → ℝ) = Pi.single (Sum.inl k) 1 := rfl
variable (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
include hT0 hT1
lemma o00 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (0,k)) (oneWayEve T (0,l)) = ((1-T)*V+T*W) * dl k l := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  rw [oE0, oE0]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (W * dl k l) * h1 + (V * dl k l) * h2
omit hT0 hT1 in
lemma o01 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (0,k)) (oneWayEve T (1,l)) = Real.sqrt T * Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [oE0, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma o10 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (1,k)) (oneWayEve T (0,l)) = Real.sqrt T * Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [oE0, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma o11 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (1,k)) (oneWayEve T (1,l)) = W * dl k l := by
  rw [oE1, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
lemma oBB (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayBob T (0,k)) (oneWayBob T (0,l)) = ((1-T)*W+T*V) * dl k l := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  rw [oBe, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (V * dl k l) * h1 + (W * dl k l) * h2
omit hT0 hT1 in
lemma o0B (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (0,k)) (oneWayBob T (0,l)) = Real.sqrt T * Real.sqrt (1-T) * (W-V) * dl k l := by
  rw [oE0, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma oB0 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayBob T (0,k)) (oneWayEve T (0,l)) = Real.sqrt T * Real.sqrt (1-T) * (W-V) * dl k l := by
  rw [oE0, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma o1B (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (1,k)) (oneWayBob T (0,l)) = Real.sqrt (1-T) * Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [oE1, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  ring
omit hT0 hT1 in
lemma oB1 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayBob T (0,k)) (oneWayEve T (1,l)) = Real.sqrt (1-T) * Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [oE1, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  ring
omit hT0 hT1 in
lemma oAA (k l : Fin 2) : Bf (oneWaySourceCov V W) (aliceVar k) (aliceVar l) = (V-1) * dl k l := by
  rw [oAe, oAe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
omit hT0 hT1 in
lemma o0A (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (0,k)) (aliceVar l) = -Real.sqrt (1-T) * (V-1) * dl k l := by
  rw [oAe, oE0]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma oA0 (k l : Fin 2) : Bf (oneWaySourceCov V W) (aliceVar k) (oneWayEve T (0,l)) = -Real.sqrt (1-T) * (V-1) * dl k l := by
  rw [oAe, oE0]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma o1A (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (1,k)) (aliceVar l) = 0 := by
  rw [oAe, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
omit hT0 hT1 in
lemma oA1 (k l : Fin 2) : Bf (oneWaySourceCov V W) (aliceVar k) (oneWayEve T (1,l)) = 0 := by
  rw [oAe, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
omit hT0 hT1 in
lemma oBA (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayBob T (0,k)) (aliceVar l) = Real.sqrt T * (V-1) * dl k l := by
  rw [oAe, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma oAB (k l : Fin 2) : Bf (oneWaySourceCov V W) (aliceVar k) (oneWayBob T (0,l)) = Real.sqrt T * (V-1) * dl k l := by
  rw [oAe, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
end oneway
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx
section twoway
def twZ0 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, k)))))) 1
def twZ1 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0, k)))))) 1
def tc1 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inl (1, k))) 1
def te1 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inr (Sum.inl (0, k)))) 1
def te2 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, k))))) 1
variable (T x V W : ℝ) (k l : Fin 2)
lemma ev0 : twoWayEve T (0,k) = Real.sqrt T • te1 k - Real.sqrt (1-T) • tc1 k := rfl
lemma ev1 : twoWayEve T (1,k) = Pi.single (Sum.inr (Sum.inr (Sum.inl (1, k)))) 1 := rfl
lemma ev2 : twoWayEve T (2,k) = Real.sqrt T • te2 k - Real.sqrt (1-T) • (Real.sqrt T • tc1 k + Real.sqrt (1-T) • te1 k + Pi.single (Sum.inl k) 1) := rfl
lemma ev3 : twoWayEve T (3,k) = Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, k))))) 1 := rfl
lemma evB : twoWayBob T (0,k) = Pi.single (Sum.inr (Sum.inl (0, k))) 1 := rfl
lemma evC : twoWayBob T (1,k) = Real.sqrt T • (Real.sqrt T • tc1 k + Real.sqrt (1-T) • te1 k + Pi.single (Sum.inl k) 1) + Real.sqrt (1-T) • te2 k := rfl
lemma evA : (aliceVar k : TwoWaySrc → ℝ) = Pi.single (Sum.inl k) 1 := rfl
lemma evY : twZ0 k = Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, k)))))) 1 := rfl
lemma evZ : twZ1 k = Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0, k)))))) 1 := rfl
lemma w00 : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayEve T (0,l)) = (Real.sqrt (1-T)^2*V+Real.sqrt T^2*W) * dl k l := by
  rw [ev0, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w01 : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayEve T (1,l)) = (Real.sqrt T*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev0, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w02 : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayEve T (2,l)) = (-Real.sqrt (1-T)^2*Real.sqrt T*(W-V)) * dl k l := by
  rw [ev0, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w03 : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayEve T (3,l)) = 0 := by
  rw [ev0, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w11 : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayEve T (1,l)) = W * dl k l := by
  rw [ev1, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w12 : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayEve T (2,l)) = (-Real.sqrt (1-T)^2*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev1, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w13 : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayEve T (3,l)) = 0 := by
  rw [ev1, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w22 : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayEve T (2,l)) = (Real.sqrt T^2*W+Real.sqrt (1-T)^2*(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)) * dl k l := by
  rw [ev2, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w23 : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayEve T (3,l)) = (Real.sqrt T*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev2, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w33 : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayEve T (3,l)) = W * dl k l := by
  rw [ev3, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0B : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayBob T (0,l)) = (-Real.sqrt (1-T)*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [ev0, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1B : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayBob T (0,l)) = 0 := by
  rw [ev1, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2B : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayBob T (0,l)) = (-Real.sqrt (1-T)*Real.sqrt T*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [ev2, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3B : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayBob T (0,l)) = 0 := by
  rw [ev3, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0C : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayBob T (1,l)) = (Real.sqrt T^2*Real.sqrt (1-T)*(W-V)) * dl k l := by
  rw [ev0, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1C : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayBob T (1,l)) = (Real.sqrt T*Real.sqrt (1-T)*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev1, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2C : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayBob T (1,l)) = (Real.sqrt T*Real.sqrt (1-T)*(W-(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x))) * dl k l := by
  rw [ev2, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3C : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayBob T (1,l)) = (Real.sqrt (1-T)*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev3, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBB : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayBob T (0,l)) = V * dl k l := by
  rw [evB, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBC : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayBob T (1,l)) = (Real.sqrt T^2*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [evB, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCC : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayBob T (1,l)) = (Real.sqrt T^2*(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)+Real.sqrt (1-T)^2*W) * dl k l := by
  rw [evC, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0A : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (aliceVar l) = 0 := by
  rw [ev0, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1A : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (aliceVar l) = 0 := by
  rw [ev1, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2A : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (aliceVar l) = (-Real.sqrt (1-T)*x) * dl k l := by
  rw [ev2, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3A : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (aliceVar l) = 0 := by
  rw [ev3, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBA : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (aliceVar l) = 0 := by
  rw [evB, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCA : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (aliceVar l) = (Real.sqrt T*x) * dl k l := by
  rw [evC, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAA : Bf (twoWaySourceCov x V W) (aliceVar k) (aliceVar l) = x * dl k l := by
  rw [evA, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYY : Bf (twoWaySourceCov x V W) (twZ0 k) (twZ0 l) = 1 * dl k l := by
  rw [evY, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZZ : Bf (twoWaySourceCov x V W) (twZ1 k) (twZ1 l) = 1 * dl k l := by
  rw [evZ, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0Y : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twZ0 l) = 0 := by
  rw [ev0, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0Z : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twZ1 l) = 0 := by
  rw [ev0, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1Y : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twZ0 l) = 0 := by
  rw [ev1, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1Z : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twZ1 l) = 0 := by
  rw [ev1, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2Y : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twZ0 l) = 0 := by
  rw [ev2, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2Z : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twZ1 l) = 0 := by
  rw [ev2, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3Y : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twZ0 l) = 0 := by
  rw [ev3, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3Z : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twZ1 l) = 0 := by
  rw [ev3, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBY : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twZ0 l) = 0 := by
  rw [evB, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBZ : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twZ1 l) = 0 := by
  rw [evB, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCY : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twZ0 l) = 0 := by
  rw [evC, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCZ : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twZ1 l) = 0 := by
  rw [evC, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAY : Bf (twoWaySourceCov x V W) (aliceVar k) (twZ0 l) = 0 := by
  rw [evA, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAZ : Bf (twoWaySourceCov x V W) (aliceVar k) (twZ1 l) = 0 := by
  rw [evA, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYZ : Bf (twoWaySourceCov x V W) (twZ0 k) (twZ1 l) = 0 := by
  rw [evY, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w10 : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayEve T (0,l)) = (Real.sqrt T*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev1, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w20 : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayEve T (0,l)) = (-Real.sqrt (1-T)^2*Real.sqrt T*(W-V)) * dl k l := by
  rw [ev2, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w30 : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayEve T (0,l)) = 0 := by
  rw [ev3, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w21 : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayEve T (1,l)) = (-Real.sqrt (1-T)^2*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev2, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w31 : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayEve T (1,l)) = 0 := by
  rw [ev3, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w32 : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayEve T (2,l)) = (Real.sqrt T*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev3, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wB0 : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayEve T (0,l)) = (-Real.sqrt (1-T)*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [evB, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wB1 : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayEve T (1,l)) = 0 := by
  rw [evB, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wB2 : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayEve T (2,l)) = (-Real.sqrt (1-T)*Real.sqrt T*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [evB, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wB3 : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayEve T (3,l)) = 0 := by
  rw [evB, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wC0 : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayEve T (0,l)) = (Real.sqrt T^2*Real.sqrt (1-T)*(W-V)) * dl k l := by
  rw [evC, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wC1 : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayEve T (1,l)) = (Real.sqrt T*Real.sqrt (1-T)*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [evC, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wC2 : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayEve T (2,l)) = (Real.sqrt T*Real.sqrt (1-T)*(W-(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x))) * dl k l := by
  rw [evC, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wC3 : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayEve T (3,l)) = (Real.sqrt (1-T)*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [evC, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCB : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayBob T (0,l)) = (Real.sqrt T^2*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [evC, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wA0 : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayEve T (0,l)) = 0 := by
  rw [evA, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wA1 : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayEve T (1,l)) = 0 := by
  rw [evA, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wA2 : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayEve T (2,l)) = (-Real.sqrt (1-T)*x) * dl k l := by
  rw [evA, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wA3 : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayEve T (3,l)) = 0 := by
  rw [evA, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAB : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayBob T (0,l)) = 0 := by
  rw [evA, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAC : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayBob T (1,l)) = (Real.sqrt T*x) * dl k l := by
  rw [evA, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wY0 : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayEve T (0,l)) = 0 := by
  rw [evY, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZ0 : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayEve T (0,l)) = 0 := by
  rw [evZ, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wY1 : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayEve T (1,l)) = 0 := by
  rw [evY, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZ1 : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayEve T (1,l)) = 0 := by
  rw [evZ, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wY2 : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayEve T (2,l)) = 0 := by
  rw [evY, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZ2 : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayEve T (2,l)) = 0 := by
  rw [evZ, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wY3 : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayEve T (3,l)) = 0 := by
  rw [evY, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZ3 : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayEve T (3,l)) = 0 := by
  rw [evZ, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYB : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayBob T (0,l)) = 0 := by
  rw [evY, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZB : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayBob T (0,l)) = 0 := by
  rw [evZ, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYC : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayBob T (1,l)) = 0 := by
  rw [evY, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZC : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayBob T (1,l)) = 0 := by
  rw [evZ, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYA : Bf (twoWaySourceCov x V W) (twZ0 k) (aliceVar l) = 0 := by
  rw [evY, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZA : Bf (twoWaySourceCov x V W) (twZ1 k) (aliceVar l) = 0 := by
  rw [evZ, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZY : Bf (twoWaySourceCov x V W) (twZ1 k) (twZ0 l) = 0 := by
  rw [evZ, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
end twoway
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open GaussianGLOCC (sympSpec)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx

lemma master' {n : ℕ} (M : ℝ → Cov n) (P Q : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Pl Ql Al Bl Ai Bi : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hM : ∀ᶠ V in atTop, (M V).PosSemidef)
    (h01 : ∀ᶠ V in atTop, ∀ i j, M V (i,0) (j,1) = 0) (h10 : ∀ᶠ V in atTop, ∀ i j, M V (i,1) (j,0) = 0)
    (hP : Tendsto P atTop (𝓝 Pl)) (hQ : Tendsto Q atTop (𝓝 Ql))
    (hPd : ∀ᶠ V in atTop, (P V).det ≠ 0) (hQd : ∀ᶠ V in atTop, (Q V).det ≠ 0)
    (hA : Tendsto (fun V => P V * qB (M V) * (P V).transpose) atTop (𝓝 Al))
    (hB : Tendsto (fun V => Q V * pB (M V) * (Q V).transpose) atTop (𝓝 Bl))
    (hAd : 0 < Al.det) (hBd : 0 < Bl.det) (hAi : Al * Ai = 1) (hBi : Bl * Bi = 1)
    (hσ : ∀ y : ℝ, ∏ i, (1 + y * σ i) = (1 + y • ((Ql.transpose * Bi * Ql) * (Pl.transpose * Ai * Pl))).det) :
      Tendsto (fun V => gaussEntropy (M V) + Real.log |(P V).det| + Real.log |(Q V).det|) atTop
        (𝓝 (1 / 2 * Real.log (Al.det * Bl.det) + ∑ i, H (Real.sqrt (σ i)))) := by
  obtain ⟨ρ, -, -, h3, -, -, -, h7⟩ := master M P Q Pl Ql Al Bl hM h01 h10 hP hQ hPd hQd hA hB hAd hBd
  rw [Matrix.inv_eq_right_inv hAi, Matrix.inv_eq_right_inv hBi] at h3
  rwa [sum_eq ρ σ (fun y => by rw [h3, hσ]) (fun r => H (Real.sqrt r))] at h7

lemma tm2 {a b c d : ℝ → ℝ} {a' b' c' d' : ℝ} (ha : Tendsto a atTop (𝓝 a')) (hb : Tendsto b atTop (𝓝 b'))
    (hc : Tendsto c atTop (𝓝 c')) (hd : Tendsto d atTop (𝓝 d')) :
    Tendsto (fun V => !![a V, b V; c V, d V]) atTop (𝓝 !![a', b'; c', d']) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  exacts [ha, hb, hc, hd]

lemma tt : Tendsto (fun V : ℝ => (Real.sqrt V)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop

/-- explicit blocks, one way -/
noncomputable def U1 (T W c V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![(1-T)*V+T*W, Real.sqrt T*c; Real.sqrt T*c, W]
noncomputable def R1 (T W N c V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1-T)*V+T*W - (1-T)*T*(W-V)^2*(T*V+(1-T)*W+N)⁻¹, Real.sqrt T*c - (1-T)*Real.sqrt T*c*(W-V)*(T*V+(1-T)*W+N)⁻¹;
     Real.sqrt T*c - (1-T)*Real.sqrt T*c*(W-V)*(T*V+(1-T)*W+N)⁻¹, W - (1-T)*c^2*(T*V+(1-T)*W+N)⁻¹]
noncomputable def Pd (V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![(Real.sqrt V)⁻¹, 0; 0, 1]

lemma Pd_det (V : ℝ) : (Pd V).det = (Real.sqrt V)⁻¹ := by simp [Pd, Matrix.det_fin_two]
lemma Pd_lim : Tendsto Pd atTop (𝓝 !![0,0;0,1]) := tm2 tt tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
lemma sqV (V : ℝ) (hV : 1 < V) : (Real.sqrt V)⁻¹ * (Real.sqrt V)⁻¹ * V = 1 := by
  rw [← mul_inv, Real.mul_self_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
lemma Pd_ne : ∀ᶠ V in atTop, (Pd V).det ≠ 0 := by
  filter_upwards [eventually_gt_atTop 1] with V hV
  rw [Pd_det]; have := Real.sqrt_pos.mpr (show (0:ℝ) < V by linarith); positivity

lemma U1_lim (T W c : ℝ) : Tendsto (fun V => Pd V * U1 T W c V * (Pd V).transpose) atTop (𝓝 !![1-T, 0; 0, W]) := by
  have h : Tendsto (fun V => !![(1-T) + (Real.sqrt V)⁻¹*(Real.sqrt V)⁻¹*(T*W), (Real.sqrt V)⁻¹*(Real.sqrt T*c); (Real.sqrt V)⁻¹*(Real.sqrt T*c), W]) atTop (𝓝 !![1-T, 0; 0, W]) := by
    refine tm2 ?_ ?_ ?_ tendsto_const_nhds
    · simpa using ((tt.mul tt).mul_const (T*W)).const_add (1-T)
    · simpa using tt.mul_const (Real.sqrt T*c)
    · simpa using tt.mul_const (Real.sqrt T*c)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with V hV
  have := sqV V hV
  unfold Pd U1
  rw [show (!![(Real.sqrt V)⁻¹, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose = !![(Real.sqrt V)⁻¹, 0; 0, 1] from by ext i j; fin_cases i <;> fin_cases j <;> rfl, Matrix.mul_fin_two, Matrix.mul_fin_two]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-(1-T)) * this
  · ring

lemma q_lim (T r : ℝ) (hT : 0 < T) : Tendsto (fun V : ℝ => (T*V+r)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hT))
lemma Vq_lim (T r : ℝ) (hT : 0 < T) : Tendsto (fun V : ℝ => V*(T*V+r)⁻¹) atTop (𝓝 T⁻¹) := by
  have h := ((q_lim T r hT).const_mul (-(r/T))).const_add T⁻¹
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_atTop_add_const_right _ r (tendsto_id.const_mul_atTop hT)).eventually_gt_atTop 0] with V hV
  have : T*V+r ≠ 0 := by simpa using hV.ne'
  field_simp; ring

lemma R1_lim (T W N c : ℝ) (hT0 : 0 < T) : Tendsto (fun V => (1:Matrix (Fin 2) (Fin 2) ℝ) * R1 T W N c V * (1:Matrix (Fin 2) (Fin 2) ℝ).transpose) atTop
    (𝓝 !![W/T+(1-T)*N/T, c*Real.sqrt T/T; c*Real.sqrt T/T, W]) := by
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have h1 := q_lim T ((1-T)*W+N) hT0
  have h2 := Vq_lim T ((1-T)*W+N) hT0
  have a01 : Tendsto (fun V => Real.sqrt T*c - (1-T)*Real.sqrt T*c*(W-V)*(T*V+(1-T)*W+N)⁻¹) atTop (𝓝 (c*Real.sqrt T/T)) := by
    have h := (((h1.const_mul W).sub h2).const_mul ((1-T)*Real.sqrt T*c)).const_sub (Real.sqrt T*c)
    convert! h using 2
    · rw [add_assoc]; ring
    · field_simp; ring
  refine tm2 ?_ a01 a01 ?_
  · have h := (((h2.const_mul ((1-T)*((1-T)*W+N+2*T*W))).sub (h1.const_mul ((1-T)*T*W^2))).add_const (T*W))
    have e : (1-T)*((1-T)*W+N+2*T*W) * T⁻¹ - (1-T)*T*W^2*0 + T*W = W/T+(1-T)*N/T := by field_simp; ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [(tendsto_atTop_add_const_right _ ((1-T)*W+N) (tendsto_id.const_mul_atTop hT0)).eventually_gt_atTop 0] with V hV
    have h3 : (T*V+((1-T)*W+N)) * (T*V+((1-T)*W+N))⁻¹ = 1 := mul_inv_cancel₀ (by simpa using hV.ne')
    rw [add_assoc (T*V)]
    linear_combination ((1-T)*V) * h3
  · have h := (h1.const_mul ((1-T)*c^2)).const_sub W
    simp only [mul_zero, sub_zero] at h
    convert! h using 2
    rw [add_assoc]
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open GaussianGLOCC (sympSpec)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx

/-- vanishing position-momentum blocks -/
def Zb {n : ℕ} (M : Cov n) : Prop := (∀ i j, M (i,0) (j,1) = 0) ∧ (∀ i j, M (i,1) (j,0) = 0)

lemma dl00 : dl 0 0 = 1 := by simp [dl]
lemma dl11 : dl 1 1 = 1 := by simp [dl]
lemma dl01 : dl 0 1 = 0 := by simp [dl]
lemma dl10 : dl 1 0 = 0 := by simp [dl]
lemma zt0 : zt 0 = 1 := by simp [zt]
lemma zt1 : zt 1 = -1 := by simp [zt]

lemma mat2 {A : Matrix (Fin 2) (Fin 2) ℝ} {a b c d : ℝ} (h0 : A 0 0 = a) (h1 : A 0 1 = b) (h2 : A 1 0 = c) (h3 : A 1 1 = d) :
    A = !![a, b; c, d] := by
  ext i j; fin_cases i <;> fin_cases j
  exacts [h0, h1, h2, h3]

section
variable (T W V : ℝ) (hT0 : 0 < T) (hT1 : T < 1)
include hT0 hT1

lemma mu_psd (hV : 1 ≤ V) (hW : 1 ≤ W) : (crossCov (oneWaySourceCov V W) (oneWayEve T) (oneWayEve T)).PosSemidef :=
  cc_psd _ (one_src_psd V W hV hW) _
lemma mu_z : Zb (crossCov (oneWaySourceCov V W) (oneWayEve T) (oneWayEve T)) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
   simp [cc_apply, o00 T V W hT0.le hT1.le, o01, o10, o11, dl]
lemma mu_q : qB (crossCov (oneWaySourceCov V W) (oneWayEve T) (oneWayEve T)) = U1 T W (Real.sqrt (W^2-1)) V := by
  refine mat2 ((o00 T V W hT0.le hT1.le _ _).trans ?_) ((o01 T V W _ _).trans ?_) ((o10 T V W _ _).trans ?_) ((o11 T V W _ _).trans ?_) <;>
  simp only [dl00, zt0, mul_one]
lemma mu_p : pB (crossCov (oneWaySourceCov V W) (oneWayEve T) (oneWayEve T)) = U1 T W (-Real.sqrt (W^2-1)) V := by
  refine mat2 ((o00 T V W hT0.le hT1.le _ _).trans ?_) ((o01 T V W _ _).trans ?_) ((o10 T V W _ _).trans ?_) ((o11 T V W _ _).trans ?_) <;>
  simp only [dl11, zt1, mul_one] <;> ring

omit hT0 hT1 in
lemma hQ1 : crossCov (oneWaySourceCov V W) aliceQ aliceQ = (V-1) • 1 := by
  ext i j; fin_cases i; fin_cases j; simp [cc_apply, aliceQ, oAA, dl]
omit hT0 hT1 in
lemma hQP1 : crossCov (oneWaySourceCov V W) aliceVar aliceVar = (V-1) • 1 := by
  ext i j; simp [cc_apply, oAA, dl, Matrix.one_apply]
lemma hB1 : crossCov (oneWaySourceCov V W) (oneWayHomBob T) (oneWayHomBob T) = (T*V+(1-T)*W+0) • 1 := by
  ext i j; fin_cases i; fin_cases j; simp [cc_apply, oneWayHomBob, oBB _ _ _ hT0.le hT1.le, dl]; ring

lemma ca_z : Zb (condCov (oneWaySourceCov V W) (oneWayEve T) aliceQ) := by
  constructor <;> intro i j <;> rw [cond_apply _ _ _ _ (hQ1 W V)] <;> fin_cases i <;> fin_cases j <;>
   simp [aliceQ, o00 T V W hT0.le hT1.le, o01, o10, o11, o0A, oA0, o1A, oA1, dl]
lemma cv_z : Zb (condCov (oneWaySourceCov V W) (oneWayEve T) aliceVar) := by
  constructor <;> intro i j <;> rw [cond_apply _ _ _ _ (hQP1 W V)] <;> fin_cases i <;> fin_cases j <;>
   simp [Fin.sum_univ_two, o00 T V W hT0.le hT1.le, o01, o10, o11, o0A, oA0, o1A, oA1, dl]
lemma cb_z : Zb (condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHomBob T)) := by
  constructor <;> intro i j <;> rw [cond_apply _ _ _ _ (hB1 T W V hT0 hT1)] <;> fin_cases i <;> fin_cases j <;>
   simp [oneWayHomBob, o00 T V W hT0.le hT1.le, o01, o10, o11, o0B, oB0, o1B, oB1, dl]

lemma ca_q (hV : 1 < V) : qB (condCov (oneWaySourceCov V W) (oneWayEve T) aliceQ) = !![(1-T)+T*W, Real.sqrt T*Real.sqrt (W^2-1); Real.sqrt T*Real.sqrt (W^2-1), W] := by
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : V - 1 ≠ 0 := by linarith
  refine mat2 ?_ ?_ ?_ ?_ <;> refine (cond_apply _ _ _ _ (hQ1 W V) _ _).trans ?_ <;>
  simp [aliceQ, o00 T V W hT0.le hT1.le, o01, o10, o11, o0A, oA0, o1A, oA1, dl, zt]
  field_simp
  linear_combination (-(V-1)) * h2
lemma ca_p : pB (condCov (oneWaySourceCov V W) (oneWayEve T) aliceQ) = U1 T W (-Real.sqrt (W^2-1)) V := by
  refine mat2 ?_ ?_ ?_ ?_ <;> refine (cond_apply _ _ _ _ (hQ1 W V) _ _).trans ?_ <;>
  simp [aliceQ, o00 T V W hT0.le hT1.le, o01, o10, o11, o0A, oA0, o1A, oA1, dl, zt]
lemma cv_q (hV : 1 < V) : qB (condCov (oneWaySourceCov V W) (oneWayEve T) aliceVar) = !![(1-T)+T*W, Real.sqrt T*Real.sqrt (W^2-1); Real.sqrt T*Real.sqrt (W^2-1), W] := by
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : V - 1 ≠ 0 := by linarith
  refine mat2 ?_ ?_ ?_ ?_ <;> refine (cond_apply _ _ _ _ (hQP1 W V) _ _).trans ?_ <;>
  simp [o00 T V W hT0.le hT1.le, o01, o10, o11, o0A, oA0, o1A, oA1, dl, zt]
  field_simp
  linear_combination (-(V-1)) * h2
lemma cv_p (hV : 1 < V) : pB (condCov (oneWaySourceCov V W) (oneWayEve T) aliceVar) = !![(1-T)+T*W, Real.sqrt T*(-Real.sqrt (W^2-1)); Real.sqrt T*(-Real.sqrt (W^2-1)), W] := by
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : V - 1 ≠ 0 := by linarith
  refine mat2 ?_ ?_ ?_ ?_ <;> refine (cond_apply _ _ _ _ (hQP1 W V) _ _).trans ?_ <;>
  simp [o00 T V W hT0.le hT1.le, o01, o10, o11, o0A, oA0, o1A, oA1, dl, zt]
  field_simp
  linear_combination (-(V-1)) * h2
lemma cb_q : qB (condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHomBob T)) = R1 T W 0 (Real.sqrt (W^2-1)) V := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  set q := (T*V+(1-T)*W+0)⁻¹ with hq
  refine mat2 ?_ ?_ ?_ ?_ <;> refine (cond_apply _ _ _ _ (hB1 T W V hT0 hT1) _ _).trans ?_ <;>
  rw [← hq] <;>
  simp only [oneWayHomBob, o00 T V W hT0.le hT1.le, o01, o10, o11, o0B, oB0, o1B, oB1, dl00, zt0, Finset.univ_unique, Finset.sum_singleton]
  · linear_combination (-q*(W-V)^2*Real.sqrt T^2) * h2 - q*(W-V)^2*(1-T) * h1
  · linear_combination (-q*(W-V)*Real.sqrt T*Real.sqrt (W^2-1)) * h2
  · linear_combination (-q*(W-V)*Real.sqrt T*Real.sqrt (W^2-1)) * h2
  · linear_combination (-q*Real.sqrt (W^2-1)^2) * h2
lemma cb_p : pB (condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHomBob T)) = U1 T W (-Real.sqrt (W^2-1)) V := by
  refine mat2 ?_ ?_ ?_ ?_ <;> refine (cond_apply _ _ _ _ (hB1 T W V hT0 hT1) _ _).trans ?_ <;>
  simp [oneWayHomBob, o00 T V W hT0.le hT1.le, o01, o10, o11, o0B, oB0, o1B, oB1, dl, zt]

omit hT0 hT1 in
lemma het_e (k : Fin 2) : oneWayHetBob T k = (Real.sqrt 2)⁻¹ • (oneWayBob T (0,k) + zt k • Pi.single (Sum.inr (Sum.inr (Sum.inr (0, k)))) 1) := by
  fin_cases k
  · simp [oneWayHetBob, zt]
  · simp [oneWayHetBob, zt, sub_eq_add_neg]
omit hT0 hT1 in
lemma oZ (x : OneWaySrc → ℝ) (k l : Fin 2) (hx : x = oneWayEve T (0,l) ∨ x = oneWayEve T (1,l) ∨ x = oneWayBob T (0,l) ∨ x = aliceVar l) :
   Bf (oneWaySourceCov V W) x (Pi.single (Sum.inr (Sum.inr (Sum.inr (0, k)))) 1) = 0 ∧ Bf (oneWaySourceCov V W) (Pi.single (Sum.inr (Sum.inr (Sum.inr (0, k)))) 1) x = 0 := by
  rcases hx with rfl | rfl | rfl | rfl <;> constructor <;>
  simp [oE0, oE1, oBe, oAe, Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov]
omit hT0 hT1 in
lemma o0H (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (0,k)) (oneWayHetBob T l) = (Real.sqrt 2)⁻¹ * (Real.sqrt T * Real.sqrt (1-T) * (W-V) * dl k l) := by
  rw [het_e, Bf_mr, Bf_ar, Bf_mr, o0B, (oZ T W V _ l k (Or.inl rfl)).1]; ring
omit hT0 hT1 in
lemma oH0 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayHetBob T k) (oneWayEve T (0,l)) = (Real.sqrt 2)⁻¹ * (Real.sqrt T * Real.sqrt (1-T) * (W-V) * dl k l) := by
  rw [het_e, Bf_ml, Bf_al, Bf_ml, oB0, (oZ T W V _ k l (Or.inl rfl)).2]; ring
omit hT0 hT1 in
lemma o1H (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (1,k)) (oneWayHetBob T l) = (Real.sqrt 2)⁻¹ * (Real.sqrt (1-T) * Real.sqrt (W^2-1) * (zt k * dl k l)) := by
  rw [het_e, Bf_mr, Bf_ar, Bf_mr, o1B, (oZ T W V _ l k (Or.inr (Or.inl rfl))).1]; ring
omit hT0 hT1 in
lemma oH1 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayHetBob T k) (oneWayEve T (1,l)) = (Real.sqrt 2)⁻¹ * (Real.sqrt (1-T) * Real.sqrt (W^2-1) * (zt k * dl k l)) := by
  rw [het_e, Bf_ml, Bf_al, Bf_ml, oB1, (oZ T W V _ k l (Or.inr (Or.inl rfl))).2]; ring
omit hT0 hT1 in
lemma oAH (k l : Fin 2) : Bf (oneWaySourceCov V W) (aliceVar k) (oneWayHetBob T l) = (Real.sqrt 2)⁻¹ * (Real.sqrt T * (V-1) * dl k l) := by
  rw [het_e, Bf_mr, Bf_ar, Bf_mr, oAB, (oZ T W V _ l k (Or.inr (Or.inr (Or.inr rfl)))).1]; ring
omit hT0 hT1 in
lemma oHA (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayHetBob T k) (aliceVar l) = (Real.sqrt 2)⁻¹ * (Real.sqrt T * (V-1) * dl k l) := by
  rw [het_e, Bf_ml, Bf_al, Bf_ml, oBA, (oZ T W V _ k l (Or.inr (Or.inr (Or.inr rfl)))).2]; ring
lemma oHH (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayHetBob T k) (oneWayHetBob T l) = ((T*V+(1-T)*W+1)/2) * dl k l := by
  rw [het_e, het_e, Bf_ml, Bf_mr, Bf_al, Bf_ar, Bf_ar, Bf_ml, Bf_mr, Bf_ml, Bf_mr, (oZ T W V _ k l (Or.inr (Or.inr (Or.inl rfl)))).2,
    (oZ T W V _ l k (Or.inr (Or.inr (Or.inl rfl)))).1, oBB _ _ _ hT0.le hT1.le, Bf_e]
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1/2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3 : (oneWaySourceCov V W) (Sum.inr (Sum.inr (Sum.inr (0, k)))) (Sum.inr (Sum.inr (Sum.inr (0, l)))) = dl k l := by
    simp [oneWaySourceCov, one1]
  have h4 : zt k * zt l * dl k l = dl k l := by fin_cases k <;> fin_cases l <;> simp [zt, dl]
  rw [h3]
  linear_combination ((1-T)*W*dl k l+T*V*dl k l + zt k * zt l * dl k l) * h2 + 1/2 * h4
lemma hH1 : crossCov (oneWaySourceCov V W) (oneWayHetBob T) (oneWayHetBob T) = ((T*V+(1-T)*W+1)/2) • 1 := by
  ext i j; simp [cc_apply, oHH _ _ _ hT0 hT1, dl, Matrix.one_apply]
lemma ch_z : Zb (condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHetBob T)) := by
  constructor <;> intro i j <;> rw [cond_apply _ _ _ _ (hH1 T W V hT0 hT1)] <;> fin_cases i <;> fin_cases j <;>
   simp [o00 T V W hT0.le hT1.le, o01, o10, o11, o0H, oH0, o1H, oH1, dl]
lemma ch_q : qB (condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHetBob T)) = R1 T W 1 (Real.sqrt (W^2-1)) V := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : ((T*V+(1-T)*W+1)/2)⁻¹ = 2 * (T*V+(1-T)*W+1)⁻¹ := by rw [inv_div]; ring
  set q := (T*V+(1-T)*W+1)⁻¹ with hq
  set r := (Real.sqrt 2)⁻¹
  refine mat2 ?_ ?_ ?_ ?_ <;> refine (cond_apply _ _ _ _ (hH1 T W V hT0 hT1) _ _).trans ?_ <;>
  rw [h4] <;>
  simp only [o00 T V W hT0.le hT1.le, o01, o10, o11, o0H, oH0, o1H, oH1, dl00, dl01, dl10, zt0, zt1, Fin.sum_univ_two] <;>
  (show _ = _ - _ * q)
  · linear_combination (-q*(W-V)^2*Real.sqrt T^2) * h2 - q*(W-V)^2*(1-T) * h1 - 2*q*(W-V)^2*Real.sqrt T^2 * Real.sqrt (1-T)^2 * h3
  · linear_combination (-q*(W-V)*Real.sqrt T*Real.sqrt (W^2-1)) * h2 - 2*q*(W-V)*Real.sqrt T * Real.sqrt (1-T)^2 * Real.sqrt (W^2-1)* h3
  · linear_combination (-q*(W-V)*Real.sqrt T*Real.sqrt (W^2-1)) * h2 - 2*q*(W-V)*Real.sqrt T * Real.sqrt (1-T)^2 * Real.sqrt (W^2-1)* h3
  · linear_combination (-q*Real.sqrt (W^2-1)^2) * h2 - 2*q*Real.sqrt (1-T)^2 * Real.sqrt (W^2-1)^2* h3
lemma ch_p : pB (condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHetBob T)) = R1 T W 1 (-Real.sqrt (W^2-1)) V := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : ((T*V+(1-T)*W+1)/2)⁻¹ = 2 * (T*V+(1-T)*W+1)⁻¹ := by rw [inv_div]; ring
  set q := (T*V+(1-T)*W+1)⁻¹ with hq
  set r := (Real.sqrt 2)⁻¹
  refine mat2 ?_ ?_ ?_ ?_ <;> refine (cond_apply _ _ _ _ (hH1 T W V hT0 hT1) _ _).trans ?_ <;>
  rw [h4] <;>
  simp only [o00 T V W hT0.le hT1.le, o01, o10, o11, o0H, oH0, o1H, oH1, dl11, dl01, dl10, zt0, zt1, Fin.sum_univ_two] <;>
  (show _ = _ - _ * q)
  · linear_combination (-q*(W-V)^2*Real.sqrt T^2) * h2 - q*(W-V)^2*(1-T) * h1 - 2*q*(W-V)^2*Real.sqrt T^2 * Real.sqrt (1-T)^2 * h3
  · linear_combination (q*(W-V)*Real.sqrt T*Real.sqrt (W^2-1)) * h2 + 2*q*(W-V)*Real.sqrt T * Real.sqrt (1-T)^2 * Real.sqrt (W^2-1)* h3
  · linear_combination (q*(W-V)*Real.sqrt T*Real.sqrt (W^2-1)) * h2 + 2*q*(W-V)*Real.sqrt T * Real.sqrt (1-T)^2 * Real.sqrt (W^2-1)* h3
  · linear_combination (-q*Real.sqrt (W^2-1)^2) * h2 - 2*q*Real.sqrt (1-T)^2 * Real.sqrt (W^2-1)^2* h3
end
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open GaussianGLOCC (sympSpec)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx

lemma H_ent (ν : ℝ) (hν : 0 < ν) : H ν⁻¹ = symplecticEntropy ν - Real.log ν := by rw [ent_eq ν hν]; ring
lemma H_one : H 1 = 0 := by
  have := H_ent 1 one_pos
  rw [inv_one, Real.log_one] at this
  rw [this]; simp [symplecticEntropy, QAlgorithms.Papers.Independent.Information100.P49.thermalEntropy]
lemma Hs (ν : ℝ) (hν : 0 < ν) : H (Real.sqrt ((ν^2)⁻¹)) = symplecticEntropy ν - Real.log ν := by
  rw [Real.sqrt_inv, Real.sqrt_sq hν.le, H_ent ν hν]

lemma Pl_mul (a b c d : ℝ) : (!![(0:ℝ),0;0,1]).transpose * !![a,b;c,d] * !![(0:ℝ),0;0,1] = !![0,0;0,d] := by
  rw [show (!![(0:ℝ),0;0,1]).transpose = !![(0:ℝ),0;0,1] from by ext i j; fin_cases i <;> fin_cases j <;> rfl, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp
lemma one_mulr (A : Matrix (Fin 2) (Fin 2) ℝ) : (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose * A * 1 = A := by simp
lemma det1 (y a b c d a' b' c' d' : ℝ) : (1 + y • (!![a,b;c,d] * !![a',b';c',d'])).det =
    (1 + y*(a*a'+b*c'))*(1+y*(c*b'+d*d')) - y*(a*b'+b*d')*(y*(c*a'+d*c')) := by
  rw [Matrix.mul_fin_two, Matrix.det_fin_two]
  simp
lemma tone : Tendsto (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) atTop (𝓝 1) := tendsto_const_nhds
lemma one_ne : ∀ᶠ _V : ℝ in atTop, (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by simp

lemma c_lim (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ V, 1 < V → M V = A) :
    Tendsto (fun V => (1:Matrix (Fin 2) (Fin 2) ℝ) * M V * (1:Matrix (Fin 2) (Fin 2) ℝ).transpose) atTop (𝓝 A) := by
  refine (tendsto_const_nhds (x := A)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with V hV
  rw [h V hV, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

section
variable (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W)
include hT0 hT1 hW

lemma ent_U : Tendsto (fun V => gaussEntropy (crossCov (oneWaySourceCov V W) (oneWayEve T) (oneWayEve T)) + 2 * Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (Real.log (1-T) + symplecticEntropy W + H 0)) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have := master' (fun V => crossCov (oneWaySourceCov V W) (oneWayEve T) (oneWayEve T)) Pd Pd _ _ _ _
    !![(1-T)⁻¹,0;0,W⁻¹] !![(1-T)⁻¹,0;0,W⁻¹] ![(W^2)⁻¹, 0]
    ((eventually_ge_atTop 1).mono fun V hV => mu_psd T W V hT0 hT1 hV hW)
    (Eventually.of_forall fun V => (mu_z T W V hT0 hT1).1) (Eventually.of_forall fun V => (mu_z T W V hT0 hT1).2)
    Pd_lim Pd_lim Pd_ne Pd_ne
    (by simp only [mu_q T W _ hT0 hT1]; exact U1_lim T W _) (by simp only [mu_p T W _ hT0 hT1]; exact U1_lim T W _)
    (by rw [Matrix.det_fin_two_of]; nlinarith [mul_pos hT hW0]) (by rw [Matrix.det_fin_two_of]; nlinarith [mul_pos hT hW0])
    (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> field_simp <;> simp) (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> field_simp <;> simp)
    (by intro y; rw [Pl_mul, det1, Fin.prod_univ_two]; simp; left; ring)
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Hs W hW0, Real.sqrt_zero, Matrix.det_fin_two_of, mul_zero, sub_zero] at this
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at this
  convert! this using 2 with V
  · rw [Pd_det, Real.log_abs]; ring
  · ring

lemma ent_CU : Tendsto (fun V => gaussEntropy (condCov (oneWaySourceCov V W) (oneWayEve T) aliceQ) + Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (1/2 * Real.log ((1-T) * eVar T W 1) + symplecticEntropy (Real.sqrt (W * bVar T W 1 / eVar T W 1)) + H 0)) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have h1 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have h2 : Real.sqrt (W^2-1) * Real.sqrt (W^2-1) = W^2-1 := Real.mul_self_sqrt (by nlinarith)
  have hb : 0 < bVar T W 1 := by unfold bVar; positivity
  have he : 0 < eVar T W 1 := by unfold eVar; positivity
  have hsc : (Real.sqrt T * Real.sqrt (W^2-1)) * (Real.sqrt T * Real.sqrt (W^2-1)) = T*(W^2-1) := by
    linear_combination (Real.sqrt (W^2-1))^2 * h1 + T * h2
  have hd : ((1-T)+T*W)*W - (Real.sqrt T * Real.sqrt (W^2-1)) * (Real.sqrt T * Real.sqrt (W^2-1)) = bVar T W 1 := by
    rw [hsc]; unfold bVar; ring
  have hbe : 0 < W * bVar T W 1 / eVar T W 1 := by positivity
  have := master' (fun V => condCov (oneWaySourceCov V W) (oneWayEve T) aliceQ) (fun _ => 1) Pd _ _ _ _
    !![W/bVar T W 1, -(Real.sqrt T * Real.sqrt (W^2-1))/bVar T W 1; -(Real.sqrt T * Real.sqrt (W^2-1))/bVar T W 1, ((1-T)+T*W)/bVar T W 1] !![(1-T)⁻¹,0;0,W⁻¹]
    ![(Real.sqrt (W * bVar T W 1 / eVar T W 1)^2)⁻¹, 0]
    ((eventually_gt_atTop 1).mono fun V hV => cond_psd _ (one_src_psd V W hV.le hW) _ _ (V-1) (by linarith) (hQ1 W V))
    (Eventually.of_forall fun V => (ca_z T W V hT0 hT1).1) (Eventually.of_forall fun V => (ca_z T W V hT0 hT1).2)
    tone Pd_lim one_ne Pd_ne
    (c_lim _ _ (fun V hV => ca_q T W V hT0 hT1 hV))
    (by simp only [ca_p T W _ hT0 hT1]; exact U1_lim T W _)
    (by rw [Matrix.det_fin_two_of, hd]; exact hb) (by rw [Matrix.det_fin_two_of]; nlinarith [mul_pos hT hW0])
    (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> field_simp <;> first | linear_combination hd | ring) (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> field_simp <;> simp)
    (by intro y; rw [Pl_mul, one_mulr, det1, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [Real.sq_sqrt hbe.le]; unfold eVar; field_simp; ring)
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_zero] at this
  rw [Hs _ (Real.sqrt_pos.mpr hbe)] at this
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of, hd, Real.log_sqrt hbe.le] at this
  convert! this using 2 with V
  · rw [Pd_det, Real.log_abs]; simp
  · rw [mul_zero, sub_zero, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring

lemma ent_CC : Tendsto (fun V => gaussEntropy (condCov (oneWaySourceCov V W) (oneWayEve T) aliceVar)) atTop
    (𝓝 (symplecticEntropy (bVar T W 1))) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have h1 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have h2 : Real.sqrt (W^2-1) * Real.sqrt (W^2-1) = W^2-1 := Real.mul_self_sqrt (by nlinarith)
  have hb : 0 < bVar T W 1 := by unfold bVar; positivity
  have hsc : (Real.sqrt T * Real.sqrt (W^2-1)) * (Real.sqrt T * Real.sqrt (W^2-1)) = T*(W^2-1) := by
    linear_combination (Real.sqrt (W^2-1))^2 * h1 + T * h2
  have hd : ((1-T)+T*W)*W - (Real.sqrt T * Real.sqrt (W^2-1)) * (Real.sqrt T * Real.sqrt (W^2-1)) = bVar T W 1 := by
    rw [hsc]; unfold bVar; ring
  have hd' : ((1-T)+T*W)*W - (Real.sqrt T * -Real.sqrt (W^2-1)) * (Real.sqrt T * -Real.sqrt (W^2-1)) = bVar T W 1 := by
    rw [← hd]; ring
  have := master' (fun V => condCov (oneWaySourceCov V W) (oneWayEve T) aliceVar) (fun _ => 1) (fun _ => 1) _ _ _ _
    !![W/bVar T W 1, -(Real.sqrt T * Real.sqrt (W^2-1))/bVar T W 1; -(Real.sqrt T * Real.sqrt (W^2-1))/bVar T W 1, ((1-T)+T*W)/bVar T W 1]
    !![W/bVar T W 1, -(Real.sqrt T * -Real.sqrt (W^2-1))/bVar T W 1; -(Real.sqrt T * -Real.sqrt (W^2-1))/bVar T W 1, ((1-T)+T*W)/bVar T W 1]
    ![1, ((bVar T W 1)^2)⁻¹]
    ((eventually_gt_atTop 1).mono fun V hV => cond_psd _ (one_src_psd V W hV.le hW) _ _ (V-1) (by linarith) (hQP1 W V))
    (Eventually.of_forall fun V => (cv_z T W V hT0 hT1).1) (Eventually.of_forall fun V => (cv_z T W V hT0 hT1).2)
    tone tone one_ne one_ne
    (c_lim _ _ (fun V hV => cv_q T W V hT0 hT1 hV))
    (c_lim _ _ (fun V hV => cv_p T W V hT0 hT1 hV))
    (by rw [Matrix.det_fin_two_of, hd]; exact hb) (by rw [Matrix.det_fin_two_of, hd']; exact hb)
    (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> field_simp <;> first | linear_combination hd | ring) (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> field_simp <;> first | linear_combination hd' | ring)
    (by
      intro y; rw [one_mulr, one_mulr, det1, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      set f := Real.sqrt T * Real.sqrt (W^2-1)
      rw [show Real.sqrt T * -Real.sqrt (W^2-1) = -f by ring]
      have hg : bVar T W 1 = (1-T)*W+T := by unfold bVar; ring
      field_simp
      rw [hg]
      have e1 : f^2 = T*(W^2-1) := by rw [sq]; exact hsc
      have e2 : f^4 = (T*(W^2-1))^2 := by rw [← e1]; ring
      ring_nf
      rw [e1, e2]
      ring)
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one, H_one, Hs _ hb] at this
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of, hd, hd', Real.log_mul hb.ne' hb.ne'] at this
  convert! this using 2 with V
  · simp
  · ring

lemma ent_RU : Tendsto (fun V => gaussEntropy (condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHomBob T)) + Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (1/2 * Real.log ((1-T) * W / T) + H 0)) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have h1 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have h2 : Real.sqrt (W^2-1) * Real.sqrt (W^2-1) = W^2-1 := Real.mul_self_sqrt (by nlinarith)
  have hsc : (Real.sqrt (W^2-1) * Real.sqrt T) * (Real.sqrt (W^2-1) * Real.sqrt T) = T*(W^2-1) := by
    linear_combination (Real.sqrt (W^2-1))^2 * h1 + T * h2
  have hd : (W/T+(1-T)*0/T)*W - (Real.sqrt (W^2-1) * Real.sqrt T/T) * (Real.sqrt (W^2-1) * Real.sqrt T/T) = 1/T := by
    field_simp; linear_combination (-1:ℝ) * hsc
  have := master' (fun V => condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHomBob T)) (fun _ => 1) Pd _ _ _ _
    !![W*T, -(Real.sqrt (W^2-1) * Real.sqrt T); -(Real.sqrt (W^2-1) * Real.sqrt T), W] !![(1-T)⁻¹,0;0,W⁻¹]
    ![1, 0]
    ((eventually_gt_atTop 1).mono fun V hV => cond_psd _ (one_src_psd V W hV.le hW) _ _ (T*V+(1-T)*W+0) (by nlinarith [mul_pos hT0 (show 0 < V by linarith), mul_pos hT hW0]) (hB1 T W V hT0 hT1))
    (Eventually.of_forall fun V => (cb_z T W V hT0 hT1).1) (Eventually.of_forall fun V => (cb_z T W V hT0 hT1).2)
    tone Pd_lim one_ne Pd_ne
    (by simp only [cb_q T W _ hT0 hT1]; exact R1_lim T W 0 _ hT0)
    (by simp only [cb_p T W _ hT0 hT1]; exact U1_lim T W _)
    (by rw [Matrix.det_fin_two_of, hd]; positivity) (by rw [Matrix.det_fin_two_of]; nlinarith [mul_pos hT hW0])
    (by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      congr <;> field_simp
      · linear_combination (-1:ℝ) * hsc
      · ring
      · ring
      · linear_combination (-1:ℝ) * hsc)
    (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> field_simp <;> simp)
    (by intro y; rw [Pl_mul, one_mulr, det1, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring)
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_zero, Real.sqrt_one, H_one] at this
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of, hd] at this
  convert! this using 2 with V
  · rw [Pd_det, Real.log_abs]; simp
  · rw [zero_add]; congr 3; ring

lemma ent_RR : Tendsto (fun V => gaussEntropy (condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHetBob T))) atTop
    (𝓝 (symplecticEntropy ((1-T+bVar T W 1)/T))) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have h1 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have h2 : Real.sqrt (W^2-1) * Real.sqrt (W^2-1) = W^2-1 := Real.mul_self_sqrt (by nlinarith)
  set c := Real.sqrt (W^2-1) with hc
  have hsc : (c * Real.sqrt T) * (c * Real.sqrt T) = T*(W^2-1) := by
    linear_combination c^2 * h1 + T * h2
  have hb : (1-T+bVar T W 1)/T = (1+(1-T)*W)/T := by unfold bVar; ring
  rw [hb]
  set D := 1+(1-T)*W with hD
  have hD0 : 0 < D := by positivity
  have hd : (W/T+(1-T)*1/T)*W - (c * Real.sqrt T/T) * (c * Real.sqrt T/T) = D/T := by
    field_simp; rw [hD]; linear_combination (-1:ℝ) * hsc
  have hd' : (W/T+(1-T)*1/T)*W - (-c * Real.sqrt T/T) * (-c * Real.sqrt T/T) = D/T := by
    rw [← hd]; ring
  have := master' (fun V => condCov (oneWaySourceCov V W) (oneWayEve T) (oneWayHetBob T)) (fun _ => 1) (fun _ => 1) _ _ _ _
    !![W*T/D, -(c * Real.sqrt T)/D; -(c * Real.sqrt T)/D, (W+(1-T))/D]
    !![W*T/D, (c * Real.sqrt T)/D; (c * Real.sqrt T)/D, (W+(1-T))/D]
    ![1, ((D/T)^2)⁻¹]
    ((eventually_gt_atTop 1).mono fun V hV => cond_psd _ (one_src_psd V W hV.le hW) _ _ ((T*V+(1-T)*W+1)/2) (by nlinarith [mul_pos hT0 (show 0 < V by linarith), mul_pos hT hW0]) (hH1 T W V hT0 hT1))
    (Eventually.of_forall fun V => (ch_z T W V hT0 hT1).1) (Eventually.of_forall fun V => (ch_z T W V hT0 hT1).2)
    tone tone one_ne one_ne
    (by simp only [ch_q T W _ hT0 hT1]; exact R1_lim T W 1 _ hT0)
    (by simp only [ch_p T W _ hT0 hT1]; exact R1_lim T W 1 _ hT0)
    (by rw [Matrix.det_fin_two_of, hd]; positivity) (by rw [Matrix.det_fin_two_of, hd']; positivity)
    (by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      congr <;> field_simp
      · rw [hD]; linear_combination (-1:ℝ) * hsc
      · ring
      · ring
      · rw [hD]; linear_combination (-1:ℝ) * hsc)
    (by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      congr <;> field_simp
      · rw [hD]; linear_combination (-1:ℝ) * hsc
      · ring
      · ring
      · rw [hD]; linear_combination (-1:ℝ) * hsc)
    (by
      intro y; rw [one_mulr, one_mulr, det1, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      set f := c * Real.sqrt T
      have e1 : f^2 = T*(W^2-1) := by rw [sq]; exact hsc
      have e2 : f^4 = (T*(W^2-1))^2 := by rw [← e1]; ring
      field_simp
      ring_nf
      rw [e1, e2, hD]
      ring)
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one, H_one, Hs (D/T) (by positivity)] at this
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of, hd, hd', Real.log_mul (by positivity) (by positivity)] at this
  convert! this using 2 with V
  · simp
  · ring
end
end Sx

end

section
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx

/-- logarithm of an affine function minus the logarithm of the variable -/
lemma log_aff (T : ℝ) (hT : 0 < T) (r : ℝ → ℝ) (R : ℝ) (hr : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun V => Real.log (T*V+r V) + 2 * Real.log (Real.sqrt V)⁻¹) atTop (𝓝 (Real.log T)) := by
  have h1 : Tendsto (fun V => T + r V * V⁻¹) atTop (𝓝 T) := by
    simpa using (hr.mul tendsto_inv_atTop_zero).const_add T
  refine (h1.log hT.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0, h1.eventually (lt_mem_nhds hT)] with V hV hp
  have e : T*V + r V = (T + r V * V⁻¹) * V := by field_simp
  rw [e, Real.log_mul hp.ne' hV.ne', Real.log_inv, Real.log_sqrt hV.le]; ring

lemma mi1 {S : Type*} [Fintype S] (Sg : Matrix S S ℝ) (xA xB : Fin 1 → S → ℝ) (a b : ℝ)
    (h1 : crossCov Sg xB xB = a • 1) (h2 : condCov Sg xB xA = b • 1) :
    classicalMI Sg xA xB = 1/2*Real.log a - 1/2*Real.log b := by
  unfold classicalMI
  rw [h1, h2, Matrix.det_smul, Matrix.det_smul]; simp; ring
lemma mi2 {S : Type*} [Fintype S] (Sg : Matrix S S ℝ) (xA xB : Fin 2 → S → ℝ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : crossCov Sg xB xB = (a/2) • 1) (h2 : condCov Sg xB xA = (b/2) • 1) :
    classicalMI Sg xA xB = Real.log a - Real.log b := by
  unfold classicalMI
  rw [h1, h2, Matrix.det_smul, Matrix.det_smul]
  simp only [Fintype.card_fin, Matrix.det_one, mul_one, Real.log_pow]
  rw [Real.log_div ha (by norm_num), Real.log_div hb (by norm_num)]; push_cast; ring

section
variable (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W)
include hT0 hT1 hW

lemma mi_hom (V : ℝ) (hV : 1 < V) : classicalMI (oneWaySourceCov V W) aliceQ (oneWayHomBob T) =
    1/2*Real.log (T*V+(1-T)*W) - 1/2*Real.log (bVar T W 1) := by
  refine mi1 _ _ _ _ _ (by rw [hB1 T W V hT0 hT1, add_zero]) ?_
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h3 : V - 1 ≠ 0 := by linarith
  ext i j; fin_cases i; fin_cases j
  rw [cond_apply _ _ _ _ (hQ1 W V)]
  simp [oneWayHomBob, aliceQ, oBB _ _ _ hT0.le hT1.le, oBA, oAB, dl, bVar]
  field_simp
  linear_combination (-(V-1)) * h1
lemma mi_het (V : ℝ) (hV : 1 < V) : classicalMI (oneWaySourceCov V W) aliceVar (oneWayHetBob T) =
    Real.log (T*V+((1-T)*W+1)) - Real.log (1 + bVar T W 1) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have hV0 : 0 < V := by linarith
  refine mi2 _ _ _ _ _ (by positivity) (by unfold bVar; positivity) (by rw [hH1 T W V hT0 hT1, add_assoc]) ?_
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3 : V - 1 ≠ 0 := by linarith
  have h4 : (V-1)⁻¹ * (V-1) = 1 := inv_mul_cancel₀ h3
  ext i j
  rw [cond_apply _ _ _ _ (hQP1 W V)]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, oHH _ _ _ hT0 hT1, oHA, oAH, Fin.sum_univ_two, dl00, dl01, dl10, dl11, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, bVar]
  · rw [if_pos trivial]
    linear_combination (-(V-1)*Real.sqrt T^2*((Real.sqrt 2)⁻¹)^2) * h4 - (V-1)*Real.sqrt T^2*h2 - (V-1)/2*h1
  · rw [if_neg (by decide)]; ring
  · rw [if_neg (by decide)]; ring
  · rw [if_pos trivial]
    linear_combination (-(V-1)*Real.sqrt T^2*((Real.sqrt 2)⁻¹)^2) * h4 - (V-1)*Real.sqrt T^2*h2 - (V-1)/2*h1

lemma mi_hom_lim : Tendsto (fun V => classicalMI (oneWaySourceCov V W) aliceQ (oneWayHomBob T) + Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (1/2*Real.log T - 1/2*Real.log (bVar T W 1))) := by
  refine (((log_aff T hT0 (fun _ => (1-T)*W) _ tendsto_const_nhds).const_mul (1/2)).sub_const (1/2*Real.log (bVar T W 1))).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with V hV
  rw [mi_hom T W hT0 hT1 hW V hV]; ring
lemma mi_het_lim : Tendsto (fun V => classicalMI (oneWaySourceCov V W) aliceVar (oneWayHetBob T) + 2 * Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (Real.log T - Real.log (1 + bVar T W 1))) := by
  refine ((log_aff T hT0 (fun _ => (1-T)*W+1) _ tendsto_const_nhds).sub_const (Real.log (1 + bVar T W 1))).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with V hV
  rw [mi_het T W hT0 hT1 hW V hV]; ring
lemma bpos : 0 < bVar T W 1 := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  unfold bVar; positivity
lemma epos : 0 < eVar T W 1 := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  unfold eVar; positivity
end

theorem dr_hom (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    Tendsto (fun V : ℝ => rateDR .hom V T W) atTop
      (𝓝 ((1 / 2) * Real.log (T * eVar T W 1 / ((1 - T) * bVar T W 1)) +
        symplecticEntropy (Real.sqrt (W * bVar T W 1 / eVar T W 1)) - symplecticEntropy W)) := by
  have hT : 0 < 1 - T := by linarith
  have hb := bpos T W hT0 hT1 hW
  have he := epos T W hT0 hT1 hW
  have h := ((mi_hom_lim T W hT0 hT1 hW).sub (ent_U T W hT0 hT1 hW)).add (ent_CU T W hT0 hT1 hW)
  convert! h using 2 with V
  · simp only [rateDR, holevoInfo]; ring
  · rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]; ring

theorem dr_het (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    Tendsto (fun V : ℝ => rateDR .het V T W) atTop
      (𝓝 (Real.log (2 * T / (Real.exp 1 * (1 - T) * (1 + bVar T W 1))) + symplecticEntropy (bVar T W 1) -
        symplecticEntropy W)) := by
  have hT : 0 < 1 - T := by linarith
  have hb := bpos T W hT0 hT1 hW
  have h := ((mi_het_lim T W hT0 hT1 hW).sub (ent_U T W hT0 hT1 hW)).add (ent_CC T W hT0 hT1 hW)
  convert! h using 2 with V
  · simp only [rateDR, holevoInfo]; ring
  · rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, H_zero]; ring

theorem rr_hom (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    Tendsto (fun V : ℝ => rateRR .hom V T W) atTop
      (𝓝 ((1 / 2) * Real.log (W / ((1 - T) * bVar T W 1)) - symplecticEntropy W)) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have hb := bpos T W hT0 hT1 hW
  have h := ((mi_hom_lim T W hT0 hT1 hW).sub (ent_U T W hT0 hT1 hW)).add (ent_RU T W hT0 hT1 hW)
  convert! h using 2 with V
  · simp only [rateRR, holevoInfo]; ring
  · rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]; ring

theorem rr_het (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    Tendsto (fun V : ℝ => rateRR .het V T W) atTop
      (𝓝 (Real.log (2 * T / (Real.exp 1 * (1 - T) * (1 + bVar T W 1))) +
        symplecticEntropy ((1 - T + bVar T W 1) / T) - symplecticEntropy W)) := by
  have hT : 0 < 1 - T := by linarith
  have hb := bpos T W hT0 hT1 hW
  have h := ((mi_het_lim T W hT0 hT1 hW).sub (ent_U T W hT0 hT1 hW)).add (ent_RR T W hT0 hT1 hW)
  convert! h using 2 with V
  · simp only [rateRR, holevoInfo]; ring
  · rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, H_zero]; ring
end Sx

end

section

open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx

lemma zz (k l : Fin 2) : zt k * zt l * dl k l = dl k l := by fin_cases k <;> fin_cases l <;> simp [zt, dl]
/-- decoded output of the double homodyne protocol -/
noncomputable def wD (T : ℝ) (k : Fin 2) : TwoWaySrc → ℝ := twoWayBob T (1,k) - (zt k * T) • twoWayBob T (0,k)
/-- extra heterodyne noise -/
noncomputable def wN (T : ℝ) (k : Fin 2) : TwoWaySrc → ℝ := T • twZ0 k - zt k • twZ1 k
lemma zt_sq (k l : Fin 2) : zt k * zt k * dl k l = dl k l := by fin_cases k <;> simp [zt]
section
variable (T x V W : ℝ) (k l : Fin 2)
lemma w0D : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (wD T l) = Real.sqrt (1-T)*(Real.sqrt T^2*(W-V)+T*Real.sqrt (V^2-1)) * dl k l := by
  rw [wD, Bf_sr, Bf_mr, w0C, w0B]; linear_combination (Real.sqrt (1-T)*T*Real.sqrt (V^2-1)) * zz k l
lemma wD0 : Bf (twoWaySourceCov x V W) (wD T k) (twoWayEve T (0,l)) = Real.sqrt (1-T)*(Real.sqrt T^2*(W-V)+T*Real.sqrt (V^2-1)) * dl k l := by
  rw [wD, Bf_sl, Bf_ml, wC0, wB0]; linear_combination (Real.sqrt (1-T)*T*Real.sqrt (V^2-1)) * (zt_sq k l)
lemma w1D : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (wD T l) = Real.sqrt T*Real.sqrt (1-T)*Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [wD, Bf_sr, Bf_mr, w1C, w1B]; ring
lemma wD1 : Bf (twoWaySourceCov x V W) (wD T k) (twoWayEve T (1,l)) = Real.sqrt T*Real.sqrt (1-T)*Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [wD, Bf_sl, Bf_ml, wC1, wB1]; ring
lemma w2D : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (wD T l) = Real.sqrt T*Real.sqrt (1-T)*(W-(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)+T*Real.sqrt (V^2-1)) * dl k l := by
  rw [wD, Bf_sr, Bf_mr, w2C, w2B]; linear_combination (Real.sqrt T*Real.sqrt (1-T)*T*Real.sqrt (V^2-1)) * zz k l
lemma wD2 : Bf (twoWaySourceCov x V W) (wD T k) (twoWayEve T (2,l)) = Real.sqrt T*Real.sqrt (1-T)*(W-(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)+T*Real.sqrt (V^2-1)) * dl k l := by
  rw [wD, Bf_sl, Bf_ml, wC2, wB2]; linear_combination (Real.sqrt T*Real.sqrt (1-T)*T*Real.sqrt (V^2-1)) * (zt_sq k l)
lemma w3D : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (wD T l) = Real.sqrt (1-T)*Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [wD, Bf_sr, Bf_mr, w3C, w3B]; ring
lemma wD3 : Bf (twoWaySourceCov x V W) (wD T k) (twoWayEve T (3,l)) = Real.sqrt (1-T)*Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [wD, Bf_sl, Bf_ml, wC3, wB3]; ring
lemma wAD : Bf (twoWaySourceCov x V W) (aliceVar k) (wD T l) = Real.sqrt T*x * dl k l := by
  rw [wD, Bf_sr, Bf_mr, wAC, wAB]; ring
lemma wDA : Bf (twoWaySourceCov x V W) (wD T k) (aliceVar l) = Real.sqrt T*x * dl k l := by
  rw [wD, Bf_sl, Bf_ml, wCA, wBA]; ring
lemma wDD : Bf (twoWaySourceCov x V W) (wD T k) (wD T l) = (Real.sqrt T^2*(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)+Real.sqrt (1-T)^2*W - 2*T*Real.sqrt T^2*Real.sqrt (V^2-1) + T^2*V) * dl k l := by
  rw [wD, wD, Bf_sl, Bf_sr, Bf_sr, Bf_ml, Bf_mr, Bf_ml, Bf_mr, wCC, wCB, wBC, wBB]
  linear_combination (-T*Real.sqrt T^2*Real.sqrt (V^2-1)) * zz k l - T*Real.sqrt T^2*Real.sqrt (V^2-1) * zt_sq k l + T^2*V*zz k l
lemma w0N : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (wN T l) = 0 := by
  rw [wN, Bf_sr, Bf_mr, Bf_mr, w0Y, w0Z]; ring
lemma wN0 : Bf (twoWaySourceCov x V W) (wN T k) (twoWayEve T (0,l)) = 0 := by
  rw [wN, Bf_sl, Bf_ml, Bf_ml, wY0, wZ0]; ring
lemma w1N : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (wN T l) = 0 := by
  rw [wN, Bf_sr, Bf_mr, Bf_mr, w1Y, w1Z]; ring
lemma wN1 : Bf (twoWaySourceCov x V W) (wN T k) (twoWayEve T (1,l)) = 0 := by
  rw [wN, Bf_sl, Bf_ml, Bf_ml, wY1, wZ1]; ring
lemma w2N : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (wN T l) = 0 := by
  rw [wN, Bf_sr, Bf_mr, Bf_mr, w2Y, w2Z]; ring
lemma wN2 : Bf (twoWaySourceCov x V W) (wN T k) (twoWayEve T (2,l)) = 0 := by
  rw [wN, Bf_sl, Bf_ml, Bf_ml, wY2, wZ2]; ring
lemma w3N : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (wN T l) = 0 := by
  rw [wN, Bf_sr, Bf_mr, Bf_mr, w3Y, w3Z]; ring
lemma wN3 : Bf (twoWaySourceCov x V W) (wN T k) (twoWayEve T (3,l)) = 0 := by
  rw [wN, Bf_sl, Bf_ml, Bf_ml, wY3, wZ3]; ring
lemma wAN : Bf (twoWaySourceCov x V W) (aliceVar k) (wN T l) = 0 := by
  rw [wN, Bf_sr, Bf_mr, Bf_mr, wAY, wAZ]; ring
lemma wNA : Bf (twoWaySourceCov x V W) (wN T k) (aliceVar l) = 0 := by
  rw [wN, Bf_sl, Bf_ml, Bf_ml, wYA, wZA]; ring
lemma wDN : Bf (twoWaySourceCov x V W) (wD T k) (wN T l) = 0 := by
  rw [wN, wD, Bf_sr, Bf_mr, Bf_mr, Bf_sl, Bf_sl, Bf_ml, Bf_ml, wCY, wCZ, wBY, wBZ]; ring
lemma wND : Bf (twoWaySourceCov x V W) (wN T k) (wD T l) = 0 := by
  rw [wN, wD, Bf_sl, Bf_ml, Bf_ml, Bf_sr, Bf_sr, Bf_mr, Bf_mr, wYC, wZC, wYB, wZB]; ring
lemma wNN : Bf (twoWaySourceCov x V W) (wN T k) (wN T l) = (1+T^2) * dl k l := by
  rw [wN, wN, Bf_sl, Bf_sr, Bf_sr, Bf_ml, Bf_mr, Bf_ml, Bf_mr, Bf_ml, Bf_mr, Bf_ml, Bf_mr, wYY, wYZ, wZY, wZZ]
  linear_combination zz k l
lemma hom_e : twoWayHomBob T 0 = wD T 0 := by simp [twoWayHomBob, wD, zt]
lemma het2_e : twoWayHetBob T k = (Real.sqrt 2)⁻¹ • (wD T k + wN T k) := by
  have e0 : twoWayHetBob T 0 = (Real.sqrt 2)⁻¹ • (twoWayBob T (1, 0) - twZ1 0) - T • ((Real.sqrt 2)⁻¹ • (twoWayBob T (0, 0) - twZ0 0)) := rfl
  have e1 : twoWayHetBob T 1 = (Real.sqrt 2)⁻¹ • (twoWayBob T (1, 1) + twZ1 1) + T • ((Real.sqrt 2)⁻¹ • (twoWayBob T (0, 1) + twZ0 1)) := rfl
  have z0 : zt 0 = 1 := by simp [zt]
  have z1 : zt 1 = -1 := by simp [zt]
  have h0 : twoWayHetBob T 0 = (Real.sqrt 2)⁻¹ • (wD T 0 + wN T 0) := by
    rw [e0, wD, wN, z0]; module
  have h1 : twoWayHetBob T 1 = (Real.sqrt 2)⁻¹ • (wD T 1 + wN T 1) := by
    rw [e1, wD, wN, z1]; module
  fin_cases k
  · exact h0
  · exact h1
lemma w0H : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayHetBob T l) = (Real.sqrt 2)⁻¹ * (Real.sqrt (1-T)*(Real.sqrt T^2*(W-V)+T*Real.sqrt (V^2-1)) * dl k l) := by
  rw [het2_e, Bf_mr, Bf_ar, w0D, w0N]; ring
lemma wH0 : Bf (twoWaySourceCov x V W) (twoWayHetBob T k) (twoWayEve T (0,l)) = (Real.sqrt 2)⁻¹ * (Real.sqrt (1-T)*(Real.sqrt T^2*(W-V)+T*Real.sqrt (V^2-1)) * dl k l) := by
  rw [het2_e, Bf_ml, Bf_al, wD0, wN0]; ring
lemma w1H : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayHetBob T l) = (Real.sqrt 2)⁻¹ * (Real.sqrt T*Real.sqrt (1-T)*Real.sqrt (W^2-1) * (zt k * dl k l)) := by
  rw [het2_e, Bf_mr, Bf_ar, w1D, w1N]; ring
lemma wH1 : Bf (twoWaySourceCov x V W) (twoWayHetBob T k) (twoWayEve T (1,l)) = (Real.sqrt 2)⁻¹ * (Real.sqrt T*Real.sqrt (1-T)*Real.sqrt (W^2-1) * (zt k * dl k l)) := by
  rw [het2_e, Bf_ml, Bf_al, wD1, wN1]; ring
lemma w2H : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayHetBob T l) = (Real.sqrt 2)⁻¹ * (Real.sqrt T*Real.sqrt (1-T)*(W-(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)+T*Real.sqrt (V^2-1)) * dl k l) := by
  rw [het2_e, Bf_mr, Bf_ar, w2D, w2N]; ring
lemma wH2 : Bf (twoWaySourceCov x V W) (twoWayHetBob T k) (twoWayEve T (2,l)) = (Real.sqrt 2)⁻¹ * (Real.sqrt T*Real.sqrt (1-T)*(W-(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)+T*Real.sqrt (V^2-1)) * dl k l) := by
  rw [het2_e, Bf_ml, Bf_al, wD2, wN2]; ring
lemma w3H : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayHetBob T l) = (Real.sqrt 2)⁻¹ * (Real.sqrt (1-T)*Real.sqrt (W^2-1) * (zt k * dl k l)) := by
  rw [het2_e, Bf_mr, Bf_ar, w3D, w3N]; ring
lemma wH3 : Bf (twoWaySourceCov x V W) (twoWayHetBob T k) (twoWayEve T (3,l)) = (Real.sqrt 2)⁻¹ * (Real.sqrt (1-T)*Real.sqrt (W^2-1) * (zt k * dl k l)) := by
  rw [het2_e, Bf_ml, Bf_al, wD3, wN3]; ring
lemma wAH : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayHetBob T l) = (Real.sqrt 2)⁻¹ * (Real.sqrt T*x * dl k l) := by
  rw [het2_e, Bf_mr, Bf_ar, wAD, wAN]; ring
lemma wHA : Bf (twoWaySourceCov x V W) (twoWayHetBob T k) (aliceVar l) = (Real.sqrt 2)⁻¹ * (Real.sqrt T*x * dl k l) := by
  rw [het2_e, Bf_ml, Bf_al, wDA, wNA]; ring
lemma wHH : Bf (twoWaySourceCov x V W) (twoWayHetBob T k) (twoWayHetBob T l) = ((Real.sqrt T^2*(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)+Real.sqrt (1-T)^2*W - 2*T*Real.sqrt T^2*Real.sqrt (V^2-1) + T^2*V + (1+T^2))/2) * dl k l := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1/2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [het2_e, het2_e, Bf_ml, Bf_mr, Bf_al, Bf_ar, Bf_ar, wDD, wDN, wND, wNN, ← mul_assoc, h2]; ring
end
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx
lemma mat4 {A : Matrix (Fin 4) (Fin 4) ℝ} (f : Fin 4 → Fin 4 → ℝ) (h00 : A 0 0 = f 0 0) (h01 : A 0 1 = f 0 1) (h02 : A 0 2 = f 0 2) (h03 : A 0 3 = f 0 3) (h10 : A 1 0 = f 1 0) (h11 : A 1 1 = f 1 1) (h12 : A 1 2 = f 1 2) (h13 : A 1 3 = f 1 3) (h20 : A 2 0 = f 2 0) (h21 : A 2 1 = f 2 1) (h22 : A 2 2 = f 2 2) (h23 : A 2 3 = f 2 3) (h30 : A 3 0 = f 3 0) (h31 : A 3 1 = f 3 1) (h32 : A 3 2 = f 3 2) (h33 : A 3 3 = f 3 3) : A = Matrix.of f := by
  ext i j; fin_cases i <;> fin_cases j
  exacts [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
noncomputable def A4 (T W x c V : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => (1-T)*V+T*W
  | 0, 1 => Real.sqrt T*c
  | 0, 2 => -(1-T)*Real.sqrt T*(W-V)
  | 0, 3 => 0
  | 1, 0 => Real.sqrt T*c
  | 1, 1 => W
  | 1, 2 => -(1-T)*c
  | 1, 3 => 0
  | 2, 0 => -(1-T)*Real.sqrt T*(W-V)
  | 2, 1 => -(1-T)*c
  | 2, 2 => T*W+(1-T)*(T*V+(1-T)*W+x)
  | 2, 3 => Real.sqrt T*c
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => Real.sqrt T*c
  | 3, 3 => W
/-- variance of the decoded variable, with additional noise -/
noncomputable def sg (T W N V : ℝ) : ℝ := T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)
noncomputable def R4 (T W N c V : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => A4 T W (V-1) c V 0 0 - (1-T)*(sg T W N V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(T*(W-(V-Real.sqrt (V^2-1)))))
  | 0, 1 => A4 T W (V-1) c V 0 1 - (1-T)*(sg T W N V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*c))
  | 0, 2 => A4 T W (V-1) c V 0 2 - (1-T)*(sg T W N V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))
  | 0, 3 => A4 T W (V-1) c V 0 3 - (1-T)*(sg T W N V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(c))
  | 1, 0 => A4 T W (V-1) c V 1 0 - (1-T)*(sg T W N V)⁻¹*((Real.sqrt T*c)*(T*(W-(V-Real.sqrt (V^2-1)))))
  | 1, 1 => A4 T W (V-1) c V 1 1 - (1-T)*(sg T W N V)⁻¹*((Real.sqrt T*c)*(Real.sqrt T*c))
  | 1, 2 => A4 T W (V-1) c V 1 2 - (1-T)*(sg T W N V)⁻¹*((Real.sqrt T*c)*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))
  | 1, 3 => A4 T W (V-1) c V 1 3 - (1-T)*(sg T W N V)⁻¹*((Real.sqrt T*c)*(c))
  | 2, 0 => A4 T W (V-1) c V 2 0 - (1-T)*(sg T W N V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))
  | 2, 1 => A4 T W (V-1) c V 2 1 - (1-T)*(sg T W N V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*c))
  | 2, 2 => A4 T W (V-1) c V 2 2 - (1-T)*(sg T W N V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))
  | 2, 3 => A4 T W (V-1) c V 2 3 - (1-T)*(sg T W N V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(c))
  | 3, 0 => A4 T W (V-1) c V 3 0 - (1-T)*(sg T W N V)⁻¹*((c)*(T*(W-(V-Real.sqrt (V^2-1)))))
  | 3, 1 => A4 T W (V-1) c V 3 1 - (1-T)*(sg T W N V)⁻¹*((c)*(Real.sqrt T*c))
  | 3, 2 => A4 T W (V-1) c V 3 2 - (1-T)*(sg T W N V)⁻¹*((c)*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))
  | 3, 3 => A4 T W (V-1) c V 3 3 - (1-T)*(sg T W N V)⁻¹*((c)*(c))

section
variable (T W V x : ℝ) (hT0 : 0 < T) (hT1 : T < 1)
include hT0 hT1
lemma tu_z : Zb (crossCov (twoWaySourceCov x V W) (twoWayEve T) (twoWayEve T)) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
   simp only [cc_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w00, w01, w02, w03, w10, w11, w12, w13, w20, w21, w22, w23, w30, w31, w32, w33, dl01, dl10, mul_zero]
lemma tu_q : qB (crossCov (twoWaySourceCov x V W) (twoWayEve T) (twoWayEve T)) = Matrix.of (A4 T W x (Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change Bf _ (twoWayEve T (0,0)) (twoWayEve T (0,0)) = _
    rw [w00]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (0,0)) (twoWayEve T (1,0)) = _
    rw [w01]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (0,0)) (twoWayEve T (2,0)) = _
    rw [w02]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (0,0)) (twoWayEve T (3,0)) = _
    rw [w03]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (1,0)) (twoWayEve T (0,0)) = _
    rw [w10]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (1,0)) (twoWayEve T (1,0)) = _
    rw [w11]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (1,0)) (twoWayEve T (2,0)) = _
    rw [w12]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (1,0)) (twoWayEve T (3,0)) = _
    rw [w13]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (2,0)) (twoWayEve T (0,0)) = _
    rw [w20]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (2,0)) (twoWayEve T (1,0)) = _
    rw [w21]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (2,0)) (twoWayEve T (2,0)) = _
    rw [w22]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (2,0)) (twoWayEve T (3,0)) = _
    rw [w23]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (3,0)) (twoWayEve T (0,0)) = _
    rw [w30]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (3,0)) (twoWayEve T (1,0)) = _
    rw [w31]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (3,0)) (twoWayEve T (2,0)) = _
    rw [w32]; simp only [dl00, zt0, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (3,0)) (twoWayEve T (3,0)) = _
    rw [w33]; simp only [dl00, zt0, h1, h2, A4] <;> ring
lemma tu_p : pB (crossCov (twoWaySourceCov x V W) (twoWayEve T) (twoWayEve T)) = Matrix.of (A4 T W x (-Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change Bf _ (twoWayEve T (0,1)) (twoWayEve T (0,1)) = _
    rw [w00]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (0,1)) (twoWayEve T (1,1)) = _
    rw [w01]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (0,1)) (twoWayEve T (2,1)) = _
    rw [w02]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (0,1)) (twoWayEve T (3,1)) = _
    rw [w03]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (1,1)) (twoWayEve T (0,1)) = _
    rw [w10]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (1,1)) (twoWayEve T (1,1)) = _
    rw [w11]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (1,1)) (twoWayEve T (2,1)) = _
    rw [w12]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (1,1)) (twoWayEve T (3,1)) = _
    rw [w13]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (2,1)) (twoWayEve T (0,1)) = _
    rw [w20]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (2,1)) (twoWayEve T (1,1)) = _
    rw [w21]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (2,1)) (twoWayEve T (2,1)) = _
    rw [w22]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (2,1)) (twoWayEve T (3,1)) = _
    rw [w23]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (3,1)) (twoWayEve T (0,1)) = _
    rw [w30]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (3,1)) (twoWayEve T (1,1)) = _
    rw [w31]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (3,1)) (twoWayEve T (2,1)) = _
    rw [w32]; simp only [dl11, zt1, h1, h2, A4] <;> ring
  · change Bf _ (twoWayEve T (3,1)) (twoWayEve T (3,1)) = _
    rw [w33]; simp only [dl11, zt1, h1, h2, A4] <;> ring
omit hT0 hT1 in
lemma tQ : crossCov (twoWaySourceCov x V W) aliceQ aliceQ = x • 1 := by
  ext i j; fin_cases i; fin_cases j; simp [cc_apply, aliceQ, wAA, dl]
omit hT0 hT1 in
lemma tQP : crossCov (twoWaySourceCov x V W) aliceVar aliceVar = x • 1 := by
  ext i j; simp [cc_apply, wAA, dl, Matrix.one_apply]
lemma sD (N : ℝ) (k l : Fin 2) : Bf (twoWaySourceCov (V-1) V W) (wD T k) (wD T l) + N * dl k l = sg T W N V * dl k l := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  rw [wDD, h1, h2]; unfold sg; ring
lemma tH : crossCov (twoWaySourceCov (V-1) V W) (twoWayHomBob T) (twoWayHomBob T) = (sg T W 0 V) • 1 := by
  ext i j; fin_cases i; fin_cases j
  have := sD T W V hT0 hT1 0 0 0
  rw [zero_mul, add_zero, dl00, mul_one] at this
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Fin.zero_eta]
  rw [← this, ← hom_e]; rfl
lemma tHH : crossCov (twoWaySourceCov (V-1) V W) (twoWayHetBob T) (twoWayHetBob T) = (sg T W (1+T^2) V / 2) • 1 := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  ext i j
  rw [cc_apply, wHH, h1, h2, Matrix.smul_apply, one2]; unfold sg; simp only [smul_eq_mul]; ring
lemma ta_z : Zb (condCov (twoWaySourceCov x V W) (twoWayEve T) aliceQ) := by
  constructor <;> intro i j <;> rw [cond_apply _ _ _ _ (tQ W V x)] <;> fin_cases i <;> fin_cases j <;>
   simp only [aliceQ, Finset.univ_unique, Finset.sum_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w00, w01, w02, w03, w10, w11, w12, w13, w20, w21, w22, w23, w30, w31, w32, w33, w0A, w1A, w2A, w3A, wA0, wA1, wA2, wA3, dl01, dl10, dl00, dl11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, Fin.isValue, Fin.default_eq_zero]
lemma tv_z : Zb (condCov (twoWaySourceCov x V W) (twoWayEve T) aliceVar) := by
  constructor <;> intro i j <;> rw [cond_apply _ _ _ _ (tQP W V x)] <;> fin_cases i <;> fin_cases j <;>
   simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w00, w01, w02, w03, w10, w11, w12, w13, w20, w21, w22, w23, w30, w31, w32, w33, w0A, w1A, w2A, w3A, wA0, wA1, wA2, wA3, dl01, dl10, dl00, dl11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, Fin.isValue, Fin.default_eq_zero]
lemma tb_z : Zb (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayHomBob T)) := by
  constructor <;> intro i j <;> rw [cond_apply _ _ _ _ (tH T W V hT0 hT1)] <;> fin_cases i <;> fin_cases j <;>
   simp only [hom_e, Finset.univ_unique, Finset.sum_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w00, w01, w02, w03, w10, w11, w12, w13, w20, w21, w22, w23, w30, w31, w32, w33, w0D, w1D, w2D, w3D, wD0, wD1, wD2, wD3, dl01, dl10, dl00, dl11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, Fin.isValue, Fin.default_eq_zero]
lemma th_z : Zb (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayHetBob T)) := by
  constructor <;> intro i j <;> rw [cond_apply _ _ _ _ (tHH T W V hT0 hT1)] <;> fin_cases i <;> fin_cases j <;>
   simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w00, w01, w02, w03, w10, w11, w12, w13, w20, w21, w22, w23, w30, w31, w32, w33, w0H, w1H, w2H, w3H, wH0, wH1, wH2, wH3, dl01, dl10, dl00, dl11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, Fin.isValue, Fin.default_eq_zero]
lemma ta_q (hx : 0 < x) : qB (condCov (twoWaySourceCov x V W) (twoWayEve T) aliceQ) = Matrix.of (A4 T W 0 (Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : x⁻¹ * x = 1 := inv_mul_cancel₀ hx.ne'
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w00]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w0A, wA0, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w01]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w0A, wA1, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w02]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w0A, wA2, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w03]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w0A, wA3, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w10]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w1A, wA0, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w11]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w1A, wA1, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w12]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w1A, wA2, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w13]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w1A, wA3, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w20]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w2A, wA0, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w21]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w2A, wA1, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w22]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w2A, wA2, dl00, dl01, dl10, zt0, h1, h2, A4]; linear_combination (-(1-T)*x) * h3 - x⁻¹*x*x*h2
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w23]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w2A, wA3, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w30]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w3A, wA0, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w31]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w3A, wA1, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w32]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w3A, wA2, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w33]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w3A, wA3, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
lemma ta_p : pB (condCov (twoWaySourceCov x V W) (twoWayEve T) aliceQ) = Matrix.of (A4 T W x (-Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w00]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w0A, wA0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w01]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w0A, wA1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w02]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w0A, wA2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w03]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w0A, wA3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w10]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w1A, wA0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w11]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w1A, wA1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w12]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w1A, wA2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w13]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w1A, wA3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w20]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w2A, wA0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w21]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w2A, wA1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w22]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w2A, wA2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w23]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w2A, wA3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w30]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w3A, wA0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w31]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w3A, wA1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w32]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w3A, wA2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQ W V x) _ _).trans ?_
    rw [w33]; simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ, Fin.default_eq_zero, w3A, wA3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
lemma tv_q (hx : 0 < x) : qB (condCov (twoWaySourceCov x V W) (twoWayEve T) aliceVar) = Matrix.of (A4 T W 0 (Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : x⁻¹ * x = 1 := inv_mul_cancel₀ hx.ne'
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w00]; simp only [Fin.sum_univ_two, w0A, wA0, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w01]; simp only [Fin.sum_univ_two, w0A, wA1, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w02]; simp only [Fin.sum_univ_two, w0A, wA2, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w03]; simp only [Fin.sum_univ_two, w0A, wA3, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w10]; simp only [Fin.sum_univ_two, w1A, wA0, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w11]; simp only [Fin.sum_univ_two, w1A, wA1, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w12]; simp only [Fin.sum_univ_two, w1A, wA2, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w13]; simp only [Fin.sum_univ_two, w1A, wA3, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w20]; simp only [Fin.sum_univ_two, w2A, wA0, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w21]; simp only [Fin.sum_univ_two, w2A, wA1, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w22]; simp only [Fin.sum_univ_two, w2A, wA2, dl00, dl01, dl10, zt0, h1, h2, A4]; linear_combination (-(1-T)*x) * h3 - x⁻¹*x*x*h2
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w23]; simp only [Fin.sum_univ_two, w2A, wA3, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w30]; simp only [Fin.sum_univ_two, w3A, wA0, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w31]; simp only [Fin.sum_univ_two, w3A, wA1, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w32]; simp only [Fin.sum_univ_two, w3A, wA2, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w33]; simp only [Fin.sum_univ_two, w3A, wA3, dl00, dl01, dl10, zt0, h1, h2, A4] <;> ring
lemma tv_p (hx : 0 < x) : pB (condCov (twoWaySourceCov x V W) (twoWayEve T) aliceVar) = Matrix.of (A4 T W 0 (-Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : x⁻¹ * x = 1 := inv_mul_cancel₀ hx.ne'
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w00]; simp only [Fin.sum_univ_two, w0A, wA0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w01]; simp only [Fin.sum_univ_two, w0A, wA1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w02]; simp only [Fin.sum_univ_two, w0A, wA2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w03]; simp only [Fin.sum_univ_two, w0A, wA3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w10]; simp only [Fin.sum_univ_two, w1A, wA0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w11]; simp only [Fin.sum_univ_two, w1A, wA1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w12]; simp only [Fin.sum_univ_two, w1A, wA2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w13]; simp only [Fin.sum_univ_two, w1A, wA3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w20]; simp only [Fin.sum_univ_two, w2A, wA0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w21]; simp only [Fin.sum_univ_two, w2A, wA1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w22]; simp only [Fin.sum_univ_two, w2A, wA2, dl11, dl01, dl10, zt1, h1, h2, A4]; linear_combination (-(1-T)*x) * h3 - x⁻¹*x*x*h2
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w23]; simp only [Fin.sum_univ_two, w2A, wA3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w30]; simp only [Fin.sum_univ_two, w3A, wA0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w31]; simp only [Fin.sum_univ_two, w3A, wA1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w32]; simp only [Fin.sum_univ_two, w3A, wA2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tQP W V x) _ _).trans ?_
    rw [w33]; simp only [Fin.sum_univ_two, w3A, wA3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
lemma tb_q : qB (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayHomBob T)) = Matrix.of (R4 T W 0 (Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w00]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w0D, wD0, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w01]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w0D, wD1, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*Real.sqrt (W^2-1)))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w02]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w0D, wD2, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w03]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w0D, wD3, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt (W^2-1)))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w10]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w1D, wD0, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt T*Real.sqrt (W^2-1))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w11]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w1D, wD1, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt T*Real.sqrt (W^2-1))*(Real.sqrt T*Real.sqrt (W^2-1)))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w12]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w1D, wD2, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt T*Real.sqrt (W^2-1))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w13]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w1D, wD3, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt T*Real.sqrt (W^2-1))*(Real.sqrt (W^2-1)))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w20]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w2D, wD0, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w21]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w2D, wD1, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*Real.sqrt (W^2-1)))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w22]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w2D, wD2, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w23]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w2D, wD3, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt (W^2-1)))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w30]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w3D, wD0, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt (W^2-1))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w31]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w3D, wD1, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt (W^2-1))*(Real.sqrt T*Real.sqrt (W^2-1)))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w32]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w3D, wD2, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt (W^2-1))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w33]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w3D, wD3, dl00, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W 0 V)⁻¹*((Real.sqrt (W^2-1))*(Real.sqrt (W^2-1)))) * h2
lemma tb_p : pB (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayHomBob T)) = Matrix.of (A4 T W (V-1) (-Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w00]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w0D, wD0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w01]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w0D, wD1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w02]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w0D, wD2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w03]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w0D, wD3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w10]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w1D, wD0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w11]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w1D, wD1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w12]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w1D, wD2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w13]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w1D, wD3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w20]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w2D, wD0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w21]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w2D, wD1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w22]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w2D, wD2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w23]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w2D, wD3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w30]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w3D, wD0, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w31]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w3D, wD1, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w32]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w3D, wD2, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
  · refine (cond_apply _ _ _ _ (tH T W V hT0 hT1) _ _).trans ?_
    rw [w33]; simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hom_e, w3D, wD3, dl11, dl01, dl10, zt1, h1, h2, A4] <;> ring
lemma th_q : qB (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayHetBob T)) = Matrix.of (R4 T W (1+T^2) (Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : (sg T W (1+T^2) V/2)⁻¹ = 2 * (sg T W (1+T^2) V)⁻¹ := by rw [inv_div]; ring
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w00, h4]; simp only [Fin.sum_univ_two, w0H, wH0, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((T*(W-(V-Real.sqrt (V^2-1))))*(T*(W-(V-Real.sqrt (V^2-1)))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w01, h4]; simp only [Fin.sum_univ_two, w0H, wH1, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*Real.sqrt (W^2-1)))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*Real.sqrt (W^2-1)))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w02, h4]; simp only [Fin.sum_univ_two, w0H, wH2, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w03, h4]; simp only [Fin.sum_univ_two, w0H, wH3, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt (W^2-1)))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt (W^2-1)))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w10, h4]; simp only [Fin.sum_univ_two, w1H, wH0, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*Real.sqrt (W^2-1))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*Real.sqrt (W^2-1))*(T*(W-(V-Real.sqrt (V^2-1)))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w11, h4]; simp only [Fin.sum_univ_two, w1H, wH1, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*Real.sqrt (W^2-1))*(Real.sqrt T*Real.sqrt (W^2-1)))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*Real.sqrt (W^2-1))*(Real.sqrt T*Real.sqrt (W^2-1)))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w12, h4]; simp only [Fin.sum_univ_two, w1H, wH2, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*Real.sqrt (W^2-1))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*Real.sqrt (W^2-1))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w13, h4]; simp only [Fin.sum_univ_two, w1H, wH3, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*Real.sqrt (W^2-1))*(Real.sqrt (W^2-1)))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*Real.sqrt (W^2-1))*(Real.sqrt (W^2-1)))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w20, h4]; simp only [Fin.sum_univ_two, w2H, wH0, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w21, h4]; simp only [Fin.sum_univ_two, w2H, wH1, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*Real.sqrt (W^2-1)))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*Real.sqrt (W^2-1)))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w22, h4]; simp only [Fin.sum_univ_two, w2H, wH2, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w23, h4]; simp only [Fin.sum_univ_two, w2H, wH3, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt (W^2-1)))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt (W^2-1)))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w30, h4]; simp only [Fin.sum_univ_two, w3H, wH0, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt (W^2-1))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt (W^2-1))*(T*(W-(V-Real.sqrt (V^2-1)))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w31, h4]; simp only [Fin.sum_univ_two, w3H, wH1, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt (W^2-1))*(Real.sqrt T*Real.sqrt (W^2-1)))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt (W^2-1))*(Real.sqrt T*Real.sqrt (W^2-1)))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w32, h4]; simp only [Fin.sum_univ_two, w3H, wH2, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt (W^2-1))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt (W^2-1))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w33, h4]; simp only [Fin.sum_univ_two, w3H, wH3, dl00, dl01, dl10, zt0, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt (W^2-1))*(Real.sqrt (W^2-1)))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt (W^2-1))*(Real.sqrt (W^2-1)))*h3
lemma th_p : pB (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayHetBob T)) = Matrix.of (R4 T W (1+T^2) (-Real.sqrt (W^2-1)) V) := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have h3 : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : (sg T W (1+T^2) V/2)⁻¹ = 2 * (sg T W (1+T^2) V)⁻¹ := by rw [inv_div]; ring
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w00, h4]; simp only [Fin.sum_univ_two, w0H, wH0, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((T*(W-(V-Real.sqrt (V^2-1))))*(T*(W-(V-Real.sqrt (V^2-1)))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w01, h4]; simp only [Fin.sum_univ_two, w0H, wH1, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*(-Real.sqrt (W^2-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*(-Real.sqrt (W^2-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w02, h4]; simp only [Fin.sum_univ_two, w0H, wH2, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((T*(W-(V-Real.sqrt (V^2-1))))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w03, h4]; simp only [Fin.sum_univ_two, w0H, wH3, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((T*(W-(V-Real.sqrt (V^2-1))))*((-Real.sqrt (W^2-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((T*(W-(V-Real.sqrt (V^2-1))))*((-Real.sqrt (W^2-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w10, h4]; simp only [Fin.sum_univ_two, w1H, wH0, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(-Real.sqrt (W^2-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(-Real.sqrt (W^2-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w11, h4]; simp only [Fin.sum_univ_two, w1H, wH1, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(-Real.sqrt (W^2-1)))*(Real.sqrt T*(-Real.sqrt (W^2-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(-Real.sqrt (W^2-1)))*(Real.sqrt T*(-Real.sqrt (W^2-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w12, h4]; simp only [Fin.sum_univ_two, w1H, wH2, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(-Real.sqrt (W^2-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(-Real.sqrt (W^2-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w13, h4]; simp only [Fin.sum_univ_two, w1H, wH3, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(-Real.sqrt (W^2-1)))*((-Real.sqrt (W^2-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(-Real.sqrt (W^2-1)))*((-Real.sqrt (W^2-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w20, h4]; simp only [Fin.sum_univ_two, w2H, wH0, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w21, h4]; simp only [Fin.sum_univ_two, w2H, wH1, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*(-Real.sqrt (W^2-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*(-Real.sqrt (W^2-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w22, h4]; simp only [Fin.sum_univ_two, w2H, wH2, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w23, h4]; simp only [Fin.sum_univ_two, w2H, wH3, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*((-Real.sqrt (W^2-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*((Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1)))*((-Real.sqrt (W^2-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w30, h4]; simp only [Fin.sum_univ_two, w3H, wH0, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*(((-Real.sqrt (W^2-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*(((-Real.sqrt (W^2-1)))*(T*(W-(V-Real.sqrt (V^2-1)))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w31, h4]; simp only [Fin.sum_univ_two, w3H, wH1, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*(((-Real.sqrt (W^2-1)))*(Real.sqrt T*(-Real.sqrt (W^2-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*(((-Real.sqrt (W^2-1)))*(Real.sqrt T*(-Real.sqrt (W^2-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w32, h4]; simp only [Fin.sum_univ_two, w3H, wH2, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*(((-Real.sqrt (W^2-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*(((-Real.sqrt (W^2-1)))*(Real.sqrt T*(T*W-T*(V-Real.sqrt (V^2-1))-(V-1))))*h3
  · refine (cond_apply _ _ _ _ (tHH T W V hT0 hT1) _ _).trans ?_
    rw [w33, h4]; simp only [Fin.sum_univ_two, w3H, wH3, dl11, dl01, dl10, zt1, h1, h2, A4, R4]
    linear_combination (-(sg T W (1+T^2) V)⁻¹*(((-Real.sqrt (W^2-1)))*((-Real.sqrt (W^2-1))))) * h2 - 2*(sg T W (1+T^2) V)⁻¹*Real.sqrt (1-T)^2*(((-Real.sqrt (W^2-1)))*((-Real.sqrt (W^2-1))))*h3
end
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx
noncomputable def pu (t : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => t
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 0
  | 1, 3 => 0
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => t
  | 2, 3 => 0
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 1
noncomputable def pc (t s : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => t
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 0
  | 1, 3 => 0
  | 2, 0 => -s
  | 2, 1 => 0
  | 2, 2 => 1
  | 2, 3 => 0
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 1
noncomputable def puf (t : ℝ) (f : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => (f 0 0)*t^2
  | 0, 1 => (f 0 1)*t
  | 0, 2 => (f 0 2)*t^2
  | 0, 3 => (f 0 3)*t
  | 1, 0 => (f 1 0)*t
  | 1, 1 => (f 1 1)
  | 1, 2 => (f 1 2)*t
  | 1, 3 => (f 1 3)
  | 2, 0 => (f 2 0)*t^2
  | 2, 1 => (f 2 1)*t
  | 2, 2 => (f 2 2)*t^2
  | 2, 3 => (f 2 3)*t
  | 3, 0 => (f 3 0)*t
  | 3, 1 => (f 3 1)
  | 3, 2 => (f 3 2)*t
  | 3, 3 => (f 3 3)
noncomputable def pcf (t s : ℝ) (f : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => (f 0 0)*t^2
  | 0, 1 => (f 0 1)*t
  | 0, 2 => -(f 0 0)*s*t + (f 0 2)*t
  | 0, 3 => (f 0 3)*t
  | 1, 0 => (f 1 0)*t
  | 1, 1 => (f 1 1)
  | 1, 2 => -(f 1 0)*s + (f 1 2)
  | 1, 3 => (f 1 3)
  | 2, 0 => -(f 0 0)*s*t + (f 2 0)*t
  | 2, 1 => -(f 0 1)*s + (f 2 1)
  | 2, 2 => (f 0 0)*s^2 - (f 0 2)*s - (f 2 0)*s + (f 2 2)
  | 2, 3 => -(f 0 3)*s + (f 2 3)
  | 3, 0 => (f 3 0)*t
  | 3, 1 => (f 3 1)
  | 3, 2 => -(f 3 0)*s + (f 3 2)
  | 3, 3 => (f 3 3)
lemma pu_mul (t : ℝ) (f : Fin 4 → Fin 4 → ℝ) : Matrix.of (pu t) * Matrix.of f * (Matrix.of (pu t)).transpose = Matrix.of (puf t f) := by
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.of_apply, pu, puf] <;> ring
lemma pc_mul (t s : ℝ) (f : Fin 4 → Fin 4 → ℝ) : Matrix.of (pc t s) * Matrix.of f * (Matrix.of (pc t s)).transpose = Matrix.of (pcf t s f) := by
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.of_apply, pc, pcf] <;> ring
lemma tm4 {F : ℝ → Fin 4 → Fin 4 → ℝ} {G : Fin 4 → Fin 4 → ℝ} (h00 : Tendsto (fun V => F V 0 0) atTop (𝓝 (G 0 0))) (h01 : Tendsto (fun V => F V 0 1) atTop (𝓝 (G 0 1))) (h02 : Tendsto (fun V => F V 0 2) atTop (𝓝 (G 0 2))) (h03 : Tendsto (fun V => F V 0 3) atTop (𝓝 (G 0 3))) (h10 : Tendsto (fun V => F V 1 0) atTop (𝓝 (G 1 0))) (h11 : Tendsto (fun V => F V 1 1) atTop (𝓝 (G 1 1))) (h12 : Tendsto (fun V => F V 1 2) atTop (𝓝 (G 1 2))) (h13 : Tendsto (fun V => F V 1 3) atTop (𝓝 (G 1 3))) (h20 : Tendsto (fun V => F V 2 0) atTop (𝓝 (G 2 0))) (h21 : Tendsto (fun V => F V 2 1) atTop (𝓝 (G 2 1))) (h22 : Tendsto (fun V => F V 2 2) atTop (𝓝 (G 2 2))) (h23 : Tendsto (fun V => F V 2 3) atTop (𝓝 (G 2 3))) (h30 : Tendsto (fun V => F V 3 0) atTop (𝓝 (G 3 0))) (h31 : Tendsto (fun V => F V 3 1) atTop (𝓝 (G 3 1))) (h32 : Tendsto (fun V => F V 3 2) atTop (𝓝 (G 3 2))) (h33 : Tendsto (fun V => F V 3 3) atTop (𝓝 (G 3 3))) :
    Tendsto (fun V => Matrix.of (F V)) atTop (𝓝 (Matrix.of G)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
lemma dlt : Tendsto (fun V : ℝ => V - Real.sqrt (V^2-1)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop 1] with V hV
    rw [sub_nonneg, Real.sqrt_le_iff]; constructor <;> nlinarith
  · filter_upwards [eventually_gt_atTop 1] with V hV
    have h0 : 0 ≤ V^2-1 := by nlinarith
    have h1 := Real.sq_sqrt h0
    have h2 := Real.sqrt_nonneg (V^2-1)
    have hV0 : V ≠ 0 := by linarith
    have h3 : V⁻¹ * V = 1 := inv_mul_cancel₀ hV0
    have h4 : 0 < V⁻¹ := by positivity
    have h5 : 0 ≤ V - V⁻¹ := by nlinarith
    have : V - V⁻¹ ≤ Real.sqrt (V^2-1) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    linarith
section
variable (T W N : ℝ) (hT0 : 0 < T)
include hT0
lemma sg_lim : Tendsto (fun V => (sg T W N V)⁻¹) atTop (𝓝 0) ∧ Tendsto (fun V => (V-1)*(sg T W N V)⁻¹) atTop (𝓝 T⁻¹) ∧ ∀ᶠ V in atTop, 0 < sg T W N V := by
  have hr : Tendsto (fun V : ℝ => 2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N) atTop (𝓝 (2*T^2*0+(1-T^2)*W+N)) :=
    ((dlt.const_mul _).add_const _).add_const _
  have hi : Tendsto (fun V : ℝ => (V-1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  have h1 : Tendsto (fun V : ℝ => T + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N) * (V-1)⁻¹) atTop (𝓝 T) := by
    simpa using (hr.mul hi).const_add T
  have h2 : Tendsto (fun V => (V-1)*(sg T W N V)⁻¹) atTop (𝓝 T⁻¹) := by
    refine (h1.inv₀ hT0.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 1] with V hV
    have h3 : V - 1 ≠ 0 := by linarith
    have : T + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N) * (V-1)⁻¹ = sg T W N V * (V-1)⁻¹ := by
      unfold sg; field_simp
    rw [this, mul_inv, inv_inv, mul_comm]
  refine ⟨?_, h2, ?_⟩
  · have := h2.mul hi
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with V hV
    have h3 : V - 1 ≠ 0 := by linarith
    field_simp
  · filter_upwards [eventually_gt_atTop 1, h1.eventually (lt_mem_nhds hT0)] with V hV h4
    have h3 : 0 < V - 1 := by linarith
    have : sg T W N V = (T + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N) * (V-1)⁻¹) * (V-1) := by
      unfold sg; field_simp
    rw [this]; positivity
lemma ent (φ : ℝ × ℝ × ℝ × ℝ → ℝ) (hφ : Continuous φ) (f : ℝ → ℝ) (L : ℝ)
    (hf : ∀ V : ℝ, 1 < V → 0 < sg T W N V → f V = φ ((Real.sqrt V)⁻¹, V - Real.sqrt (V^2-1), (sg T W N V)⁻¹, (V-1)*(sg T W N V)⁻¹))
    (hL : φ (0,0,0,T⁻¹) = L) : Tendsto f atTop (𝓝 L) := by
  obtain ⟨h1, h2, h3⟩ := sg_lim T W N hT0
  have h := (hφ.tendsto (0,0,0,T⁻¹)).comp (tt.prodMk_nhds (dlt.prodMk_nhds (h1.prodMk_nhds h2)))
  rw [hL] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1, h3] with V hV h4
  exact (hf V hV h4).symm
end
noncomputable def L4 (a W p X r : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => a
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => 0
  | 1, 1 => W
  | 1, 2 => p
  | 1, 3 => 0
  | 2, 0 => 0
  | 2, 1 => p
  | 2, 2 => X
  | 2, 3 => r
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => r
  | 3, 3 => W
noncomputable def LU (T W : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 1-T
  | 0, 1 => 0
  | 0, 2 => (1-T)*Real.sqrt T
  | 0, 3 => 0
  | 1, 0 => 0
  | 1, 1 => W
  | 1, 2 => 0
  | 1, 3 => 0
  | 2, 0 => (1-T)*Real.sqrt T
  | 2, 1 => 0
  | 2, 2 => (1-T)*(1+T)
  | 2, 3 => 0
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => W
lemma l_U (T W c : ℝ) (hT0 : 0 < T) : Tendsto (fun V => Matrix.of (pu (Real.sqrt V)⁻¹) * Matrix.of (A4 T W (V-1) c V) * (Matrix.of (pu (Real.sqrt V)⁻¹)).transpose) atTop (𝓝 (Matrix.of (LU T W))) := by
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  simp only [pu_mul]
  refine tm4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ent T W 0 hT0 (fun p => T*W*p.1^2 - T + 1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (1 - T)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => c*Real.sqrt T*p.1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => Real.sqrt T*(1 - T)*(-W*p.1^2 + 1)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (-T*Real.sqrt T + Real.sqrt T)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => 0) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => c*Real.sqrt T*p.1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => W) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => -c*p.1*(1 - T)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => 0) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => Real.sqrt T*(1 - T)*(-W*p.1^2 + 1)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (-T*Real.sqrt T + Real.sqrt T)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => -c*p.1*(1 - T)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => p.1^2*(T*W + (1 - T)*(W*(1 - T) - 1)) + (1 - T)*(T + 1)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (1 - T^2)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => c*Real.sqrt T*p.1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => 0) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => 0) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => c*Real.sqrt T*p.1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => W) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [puf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
lemma l_C (T W c : ℝ) (hT0 : 0 < T) : Tendsto (fun V => Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T)) * Matrix.of (A4 T W 0 c V) * (Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T))).transpose) atTop (𝓝 (Matrix.of (L4 (1-T) W (-c) ((1+T)*W) (Real.sqrt T*c)))) := by
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  simp only [pc_mul]
  refine tm4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ent T W 0 hT0 (fun p => T*W*p.1^2 - T + 1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (1 - T)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => c*Real.sqrt T*p.1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => -W*Real.sqrt T*p.1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => 0) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => c*Real.sqrt T*p.1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => W) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => -c) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (-c)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => 0) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => -W*Real.sqrt T*p.1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => -c) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (-c)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => W*(T + 1)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (T*V - T*W - V + 2*W)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => c*Real.sqrt T) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => 0) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => 0) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => c*Real.sqrt T) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W 0 hT0 (fun p => W) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W 0 V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + 0)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
lemma l_R (T W N c : ℝ) (hT0 : 0 < T) : Tendsto (fun V => Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T)) * Matrix.of (R4 T W N c V) * (Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T))).transpose) atTop (𝓝 (Matrix.of (L4 (1-T) W (-(T*c)) ((T^2+T⁻¹)*W+(1-T)*N/T) (Real.sqrt T*c/T)))) := by
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  simp only [pc_mul]
  refine tm4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ent T W N hT0 (fun p => -T^2*p.2.2.1*p.1^2*(1 - T)*(-p.2.1 + W)^2 + T*W*p.1^2 - T + 1) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (1 - T)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => p.1*(-T*c*p.2.2.1*Real.sqrt T*(1 - T)*(-p.2.1 + W) + c*Real.sqrt T)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => p.1*(T*p.2.2.2*Real.sqrt T*(1 - T)*(-p.2.1 + W) - W*Real.sqrt T)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => -T*c*p.2.2.1*p.1*(1 - T)*(-p.2.1 + W)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => p.1*(-T*c*p.2.2.1*Real.sqrt T*(1 - T)*(-p.2.1 + W) + c*Real.sqrt T)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => -T*c^2*p.2.2.1*(1 - T) + W) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (T*c^2*(sg T W N V)⁻¹ - c^2*(sg T W N V)⁻¹)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => T*p.2.2.2*c*(1 - T) - c) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (-T*V*c*(sg T W N V)⁻¹ + T*c*(sg T W N V)⁻¹ + V*c*(sg T W N V)⁻¹ - c*(sg T W N V)⁻¹ - c)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => c^2*p.2.2.1*Real.sqrt T*(T - 1)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => p.1*(T*p.2.2.2*Real.sqrt T*(1 - T)*(-p.2.1 + W) - W*Real.sqrt T)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => T*p.2.2.2*c*(1 - T) - c) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (-T*V*c*(sg T W N V)⁻¹ + T*c*(sg T W N V)⁻¹ + V*c*(sg T W N V)⁻¹ - c*(sg T W N V)⁻¹ - c)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => W*(T + 1) + p.2.2.2*(1 - T)*(2*p.2.1*T^2 + N + W*(1 - T^2))) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (T*V^2*(sg T W N V)⁻¹ - 2*T*V*(sg T W N V)⁻¹ + T*V - T*W + T*(sg T W N V)⁻¹ - V^2*(sg T W N V)⁻¹ + 2*V*(sg T W N V)⁻¹ - V + 2*W - (sg T W N V)⁻¹)*hs + (0)*ht + (T*V - T - V + 1)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => p.2.2.2*c*Real.sqrt T*(1 - T) + c*Real.sqrt T) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => -T*c*p.2.2.1*p.1*(1 - T)*(-p.2.1 + W)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => c^2*p.2.2.1*Real.sqrt T*(T - 1)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => p.2.2.2*c*Real.sqrt T*(1 - T) + c*Real.sqrt T) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
  · refine ent T W N hT0 (fun p => W - c^2*p.2.2.1*(1 - T)) (by fun_prop) _ _ (fun V hV h => ?_) ?_
    · have ht := sqV V hV
      have hq : (sg T W N V)⁻¹ * (T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W + N)) = 1 := inv_mul_cancel₀ h.ne'
      simp only [pcf, A4, R4] <;>
      linear_combination (0)*hs + (0)*ht + (0)*hq
    · simp only [L4, LU] <;> (try field_simp) <;> ring_nf
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open GaussianGLOCC (sympSpec)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx
noncomputable def L4i (a W p X r d : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => a⁻¹
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => 0
  | 1, 1 => (X*W-r^2)*d
  | 1, 2 => -p*W*d
  | 1, 3 => p*r*d
  | 2, 0 => 0
  | 2, 1 => -p*W*d
  | 2, 2 => W^2*d
  | 2, 3 => -W*r*d
  | 3, 0 => 0
  | 3, 1 => p*r*d
  | 3, 2 => -W*r*d
  | 3, 3 => (W*X-p^2)*d
noncomputable def LUi (T W : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => (1+T)/(1-T)
  | 0, 1 => 0
  | 0, 2 => -Real.sqrt T/(1-T)
  | 0, 3 => 0
  | 1, 0 => 0
  | 1, 1 => W⁻¹
  | 1, 2 => 0
  | 1, 3 => 0
  | 2, 0 => -Real.sqrt T/(1-T)
  | 2, 1 => 0
  | 2, 2 => (1-T)⁻¹
  | 2, 3 => 0
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => W⁻¹
lemma L4_inv (a W p X r d : ℝ) (ha : a ≠ 0) (hd : (W*(W*X-r^2-p^2))*d = 1) : Matrix.of (L4 a W p X r) * Matrix.of (L4i a W p X r d) = 1 := by
  have hone : (Matrix.of fun i j : Fin 4 => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) = 1 := rfl
  rw [← hone]
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_eq]; rw [mul_inv_cancel₀ ha]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (0 : Fin 4) ≠ 1 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (0 : Fin 4) ≠ 2 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (0 : Fin 4) ≠ 3 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (1 : Fin 4) ≠ 0 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_eq]; linear_combination hd
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (1 : Fin 4) ≠ 2 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (1 : Fin 4) ≠ 3 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (2 : Fin 4) ≠ 0 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (2 : Fin 4) ≠ 1 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_eq]; linear_combination hd
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (2 : Fin 4) ≠ 3 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (3 : Fin 4) ≠ 0 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (3 : Fin 4) ≠ 1 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_ne (show (3 : Fin 4) ≠ 2 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, L4, L4i, Matrix.one_apply_eq]; linear_combination hd
lemma LU_inv (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 0 < W) : Matrix.of (LU T W) * Matrix.of (LUi T W) = 1 := by
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hT : 1 - T ≠ 0 := by linarith
  have hone : (Matrix.of fun i j : Fin 4 => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) = 1 := rfl
  rw [← hone]
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_eq]; field_simp; linear_combination (-1:ℝ)*hs
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (0 : Fin 4) ≠ 1 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (0 : Fin 4) ≠ 2 by decide)]; field_simp; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (0 : Fin 4) ≠ 3 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (1 : Fin 4) ≠ 0 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_eq]; field_simp; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (1 : Fin 4) ≠ 2 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (1 : Fin 4) ≠ 3 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (2 : Fin 4) ≠ 0 by decide)]; field_simp; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (2 : Fin 4) ≠ 1 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_eq]; field_simp; linear_combination (-1:ℝ)*hs
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (2 : Fin 4) ≠ 3 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (3 : Fin 4) ≠ 0 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (3 : Fin 4) ≠ 1 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_ne (show (3 : Fin 4) ≠ 2 by decide)]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, LU, LUi, Matrix.one_apply_eq]; field_simp; ring
lemma det4_a (f : Fin 4 → Fin 4 → ℝ) (h1 : f 0 1 = 0) (h2 : f 0 2 = 0) (h3 : f 0 3 = 0) : (Matrix.of f).det =
    f 0 0 * (f 1 1 * f 2 2 * f 3 3 - f 1 1 * f 2 3 * f 3 2 - f 1 2 * f 2 1 * f 3 3 + f 1 2 * f 2 3 * f 3 1 + f 1 3 * f 2 1 * f 3 2 - f 1 3 * f 2 2 * f 3 1) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.of_apply, h1, h2, h3, mul_zero, zero_mul, add_zero]
  rw [Matrix.det_fin_three]
  change (-1:ℝ)^0 * f 0 0 * (f 1 1 * f 2 2 * f 3 3 - f 1 1 * f 2 3 * f 3 2 - f 1 2 * f 2 1 * f 3 3 + f 1 2 * f 2 3 * f 3 1 + f 1 3 * f 2 1 * f 3 2 - f 1 3 * f 2 2 * f 3 1) = _
  ring
lemma det4_b (f : Fin 4 → Fin 4 → ℝ) (h1 : f 1 0 = 0) (h2 : f 1 2 = 0) (h3 : f 1 3 = 0) (h4 : f 3 0 = 0) (h5 : f 3 1 = 0) (h6 : f 3 2 = 0) : (Matrix.of f).det =
    f 1 1 * f 3 3 * (f 0 0 * f 2 2 - f 0 2 * f 2 0) := by
  rw [Matrix.det_succ_row _ 1, Fin.sum_univ_four]
  simp only [Matrix.of_apply, h1, h2, h3, mul_zero, zero_mul, add_zero, zero_add]
  rw [Matrix.det_fin_three]
  change (-1:ℝ)^2 * f 1 1 * (f 0 0 * f 2 2 * f 3 3 - f 0 0 * f 2 3 * f 3 2 - f 0 2 * f 2 0 * f 3 3 + f 0 2 * f 2 3 * f 3 0 + f 0 3 * f 2 0 * f 3 2 - f 0 3 * f 2 2 * f 3 0) = _
  rw [h4, h6]; ring
lemma L4_det (a W p X r : ℝ) : (Matrix.of (L4 a W p X r)).det = a * (W*(W*X-r^2-p^2)) := by
  rw [det4_a _ rfl rfl rfl]; simp only [L4]; ring
lemma pc_det (t s : ℝ) : (Matrix.of (pc t s)).det = t := by
  rw [det4_a _ rfl rfl rfl]; simp only [pc]; ring
lemma pu_det (t : ℝ) : (Matrix.of (pu t)).det = t^2 := by
  rw [det4_b _ rfl rfl rfl rfl rfl rfl]; simp only [pu]; ring
lemma LU_det (T W : ℝ) (hT0 : 0 < T) : (Matrix.of (LU T W)).det = (1-T)^2*W^2 := by
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  rw [det4_b _ rfl rfl rfl rfl rfl rfl]; simp only [LU]; linear_combination (-(1-T)^2*W^2)*hs
noncomputable def kk (s : ℝ) : Fin 3 → Fin 4 → ℝ
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => -s
  | 1, 1 => 0
  | 1, 2 => 1
  | 1, 3 => 0
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 0
  | 2, 3 => 1
noncomputable def B3 (W p X r d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![(X*W-r^2)*d,-p*W*d,p*r*d;-p*W*d,W^2*d,-W*r*d;p*r*d,-W*r*d,(W*X-p^2)*d]
noncomputable def D3 (W : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![W⁻¹,0,0;0,0,0;0,0,W⁻¹]
noncomputable def G3 (g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0;0,g,0;0,0,1]
lemma B3_00 (W p X r d : ℝ) : B3 W p X r d 0 0 = (X*W-r^2)*d := rfl
lemma B3_01 (W p X r d : ℝ) : B3 W p X r d 0 1 = -p*W*d := rfl
lemma B3_02 (W p X r d : ℝ) : B3 W p X r d 0 2 = p*r*d := rfl
lemma B3_10 (W p X r d : ℝ) : B3 W p X r d 1 0 = -p*W*d := rfl
lemma B3_11 (W p X r d : ℝ) : B3 W p X r d 1 1 = W^2*d := rfl
lemma B3_12 (W p X r d : ℝ) : B3 W p X r d 1 2 = -W*r*d := rfl
lemma B3_20 (W p X r d : ℝ) : B3 W p X r d 2 0 = p*r*d := rfl
lemma B3_21 (W p X r d : ℝ) : B3 W p X r d 2 1 = -W*r*d := rfl
lemma B3_22 (W p X r d : ℝ) : B3 W p X r d 2 2 = (W*X-p^2)*d := rfl
lemma D3_00 (W : ℝ) : D3 W 0 0 = W⁻¹ := rfl
lemma D3_01 (W : ℝ) : D3 W 0 1 = 0 := rfl
lemma D3_02 (W : ℝ) : D3 W 0 2 = 0 := rfl
lemma D3_10 (W : ℝ) : D3 W 1 0 = 0 := rfl
lemma D3_11 (W : ℝ) : D3 W 1 1 = 0 := rfl
lemma D3_12 (W : ℝ) : D3 W 1 2 = 0 := rfl
lemma D3_20 (W : ℝ) : D3 W 2 0 = 0 := rfl
lemma D3_21 (W : ℝ) : D3 W 2 1 = 0 := rfl
lemma D3_22 (W : ℝ) : D3 W 2 2 = W⁻¹ := rfl
lemma red_c (a W p X r d s : ℝ) : (Matrix.of (pc 0 s)).transpose * Matrix.of (L4i a W p X r d) * Matrix.of (pc 0 s) = (Matrix.of (kk s)).transpose * B3 W p X r d * Matrix.of (kk s) := by
  have e : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A = Matrix.of (fun i j => A i j) := fun A => rfl
  rw [e ((Matrix.of (kk s)).transpose * B3 W p X r d * Matrix.of (kk s))]
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, pc, L4i, kk, B3_00, B3_01, B3_02, B3_10, B3_11, B3_12, B3_20, B3_21, B3_22] <;> ring
lemma red_u (T W s : ℝ) : (Matrix.of (pu 0)).transpose * Matrix.of (LUi T W) * Matrix.of (pu 0) = (Matrix.of (kk s)).transpose * D3 W * Matrix.of (kk s) := by
  have e : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A = Matrix.of (fun i j => A i j) := fun A => rfl
  rw [e ((Matrix.of (kk s)).transpose * D3 W * Matrix.of (kk s))]
  refine mat4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, pu, LUi, kk, D3_00, D3_01, D3_02, D3_10, D3_11, D3_12, D3_20, D3_21, D3_22] <;> ring
lemma kk_G (T : ℝ) (hT0 : 0 < T) : Matrix.of (kk (Real.sqrt T)) * (Matrix.of (kk (Real.sqrt T))).transpose = G3 (1+T) := by
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, kk, G3]
  linear_combination hs
lemma det_red (T : ℝ) (hT0 : 0 < T) (y : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 + y • (((Matrix.of (kk (Real.sqrt T))).transpose * B * Matrix.of (kk (Real.sqrt T))) * ((Matrix.of (kk (Real.sqrt T))).transpose * A * Matrix.of (kk (Real.sqrt T))))).det =
     (1 + y • (B * G3 (1+T) * A * G3 (1+T))).det := by
  rw [← kk_G T hT0]
  set K := Matrix.of (kk (Real.sqrt T))
  have e1 : y • ((K.transpose * B * K) * (K.transpose * A * K)) = K.transpose * (y • (B * (K * K.transpose) * A * K)) := by
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  rw [e1, Matrix.det_one_add_mul_comm]
  congr 2
  simp only [Matrix.smul_mul, Matrix.mul_assoc]
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open GaussianGLOCC (sympSpec)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx

lemma det_uu (y W g : ℝ) : (1 + y • (D3 W * G3 g * D3 W * G3 g)).det = (1+y*(W⁻¹*W⁻¹))*(1+y*(W⁻¹*W⁻¹)) := by
  unfold D3 G3
  rw [Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.det_fin_three]
  simp
lemma det_uc (y W p X r d g : ℝ) : (1 + y • (D3 W * G3 g * B3 W p X r d * G3 g)).det =
    (1+y*(W⁻¹*((X*W-r^2)*d)))*(1+y*(W⁻¹*((W*X-p^2)*d))) - y*y*(W⁻¹*(p*r*d))*(W⁻¹*(p*r*d)) := by
  unfold D3 G3 B3
  rw [Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.det_fin_three]
  simp
  ring

lemma pc_lim (s : ℝ) : Tendsto (fun V => Matrix.of (pc (Real.sqrt V)⁻¹ s)) atTop (𝓝 (Matrix.of (pc 0 s))) := by
  refine tm4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | exact tt | exact tendsto_const_nhds
lemma pu_lim : Tendsto (fun V => Matrix.of (pu (Real.sqrt V)⁻¹)) atTop (𝓝 (Matrix.of (pu 0))) := by
  refine tm4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | exact tt | exact tendsto_const_nhds
lemma pc_ne (s : ℝ) : ∀ᶠ V in atTop, (Matrix.of (pc (Real.sqrt V)⁻¹ s)).det ≠ 0 := by
  filter_upwards [eventually_gt_atTop 1] with V hV
  rw [pc_det]; have := Real.sqrt_pos.mpr (show (0:ℝ) < V by linarith); positivity
lemma pu_ne : ∀ᶠ V in atTop, (Matrix.of (pu (Real.sqrt V)⁻¹)).det ≠ 0 := by
  filter_upwards [eventually_gt_atTop 1] with V hV
  rw [pu_det]; have := Real.sqrt_pos.mpr (show (0:ℝ) < V by linarith); positivity
lemma lp2 (V : ℝ) : Real.log |(Matrix.of (pu (Real.sqrt V)⁻¹)).det| = 2 * Real.log (Real.sqrt V)⁻¹ := by
  rw [pu_det, Real.log_abs, Real.log_pow]; norm_num
lemma lp1 (V s : ℝ) : Real.log |(Matrix.of (pc (Real.sqrt V)⁻¹ s)).det| = Real.log (Real.sqrt V)⁻¹ := by
  rw [pc_det, Real.log_abs]

/-- mixed polynomial: one collapsed block, one regular block -/
lemma pol_uc (W Pm Rm p r y : ℝ) (hW : 0 < W) (hs : 0 < Pm + Rm) (hp : p^2 = Pm*(W^2-1)) (hr : r^2 = Rm*(W^2-1)) :
    (1+y*(W⁻¹*((((Pm+Rm)*W)*W-r^2)*(W*(Pm+Rm))⁻¹)))*(1+y*(W⁻¹*((W*((Pm+Rm)*W)-p^2)*(W*(Pm+Rm))⁻¹))) - y*y*(W⁻¹*(p*r*(W*(Pm+Rm))⁻¹))*(W⁻¹*(p*r*(W*(Pm+Rm))⁻¹))
      = (1+y*1)*(1+y*(W^2)⁻¹) := by
  have e : y*y*(W⁻¹*(p*r*(W*(Pm+Rm))⁻¹))*(W⁻¹*(p*r*(W*(Pm+Rm))⁻¹)) = y*y*W⁻¹*W⁻¹*(p^2*r^2)*(W*(Pm+Rm))⁻¹*(W*(Pm+Rm))⁻¹ := by ring
  rw [e, hp, hr]
  field_simp
  ring

lemma prod4 (y a b c d : ℝ) : ∏ i, (1 + y * (![a,b,c,d] : Fin 4 → ℝ) i) = (1+y*a)*(1+y*b)*(1+y*c)*(1+y*d) := by
  rw [Fin.prod_univ_four]; rfl
lemma sum4 (a b c d : ℝ) : ∑ i, H (Real.sqrt ((![a,b,c,d] : Fin 4 → ℝ) i)) = H (Real.sqrt a)+H (Real.sqrt b)+H (Real.sqrt c)+H (Real.sqrt d) := by
  rw [Fin.sum_univ_four]; rfl

section
variable (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W)
include hT0 hT1 hW

lemma sgpos (N V : ℝ) (hN : 0 ≤ N) (hV : 1 < V) : 0 < sg T W N V := by
  have h1 : 0 ≤ V - Real.sqrt (V^2-1) := by
    rw [sub_nonneg, Real.sqrt_le_iff]; constructor <;> nlinarith
  have h2 : 0 < 1 - T^2 := by nlinarith
  have h3 : 0 < V - 1 := by linarith
  have hW0 : 0 < W := by linarith
  unfold sg; positivity
lemma psdA (y : Fin 1 → TwoWaySrc → ℝ) (a V : ℝ) (hV : 1 < V) (ha : 0 < a) (h : crossCov (twoWaySourceCov (V-1) V W) y y = a • 1) :
   (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) y).PosSemidef := cond_psd _ (two_src_psd _ V W (by linarith) hV.le hW) _ _ a ha h
lemma psdB (y : Fin 2 → TwoWaySrc → ℝ) (a V : ℝ) (hV : 1 < V) (ha : 0 < a) (h : crossCov (twoWaySourceCov (V-1) V W) y y = a • 1) :
   (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) y).PosSemidef := cond_psd _ (two_src_psd _ V W (by linarith) hV.le hW) _ _ a ha h

lemma e2_U : Tendsto (fun V => gaussEntropy (crossCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayEve T)) + 4 * Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (2 * Real.log (1-T) + 2 * symplecticEntropy W + 2 * H 0)) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have hdet : 0 < (Matrix.of (LU T W)).det := by rw [LU_det T W hT0]; positivity
  have := master' (fun V => crossCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayEve T)) _ _ _ _ _ _
    (Matrix.of (LUi T W)) (Matrix.of (LUi T W)) ![(W^2)⁻¹, (W^2)⁻¹, 0, 0]
    ((eventually_gt_atTop 1).mono fun V hV => cc_psd _ (two_src_psd (V-1) V W (by linarith) hV.le hW) _)
    (Eventually.of_forall fun V => (tu_z T W V (V-1) hT0 hT1).1) (Eventually.of_forall fun V => (tu_z T W V (V-1) hT0 hT1).2)
    pu_lim pu_lim pu_ne pu_ne
    (by simp only [tu_q T W _ _ hT0 hT1]; exact l_U T W _ hT0) (by simp only [tu_p T W _ _ hT0 hT1]; exact l_U T W _ hT0)
    hdet hdet (LU_inv T W hT0 hT1 hW0) (LU_inv T W hT0 hT1 hW0)
    (by
      intro y; rw [red_u T W (Real.sqrt T), det_red T hT0, det_uu, prod4, ← mul_inv, ← sq]; ring)
  simp only [lp2] at this
  rw [sum4, Hs W hW0, Real.sqrt_zero, LU_det T W hT0, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
  convert! this using 2 with V
  · ring
  · push_cast; ring

/-- one regular block with parameters `Pm, Rm`, one collapsed block -/
lemma e2_mix (M : ℝ → Cov 4) (F : ℝ → Fin 4 → Fin 4 → ℝ) (Pm Rm p r : ℝ) (hs : 0 < Pm + Rm) (hp : p^2 = Pm*(W^2-1)) (hr : r^2 = Rm*(W^2-1))
    (h1 : ∀ V, 1 < V → (M V).PosSemidef) (h2 : ∀ V, Zb (M V)) (hF : ∀ V, 1 < V → qB (M V) = Matrix.of (F V))
    (hl : Tendsto (fun V => Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T)) * Matrix.of (F V) * (Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T))).transpose) atTop (𝓝 (Matrix.of (L4 (1-T) W p ((Pm+Rm)*W) r))))
    (h3 : ∀ V, pB (M V) = Matrix.of (A4 T W (V-1) (-Real.sqrt (W^2-1)) V)) :
    Tendsto (fun V => gaussEntropy (M V) + 3 * Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (1/2 * (3 * Real.log (1-T) + Real.log W + Real.log (Pm+Rm)) + symplecticEntropy W + 2 * H 0)) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have hE : W*((Pm+Rm)*W)-r^2-p^2 = Pm+Rm := by rw [hp, hr]; ring
  have hdet : 0 < (Matrix.of (LU T W)).det := by rw [LU_det T W hT0]; positivity
  have hdet' : (Matrix.of (L4 (1-T) W p ((Pm+Rm)*W) r)).det = (1-T)*(W*(Pm+Rm)) := by rw [L4_det, hE]
  have := master' M _ _ _ _ _ _
    (Matrix.of (L4i (1-T) W p ((Pm+Rm)*W) r (W*(Pm+Rm))⁻¹)) (Matrix.of (LUi T W)) ![1, (W^2)⁻¹, 0, 0]
    ((eventually_gt_atTop 1).mono fun V hV => h1 V hV)
    (Eventually.of_forall fun V => (h2 V).1) (Eventually.of_forall fun V => (h2 V).2)
    (pc_lim (Real.sqrt T)) pu_lim (pc_ne _) pu_ne
    (hl.congr' ((eventually_gt_atTop 1).mono fun V hV => by simp only [hF V hV])) (by simp only [h3]; exact l_U T W _ hT0)
    (by rw [hdet']; positivity) hdet
    (L4_inv _ _ _ _ _ _ hT.ne' (by rw [hE]; exact mul_inv_cancel₀ (by positivity))) (LU_inv T W hT0 hT1 hW0)
    (by
      intro y; rw [red_c, red_u T W (Real.sqrt T), det_red T hT0, det_uc, pol_uc W Pm Rm p r y hW0 hs hp hr, prod4]; ring)
  simp only [lp2, lp1] at this
  rw [sum4, Hs W hW0, Real.sqrt_zero, Real.sqrt_one, H_one, hdet', LU_det T W hT0, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
  convert! this using 2 with V
  · ring
  · push_cast; ring

lemma sc2 : (-Real.sqrt (W^2-1))^2 = 1*(W^2-1) := by rw [neg_sq, Real.sq_sqrt (by nlinarith)]; ring
lemma e2_CU : Tendsto (fun V => gaussEntropy (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) aliceQ) + 3 * Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (1/2 * (3 * Real.log (1-T) + Real.log W + Real.log (1+T)) + symplecticEntropy W + 2 * H 0)) := by
  refine e2_mix T W hT0 hT1 hW _ _ 1 T (-Real.sqrt (W^2-1)) (Real.sqrt T * Real.sqrt (W^2-1)) (by linarith) (sc2 T W hT0 hT1 hW)
    (by rw [mul_pow, Real.sq_sqrt hT0.le, Real.sq_sqrt (by nlinarith)])
    (fun V hV => psdA T W hT0 hT1 hW _ (V-1) V hV (by linarith) (tQ W V (V-1))) (fun V => ta_z T W V (V-1) hT0 hT1)
    (fun V hV => ta_q T W V (V-1) hT0 hT1 (by linarith)) (l_C T W _ hT0) (fun V => ta_p T W V (V-1) hT0 hT1)
lemma e2_RU : Tendsto (fun V => gaussEntropy (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayHomBob T)) + 3 * Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (1/2 * (3 * Real.log (1-T) + Real.log W + Real.log (T^2+T⁻¹)) + symplecticEntropy W + 2 * H 0)) := by
  refine e2_mix T W hT0 hT1 hW _ _ (T^2) T⁻¹ (-(T*Real.sqrt (W^2-1))) (Real.sqrt T * Real.sqrt (W^2-1)/T) (by positivity)
    (by rw [neg_sq, mul_pow, Real.sq_sqrt (by nlinarith)])
    (by rw [div_pow, mul_pow, Real.sq_sqrt hT0.le, Real.sq_sqrt (by nlinarith)]; field_simp)
    (fun V hV => psdA T W hT0 hT1 hW _ _ V hV (sgpos T W hT0 hT1 hW 0 V le_rfl hV) (tH T W V hT0 hT1)) (fun V => tb_z T W V hT0 hT1)
    (fun V hV => tb_q T W V hT0 hT1) ?_ (fun V => tb_p T W V hT0 hT1)
  have := l_R T W 0 (Real.sqrt (W^2-1)) hT0
  rwa [mul_zero, zero_div, add_zero] at this
end
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open GaussianGLOCC (sympSpec)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx

lemma det_cc' (y W s c T d w : ℝ) (hs : s^2 = T) (hc : c^2 = W^2-1) (h1 : W*w = 1) (h2 : T*d+d = w) :
   (1 + y • (B3 W c ((1+T)*W) (s*(-c)) d * G3 (1+T) * B3 W (-c) ((1+T)*W) (s*c) d * G3 (1+T))).det = (1+y)*(1+y)*(1+y*w^2) := by
  unfold G3 B3
  rw [Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0:Fin 3) ≠ 1 by decide), Matrix.one_apply_ne (show (0:Fin 3) ≠ 2 by decide), Matrix.one_apply_ne (show (1:Fin 3) ≠ 0 by decide),
    Matrix.one_apply_ne (show (1:Fin 3) ≠ 2 by decide), Matrix.one_apply_ne (show (2:Fin 3) ≠ 0 by decide), Matrix.one_apply_ne (show (2:Fin 3) ≠ 1 by decide)]
  linear_combination (-4*T^5*W^10*c^2*d^6*y^3 + 6*T^5*W^8*c^4*d^6*y^3 - 4*T^5*W^6*c^6*d^6*y^3 + T^5*W^4*c^8*d^6*y^3 - 20*T^4*W^10*c^2*d^6*y^3 + 6*T^4*W^8*c^4*d^6*s^2*y^3 + 36*T^4*W^8*c^4*d^6*y^3 - 4*T^4*W^6*c^6*d^6*s^2*y^3 - 24*T^4*W^6*c^6*d^6*y^3 + T^4*W^4*c^8*d^6*s^2*y^3 + 6*T^4*W^4*c^8*d^6*y^3 - 40*T^3*W^10*c^2*d^6*y^3 + 24*T^3*W^8*c^4*d^6*s^2*y^3 + 84*T^3*W^8*c^4*d^6*y^3 - 4*T^3*W^6*c^6*d^6*s^4*y^3 - 24*T^3*W^6*c^6*d^6*s^2*y^3 - 60*T^3*W^6*c^6*d^6*y^3 - 8*T^3*W^6*c^2*d^4*y^2 + T^3*W^4*c^8*d^6*s^4*y^3 + 6*T^3*W^4*c^8*d^6*s^2*y^3 + 15*T^3*W^4*c^8*d^6*y^3 + 7*T^3*W^4*c^4*d^4*y^2 - 2*T^3*W^2*c^6*d^4*y^2 - 40*T^2*W^10*c^2*d^6*y^3 + 36*T^2*W^8*c^4*d^6*s^2*y^3 + 96*T^2*W^8*c^4*d^6*y^3 - 12*T^2*W^6*c^6*d^6*s^4*y^3 - 48*T^2*W^6*c^6*d^6*s^2*y^3 - 76*T^2*W^6*c^6*d^6*y^3 - 24*T^2*W^6*c^2*d^4*y^2 + T^2*W^4*c^8*d^6*s^6*y^3 + 6*T^2*W^4*c^8*d^6*s^4*y^3 + 15*T^2*W^4*c^8*d^6*s^2*y^3 + 20*T^2*W^4*c^8*d^6*y^3 + 7*T^2*W^4*c^4*d^4*s^2*y^2 + 28*T^2*W^4*c^4*d^4*y^2 - 2*T^2*W^2*c^6*d^4*s^2*y^2 - 8*T^2*W^2*c^6*d^4*y^2 - 20*T*W^10*c^2*d^6*y^3 + 24*T*W^8*c^4*d^6*s^2*y^3 + 54*T*W^8*c^4*d^6*y^3 - 12*T*W^6*c^6*d^6*s^4*y^3 - 40*T*W^6*c^6*d^6*s^2*y^3 - 48*T*W^6*c^6*d^6*y^3 - 24*T*W^6*c^2*d^4*y^2 + 2*T*W^4*c^8*d^6*s^6*y^3 + 9*T*W^4*c^8*d^6*s^4*y^3 + 16*T*W^4*c^8*d^6*s^2*y^3 + 14*T*W^4*c^8*d^6*y^3 + 14*T*W^4*c^4*d^4*s^2*y^2 + 35*T*W^4*c^4*d^4*y^2 - 2*T*W^2*c^6*d^4*s^4*y^2 - 8*T*W^2*c^6*d^4*s^2*y^2 - 12*T*W^2*c^6*d^4*y^2 - 4*T*W^2*c^2*d^2*y + T*c^4*d^2*y - 4*W^10*c^2*d^6*y^3 + 6*W^8*c^4*d^6*s^2*y^3 + 12*W^8*c^4*d^6*y^3 - 4*W^6*c^6*d^6*s^4*y^3 - 12*W^6*c^6*d^6*s^2*y^3 - 12*W^6*c^6*d^6*y^3 - 8*W^6*c^2*d^4*y^2 + W^4*c^8*d^6*s^6*y^3 + 4*W^4*c^8*d^6*s^4*y^3 + 6*W^4*c^8*d^6*s^2*y^3 + 4*W^4*c^8*d^6*y^3 + 7*W^4*c^4*d^4*s^2*y^2 + 14*W^4*c^4*d^4*y^2 - 2*W^2*c^6*d^4*s^4*y^2 - 6*W^2*c^6*d^4*s^2*y^2 - 6*W^2*c^6*d^4*y^2 - 4*W^2*c^2*d^2*y + c^4*d^2*s^2*y + 2*c^4*d^2*y)*hs + (-T^6*W^10*d^6*y^3 + 3*T^6*W^8*c^2*d^6*y^3 - T^6*W^8*d^6*y^3 - 3*T^6*W^6*c^4*d^6*y^3 + 2*T^6*W^6*c^2*d^6*y^3 - T^6*W^6*d^6*y^3 + T^6*W^4*c^6*d^6*y^3 - T^6*W^4*c^4*d^6*y^3 + T^6*W^4*c^2*d^6*y^3 - T^6*W^4*d^6*y^3 - 6*T^5*W^10*d^6*y^3 + 18*T^5*W^8*c^2*d^6*y^3 - 6*T^5*W^8*d^6*y^3 - 18*T^5*W^6*c^4*d^6*y^3 + 12*T^5*W^6*c^2*d^6*y^3 - 6*T^5*W^6*d^6*y^3 + 6*T^5*W^4*c^6*d^6*y^3 - 6*T^5*W^4*c^4*d^6*y^3 + 6*T^5*W^4*c^2*d^6*y^3 - 6*T^5*W^4*d^6*y^3 - 15*T^4*W^10*d^6*y^3 + 45*T^4*W^8*c^2*d^6*y^3 - 15*T^4*W^8*d^6*y^3 - 45*T^4*W^6*c^4*d^6*y^3 + 30*T^4*W^6*c^2*d^6*y^3 - 15*T^4*W^6*d^6*y^3 - 3*T^4*W^6*d^4*y^2 + 15*T^4*W^4*c^6*d^6*y^3 - 15*T^4*W^4*c^4*d^6*y^3 + 15*T^4*W^4*c^2*d^6*y^3 + 5*T^4*W^4*c^2*d^4*y^2 - 15*T^4*W^4*d^6*y^3 - 3*T^4*W^4*d^4*y^2 - 2*T^4*W^2*c^4*d^4*y^2 + 2*T^4*W^2*c^2*d^4*y^2 - 2*T^4*W^2*d^4*y^2 - 20*T^3*W^10*d^6*y^3 + 60*T^3*W^8*c^2*d^6*y^3 - 20*T^3*W^8*d^6*y^3 - 60*T^3*W^6*c^4*d^6*y^3 + 40*T^3*W^6*c^2*d^6*y^3 - 20*T^3*W^6*d^6*y^3 - 12*T^3*W^6*d^4*y^2 + 20*T^3*W^4*c^6*d^6*y^3 - 20*T^3*W^4*c^4*d^6*y^3 + 20*T^3*W^4*c^2*d^6*y^3 + 20*T^3*W^4*c^2*d^4*y^2 - 20*T^3*W^4*d^6*y^3 - 12*T^3*W^4*d^4*y^2 - 8*T^3*W^2*c^4*d^4*y^2 + 8*T^3*W^2*c^2*d^4*y^2 - 8*T^3*W^2*d^4*y^2 - 15*T^2*W^10*d^6*y^3 + 45*T^2*W^8*c^2*d^6*y^3 - 15*T^2*W^8*d^6*y^3 - 45*T^2*W^6*c^4*d^6*y^3 + 30*T^2*W^6*c^2*d^6*y^3 - 15*T^2*W^6*d^6*y^3 - 18*T^2*W^6*d^4*y^2 + 15*T^2*W^4*c^6*d^6*y^3 - 15*T^2*W^4*c^4*d^6*y^3 + 15*T^2*W^4*c^2*d^6*y^3 + 30*T^2*W^4*c^2*d^4*y^2 - 15*T^2*W^4*d^6*y^3 - 18*T^2*W^4*d^4*y^2 - 12*T^2*W^2*c^4*d^4*y^2 + 12*T^2*W^2*c^2*d^4*y^2 - 12*T^2*W^2*d^4*y^2 - 3*T^2*W^2*d^2*y + T^2*c^2*d^2*y - T^2*d^2*y - 6*T*W^10*d^6*y^3 + 18*T*W^8*c^2*d^6*y^3 - 6*T*W^8*d^6*y^3 - 18*T*W^6*c^4*d^6*y^3 + 12*T*W^6*c^2*d^6*y^3 - 6*T*W^6*d^6*y^3 - 12*T*W^6*d^4*y^2 + 6*T*W^4*c^6*d^6*y^3 - 6*T*W^4*c^4*d^6*y^3 + 6*T*W^4*c^2*d^6*y^3 + 20*T*W^4*c^2*d^4*y^2 - 6*T*W^4*d^6*y^3 - 12*T*W^4*d^4*y^2 - 8*T*W^2*c^4*d^4*y^2 + 8*T*W^2*c^2*d^4*y^2 - 8*T*W^2*d^4*y^2 - 6*T*W^2*d^2*y + 2*T*c^2*d^2*y - 2*T*d^2*y - W^10*d^6*y^3 + 3*W^8*c^2*d^6*y^3 - W^8*d^6*y^3 - 3*W^6*c^4*d^6*y^3 + 2*W^6*c^2*d^6*y^3 - W^6*d^6*y^3 - 3*W^6*d^4*y^2 + W^4*c^6*d^6*y^3 - W^4*c^4*d^6*y^3 + W^4*c^2*d^6*y^3 + 5*W^4*c^2*d^4*y^2 - W^4*d^6*y^3 - 3*W^4*d^4*y^2 - 2*W^2*c^4*d^4*y^2 + 2*W^2*c^2*d^4*y^2 - 2*W^2*d^4*y^2 - 3*W^2*d^2*y + c^2*d^2*y - d^2*y)*hc + (T^5*W^3*d^5*y^3 + 5*T^4*W^3*d^5*y^3 + T^4*W^2*d^4*y^3 + 10*T^3*W^3*d^5*y^3 + T^3*W^3*d^3*y^2 + 4*T^3*W^2*d^4*y^3 + T^3*W*d^3*y^3 + 2*T^3*W*d^3*y^2 + 10*T^2*W^3*d^5*y^3 + 3*T^2*W^3*d^3*y^2 + 6*T^2*W^2*d^4*y^3 + T^2*W^2*d^2*y^2 + 3*T^2*W*d^3*y^3 + 6*T^2*W*d^3*y^2 + T^2*d^2*y^3 + 2*T^2*d^2*y^2 + 5*T*W^3*d^5*y^3 + 3*T*W^3*d^3*y^2 + 4*T*W^2*d^4*y^3 + 2*T*W^2*d^2*y^2 + 3*T*W*d^3*y^3 + 6*T*W*d^3*y^2 + T*W*d*y^2 + 2*T*W*d*y + 2*T*d^2*y^3 + 4*T*d^2*y^2 + W^3*d^5*y^3 + W^3*d^3*y^2 + W^2*d^4*y^3 + W^2*d^2*y^2 + W*d^3*y^3 + 2*W*d^3*y^2 + W*d*y^2 + 2*W*d*y + d^2*y^3 + 2*d^2*y^2 + y^2 + 2*y)*h1 + (T^5*W^4*d^5*y^3 + 5*T^4*W^4*d^5*y^3 + T^4*W^3*d^4*y^3 + 10*T^3*W^4*d^5*y^3 + T^3*W^4*d^3*y^2 + 4*T^3*W^3*d^4*y^3 + T^3*W^2*d^3*y^3 + 2*T^3*W^2*d^3*y^2 + 10*T^2*W^4*d^5*y^3 + 3*T^2*W^4*d^3*y^2 + 6*T^2*W^3*d^4*y^3 + T^2*W^3*d^2*y^2 + 3*T^2*W^2*d^3*y^3 + 6*T^2*W^2*d^3*y^2 + T^2*W*d^2*y^3 + 2*T^2*W*d^2*y^2 + 5*T*W^4*d^5*y^3 + 3*T*W^4*d^3*y^2 + 4*T*W^3*d^4*y^3 + 2*T*W^3*d^2*y^2 + 3*T*W^2*d^3*y^3 + 6*T*W^2*d^3*y^2 + T*W^2*d*y^2 + 2*T*W^2*d*y + 2*T*W*d^2*y^3 + 4*T*W*d^2*y^2 + T*d*y^3 + 2*T*d*y^2 + T*d*y + W^4*d^5*y^3 + W^4*d^3*y^2 + W^3*d^4*y^3 + W^3*d^2*y^2 + W^2*d^3*y^3 + 2*W^2*d^3*y^2 + W^2*d*y^2 + 2*W^2*d*y + W*d^2*y^3 + 2*W*d^2*y^2 + W*y^2 + 2*W*y + d*y^3 + 2*d*y^2 + d*y + w*y^3 + 2*w*y^2 + w*y)*h2
lemma det_cc (y W s c T : ℝ) (hW : 0 < W) (hT : 0 < T) (hs : s^2 = T) (hc : c^2 = W^2-1) :
   (1 + y • (B3 W c ((1+T)*W) (s*(-c)) (W*(1+T))⁻¹ * G3 (1+T) * B3 W (-c) ((1+T)*W) (s*c) (W*(1+T))⁻¹ * G3 (1+T))).det = (1+y)*(1+y)*(1+y*(W^2)⁻¹) := by
  rw [det_cc' y W s c T (W*(1+T))⁻¹ W⁻¹ hs hc (mul_inv_cancel₀ hW.ne') (by field_simp; ring), inv_pow]

lemma prod_det {n : ℕ} (ρ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (h : ∀ y : ℝ, ∏ i, (1 + y * ρ i) = (1 + y • X).det) : ∏ i, ρ i = X.det := by
  have key : (fun z : ℝ => ∏ i, (z + ρ i)) = fun z : ℝ => (z • (1 : Matrix (Fin n) (Fin n) ℝ) + X).det := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) (by fun_prop)
      (Continuous.matrix_det ((continuous_id.smul continuous_const).add continuous_const))
    intro z hz
    have hz' : z ≠ 0 := hz
    have h1 : ∏ i, (z + ρ i) = z^n * ∏ i, (1 + z⁻¹ * ρ i) := by
      have h1 : z^n = ∏ i : Fin n, z := by simp
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      field_simp
    have h2 : (z • (1 : Matrix (Fin n) (Fin n) ℝ) + X) = z • (1 + z⁻¹ • X) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hz', one_smul]
    show ∏ i, (z + ρ i) = (z • (1 : Matrix (Fin n) (Fin n) ℝ) + X).det
    rw [h1, h, h2, Matrix.det_smul, Fintype.card_fin]
  have := congrFun key 0
  simpa using this

lemma B3_det (W p X r d : ℝ) (h : W*(W*X-r^2-p^2)*d = 1) : (B3 W p X r d).det = d := by
  unfold B3
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
  linear_combination (d*(W*(W*X-r^2-p^2)*d+1))*h
lemma G3_det (g : ℝ) : (G3 g).det = g := by
  unfold G3; rw [Matrix.det_fin_three]; simp

section
variable (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W)
include hT0 hT1 hW

lemma e2_CC : Tendsto (fun V => gaussEntropy (condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) aliceVar) + 2 * Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (Real.log (1-T) + Real.log (1+T) + symplecticEntropy W + H 0)) := by
  have hT : 0 < 1 - T := by linarith
  have hW0 : 0 < W := by linarith
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hc : Real.sqrt (W^2-1)^2 = W^2-1 := Real.sq_sqrt (by nlinarith)
  have hE : W*(W*((1+T)*W)-(Real.sqrt T*Real.sqrt (W^2-1))^2-(-Real.sqrt (W^2-1))^2) = W*(1+T) := by rw [neg_sq, mul_pow, hs, hc]; ring
  have hE' : W*(W*((1+T)*W)-(Real.sqrt T*-Real.sqrt (W^2-1))^2-(Real.sqrt (W^2-1))^2) = W*(1+T) := by rw [mul_pow, neg_sq, hs, hc]; ring
  have hlp := l_C T W (-Real.sqrt (W^2-1)) hT0
  rw [neg_neg] at hlp
  have := master' (fun V => condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) aliceVar) _ _ _ _ _ _
    (Matrix.of (L4i (1-T) W (-Real.sqrt (W^2-1)) ((1+T)*W) (Real.sqrt T*Real.sqrt (W^2-1)) (W*(1+T))⁻¹)) (Matrix.of (L4i (1-T) W (Real.sqrt (W^2-1)) ((1+T)*W) (Real.sqrt T*-Real.sqrt (W^2-1)) (W*(1+T))⁻¹)) ![1, 1, (W^2)⁻¹, 0]
    ((eventually_gt_atTop 1).mono fun V hV => psdB T W hT0 hT1 hW _ (V-1) V hV (by linarith) (tQP W V (V-1)))
    (Eventually.of_forall fun V => (tv_z T W V (V-1) hT0 hT1).1) (Eventually.of_forall fun V => (tv_z T W V (V-1) hT0 hT1).2)
    (pc_lim (Real.sqrt T)) (pc_lim (Real.sqrt T)) (pc_ne _) (pc_ne _)
    ((l_C T W (Real.sqrt (W^2-1)) hT0).congr' ((eventually_gt_atTop 1).mono fun V hV => by simp only [tv_q T W V (V-1) hT0 hT1 (by linarith)]))
    (hlp.congr' ((eventually_gt_atTop 1).mono fun V hV => by simp only [tv_p T W V (V-1) hT0 hT1 (by linarith)]))
    (by rw [L4_det, hE]; positivity) (by rw [L4_det, hE']; positivity)
    (L4_inv _ _ _ _ _ _ hT.ne' (by rw [hE]; exact mul_inv_cancel₀ (by positivity))) (L4_inv _ _ _ _ _ _ hT.ne' (by rw [hE']; exact mul_inv_cancel₀ (by positivity)))
    (by
      intro y; rw [red_c, red_c, det_red T hT0, det_cc y W _ _ T hW0 hT0 hs hc, prod4]; ring)
  simp only [lp1] at this
  rw [sum4, Hs W hW0, Real.sqrt_zero, Real.sqrt_one, H_one, L4_det, L4_det, hE, hE', Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at this
  convert! this using 2 with V
  · ring
  · ring

lemma mi2_hom_lim : Tendsto (fun V => classicalMI (twoWaySourceCov (V-1) V W) aliceQ (twoWayHomBob T) + Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (1/2*Real.log T - 1/2*Real.log ((1-T^2)*W))) := by
  have h2 : 0 < 1 - T^2 := by nlinarith
  have hW0 : 0 < W := by linarith
  have hr : Tendsto (fun V : ℝ => 2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W) atTop (𝓝 ((1-T^2)*W)) := by
    simpa using (dlt.const_mul (2*T^2)).add_const ((1-T^2)*W)
  have h := ((log_aff T hT0 _ _ (hr.sub_const T)).const_mul (1/2)).sub ((hr.log (by positivity)).const_mul (1/2))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with V hV
  have h3 : (V-1)⁻¹ * (V-1) = 1 := inv_mul_cancel₀ (by linarith)
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  rw [mi1 _ _ _ (sg T W 0 V) (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W) (tH T W V hT0 hT1) ?_]
  · unfold sg
    rw [show T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W+0) = T*V + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W - T) by ring]
    ring
  · have h5 := sD T W V hT0 hT1 0 0 0
    ext i j; fin_cases i; fin_cases j
    rw [cond_apply _ _ _ _ (tQ W V (V-1))]
    simp only [Fin.zero_eta, hom_e, aliceQ, Finset.univ_unique, Finset.sum_singleton, wDA, wAD, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    simp only [zero_mul, add_zero, dl00, mul_one] at h5
    rw [h5, dl00]; unfold sg
    linear_combination (-(V-1)*Real.sqrt T^2)*h3 - (V-1)*hs

lemma mi2_het_lim : Tendsto (fun V => classicalMI (twoWaySourceCov (V-1) V W) aliceVar (twoWayHetBob T) + 2 * Real.log (Real.sqrt V)⁻¹) atTop
    (𝓝 (Real.log T - Real.log (1+T^2+(1-T^2)*W))) := by
  have h2 : 0 < 1 - T^2 := by nlinarith
  have hW0 : 0 < W := by linarith
  have hr : Tendsto (fun V : ℝ => 2*T^2*(V-Real.sqrt (V^2-1)) + (1+T^2+(1-T^2)*W)) atTop (𝓝 (1+T^2+(1-T^2)*W)) := by
    simpa using (dlt.const_mul (2*T^2)).add_const (1+T^2+(1-T^2)*W)
  have h := (log_aff T hT0 _ _ (hr.sub_const T)).sub (hr.log (by positivity))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with V hV
  have h3 : (V-1)⁻¹ * (V-1) = 1 := inv_mul_cancel₀ (by linarith)
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hs2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have hh : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hd : 0 ≤ V - Real.sqrt (V^2-1) := by
    rw [sub_nonneg, Real.sqrt_le_iff]; constructor <;> nlinarith
  rw [mi2 _ _ _ (sg T W (1+T^2) V) (2*T^2*(V-Real.sqrt (V^2-1)) + (1+T^2+(1-T^2)*W)) (sgpos T W hT0 hT1 hW _ V (by positivity) hV).ne' (by positivity) (tHH T W V hT0 hT1) ?_]
  · unfold sg
    rw [show T*(V-1) + (2*T^2*(V-Real.sqrt (V^2-1)) + (1-T^2)*W+(1+T^2)) = T*V + (2*T^2*(V-Real.sqrt (V^2-1)) + (1+T^2+(1-T^2)*W) - T) by ring]
    ring
  · ext i j
    rw [cond_apply _ _ _ _ (tQP W V (V-1)), wHH, hs, hs2]
    fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, wHA, wAH, dl00, dl01, dl10, dl11, Matrix.smul_apply, one2, smul_eq_mul]
    · linear_combination (-(V-1)*Real.sqrt T^2*((Real.sqrt 2)⁻¹)^2) * h3 - (V-1)*Real.sqrt T^2*hh - (V-1)/2*hs
    · ring
    · ring
    · linear_combination (-(V-1)*Real.sqrt T^2*((Real.sqrt 2)⁻¹)^2) * h3 - (V-1)*Real.sqrt T^2*hh - (V-1)/2*hs

theorem dr_hom2 : Tendsto (fun V : ℝ => rateDR .hom2 V T W) atTop
      (𝓝 ((1 / 2) * Real.log (T / (1 - T) ^ 2) - symplecticEntropy W)) := by
  have hT : 0 < 1 - T := by linarith
  have hT' : 0 < 1 + T := by linarith
  have hW0 : 0 < W := by linarith
  have h := ((mi2_hom_lim T W hT0 hT1 hW).sub (e2_U T W hT0 hT1 hW)).add (e2_CU T W hT0 hT1 hW)
  convert! h using 2 with V
  · simp only [rateDR, holevoInfo]; ring
  · rw [show 1 - T^2 = (1-T)*(1+T) by ring, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
theorem rr_hom2 : Tendsto (fun V : ℝ => rateRR .hom2 V T W) atTop
      (𝓝 ((1 / 2) * Real.log ((1 - T + T ^ 2) / (1 - T) ^ 2) - symplecticEntropy W)) := by
  have hT : 0 < 1 - T := by linarith
  have hT' : 0 < 1 + T := by linarith
  have hW0 : 0 < W := by linarith
  have h7 : 0 < 1 - T + T^2 := by positivity
  have h := ((mi2_hom_lim T W hT0 hT1 hW).sub (e2_U T W hT0 hT1 hW)).add (e2_RU T W hT0 hT1 hW)
  convert! h using 2 with V
  · simp only [rateRR, holevoInfo]; ring
  · rw [show T^2+T⁻¹ = (1+T)*(1-T+T^2)/T by field_simp; ring, show 1 - T^2 = (1-T)*(1+T) by ring, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
theorem dr_het2 : Tendsto (fun V : ℝ => rateDR .het2 V T W) atTop
      (𝓝 (Real.log (2 * T * (1 + T) /
        (Real.exp 1 * (1 - T) * (1 + T ^ 2 + (1 - T ^ 2) * W))) - symplecticEntropy W)) := by
  have hT : 0 < 1 - T := by linarith
  have hT' : 0 < 1 + T := by linarith
  have hT2 : 0 < 1 - T^2 := by nlinarith
  have hW0 : 0 < W := by linarith
  have h := ((mi2_het_lim T W hT0 hT1 hW).sub (e2_U T W hT0 hT1 hW)).add (e2_CC T W hT0 hT1 hW)
  convert! h using 2 with V
  · simp only [rateDR, holevoInfo]; ring
  · rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, H_zero]; ring
end
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open GaussianGLOCC (sympSpec)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx
section
variable (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W)
include hT0 hT1 hW

/-- the middle diagonal entry of the limiting block -/
noncomputable def XX (T W : ℝ) : ℝ := (T^2+T⁻¹)*W+(1-T)*(1+T^2)/T

lemma rr_het2_ex :
    ∃ n : Fin 3 → ℝ, (∀ i, 0 < n i) ∧
      n 0 * n 1 * n 2 = (1 + T ^ 3 + (1 - T) * (1 + T ^ 2) * W) * W / (T * (1 + T)) ∧
      (∀ y : ℝ, ∏ i, (1 + y * (n i ^ 2)⁻¹) = (1 + y • (B3 W (-(T*-Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*-Real.sqrt (W^2-1)/T) (W*(T^2+T⁻¹+(1-T)*(1+T^2)/T*W))⁻¹ * G3 (1+T) *
         B3 W (-(T*Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*Real.sqrt (W^2-1)/T) (W*(T^2+T⁻¹+(1-T)*(1+T^2)/T*W))⁻¹ * G3 (1+T))).det) ∧
      (∀ i : Fin 3, Tendsto (fun V : ℝ => sympSpec
        (condCov (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHetBob T)) i.castSucc)
          atTop (𝓝 (n i))) ∧
      Tendsto (fun V : ℝ => sympSpec
        (condCov (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHetBob T)) 3 / V)
          atTop (𝓝 (1 - T ^ 2)) ∧
      Tendsto (fun V : ℝ => rateRR .het2 V T W) atTop
        (𝓝 (Real.log (2 * T * (1 + T) /
            (Real.exp 1 * (1 - T) * (1 + T ^ 2 + (1 - T ^ 2) * W))) +
          ∑ i, symplecticEntropy (n i) - 2 * symplecticEntropy W)) := by
  have hT : 0 < 1 - T := by linarith
  have hT' : 0 < 1 + T := by linarith
  have hT2 : 0 < 1 - T^2 := by nlinarith
  have hW0 : 0 < W := by linarith
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hc : Real.sqrt (W^2-1)^2 = W^2-1 := Real.sq_sqrt (by nlinarith)
  set E := T^2+T⁻¹+(1-T)*(1+T^2)/T*W with hEd
  have hE0 : 0 < E := by positivity
  have hE : W*(W*(XX T W)-(Real.sqrt T*Real.sqrt (W^2-1)/T)^2-(-(T*Real.sqrt (W^2-1)))^2) = W*E := by
    rw [neg_sq, div_pow, mul_pow, mul_pow, hs, hc, hEd]; unfold XX; field_simp; ring
  have hE' : W*(W*(XX T W)-(Real.sqrt T*-Real.sqrt (W^2-1)/T)^2-(-(T*-Real.sqrt (W^2-1)))^2) = W*E := by
    rw [neg_sq, div_pow, mul_pow, mul_pow, neg_sq, hs, hc, hEd]; unfold XX; field_simp; ring
  have hWE : W*E*(W*E)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  set M : ℝ → Cov 4 := fun V => condCov (twoWaySourceCov (V-1) V W) (twoWayEve T) (twoWayHetBob T) with hM
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7⟩ := master M _ _ _ _ _ _
    ((eventually_gt_atTop 1).mono fun V hV => psdB T W hT0 hT1 hW _ _ V hV (half_pos (sgpos T W hT0 hT1 hW (1+T^2) V (by positivity) hV)) (tHH T W V hT0 hT1))
    (Eventually.of_forall fun V => (th_z T W V hT0 hT1).1) (Eventually.of_forall fun V => (th_z T W V hT0 hT1).2)
    (pc_lim (Real.sqrt T)) (pc_lim (Real.sqrt T)) (pc_ne _) (pc_ne _)
    (by simp only [hM, th_q T W _ hT0 hT1]; exact l_R T W (1+T^2) (Real.sqrt (W^2-1)) hT0) (by simp only [hM, th_p T W _ hT0 hT1]; exact l_R T W (1+T^2) (-Real.sqrt (W^2-1)) hT0)
    (by
      have := L4_det (1-T) W (-(T*Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*Real.sqrt (W^2-1)/T)
      rw [hE] at this; unfold XX at this; rw [this]; positivity)
    (by
      have := L4_det (1-T) W (-(T*-Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*-Real.sqrt (W^2-1)/T)
      rw [hE'] at this; unfold XX at this; rw [this]; positivity)
  change ∀ y : ℝ, ∏ i, (1 + y * ρ i) =
        (1 + y • (((Matrix.of (pc 0 (Real.sqrt T))).transpose * (Matrix.of (L4 (1-T) W (-(T*-Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*-Real.sqrt (W^2-1)/T)))⁻¹ * (Matrix.of (pc 0 (Real.sqrt T)))) *
         ((Matrix.of (pc 0 (Real.sqrt T))).transpose * (Matrix.of (L4 (1-T) W (-(T*Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*Real.sqrt (W^2-1)/T)))⁻¹ * (Matrix.of (pc 0 (Real.sqrt T)))))).det at h3
  change Tendsto _ atTop (𝓝 (1 / 2 * Real.log ((Matrix.of (L4 (1-T) W (-(T*Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*Real.sqrt (W^2-1)/T))).det *
     (Matrix.of (L4 (1-T) W (-(T*-Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*-Real.sqrt (W^2-1)/T))).det) + ∑ i, H (Real.sqrt (ρ i)))) at h7
  have hq : Tendsto (fun V => (Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T)) * qB (M V) * (Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T))).transpose).det) atTop (𝓝 ((1-T)*(W*E))) := by
    have : Tendsto (fun V => Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T)) * qB (M V) * (Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T))).transpose) atTop (𝓝 (Matrix.of (L4 (1-T) W (-(T*Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*Real.sqrt (W^2-1)/T)))) := by
      simp only [hM, th_q T W _ hT0 hT1]; exact l_R T W (1+T^2) (Real.sqrt (W^2-1)) hT0
    have h := (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp this
    simp only [id, L4_det, hE] at h
    exact h
  have hp : Tendsto (fun V => (Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T)) * pB (M V) * (Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T))).transpose).det) atTop (𝓝 ((1-T)*(W*E))) := by
    have : Tendsto (fun V => Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T)) * pB (M V) * (Matrix.of (pc (Real.sqrt V)⁻¹ (Real.sqrt T))).transpose) atTop (𝓝 (Matrix.of (L4 (1-T) W (-(T*-Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*-Real.sqrt (W^2-1)/T)))) := by
      simp only [hM, th_p T W _ hT0 hT1]; exact l_R T W (1+T^2) (-Real.sqrt (W^2-1)) hT0
    have h := (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp this
    simp only [id, L4_det, hE'] at h
    exact h
  rw [L4_det, L4_det, hE, hE'] at h7
  rw [Matrix.inv_eq_right_inv (L4_inv _ _ _ _ _ _ hT.ne' (by rw [hE']; exact hWE)), Matrix.inv_eq_right_inv (L4_inv _ _ _ _ _ _ hT.ne' (by rw [hE]; exact hWE))] at h3
  -- the last inverse eigenvalue vanishes
  have hz : ∏ i, ρ i = 0 := by
    rw [prod_det ρ _ h3]
    simp only [Matrix.det_mul, pc_det, mul_zero]
  have h03 : ρ 3 = 0 := by
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    exact le_antisymm (hi ▸ h1 (Fin.le_last i)) (h2 3)
  simp only [red_c, det_red T hT0] at h3
  have h3' : ∀ y : ℝ, ∏ i : Fin 3, (1 + y * ρ i.castSucc) = (1 + y • (B3 W (-(T*-Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*-Real.sqrt (W^2-1)/T) (W*E)⁻¹ * G3 (1+T) *
         B3 W (-(T*Real.sqrt (W^2-1))) (XX T W) (Real.sqrt T*Real.sqrt (W^2-1)/T) (W*E)⁻¹ * G3 (1+T))).det := fun y => by
    have := h3 y
    rw [Fin.prod_univ_castSucc, show ρ (Fin.last 3) = 0 from h03, mul_zero, add_zero, mul_one] at this
    exact this
  have hpr := prod_det (fun i : Fin 3 => ρ i.castSucc) _ h3'
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, G3_det, B3_det _ _ _ _ _ (by rw [hE']; exact hWE), B3_det _ _ _ _ _ (by rw [hE]; exact hWE)] at hpr
  have hpos : ∀ i : Fin 3, 0 < ρ i.castSucc := by
    intro i
    refine lt_of_le_of_ne (h2 _) (fun h => ?_)
    have h0 : ∏ i : Fin 3, ρ i.castSucc = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
    rw [h0] at hpr
    have : 0 < (W*E)⁻¹ * (1+T) * (W*E)⁻¹ * (1+T) := by positivity
    linarith
  have hsq : ∀ i : Fin 3, 0 < Real.sqrt (ρ i.castSucc) := fun i => Real.sqrt_pos.mpr (hpos i)
  have hn2 : ∀ i : Fin 3, (((Real.sqrt (ρ i.castSucc))⁻¹)^2)⁻¹ = ρ i.castSucc := fun i => by
    rw [inv_pow, inv_inv, Real.sq_sqrt (h2 _)]
  have hpn : (∏ i : Fin 3, Real.sqrt (ρ i.castSucc)) = (1+T)/(W*E) := by
    rw [← Real.sqrt_prod _ (fun i _ => h2 _), hpr]
    rw [show (W*E)⁻¹ * (1+T) * (W*E)⁻¹ * (1+T) = ((1+T)/(W*E))^2 by ring, Real.sqrt_sq (by positivity)]
  have hEs : W*E/(1+T) = (1 + T ^ 3 + (1 - T) * (1 + T ^ 2) * W) * W / (T * (1 + T)) := by
    rw [hEd]; field_simp; ring
  have hconv : ∀ i : Fin 3, Tendsto (fun V : ℝ => sympSpec (M V) i.castSucc) atTop (𝓝 ((Real.sqrt (ρ i.castSucc))⁻¹)) := by
    intro i
    have h := (((tendsto_pi_nhds.mp h5) i.castSucc).sqrt).inv₀ (hsq i).ne'
    refine h.congr' ?_
    filter_upwards [h4] with V hV
    rw [Real.sqrt_inv, inv_inv, Real.sqrt_sq (hV _).le]
  refine ⟨fun i => (Real.sqrt (ρ i.castSucc))⁻¹, fun i => inv_pos.mpr (hsq i), ?_, ?_, hconv, ?_, ?_⟩
  · rw [Fin.prod_univ_three] at hpn
    rw [← hEs, ← mul_inv, ← mul_inv, hpn, inv_div]
  · intro y
    simp only [hn2]
    exact h3' y
  · have hpc := ((hconv 0).mul (hconv 1)).mul (hconv 2)
    have hlim := ((hq.mul hp).sqrt).div hpc (by have := hsq 0; have := hsq 1; have := hsq 2; positivity)
    have hval : Real.sqrt ((1-T)*(W*E)*((1-T)*(W*E))) / ((Real.sqrt (ρ (Fin.castSucc 0)))⁻¹ * (Real.sqrt (ρ (Fin.castSucc 1)))⁻¹ * (Real.sqrt (ρ (Fin.castSucc 2)))⁻¹) = 1 - T^2 := by
      rw [Fin.prod_univ_three] at hpn
      rw [Real.sqrt_mul_self (by positivity), ← mul_inv, ← mul_inv, hpn]; field_simp; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [h4, h6, eventually_gt_atTop 1] with V a b hV
    simp only [Pi.div_apply]
    rw [← b, pc_det, Fin.prod_univ_four]
    have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
    have hV0 : 0 < V := by linarith
    have hv : (Real.sqrt V)⁻¹^2 = V⁻¹ := by rw [inv_pow, Real.sq_sqrt hV0.le]
    change Real.sqrt _ / (sympSpec (M V) 0 * sympSpec (M V) 1 * sympSpec (M V) 2) = _
    rw [hv, show sympSpec (M V) 0 ^ 2 * sympSpec (M V) 1 ^ 2 * sympSpec (M V) 2 ^ 2 * sympSpec (M V) 3 ^ 2 * (V⁻¹ * V⁻¹) =
      (sympSpec (M V) 0 * sympSpec (M V) 1 * sympSpec (M V) 2 * (sympSpec (M V) 3 / V))^2 by field_simp, Real.sqrt_sq (by positivity)]
    field_simp
    rfl
  · have h := ((mi2_het_lim T W hT0 hT1 hW).sub (e2_U T W hT0 hT1 hW)).add h7
    have hH : ∀ i : Fin 3, H (Real.sqrt (ρ i.castSucc)) = symplecticEntropy ((Real.sqrt (ρ i.castSucc))⁻¹) - Real.log ((Real.sqrt (ρ i.castSucc))⁻¹) := by
      intro i; rw [← H_ent _ (inv_pos.mpr (hsq i)), inv_inv]
    have hlg : ∑ i : Fin 3, Real.log ((Real.sqrt (ρ i.castSucc))⁻¹) = Real.log (W*E/(1+T)) := by
      rw [← Real.log_prod (fun i _ => (inv_pos.mpr (hsq i)).ne'), Finset.prod_inv_distrib, hpn, inv_div]
    rw [Fin.sum_univ_castSucc, show ρ (Fin.last 3) = 0 from h03, Real.sqrt_zero] at h
    simp only [hH] at h
    rw [Finset.sum_sub_distrib, hlg] at h
    convert! h using 2 with V
    · simp only [rateRR, holevoInfo, lp1]; ring
    · rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, H_zero]; ring

theorem rr_het2 :
    ∃ n : Fin 3 → ℝ,
      n 0 * n 1 * n 2 = (1 + T ^ 3 + (1 - T) * (1 + T ^ 2) * W) * W / (T * (1 + T)) ∧
      (∀ i : Fin 3, Tendsto (fun V : ℝ => sympSpec
        (condCov (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHetBob T)) i.castSucc)
          atTop (𝓝 (n i))) ∧
      Tendsto (fun V : ℝ => sympSpec
        (condCov (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHetBob T)) 3 / V)
          atTop (𝓝 (1 - T ^ 2)) ∧
      Tendsto (fun V : ℝ => rateRR .het2 V T W) atTop
        (𝓝 (Real.log (2 * T * (1 + T) /
            (Real.exp 1 * (1 - T) * (1 + T ^ 2 + (1 - T ^ 2) * W))) +
          ∑ i, symplecticEntropy (n i) - 2 * symplecticEntropy W)) := by
  obtain ⟨n, -, a, -, b, c, d⟩ := rr_het2_ex T W hT0 hT1 hW
  exact ⟨n, a, b, c, d⟩
end
end Sx

end

open GaussianGLOCC (sympSpec)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open Filter
open scoped Topology
open TwoWayCVQKD

theorem solution (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    ∃ n : Fin 3 → ℝ,
      n 0 * n 1 * n 2 = (1 + T ^ 3 + (1 - T) * (1 + T ^ 2) * W) * W / (T * (1 + T)) ∧
      (∀ i : Fin 3, Tendsto (fun V : ℝ => sympSpec
        (condCov (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHetBob T)) i.castSucc)
          atTop (𝓝 (n i))) ∧
      Tendsto (fun V : ℝ => sympSpec
        (condCov (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHetBob T)) 3 / V)
          atTop (𝓝 (1 - T ^ 2)) ∧
      Tendsto (fun V : ℝ => rateRR .het2 V T W) atTop
        (𝓝 (Real.log (2 * T * (1 + T) /
            (Real.exp 1 * (1 - T) * (1 + T ^ 2 + (1 - T ^ 2) * W))) +
          ∑ i, symplecticEntropy (n i) - 2 * symplecticEntropy W)) := Sx.rr_het2 T W hT0 hT1 hW
