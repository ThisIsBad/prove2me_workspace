import Mathlib
import Definitions.Def_TwoWayCVQKD_rateDR
import Definitions.Def_TwoWayCVQKD_bVar
import Definitions.Def_TwoWayCVQKD_eVar
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P49
import Definitions.Def_TwoWayCVQKD_rateRR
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

open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open Filter
open scoped Topology
open TwoWayCVQKD

theorem solution (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    Tendsto (fun V : ℝ => rateDR .hom V T W) atTop
      (𝓝 ((1 / 2) * Real.log (T * eVar T W 1 / ((1 - T) * bVar T W 1)) +
        symplecticEntropy (Real.sqrt (W * bVar T W 1 / eVar T W 1)) - symplecticEntropy W)) := Sx.dr_hom T W hT0 hT1 hW
