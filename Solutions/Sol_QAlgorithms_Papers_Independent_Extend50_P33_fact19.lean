import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P33

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QAlgorithms.Papers.Independent.Extend50.P33

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Gap20.P01 (spechtMatrix)

namespace F19

theorem tensorPerm_mul (d n : ℕ) (g h : Equiv.Perm (Fin n)) :
    Schur.tensorPermutation d n g * Schur.tensorPermutation d n h =
      Schur.tensorPermutation d n (g * h) := by
  ext y x
  have e : (x ∘ ⇑h.symm) ∘ ⇑g.symm = x ∘ ⇑(g * h).symm := by
    funext i
    simp [Equiv.Perm.mul_def]
  simp only [Schur.tensorPermutation, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, e]

theorem extendPerm_apply_castSucc {r : ℕ} (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    extendPerm σ i.castSucc = (σ i).castSucc := by
  simp [extendPerm, Equiv.permCongr_apply]
  rfl

theorem extendPerm_apply_last {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    extendPerm σ (Fin.last r) = Fin.last r := by
  simp [extendPerm, Equiv.permCongr_apply]
  exact Fin.ext (by simp)

theorem extendPerm_mul {r : ℕ} (σ τ : Equiv.Perm (Fin r)) :
    extendPerm (σ * τ) = extendPerm σ * extendPerm τ := by
  ext x : 1
  rw [Equiv.Perm.mul_apply]
  induction x using Fin.lastCases with
  | last => simp only [extendPerm_apply_last]
  | cast i => simp only [extendPerm_apply_castSucc, Equiv.Perm.mul_apply]

theorem extendPerm_one {r : ℕ} : extendPerm (1 : Equiv.Perm (Fin r)) = 1 := by
  ext x : 1
  induction x using Fin.lastCases with
  | last => simp only [extendPerm_apply_last, Equiv.Perm.one_apply]
  | cast i => simp only [extendPerm_apply_castSucc, Equiv.Perm.one_apply]

theorem extendPerm_inv {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    (extendPerm σ)⁻¹ = extendPerm σ⁻¹ := by
  rw [eq_comm, eq_inv_iff_mul_eq_one, ← extendPerm_mul, inv_mul_cancel, extendPerm_one]

def cosetMap (k : ℕ) : Fin (k+2) × Equiv.Perm (Fin (k+1)) → Equiv.Perm (Fin (k+2)) :=
  fun p => Equiv.swap p.1 (Fin.last (k+1)) * extendPerm p.2

theorem cosetMap_injective (k : ℕ) : Function.Injective (cosetMap k) := by
  rintro ⟨a, σ⟩ ⟨b, τ⟩ h
  simp only [cosetMap] at h
  have h1 : a = b := by
    have := congrArg (fun π : Equiv.Perm (Fin (k+2)) => π (Fin.last (k+1))) h
    simpa [Equiv.Perm.mul_apply, extendPerm_apply_last] using this
  subst h1
  have h2 : extendPerm σ = extendPerm τ := mul_left_cancel h
  have h3 : σ = τ := by
    ext i : 1
    have := congrArg (fun π : Equiv.Perm (Fin (k+2)) => π i.castSucc) h2
    simp only [extendPerm_apply_castSucc] at this
    exact Fin.castSucc_injective _ this
  rw [h3]

theorem cosetMap_bijective (k : ℕ) : Function.Bijective (cosetMap k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨cosetMap_injective k, ?_⟩
  simp [Fintype.card_prod, Fintype.card_perm, Nat.factorial_succ]

theorem leftRegular_mul_apply {n : ℕ} (g : Equiv.Perm (Fin n))
    (M : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ) (x y : Equiv.Perm (Fin n)) :
    (Schur.leftRegular g * M) x y = M (g⁻¹ * x) y := by
  simp only [Matrix.mul_apply, Schur.leftRegular, Matrix.of_apply]
  rw [Finset.sum_eq_single (g⁻¹ * x)]
  · simp only [mul_inv_cancel_left, if_true, one_mul]
  · intro c _ hc
    rw [if_neg, zero_mul]
    intro he
    apply hc
    rw [he, inv_mul_cancel_left]
  · intro hc; exact absurd (Finset.mem_univ _) hc

theorem mul_leftRegular_apply {n : ℕ} (g : Equiv.Perm (Fin n))
    (M : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ) (x y : Equiv.Perm (Fin n)) :
    (M * Schur.leftRegular g) x y = M x (g * y) := by
  simp only [Matrix.mul_apply, Schur.leftRegular, Matrix.of_apply]
  rw [Finset.sum_eq_single (g * y)]
  · simp only [if_true, mul_one]
  · intro c _ hc
    rw [if_neg hc, mul_zero]
  · intro hc; exact absurd (Finset.mem_univ _) hc

theorem leftRegular_mul_young {d n : ℕ} (b : Schur.Partition d n) (g : Equiv.Perm (Fin n)) :
    Schur.leftRegular g * Schur.youngRightOperator b =
      Schur.youngRightOperator b * Schur.leftRegular g := by
  ext x h
  rw [leftRegular_mul_apply, mul_leftRegular_apply]
  simp only [Schur.youngRightOperator, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [inv_mul_eq_iff_eq_mul, mul_assoc]

theorem leftRegular_mul {n : ℕ} (g h : Equiv.Perm (Fin n)) :
    Schur.leftRegular g * Schur.leftRegular h = Schur.leftRegular (g * h) := by
  ext x y
  simp only [Matrix.mul_apply, Schur.leftRegular, Matrix.of_apply]
  rw [Finset.sum_eq_single (h * y)]
  · simp only [if_true, mul_one, mul_assoc]
  · intro c _ hc
    rw [if_neg hc, mul_zero]
  · intro hc; exact absurd (Finset.mem_univ _) hc

theorem specht_invariant {d n : ℕ} (b : Schur.Partition d n) (g : Equiv.Perm (Fin n))
    (v : EuclideanSpace ℂ (Equiv.Perm (Fin n))) (hv : v ∈ Schur.spechtSpace b) :
    Matrix.toEuclideanLin (Schur.leftRegular g) v ∈ Schur.spechtSpace b := by
  rw [Schur.spechtSpace, LinearMap.mem_range] at hv ⊢
  obtain ⟨u, rfl⟩ := hv
  refine ⟨Matrix.toEuclideanLin (Schur.leftRegular g) u, ?_⟩
  change WithLp.toLp 2 (Schur.youngRightOperator b *ᵥ WithLp.ofLp
      (WithLp.toLp 2 (Schur.leftRegular g *ᵥ WithLp.ofLp u))) =
    WithLp.toLp 2 (Schur.leftRegular g *ᵥ WithLp.ofLp
      (WithLp.toLp 2 (Schur.youngRightOperator b *ᵥ WithLp.ofLp u)))
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    leftRegular_mul_young]

theorem rep_coe {d n : ℕ} (b : Schur.Partition d n) (g : Equiv.Perm (Fin n))
    (w : Schur.spechtSpace b) :
    ((Schur.spechtRepresentation b g w : Schur.spechtSpace b) :
        EuclideanSpace ℂ (Equiv.Perm (Fin n))) =
      Matrix.toEuclideanLin (Schur.leftRegular g) (w : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :=
  congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, specht_invariant b g w w.2⟩)

theorem rep_mul {d n : ℕ} (b : Schur.Partition d n) (g h : Equiv.Perm (Fin n))
    (w : Schur.spechtSpace b) :
    Schur.spechtRepresentation b (g * h) w =
      Schur.spechtRepresentation b g (Schur.spechtRepresentation b h w) := by
  apply Subtype.ext
  rw [rep_coe, rep_coe, rep_coe, ← leftRegular_mul]
  change WithLp.toLp 2 ((Schur.leftRegular g * Schur.leftRegular h) *ᵥ WithLp.ofLp (w : EuclideanSpace ℂ _)) =
    WithLp.toLp 2 (Schur.leftRegular g *ᵥ WithLp.ofLp
      (WithLp.toLp 2 (Schur.leftRegular h *ᵥ WithLp.ofLp (w : EuclideanSpace ℂ _))))
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem spechtMatrix_mul {d n : ℕ} (b : Schur.Partition d n) (g h : Equiv.Perm (Fin n)) :
    spechtMatrix b (g * h) = spechtMatrix b g * spechtMatrix b h := by
  ext i j
  simp only [spechtMatrix, Matrix.mul_apply]
  rw [rep_mul]
  conv_lhs => rw [← (stdOrthonormalBasis ℂ (Schur.spechtSpace b)).sum_repr'
    (Schur.spechtRepresentation b h (stdOrthonormalBasis ℂ (Schur.spechtSpace b) j))]
  simp only [map_sum, map_smul]
  simp only [Submodule.coe_inner, Submodule.coe_sum, Submodule.coe_smul, inner_sum,
    inner_smul_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm]

theorem leftRegular_mulVec {n : ℕ} (g : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin n) → ℂ)
    (x : Equiv.Perm (Fin n)) :
    (Schur.leftRegular g *ᵥ v) x = v (g⁻¹ * x) := by
  simp only [Matrix.mulVec, dotProduct, Schur.leftRegular, Matrix.of_apply]
  rw [Finset.sum_eq_single (g⁻¹ * x)]
  · simp
  · intro c _ hc
    rw [if_neg, zero_mul]
    intro he
    apply hc
    rw [he, inv_mul_cancel_left]
  · intro hc; exact absurd (Finset.mem_univ _) hc

theorem character_eq_trace {d n : ℕ} (b : Schur.Partition d n) (π : Equiv.Perm (Fin n)) :
    Schur.spechtCharacter b π = (spechtMatrix b π).trace := by
  have hP : ∀ x : EuclideanSpace ℂ (Equiv.Perm (Fin n)), (Schur.spechtSpace b).starProjection x =
      ∑ i, inner ℂ ((stdOrthonormalBasis ℂ (Schur.spechtSpace b) i : Schur.spechtSpace b) :
        EuclideanSpace ℂ (Equiv.Perm (Fin n))) x •
        ((stdOrthonormalBasis ℂ (Schur.spechtSpace b) i : Schur.spechtSpace b) :
          EuclideanSpace ℂ (Equiv.Perm (Fin n))) := by
    intro x
    rw [Submodule.starProjection_apply,
      (stdOrthonormalBasis ℂ (Schur.spechtSpace b)).orthogonalProjectionOnto_apply_eq_sum,
      Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  have lhs : Schur.spechtCharacter b π = ∑ x, ∑ i,
      starRingEnd ℂ (((stdOrthonormalBasis ℂ (Schur.spechtSpace b) i : Schur.spechtSpace b) :
        EuclideanSpace ℂ (Equiv.Perm (Fin n))) x) *
      (((stdOrthonormalBasis ℂ (Schur.spechtSpace b) i : Schur.spechtSpace b) :
        EuclideanSpace ℂ (Equiv.Perm (Fin n))) (π⁻¹ * x)) := by
    simp only [Schur.spechtCharacter, Matrix.trace, Matrix.diag, leftRegular_mul_apply,
      Schur.spechtProjection, Matrix.of_apply, hP, inner_sum, inner_smul_right, QAlgorithms.ket,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    simp
  have rhs : (spechtMatrix b π).trace = ∑ i, ∑ x,
      starRingEnd ℂ (((stdOrthonormalBasis ℂ (Schur.spechtSpace b) i : Schur.spechtSpace b) :
        EuclideanSpace ℂ (Equiv.Perm (Fin n))) x) *
      (((stdOrthonormalBasis ℂ (Schur.spechtSpace b) i : Schur.spechtSpace b) :
        EuclideanSpace ℂ (Equiv.Perm (Fin n))) (π⁻¹ * x)) := by
    simp only [Matrix.trace, Matrix.diag, spechtMatrix, Submodule.coe_inner, rep_coe]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (Schur.leftRegular π *ᵥ WithLp.ofLp _) x * _ = _
    rw [leftRegular_mulVec, mul_comm]
    rfl
  rw [lhs, rhs, Finset.sum_comm]


theorem fact19_proof (d k : ℕ) (b : Schur.Partition d (k+2)) :
    Schur.isotypicProjector b = ((sdim b:ℂ) / ((k+2).factorial:ℂ)) •
      ∑ a : Fin (k+2), ∑ i : Fin (sdim b), ∑ j : Fin (sdim b),
        spechtMatrix b (Equiv.swap a (Fin.last (k+1))) i j •
          (Schur.tensorPermutation d (k+2) (Equiv.swap a (Fin.last (k+1))) *
          fourierSubgroup b i j) := by
  have hterm : ∀ (a : Fin (k+2)) (σ : Equiv.Perm (Fin (k+1))),
      Schur.spechtCharacter b (Equiv.swap a (Fin.last (k+1)) * extendPerm σ)⁻¹ =
        ∑ i, ∑ j, spechtMatrix b (Equiv.swap a (Fin.last (k+1))) i j *
          spechtMatrix b (extendPerm σ⁻¹) j i := by
    intro a σ
    rw [mul_inv_rev, Equiv.swap_inv, extendPerm_inv, character_eq_trace, spechtMatrix_mul,
      Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  unfold Schur.isotypicProjector
  change ((sdim b : ℂ) / ((k+2).factorial : ℂ)) • _ = _
  congr 1
  rw [← (cosetMap_bijective k).sum_comp
    (fun π => Schur.spechtCharacter b π⁻¹ • Schur.tensorPermutation d (k+2) π),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [cosetMap, fourierSubgroup, Matrix.mul_sum, Matrix.mul_smul, tensorPerm_mul,
    Finset.smul_sum, smul_smul, hterm, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  rfl

end F19

end QAlgorithms.Papers.Independent.Extend50.P33

open QAlgorithms.Papers.Independent.Extend50.P33

attribute [local instance] Classical.propDecidable Classical.decEq

local notation "Word" => (fun d r : ℕ =>
  QAlgorithms.Papers.Independent.Information100.P58.Word r d)

local notation "Op" => (fun d r : ℕ =>
  QAlgorithms.Papers.Independent.Information100.P21.Op
    (QAlgorithms.Papers.Independent.Information100.P58.Word r d))

open QAlgorithms.Papers.Independent.Information100.P07 (support)

open QAlgorithms.Papers.Independent.Gap20.P01 (spechtMatrix)

theorem solution (d k : ℕ) (hd : 2 ≤ d) (b : QAlgorithms.Schur.Partition d (k+2)) :
    QAlgorithms.Schur.isotypicProjector b = ((sdim b:ℂ) / ((k+2).factorial:ℂ)) •
      ∑ a : Fin (k+2), ∑ i : Fin (sdim b), ∑ j : Fin (sdim b),
        spechtMatrix b (Equiv.swap a (Fin.last (k+1))) i j •
          (QAlgorithms.Schur.tensorPermutation d (k+2) (Equiv.swap a (Fin.last (k+1))) *
          fourierSubgroup b i j) :=
  QAlgorithms.Papers.Independent.Extend50.P33.F19.fact19_proof d k b

end
