import Mathlib
import Definitions.Def_NetServicePricing_adjusted
import Definitions.Def_NetServicePricing_consumption
import Definitions.Def_NetServicePricing_IsNetwork
import Definitions.Def_NetServicePricing_Assumption1
import Definitions.Def_NetServicePricing_fixedPriceTraj
import Definitions.Def_NetServicePricing_fixedPriceRevenue

open Matrix
open NetServicePricing

namespace NSPAux

lemma hs_congr {ι : Type*} {f g : ι → ℝ} {a b : ℝ} (h : HasSum f a) (hf : ∀ t, g t = f t)
    (hb : b = a) : HasSum g b := by
  have : g = f := funext hf
  rw [this, hb]; exact h

/-- inner product with a function -/
noncomputable def ip {n : ℕ} (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (x : Fin n → ℝ) : ℝ := ∑ j, v i j * x j

lemma parseval {n : ℕ} (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x y : Fin n → ℝ) : ∑ i, ip v i x * ip v i y = ∑ j, x j * y j := by
  have h := v.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
  calc _ = ∑ i, (∑ j, (v i) j * x j) * ∑ j, y j * (v i) j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ip]
        congr 1
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = _ := h
    _ = _ := Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma ip_one {n : ℕ} (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    ip v i 1 = ∑ j, v i j := by simp [ip]

lemma sum_eq {n : ℕ} (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : Fin n → ℝ) : ∑ j, x j = ∑ i, (∑ j, v i j) * ip v i x := by
  have h := parseval v 1 x
  simp only [ip_one, Pi.one_apply, one_mul] at h
  exact h.symm

lemma ip_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (i : Fin n) (x : Fin n → ℝ) :
    ip v i (M *ᵥ x) = lam i * ip v i x := by
  have h1 : ip v i (M *ᵥ x) = ⇑(v i) ⬝ᵥ (M *ᵥ x) := rfl
  have h2 : ip v i x = ⇑(v i) ⬝ᵥ x := rfl
  have h3 : ⇑(v i) ᵥ* M = M *ᵥ ⇑(v i) := by
    rw [← Matrix.mulVec_transpose, hM.eq]
  rw [h1, h2, Matrix.dotProduct_mulVec, h3, hv, smul_dotProduct, smul_eq_mul]

lemma ip_step {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (μ c : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    ip v i (c • (1 : Fin n → ℝ) + adjusted M μ *ᵥ x)
      = c * (∑ j, v i j) + (lam i + μ) * ip v i x := by
  have h1 : adjusted M μ *ᵥ x = M *ᵥ x + μ • x := by
    simp [adjusted, Matrix.add_mulVec, Matrix.smul_mulVec]
  have h2 : ip v i (c • (1 : Fin n → ℝ) + (M *ᵥ x + μ • x))
      = c * ip v i 1 + (ip v i (M *ᵥ x) + μ * ip v i x) := by
    simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, ip_mulVec hM v hv, ip_one]; ring

lemma eig_bd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {μ δ : ℝ} (hA : Assumption1 M μ δ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (i : Fin n) :
    -1 < lam i + μ ∧ lam i + μ < 1 := by
  refine hA.1 _ (Module.End.hasEigenvalue_of_hasEigenvector (x := ⇑(v i)) ?_)
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
  · rw [Matrix.toLin'_apply]; exact hv i
  · intro h
    apply v.orthonormal.ne_zero i
    ext j
    exact congrFun h j

/-- scalar closed form of the discounted affine recursion -/
lemma scalar_hasSum {l δ c : ℝ} (hl : -1 < l ∧ l < 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (z : ℕ → ℝ) (hz : ∀ t, z (t + 1) = c + l * z t) :
    HasSum (fun t : ℕ => δ ^ (t + 1) * z (t + 1))
      ((c * δ + δ * (1 - δ) * l * z 0) / ((1 - δ) * (1 - δ * l))) := by
  obtain ⟨h0, h1⟩ := hδ
  have hl1 : (1 - l) ≠ 0 := by linarith [hl.2]
  have hd1 : (1 - δ) ≠ 0 := by linarith
  have habs : |δ * l| < 1 := by
    rw [abs_mul, abs_of_pos h0]
    have : |l| < 1 := abs_lt.2 hl
    nlinarith [abs_nonneg l]
  have hdl : (1 - δ * l) ≠ 0 := by have := (abs_lt.1 habs).2; linarith
  have hcl : ∀ t, z t = c / (1 - l) + l ^ t * (z 0 - c / (1 - l)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hz, ih]; field_simp; ring
  have s1 := (hasSum_geometric_of_abs_lt_one (r := δ) (by rwa [abs_of_pos h0])).mul_left
    (δ * (c / (1 - l)))
  have s2 := (hasSum_geometric_of_abs_lt_one habs).mul_left
    (δ * l * (z 0 - c / (1 - l)))
  have s := s1.add s2
  refine hs_congr s (fun t => ?_) ?_
  · rw [hcl (t + 1)]; ring
  · field_simp; ring

/-- the general fixed-price series from any start -/
lemma traj_hasSum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ δ c : ℝ)
    (hM : M.IsSymm) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hA : Assumption1 M μ δ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (X : ℕ → Fin n → ℝ)
    (hX : ∀ t, X (t + 1) = c • (1 : Fin n → ℝ) + adjusted M μ *ᵥ X t) :
    HasSum (fun t : ℕ => δ ^ (t + 1) * ∑ j, X (t + 1) j)
      (∑ i, (∑ j, v i j) * ((c * (∑ j, v i j) * δ + δ * (1 - δ) * (lam i + μ) * ip v i (X 0)) /
        ((1 - δ) * (1 - δ * (lam i + μ))))) := by
  have key : ∀ i, HasSum (fun t : ℕ => (∑ j, v i j) * (δ ^ (t + 1) * ip v i (X (t + 1))))
      ((∑ j, v i j) * ((c * (∑ j, v i j) * δ + δ * (1 - δ) * (lam i + μ) * ip v i (X 0)) /
        ((1 - δ) * (1 - δ * (lam i + μ))))) := fun i =>
    (scalar_hasSum (eig_bd hA v hv i) hδ (fun t => ip v i (X t))
      (fun t => by simp only [hX, ip_step hM v hv])).mul_left _
  have := hasSum_sum (s := Finset.univ) fun i _ => key i
  refine hs_congr this (fun t => ?_) rfl
  rw [sum_eq v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lemma1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ δ α β : ℝ)
    (hM : IsNetwork M) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hA : Assumption1 M μ δ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (p : ℝ) (X : ℕ → Fin n → ℝ)
    (hX : ∀ t, X (t + 1) = (α - β * p) • (1 : Fin n → ℝ) + adjusted M μ *ᵥ X t) :
    HasSum (fun t : ℕ => δ ^ (t + 1) * p * ∑ j, X (t + 1) j)
      (∑ i, (p * (α - β * p) * δ * (∑ j, v i j) ^ 2 +
          p * δ * (1 - δ) * (lam i + μ) * (∑ j, v i j) * (∑ j, v i j * X 0 j)) /
        ((1 - δ) * (1 - δ * (lam i + μ)))) := by
  have h := (traj_hasSum M μ δ (α - β * p) hM.1 hδ hA v lam hv X hX).mul_left p
  refine hs_congr h (fun t => ?_) ?_
  · ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ip]; ring

end NSPAux

theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ δ α β : ℝ)
    (hM : IsNetwork M) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) (hβ : 0 < β) (hA : Assumption1 M μ δ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i))
    (p : ℝ) (hp : p ≤ α / β) (x : Fin n → ℝ) :
    Summable (fun t : ℕ => δ ^ (t + 1) * p * ∑ j, fixedPriceTraj M μ α β p x (t + 1) j) ∧
    fixedPriceRevenue M μ α β δ p x =
      ∑ i, (p * (α - β * p) * δ * (∑ j, v i j) ^ 2 +
          p * δ * (1 - δ) * (lam i + μ) * (∑ j, v i j) * (∑ j, v i j * x j)) /
        ((1 - δ) * (1 - δ * (lam i + μ))) := by
  have h := NSPAux.lemma1 M μ δ α β hM hδ hA v lam hv p (fixedPriceTraj M μ α β p x)
    (fun _ => rfl)
  exact ⟨h.summable, h.tsum_eq⟩
