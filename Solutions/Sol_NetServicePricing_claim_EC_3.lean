import Mathlib
import Definitions.Def_NetServicePricing_adjusted
import Definitions.Def_NetServicePricing_fixedPriceTraj
import Definitions.Def_NetServicePricing_consumption
import Definitions.Def_NetServicePricing_IsNetwork
import Definitions.Def_NetServicePricing_Assumption1
import Definitions.Def_NetServicePricing_revenue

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

lemma cons_free {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {μ δ α β : ℝ}
    (hM : M.IsSymm) (hA : Assumption1 M μ δ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (τ : ℕ) (p : ℝ) (i : Fin n) (t : ℕ) (ht : t ≤ τ) :
    ip v i (consumption M μ α β τ p t)
      = α * (∑ j, v i j) * (1 - (lam i + μ) ^ t) / (1 - (lam i + μ)) := by
  have hl : 1 - (lam i + μ) ≠ 0 := by linarith [(eig_bd hA v hv i).2]
  induction t with
  | zero => simp [consumption, ip]
  | succ t ih =>
    rw [consumption, ip_step hM v hv, ih (by omega), if_pos ht]
    field_simp; ring

lemma lemmaEC1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ δ α β : ℝ)
    (hM : IsNetwork M) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hA : Assumption1 M μ δ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (τ : ℕ) (p : ℝ) :
    HasSum (fun t : ℕ => δ ^ (τ + t + 1) * p * ∑ i, consumption M μ α β τ p (τ + t + 1) i)
      ((∑ i, p * (α - β * p) * δ ^ (τ + 1) * (∑ j, v i j) ^ 2 /
          ((1 - δ) * (1 - δ * (lam i + μ)))) +
        α * ∑ i, δ ^ (τ + 1) * (lam i + μ) * p * (1 - (lam i + μ) ^ τ) * (∑ j, v i j) ^ 2 /
          ((1 - δ * (lam i + μ)) * (1 - (lam i + μ)))) := by
  have h := (lemma1 M μ δ α β hM hδ hA v lam hv p (fun t => consumption M μ α β τ p (τ + t))
    (fun t => by
      change consumption M μ α β τ p ((τ + t) + 1) = _
      rw [consumption, if_neg (by omega)])).mul_left (δ ^ τ)
  refine hs_congr h (fun t => ?_) ?_
  · change _ = δ ^ τ * (δ ^ (t + 1) * p * ∑ j, consumption M μ α β τ p (τ + t + 1) j)
    ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ∑ j, v i j * consumption M μ α β τ p (τ + 0) j
        = α * (∑ j, v i j) * (1 - (lam i + μ) ^ τ) / (1 - (lam i + μ)) :=
      cons_free hM.1 hA v hv τ p i τ le_rfl
    simp only [h3]
    have hl := eig_bd hA v hv i
    have h4 : 1 - (lam i + μ) ≠ 0 := by linarith [hl.2]
    have h5 : 1 - δ ≠ 0 := by linarith [hδ.2]
    have h6 : 1 - δ * (lam i + μ) ≠ 0 := by
      have := hδ.1; have := hδ.2; nlinarith [hl.1, hl.2]
    field_simp
    ring

/-- iterates of a matrix on the all-ones vector -/
def fw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Fin n → ℝ
  | 0 => 1
  | k + 1 => A *ᵥ fw A k

lemma fw_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∀ i, 0 ≤ fw A k i := by
  induction k with
  | zero => intro i; simp [fw]
  | succ k ih =>
    intro i
    change 0 ≤ ∑ j, A i j * fw A k j
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (ih j)

lemma sum_fw {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {l : Fin n → ℝ}
    (hv : ∀ i, A *ᵥ ⇑(v i) = l i • ⇑(v i)) (k : ℕ) :
    ∑ j, fw A k j = ∑ i, l i ^ k * (∑ j, v i j) ^ 2 := by
  have h : ∀ i, ip v i (fw A k) = l i ^ k * ∑ j, v i j := by
    intro i
    induction k with
    | zero => simp [fw, ip_one]
    | succ k ih => rw [fw, ip_mulVec hA v hv, ih]; ring
  rw [sum_eq v]
  exact Finset.sum_congr rfl fun i _ => by rw [h]; ring

open Polynomial in
/-- the consumption polynomial -/
noncomputable def cpoly (c : ℕ → ℝ) (ν : ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | t + 1 => C (c (t + 1)) + (X + C ν) * cpoly c ν t

lemma cpoly_nonneg {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) {ν : ℝ} (hν : 0 ≤ ν) (t : ℕ) :
    ∀ k, 0 ≤ (cpoly c ν t).coeff k := by
  induction t with
  | zero => intro k; simp [cpoly]
  | succ t ih =>
    intro k
    rw [cpoly, add_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C]
    have h1 : 0 ≤ (Polynomial.X * cpoly c ν t).coeff k := by
      cases k with
      | zero => simp
      | succ k => rw [Polynomial.coeff_X_mul]; exact ih k
    have h2 := mul_nonneg hν (ih k)
    have h3 : 0 ≤ (if k = 0 then c (t + 1) else 0) := by split_ifs <;> [exact hc _; exact le_rfl]
    linarith

/-- resummation of a nonnegative double series -/
lemma resum {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t) {P : ℕ → Polynomial ℝ}
    (hP : ∀ t k, 0 ≤ (P t).coeff k) {W : ℕ → ℝ} (hW : ∀ k, 0 ≤ W k) {R : ℝ}
    (h : HasSum (fun t => u t * ∑ k ∈ (P t).support, (P t).coeff k * W k) R) :
    HasSum (fun k => (∑' t, u t * (P t).coeff k) * W k) R := by
  let F : ℕ × ℕ → ℝ := fun q => u q.1 * (P q.1).coeff q.2 * W q.2
  have hF : ∀ q, 0 ≤ F q := fun q => mul_nonneg (mul_nonneg (hu _) (hP _ _)) (hW _)
  have hrow : ∀ t, HasSum (fun k => F (t, k))
      (u t * ∑ k ∈ (P t).support, (P t).coeff k * W k) := by
    intro t
    rw [Finset.mul_sum]
    have hz : ∀ k ∉ (P t).support, F (t, k) = 0 := by
      intro k hk
      simp [F, Polynomial.notMem_support_iff.1 hk]
    have : HasSum (fun k => F (t, k)) (∑ k ∈ (P t).support, F (t, k)) :=
      hasSum_sum_of_ne_finset_zero hz
    refine hs_congr this (fun _ => rfl) ?_
    exact Finset.sum_congr rfl fun k _ => by simp only [F]; ring
  have hsum : Summable F := by
    rw [summable_prod_of_nonneg hF]
    refine ⟨fun t => (hrow t).summable, ?_⟩
    simp only [fun t => (hrow t).tsum_eq]
    exact h.summable
  have hval : HasSum F R := by
    have h1 := hsum.hasSum.prod_fiberwise hrow
    rw [h.unique h1]
    exact hsum.hasSum
  have hswap : HasSum (fun q : ℕ × ℕ => F q.swap) R := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hval
  have h2 := hswap.prod_fiberwise fun k => (hswap.summable.prod_factor k).hasSum
  refine hs_congr h2 (fun k => ?_) rfl
  rw [← tsum_mul_right]
  rfl

lemma cons_poly {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {μ α β : ℝ} (hM : M.IsSymm)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (τ : ℕ) (p : ℝ) {l : Fin n → ℝ} {ν : ℝ}
    (hl : ∀ i, l i + ν = lam i + μ) (t : ℕ) :
    ∑ j, consumption M μ α β τ p t j
      = ∑ k ∈ (cpoly (fun s => α - β * (if s ≤ τ then 0 else p)) ν t).support,
          (cpoly (fun s => α - β * (if s ≤ τ then 0 else p)) ν t).coeff k
            * ∑ i, l i ^ k * (∑ j, v i j) ^ 2 := by
  have h : ∀ i, ip v i (consumption M μ α β τ p t)
      = (cpoly (fun s => α - β * (if s ≤ τ then 0 else p)) ν t).eval (l i) * ∑ j, v i j := by
    intro i
    induction t with
    | zero => simp [consumption, cpoly, ip]
    | succ t ih =>
      rw [consumption, ip_step hM v hv, ih, cpoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        hl]
      ring
  rw [sum_eq v]
  generalize cpoly (fun s => α - β * (if s ≤ τ then 0 else p)) ν t = Q at h ⊢
  have h1 : ∀ i, (∑ j, v i j) * ip v i (consumption M μ α β τ p t)
      = ∑ k ∈ Q.support, Q.coeff k * (l i ^ k * (∑ j, v i j) ^ 2) := by
    intro i
    have e : ∀ s : ℝ, s * ((∑ k ∈ Q.support, Q.coeff k * l i ^ k) * s)
        = ∑ k ∈ Q.support, Q.coeff k * (l i ^ k * s ^ 2) := by
      intro s
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h, Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact e _
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]

/-- the coefficient sequence -/
noncomputable def cf (α β δ : ℝ) (τ : ℕ) (p ν : ℝ) (k : ℕ) : ℝ :=
  ∑' t : ℕ, (δ ^ (τ + t + 1) * p) *
    (cpoly (fun s => α - β * (if s ≤ τ then 0 else p)) ν (τ + t + 1)).coeff k

lemma c_nonneg {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : p ∈ Set.Icc (0 : ℝ) (α / β))
    (τ s : ℕ) : 0 ≤ α - β * (if s ≤ τ then 0 else p) := by
  have := (le_div_iff₀ hβ).1 hp.2
  split_ifs <;> nlinarith

lemma cf_nonneg {α β δ p ν : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (hβ : 0 < β)
    (hp : p ∈ Set.Icc (0 : ℝ) (α / β)) (hν : 0 ≤ ν) (τ k : ℕ) : 0 ≤ cf α β δ τ p ν k :=
  tsum_nonneg fun t => mul_nonneg (mul_nonneg (pow_nonneg hδ.1.le _) hp.1)
    (cpoly_nonneg (c_nonneg hα hβ hp τ) hν _ k)

lemma cf_hasSum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {μ δ α β p : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (hβ : 0 < β)
    (hp : p ∈ Set.Icc (0 : ℝ) (α / β)) (τ : ℕ)
    (hM : IsNetwork M) (hA : Assumption1 M μ δ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) {l : Fin n → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (hl : ∀ i, l i + ν = lam i + μ) (hW : ∀ k, 0 ≤ ∑ i, l i ^ k * (∑ j, v i j) ^ 2) :
    HasSum (fun k : ℕ => cf α β δ τ p ν k * ∑ i, l i ^ k * (∑ j, v i j) ^ 2)
      (revenue M μ α β δ τ p) := by
  refine resum (fun t => mul_nonneg (pow_nonneg hδ.1.le _) hp.1)
    (fun t k => cpoly_nonneg (c_nonneg hα hβ hp τ) hν _ k) hW ?_
  simp only [← cons_poly hM.1 v hv τ p hl]
  exact (lemmaEC1 M μ δ α β hM hδ hA v lam hv τ p).summable.hasSum

end NSPAux

theorem solution (μ δ α β : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) (α / β)) :
    ∃ a b : ℕ → ℝ, (∀ k, 0 ≤ a k ∧ 0 ≤ b k) ∧
      ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), IsNetwork M → Assumption1 M μ δ →
        ∀ (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
          (∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) →
          HasSum (fun k : ℕ => a k * ∑ i, (lam i + μ) ^ k * (∑ j, v i j) ^ 2)
              (revenue M μ α β δ τ p) ∧
            HasSum (fun k : ℕ => b k * ∑ i, lam i ^ k * (∑ j, v i j) ^ 2)
              (revenue M μ α β δ τ p) := by
  refine ⟨NSPAux.cf α β δ τ p 0, NSPAux.cf α β δ τ p μ, fun k =>
    ⟨NSPAux.cf_nonneg hδ hα hβ hp le_rfl τ k, NSPAux.cf_nonneg hδ hα hβ hp hμ.1 τ k⟩, ?_⟩
  intro n M hM hA v lam hv
  constructor
  · refine NSPAux.cf_hasSum hδ hα hβ hp τ hM hA v hv le_rfl (fun i => by simp) fun k => ?_
    have hs : (adjusted M μ).IsSymm := by
      refine Matrix.IsSymm.ext fun i j => ?_
      simp [adjusted, hM.1.apply i j, Matrix.one_apply, eq_comm]
    have hn : ∀ i j, 0 ≤ adjusted M μ i j := by
      intro i j
      have h1 := hM.2.1 i j
      have h2 : (0 : ℝ) ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
        rw [Matrix.one_apply]; split_ifs <;> norm_num
      have := mul_nonneg hμ.1 h2
      simpa [adjusted] using add_nonneg h1 this
    rw [← NSPAux.sum_fw (A := adjusted M μ) hs v (fun i => by
      rw [adjusted, Matrix.add_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul])]
    exact Finset.sum_nonneg fun i _ => NSPAux.fw_nonneg hn k i
  · refine NSPAux.cf_hasSum hδ hα hβ hp τ hM hA v hv hμ.1 (fun i => rfl) fun k => ?_
    rw [← NSPAux.sum_fw hM.1 v hv]
    exact Finset.sum_nonneg fun i _ => NSPAux.fw_nonneg hM.2.1 k i
