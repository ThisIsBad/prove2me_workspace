import Mathlib
import Definitions.Def_NetServicePricing_adjusted
import Definitions.Def_NetServicePricing_Assumption1
import Definitions.Def_NetServicePricing_fixedPriceTraj
import Definitions.Def_NetServicePricing_consumption
import Definitions.Def_NetServicePricing_IsNetwork
import Definitions.Def_NetServicePricing_averageDegree
import Definitions.Def_NetServicePricing_completeNetwork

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

/-- **Walk inequality** for a symmetric nonnegative matrix. -/
lemma walk {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hs : A.IsSymm) (hA : ∀ i j, 0 ≤ A i j)
    (k : ℕ) : (n : ℝ) * ((∑ i, ∑ j, A i j) / n) ^ k ≤ ∑ i, fw A k i := by
  cases k with
  | zero => simp [fw]
  | succ k =>
  set d : Fin n → ℝ := fun i => ∑ j, A i j with hd
  set S : ℝ := ∑ i, d i with hS
  have hd0 : ∀ i, 0 ≤ d i := fun i => Finset.sum_nonneg fun j _ => hA i j
  have hsym : ∀ i j, A i j = A j i := fun i j => (hs.apply i j).symm
  have hswap : ∀ g : Fin n → ℝ, ∑ i, ∑ j, A i j * g j = ∑ j, d j * g j := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hsym i j
  have hlast : ∑ i, fw A (k + 1) i = ∑ j, d j * fw A k j := hswap (fw A k)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hd0 i
  rcases hS0.eq_or_lt with h0 | hSpos
  · change (n : ℝ) * (S / n) ^ (k + 1) ≤ _
    rw [← h0]
    simpa using Finset.sum_nonneg fun i _ => fw_nonneg hA (k + 1) i
  have hn : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [hS] at hSpos
    · exact_mod_cast h
  have hpos : ∀ m i, 0 < d i → 0 < fw A m i := by
    intro m
    induction m with
    | zero => intro i _; simp [fw]
    | succ m ih =>
      intro i hi
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt
        (s := Finset.univ) (f := fun _ : Fin n => (0 : ℝ)) (g := fun j => A i j)
        (by simpa using hi)
      have hdj : 0 < d j := lt_of_lt_of_le (hsym i j ▸ hj)
        (Finset.single_le_sum (f := fun i' => A j i') (fun i' _ => hA j i') (Finset.mem_univ i))
      exact Finset.sum_pos' (fun j' _ => mul_nonneg (hA i j') (fw_nonneg hA m j'))
        ⟨j, Finset.mem_univ j, mul_pos hj (ih j hdj)⟩
  set E : ℝ := ∑ i, d i * Real.log (d i) with hE
  have hstep : ∀ m, ∑ i, d i * Real.log (fw A m i) + E
      ≤ ∑ i, d i * Real.log (fw A (m + 1) i) := by
    intro m
    rw [← hswap (fun j => Real.log (fw A m j)), hE, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hd0 i).eq_or_lt with hi | hi
    · have hz : ∀ j, A i j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hA i j)).1 hi.symm j (Finset.mem_univ j)
      rw [← hi]
      simp [hz]
    · have hfi := hpos (m + 1) i hi
      set c : ℝ := fw A (m + 1) i / d i with hc
      have hcpos : 0 < c := div_pos hfi hi
      have hlogc : Real.log c = Real.log (fw A (m + 1) i) - Real.log (d i) :=
        Real.log_div hfi.ne' hi.ne'
      have h1 : ∑ j, A i j * Real.log (fw A m j)
          ≤ ∑ j, (A i j * fw A m j * c⁻¹ + A i j * (Real.log c - 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases (hA i j).eq_or_lt with hj | hj
        · rw [← hj]; simp
        · have hdj : 0 < d j := lt_of_lt_of_le (hsym i j ▸ hj)
            (Finset.single_le_sum (f := fun i' => A j i') (fun i' _ => hA j i')
              (Finset.mem_univ i))
          have hfj := hpos m j hdj
          have h2 := Real.log_le_sub_one_of_pos (div_pos hfj hcpos)
          rw [Real.log_div hfj.ne' hcpos.ne', div_eq_mul_inv] at h2
          nlinarith
      have h3 : ∑ j, (A i j * fw A m j * c⁻¹ + A i j * (Real.log c - 1))
          = fw A (m + 1) i * c⁻¹ + d i * (Real.log c - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        rfl
      have h4 : fw A (m + 1) i * c⁻¹ = d i := by
        rw [hc]; field_simp
      rw [h3, h4, hlogc] at h1
      linarith
  have hL : ∀ m : ℕ, (m : ℝ) * E ≤ ∑ i, d i * Real.log (fw A m i) := by
    intro m
    induction m with
    | zero => simp [fw]
    | succ m ih => push_cast; linarith [hstep m]
  set r : ℝ := S / n with hr
  have hrpos : 0 < r := div_pos hSpos hn
  have hent : S * Real.log r ≤ E := by
    have h1 : ∑ i, (d i * Real.log r + d i - r) ≤ E := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (hd0 i).eq_or_lt with hi | hi
      · rw [← hi]; simp; exact hrpos.le
      · have h2 := Real.log_le_sub_one_of_pos (div_pos hrpos hi)
        rw [Real.log_div hrpos.ne' hi.ne'] at h2
        have h3 : d i * (r / d i) = r := by field_simp
        nlinarith
    have h2 : ∑ i, (d i * Real.log r + d i - r) = S * Real.log r := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      have : (n : ℝ) * r = S := by rw [hr]; field_simp
      simp [← hS, this]
    linarith
  set G : ℝ := (∑ i, d i * Real.log (fw A k i)) / S with hG
  have hGS : S * G = ∑ i, d i * Real.log (fw A k i) := by rw [hG]; field_simp
  have hfin : S * Real.exp G ≤ ∑ j, d j * fw A k j := by
    have h1 : ∑ i, Real.exp G * (d i + d i * Real.log (fw A k i) - d i * G)
        ≤ ∑ j, d j * fw A k j := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (hd0 i).eq_or_lt with hi | hi
      · rw [← hi]; simp
      · have hf := hpos k i hi
        have h2 := Real.add_one_le_exp (Real.log (fw A k i) - G)
        have h3 : fw A k i = Real.exp G * Real.exp (Real.log (fw A k i) - G) := by
          rw [← Real.exp_add, add_sub_cancel, Real.exp_log hf]
        calc _ = d i * (Real.exp G * (Real.log (fw A k i) - G + 1)) := by ring
          _ ≤ d i * (Real.exp G * Real.exp (Real.log (fw A k i) - G)) := by gcongr
          _ = _ := by rw [← h3]
    have h2 : ∑ i, Real.exp G * (d i + d i * Real.log (fw A k i) - d i * G)
        = S * Real.exp G := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← hGS, ← hS]
      ring
    linarith
  have hGr : r ^ k ≤ Real.exp G := by
    rw [← Real.exp_log (pow_pos hrpos k), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have h1 : S * ((k : ℝ) * Real.log r) ≤ S * G := by
      rw [hGS]
      refine le_trans ?_ (hL k)
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    exact le_of_mul_le_mul_left h1 hSpos
  rw [hlast]
  calc (n : ℝ) * r ^ (k + 1) = S * r ^ k := by
        have : (n : ℝ) * r = S := by rw [hr]; field_simp
        rw [pow_succ, ← this]; ring
    _ ≤ S * Real.exp G := by gcongr
    _ ≤ _ := hfin

lemma walk_eig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNetwork M)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (k : ℕ) :
    (n : ℝ) * averageDegree M ^ k ≤ ∑ i, lam i ^ k * (∑ j, v i j) ^ 2 := by
  rw [← sum_fw hM.1 v hv]
  exact walk hM.1 hM.2.1 k

lemma reg_eig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {D : ℝ}
    (hD : ∀ i, ∑ j, M i j = D)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) (k : ℕ) :
    ∑ i, lam i ^ k * (∑ j, v i j) ^ 2 = (n : ℝ) * D ^ k := by
  rw [← sum_fw hM v hv]
  have : ∀ i, fw M k i = D ^ k := by
    induction k with
    | zero => intro i; simp [fw]
    | succ k ih =>
      intro i
      change ∑ j, M i j * fw M k j = _
      simp only [ih, ← Finset.sum_mul, hD]
      ring
  simp [this]

end NSPAux

theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsNetwork M) (D : ℝ)
    (hD : averageDegree M = D)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i))
    (vC : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lamC : Fin n → ℝ)
    (hvC : ∀ i, completeNetwork n D *ᵥ ⇑(vC i) = lamC i • ⇑(vC i)) (k : ℕ) :
    ∑ i, lamC i ^ k * (∑ j, vC i j) ^ 2 ≤ ∑ i, lam i ^ k * (∑ j, v i j) ^ 2 ∧
      ∑ i, lamC i ^ k * (∑ j, vC i j) ^ 2 = (n : ℝ) * D ^ k := by
  subst hD
  have hC : ∑ i, lamC i ^ k * (∑ j, vC i j) ^ 2 = (n : ℝ) * averageDegree M ^ k := by
    refine NSPAux.reg_eig ?_ ?_ vC hvC k
    · refine Matrix.IsSymm.ext fun i j => ?_
      simp only [completeNetwork, eq_comm]
    · intro i
      have h1 : ∑ j, completeNetwork n (averageDegree M) i j
          = ((n : ℝ) - 1) * (averageDegree M / ((n : ℝ) - 1)) := by
        simp only [completeNetwork]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have : (Finset.univ.filter fun j : Fin n => ¬ i = j) = Finset.univ.erase i := by
          ext j; simp [eq_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, Nat.cast_sub (by have := i.2; omega)]
        simp
      rw [h1]
      by_cases hn : (n : ℝ) - 1 = 0
      · have hn1 : n = 1 := by
          have : (n : ℝ) = 1 := by linarith
          exact_mod_cast this
        subst hn1
        simp [averageDegree, weightedDegree, hM.2.2]
      · field_simp
  exact ⟨hC ▸ NSPAux.walk_eig hM v hv k, hC⟩
