import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_PathExperiment
import Definitions.Def_QCopyMono_PathObservables
import Definitions.Def_QCopyMono_ObsLaw
import Definitions.Def_QCopyMono_ViolatedEdge

section

open QAlgorithms QCopyMono Matrix MeasureTheory

namespace Pth

section spectral
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem obs_integral (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ ι) (g : ℝ → ℝ) :
    ∫ u, g u ∂(obsLaw A hA ψ) =
      ∑ i, ‖inner ℂ (hA.eigenvectorBasis i) ψ‖ ^ 2 * g (hA.eigenvalues i) := by
  unfold obsLaw
  rw [integral_finset_sum_measure]
  · apply Finset.sum_congr rfl; intro i _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem eig_inner (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (i : ι) (φ : ι → ℂ) :
    inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 (A *ᵥ φ)) =
      (hA.eigenvalues i : ℂ) * inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 φ) := by
  have h := congrArg star (hA.mulVec_eigenvectorBasis i)
  rw [star_mulVec, hA.eq] at h
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm _ (star _), dotProduct_mulVec, h, star_smul, smul_dotProduct]
  simp

theorem mean_eq (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (φ : ι → ℂ) :
    ((∫ u, u ∂(obsLaw A hA (WithLp.toLp 2 φ)) : ℝ) : ℂ) = star φ ⬝ᵥ (A *ᵥ φ) := by
  have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 φ) (WithLp.toLp 2 (A *ᵥ φ))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  refine Eq.trans ?_ h
  rw [obs_integral A hA _ (fun u => u)]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [eig_inner, ← inner_conj_symm (WithLp.toLp 2 φ), ← Complex.conj_mul']
  ring

theorem second_eq (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (φ : ι → ℂ) :
    ((∫ u, u ^ 2 ∂(obsLaw A hA (WithLp.toLp 2 φ)) : ℝ) : ℂ) = star (A *ᵥ φ) ⬝ᵥ (A *ᵥ φ) := by
  have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 (A *ᵥ φ)) (WithLp.toLp 2 (A *ᵥ φ))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  refine Eq.trans ?_ h
  rw [obs_integral A hA _ (fun u => u ^ 2)]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [← inner_conj_symm (WithLp.toLp 2 (A *ᵥ φ)), eig_inner, ← Complex.conj_mul']
  simp only [map_mul, Complex.conj_ofReal]
  ring

theorem total_eq (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (φ : ι → ℂ) :
    ((∫ _u, (1 : ℝ) ∂(obsLaw A hA (WithLp.toLp 2 φ)) : ℝ) : ℂ) = star φ ⬝ᵥ φ := by
  have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 φ) (WithLp.toLp 2 φ)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  refine Eq.trans ?_ h
  rw [obs_integral A hA _ (fun _ => 1)]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [← inner_conj_symm (WithLp.toLp 2 φ), ← Complex.conj_mul']
  ring
end spectral

section moves
variable {n : ℕ}

theorem hw_ones (x : Qubits n) : hammingWeight x = (ones x).card := rfl

theorem card_zeros (x : Qubits n) : (zeros x).card = n - hammingWeight x := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => x i = true)
  simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at h
  unfold zeros hammingWeight; omega

theorem hw_le (x : Qubits n) : hammingWeight x ≤ n := by
  have := Finset.card_le_univ (ones x); simpa [hw_ones] using this

theorem le_iff (x y : Qubits n) : x ≤ y ↔ ∀ i, x i = true → y i = true := by
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · exact Bool.le_iff_imp.1 (h i) hi
  · exact Bool.le_iff_imp.2 (h i)

def diff (x y : Qubits n) : Finset (Fin n) := Finset.univ.filter fun i => x i = false ∧ y i = true

theorem card_diff {x y : Qubits n} (h : x ≤ y) :
    hammingWeight y = hammingWeight x + (diff x y).card := by
  rw [hw_ones, hw_ones, ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    have := (le_iff x y).1 h i
    simp only [ones, diff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    revert this; cases x i <;> cases y i <;> simp
  · rw [Finset.disjoint_left]; intro i; simp only [ones, diff, Finset.mem_filter]
    rintro ⟨_, h1⟩ ⟨_, h2, _⟩; rw [h1] at h2; exact absurd h2 (by decide)

theorem le_setOnes (x : Qubits n) (S) : x ≤ setOnes x S := by
  rw [le_iff]; intro i hi; simp [setOnes, hi]

theorem setZeros_le (x : Qubits n) (S) : setZeros x S ≤ x := by
  rw [le_iff]; intro i hi; simp [setZeros] at hi; exact hi.2

theorem diff_setOnes (x : Qubits n) {S} (h : S ⊆ zeros x) : diff x (setOnes x S) = S := by
  ext i
  have := @h i
  simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and] at this
  simp only [diff, setOnes, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ S
  · simp [hi, this hi]
  · simp [hi]

theorem diff_setZeros (x : Qubits n) {S} (h : S ⊆ ones x) : diff (setZeros x S) x = S := by
  ext i
  have := @h i
  simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and] at this
  simp only [diff, setZeros, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ S
  · simp [hi, this hi]
  · simp [hi]

theorem setOnes_diff {x y : Qubits n} (h : x ≤ y) : setOnes x (diff x y) = y := by
  ext i; have := (le_iff x y).1 h i
  simp only [setOnes, diff, Finset.mem_filter, Finset.mem_univ, true_and]
  revert this; cases x i <;> cases y i <;> simp

theorem setZeros_diff {x y : Qubits n} (h : y ≤ x) : setZeros x (diff y x) = y := by
  ext i; have := (le_iff y x).1 h i
  simp only [setZeros, diff, Finset.mem_filter, Finset.mem_univ, true_and]
  revert this; cases x i <;> cases y i <;> simp

open Classical in
theorem up_sum (x : Qubits n) (t : ℕ) (φ : Qubits n → ℝ) :
    ∑ S ∈ (zeros x).powersetCard t, φ (setOnes x S) =
      ∑ y, if x ≤ y ∧ hammingWeight y = hammingWeight x + t then φ y else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun S _ => setOnes x S) (fun y _ => diff x y) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_setOnes _ _, by rw [card_diff (le_setOnes x S), diff_setOnes x hS.1, hS.2]⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Finset.mem_powersetCard]
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [diff, zeros, Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩
    · have := card_diff hy.1; omega
  · intro S hS; rw [Finset.mem_powersetCard] at hS; exact diff_setOnes x hS.1
  · intro y hy; simp only [Finset.mem_filter] at hy; exact setOnes_diff hy.2.1
  · intros; rfl

open Classical in
theorem down_sum (x : Qubits n) (t : ℕ) (φ : Qubits n → ℝ) :
    ∑ S ∈ (ones x).powersetCard t, φ (setZeros x S) =
      ∑ y, if y ≤ x ∧ hammingWeight x = hammingWeight y + t then φ y else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun S _ => setZeros x S) (fun y _ => diff y x) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨setZeros_le _ _, by
      have := card_diff (setZeros_le x S); rw [diff_setZeros x hS.1, hS.2] at this; exact this⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Finset.mem_powersetCard]
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [diff, ones, Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2⟩
    · have := card_diff hy.1; omega
  · intro S hS; rw [Finset.mem_powersetCard] at hS; exact diff_setZeros x hS.1
  · intro y hy; simp only [Finset.mem_filter] at hy; exact setZeros_diff hy.2.1
  · intros; rfl

/-- indicator -/
noncomputable def b01 (b : Bool) : ℝ := if b = true then 1 else 0

open Classical in
theorem up_eq (ε : ℝ) (t : ℕ) (f : Qubits n → Bool) (x : Qubits n) :
    upSucc ε t f x = ∑ y, if PathPair ε t x y then
      (((n - hammingWeight x).choose t : ℕ) : ℝ)⁻¹ * (b01 (f x) * (1 - b01 (f y))) else 0 := by
  classical
  unfold upSucc
  rw [up_sum x t (fun y => (((zeros x).card.choose t : ℕ) : ℝ)⁻¹ *
    (if InBand ε x ∧ InBand ε y ∧ f x = true ∧ f y = false then 1 else 0)), card_zeros]
  apply Finset.sum_congr rfl; intro y _
  unfold PathPair b01
  by_cases h1 : InBand ε x <;> by_cases h2 : InBand ε y <;> by_cases h3 : x ≤ y <;>
    by_cases h4 : hammingWeight y = hammingWeight x + t <;> cases f x <;> cases f y <;>
    simp [h1, h2, h3, h4]

open Classical in
theorem down_eq (ε : ℝ) (t : ℕ) (f : Qubits n → Bool) (x : Qubits n) :
    downSucc ε t f x = ∑ y, if PathPair ε t y x then
      (((hammingWeight x).choose t : ℕ) : ℝ)⁻¹ * (b01 (f y) * (1 - b01 (f x))) else 0 := by
  classical
  unfold downSucc
  rw [down_sum x t (fun y => (((ones x).card.choose t : ℕ) : ℝ)⁻¹ *
    (if InBand ε x ∧ InBand ε y ∧ f x = false ∧ f y = true then 1 else 0)), ← hw_ones]
  apply Finset.sum_congr rfl; intro y _
  unfold PathPair b01
  by_cases h1 : InBand ε x <;> by_cases h2 : InBand ε y <;> by_cases h3 : y ≤ x <;>
    by_cases h4 : hammingWeight x = hammingWeight y + t <;> cases f x <;> cases f y <;>
    simp [h1, h2, h3, h4]

theorem eq16 (ε : ℝ) (t : ℕ) (f : Qubits n → Bool) :
    pathProb ε t f = (∑ x : Qubits n, ∑ y : Qubits n, kappa ε t x y *
      (b01 (f x) * (1 - b01 (f y)))) / 2 ^ n := by
  classical
  unfold pathProb
  congr 1
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp only [up_eq, down_eq]
  rw [Finset.sum_comm (f := fun x y => if PathPair ε t y x then
      (((hammingWeight x).choose t : ℕ) : ℝ)⁻¹ * (b01 (f y) * (1 - b01 (f x))) else 0),
    ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro y _
  unfold kappa
  split_ifs <;> ring

theorem km_eq (c : Bool) : ketMinus c = ((sgn c * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  cases c <;> simp [ketMinus, sgn]

theorem fn_sum (f : Qubits n → Bool) (φ : X n → ℂ) :
    ∑ a, φ a * fnState f a = ∑ x, φ (x, f x) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  simp only [fnState, Fintype.sum_bool]
  cases f x <;> simp

theorem xi_dot (x y : Qubits n) (f : Qubits n → Bool) :
    star (xi x y) ⬝ᵥ fnState f =
      (((sgn (f x) - sgn (f y)) / 2 * (Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [dotProduct, fn_sum]
  have : ∀ z, star (xi x y) (z, f z) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      (((((if z = x then 1 else 0) - (if z = y then 1 else 0)) * (sgn (f z) / 2)) *
        (Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
    intro z
    have h3 : xi x y (z, f z) =
        ((((if z = x then 1 else 0) - (if z = y then 1 else 0)) * (sgn (f z) / 2) : ℝ) : ℂ) := by
      unfold xi
      simp only [km_eq]
      have : ∀ r : ℝ, r * (sgn (f z) / 2) = r / Real.sqrt 2 * (sgn (f z) * (Real.sqrt 2)⁻¹) := by
        intro r; field_simp; rw [sq, hs]
      rw [this]; push_cast [apply_ite]; rfl
    rw [Pi.star_apply, h3, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  simp only [this]
  rw [← Complex.ofReal_sum, ← Finset.sum_mul]
  congr 2
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem xi_prob (x y : Qubits n) (f : Qubits n → Bool) :
    Complex.normSq (star (xi x y) ⬝ᵥ fnState f) = (if f x ≠ f y then 1 else 0) / 2 ^ n := by
  rw [xi_dot, Complex.normSq_ofReal]
  have : (Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ = 1 / 2 ^ n := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  calc _ = ((sgn (f x) - sgn (f y)) / 2) ^ 2 * ((Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹) := by ring
    _ = _ := by
      rw [this]; cases f x <;> cases f y <;> norm_num [sgn]

theorem Q_mulVec (ε : ℝ) (t : ℕ) (φ : X n → ℂ) (a : X n) :
    (pathQ n ε t *ᵥ φ) a = ∑ x, ∑ y, (kappa ε t x y : ℂ) * xi x y a * (star (xi x y) ⬝ᵥ φ) := by
  simp only [mulVec, dotProduct, pathQ, Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem Q_form (ε : ℝ) (t : ℕ) (φ : X n → ℂ) :
    star φ ⬝ᵥ (pathQ n ε t *ᵥ φ) =
      ((∑ x, ∑ y, kappa ε t x y * Complex.normSq (star (xi x y) ⬝ᵥ φ) : ℝ) : ℂ) := by
  rw [dotProduct]
  simp only [Q_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  have h : star (star (xi x y) ⬝ᵥ φ) = star φ ⬝ᵥ xi x y := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  have h' : star φ ⬝ᵥ xi x y = ∑ a, star φ a * xi x y a := rfl
  rw [← Complex.mul_conj, ← Complex.star_def, h, h', Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Pi.star_apply]; ring

theorem eq19 (ε : ℝ) (t : ℕ) (f : Qubits n → Bool) :
    star (fnState f) ⬝ᵥ (pathQ n ε t *ᵥ fnState f) = ((qd ε t f : ℝ) : ℂ) := by
  rw [Q_form]
  congr 1
  unfold qd
  simp only [xi_prob, Finset.sum_div, mul_div_assoc]

theorem h_sum (ε : ℝ) (t : ℕ) : ∑ x : Qubits n, hFun ε t x = 0 := by
  unfold hFun
  rw [Finset.sum_sub_distrib, Finset.sum_comm, sub_self]

theorem h_mul (ε : ℝ) (t : ℕ) (g : Qubits n → ℝ) :
    ∑ x, hFun ε t x * g x = ∑ x, ∑ y, kappa ε t x y * (g x - g y) := by
  unfold hFun
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

theorem HZ_form (ε : ℝ) (t : ℕ) (f : Qubits n → Bool) :
    star (fnState f) ⬝ᵥ (pathHZ n ε t *ᵥ fnState f) =
      (((∑ x : Qubits n, hFun ε t x * (1 - 2 * b01 (f x))) / 2 ^ n : ℝ) : ℂ) := by
  have h1 : ∀ a, (pathHZ n ε t *ᵥ fnState f) a =
      ((hFun ε t a.1 * (if a.2 then -1 else 1) : ℝ) : ℂ) * fnState f a := by
    intro a; rw [pathHZ, mulVec_diagonal]
  rw [dotProduct]
  simp only [h1, ← mul_assoc]
  rw [fn_sum f (fun a => star (fnState f) a * ((hFun ε t a.1 * (if a.2 then -1 else 1) : ℝ) : ℂ))]
  rw [Finset.sum_div, Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro x _
  have : (Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ = 1 / 2 ^ n := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  have h3 : star (fnState f) (x, f x) = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
    simp [fnState]
  rw [h3, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [div_eq_mul_one_div, ← this]
  cases f x <;> simp [b01] <;> ring

theorem expectation (ε : ℝ) (t : ℕ) (f : Qubits n → Bool) :
    (∫ u, u ∂(obsLaw (pathQ n ε t) (pathQ_isHermitian n ε t) (fnVec f))) / 2 -
      (∫ v, v ∂(obsLaw (pathHZ n ε t) (pathHZ_isHermitian n ε t) (fnVec f))) / 4 =
        pathProb ε t f := by
  have a1 := mean_eq (pathQ n ε t) (pathQ_isHermitian n ε t) (fnState f)
  have a2 := mean_eq (pathHZ n ε t) (pathHZ_isHermitian n ε t) (fnState f)
  rw [eq19] at a1
  rw [HZ_form] at a2
  have b1 := Complex.ofReal_injective a1
  have b2 := Complex.ofReal_injective a2
  unfold fnVec
  rw [b1, b2, eq16, h_mul, qd]
  have key : (∑ x : Qubits n, ∑ y : Qubits n, kappa ε t x y * (if f x ≠ f y then 1 else 0)) / 2 -
      (∑ x : Qubits n, ∑ y : Qubits n, kappa ε t x y * ((1 - 2 * b01 (f x)) - (1 - 2 * b01 (f y)))) / 4 =
      ∑ x : Qubits n, ∑ y : Qubits n, kappa ε t x y * (b01 (f x) * (1 - b01 (f y))) := by
    simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    cases f x <;> cases f y <;> simp [b01] <;> ring
  rw [← key]; ring

end moves
end Pth

end
section

open QAlgorithms QCopyMono

namespace Pth
variable {n : ℕ}

/-! ### Layers of the cube -/

theorem card_layer (n c : ℕ) :
    (Finset.univ.filter fun x : Qubits n => hammingWeight x = c).card = n.choose c := by
  have h := up_sum (fun _ : Fin n => false) c (fun _ => (1 : ℝ))
  have h0 : hammingWeight (fun _ : Fin n => false) = 0 := by simp [hammingWeight]
  have h1 : ∀ y : Qubits n, (fun _ : Fin n => false) ≤ y := fun y => by
    rw [le_iff]; intro i hi; exact absurd hi (by decide)
  have h2 : (zeros (fun _ : Fin n => false)).card = n := by rw [card_zeros, h0]; rfl
  simp only [h0, h1, true_and, zero_add, Finset.sum_const, Finset.card_powersetCard, h2,
    nsmul_eq_mul, mul_one, Finset.sum_boole] at h
  exact_mod_cast h.symm

theorem cb_sq (j : ℕ) : (Nat.centralBinom j) ^ 2 * (2 * j + 1) ≤ 16 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.succ_mul_centralBinom_succ j
    have h2 : (j + 1) ^ 2 * ((Nat.centralBinom (j + 1)) ^ 2 * (2 * (j + 1) + 1)) ≤
        (j + 1) ^ 2 * 16 ^ (j + 1) := by
      calc (j + 1) ^ 2 * ((Nat.centralBinom (j + 1)) ^ 2 * (2 * (j + 1) + 1))
          = ((j + 1) * Nat.centralBinom (j + 1)) ^ 2 * (2 * j + 3) := by ring
        _ = (Nat.centralBinom j ^ 2 * (2 * j + 1)) * (4 * ((2 * j + 1) * (2 * j + 3))) := by
            rw [h]; ring
        _ ≤ 16 ^ j * (4 * (4 * (j + 1) ^ 2)) := by
            apply Nat.mul_le_mul ih; nlinarith
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

theorem mid_sq (m : ℕ) : (m.choose (m / 2)) ^ 2 * (m + 1) ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have h := cb_sq j
    rw [Nat.mul_div_cancel_left j (by norm_num), pow_mul]
    simpa [Nat.centralBinom] using h
  · have h := cb_sq (j + 1)
    have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : Nat.centralBinom (j + 1) = 2 * (2 * j + 1).choose j := by
      rw [Nat.centralBinom, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.choose_succ_succ',
        Nat.choose_symm_half]; ring
    rw [h1]
    rw [h2] at h
    have h3 : (4 : ℕ) ^ (2 * j + 1) * 4 = 16 ^ (j + 1) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul, ← pow_succ]; congr 1
    nlinarith [sq_nonneg ((2 * j + 1).choose j)]

theorem layer_bound (m k : ℕ) : (m.choose k : ℝ) * Real.sqrt (m + 1) ≤ 2 ^ m := by
  have h1 : (m.choose k : ℝ) ≤ m.choose (m / 2) := by exact_mod_cast Nat.choose_le_middle k m
  refine (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, pow_mul]
  norm_num
  exact_mod_cast mid_sq m

theorem hw_flip_false (x : Qubits n) (i : Fin n) (h : x i = false) :
    hammingWeight (QCopyMono.flip x i) = hammingWeight x + 1 := by
  have h1 : ones (QCopyMono.flip x i) = insert i (ones x) := by
    ext j
    simp only [ones, QCopyMono.flip, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Function.update_apply]
    by_cases hj : j = i <;> simp [hj, h]
  rw [hw_ones, h1, Finset.card_insert_of_notMem, hw_ones]
  simp [ones, h]

theorem hw_flip_true (x : Qubits n) (i : Fin n) (h : x i = true) :
    hammingWeight x = hammingWeight (QCopyMono.flip x i) + 1 := by
  have h2 : QCopyMono.flip x i i = false := by simp [QCopyMono.flip, h]
  have h3 : QCopyMono.flip (QCopyMono.flip x i) i = x := by
    ext j; by_cases hj : j = i
    · subst hj; simp [QCopyMono.flip]
    · simp [QCopyMono.flip, hj]
  rw [← hw_flip_false _ i h2, h3]

/-! ### Exponential moment and Hoeffding -/

theorem sum_prod_bool (n : ℕ) (F : Bool → ℝ) :
    ∑ x : Qubits n, ∏ i, F (x i) = (∑ b, F b) ^ n := by
  classical
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) (fun _ b => F b)
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp

theorem exp_hw (x : Qubits n) (s : ℝ) :
    Real.exp (s * (2 * hammingWeight x - n)) = ∏ i, Real.exp (if x i then s else -s) := by
  rw [← Real.exp_sum]; congr 1
  have h1 : ∀ i, (if x i then s else -s) = 2 * s * (if x i = true then 1 else 0) - s := by
    intro i; split_ifs <;> ring
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [hammingWeight]; ring

theorem exp_moment (n : ℕ) (s : ℝ) :
    ∑ x : Qubits n, Real.exp (s * (2 * hammingWeight x - n)) ≤ 2 ^ n * Real.exp (n * s ^ 2 / 2) := by
  simp only [exp_hw]
  rw [sum_prod_bool n (fun b => Real.exp (if b then s else -s))]
  have h : ∑ b : Bool, Real.exp (if b then s else -s) = 2 * Real.cosh s := by
    rw [Real.cosh_eq]; simp; ring
  rw [h, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc Real.cosh s ^ n ≤ (Real.exp (s ^ 2 / 2)) ^ n :=
        pow_le_pow_left₀ (Real.cosh_pos s).le (Real.cosh_le_exp_half_sq s) n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem inBand_iff (ε : ℝ) (x : Qubits n) :
    InBand ε x ↔ 2 * hammingWeight x ≤ n + 2 * bandW ε n ∧ n ≤ 2 * hammingWeight x + 2 * bandW ε n := by
  unfold InBand
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (2 * hammingWeight x : ℝ) ≤ n + 2 * bandW ε n := by linarith
      exact_mod_cast this
    · have : (n : ℝ) ≤ 2 * hammingWeight x + 2 * bandW ε n := by linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : (2 * hammingWeight x : ℝ) ≤ n + 2 * bandW ε n := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ 2 * hammingWeight x + 2 * bandW ε n := by exact_mod_cast h2
    constructor <;> linarith

open Classical in
theorem hoeffding (hn : 1 ≤ n) (ε : ℝ) :
    ((Finset.univ.filter fun x : Qubits n => ¬ InBand ε x).card : ℝ) / 2 ^ n ≤
      2 * Real.exp (-2 * (bandW ε n : ℝ) ^ 2 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set w : ℝ := (bandW ε n : ℝ) with hw
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  set s : ℝ := 2 * w / n with hs
  have hs0 : 0 ≤ s := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h1 : ((Finset.univ.filter fun x : Qubits n => ¬ InBand ε x).card : ℝ) ≤
      ∑ x : Qubits n, Real.exp (-(2 * w * s)) * (Real.exp (s * (2 * hammingWeight x - n)) +
        Real.exp (-s * (2 * hammingWeight x - n))) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum; intro x _
    split_ifs with h
    swap
    · rw [Nat.cast_one, mul_add, ← Real.exp_add, ← Real.exp_add]
      unfold InBand at h
      rw [not_le, lt_abs] at h
      rcases h with h | h
      · have : 1 ≤ Real.exp (-(2 * w * s) + s * (2 * hammingWeight x - n)) := by
          apply Real.one_le_exp
          have : 0 ≤ s * (2 * hammingWeight x - n - 2 * w) := mul_nonneg hs0 (by linarith)
          linarith
        linarith [Real.exp_pos (-(2 * w * s) + -s * (2 * hammingWeight x - n))]
      · have : 1 ≤ Real.exp (-(2 * w * s) + -s * (2 * hammingWeight x - n)) := by
          apply Real.one_le_exp
          have : 0 ≤ s * (n - 2 * hammingWeight x - 2 * w) := mul_nonneg hs0 (by linarith)
          linarith
        linarith [Real.exp_pos (-(2 * w * s) + s * (2 * hammingWeight x - n))]
    · rw [Nat.cast_zero]; positivity
  refine h1.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have e1 := exp_moment n s
  have e2 := exp_moment n (-s)
  rw [neg_sq] at e2
  have h3 : Real.exp (-(2 * w * s)) * (2 ^ n * Real.exp (n * s ^ 2 / 2) + 2 ^ n * Real.exp (n * s ^ 2 / 2))
      = 2 * Real.exp (-2 * w ^ 2 / n) * 2 ^ n := by
    have : -2 * w ^ 2 / n = -(2 * w * s) + n * s ^ 2 / 2 := by rw [hs]; field_simp; ring
    rw [this, Real.exp_add]; ring
  rw [← h3]
  exact mul_le_mul_of_nonneg_left (add_le_add e1 e2) (Real.exp_pos _).le

theorem bandW_sq (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    (n : ℝ) / 2 * Real.log (100 / ε) ≤ (bandW ε n : ℝ) ^ 2 := by
  have h0 : 0 ≤ Real.log (100 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h1 : Real.sqrt ((n : ℝ) / 2 * Real.log (100 / ε)) ≤ bandW ε n := Nat.le_ceil _
  calc _ = Real.sqrt ((n : ℝ) / 2 * Real.log (100 / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

theorem tail_small (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    2 * Real.exp (-2 * (bandW ε n : ℝ) ^ 2 / n) ≤ ε / 50 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := bandW_sq n ε hε hε'
  have h1 : -2 * (bandW ε n : ℝ) ^ 2 / n ≤ - Real.log (100 / ε) := by
    rw [div_le_iff₀ hn']; linarith
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
  linarith

end Pth

end
section

open QAlgorithms QCopyMono

namespace Pth
variable {n : ℕ}

theorem trunc_in {ε : ℝ} {f : Qubits n → Bool} {x : Qubits n} (h : InBand ε x) :
    truncate ε f x = f x := by unfold truncate; rw [if_pos h]

theorem trunc_out {ε : ℝ} {f : Qubits n → Bool} {x : Qubits n} (h : ¬ InBand ε x) :
    truncate ε f x = decide (n < 2 * hammingWeight x) := by
  unfold truncate; rw [if_neg h]
  congr 1
  apply propext
  constructor
  · intro h; have : (n : ℝ) < 2 * hammingWeight x := by linarith
    exact_mod_cast this
  · intro h; have : (n : ℝ) < 2 * hammingWeight x := by exact_mod_cast h
    linarith

theorem hw_mono {x y : Qubits n} (h : x ≤ y) : hammingWeight x ≤ hammingWeight y := by
  have := card_diff h; omega

theorem trunc_viol (ε : ℝ) (f : Qubits n → Bool) (x y : Qubits n) (hxy : x ≤ y)
    (hx : truncate ε f x = true) (hy : truncate ε f y = false) :
    InBand ε x ∧ InBand ε y ∧ f x = true ∧ f y = false := by
  have h := hw_mono hxy
  have h1 : InBand ε x := by
    by_contra h1
    rw [trunc_out h1, decide_eq_true_eq] at hx
    by_cases h2 : InBand ε y
    · rw [inBand_iff] at h1 h2; omega
    · rw [trunc_out h2, decide_eq_false_iff_not] at hy; omega
  have h2 : InBand ε y := by
    by_contra h2
    rw [trunc_out h2, decide_eq_false_iff_not] at hy
    rw [inBand_iff] at h1 h2; omega
  rw [trunc_in h1] at hx; rw [trunc_in h2] at hy
  exact ⟨h1, h2, hx, hy⟩

theorem trunc_path (ε : ℝ) (f : Qubits n → Bool) (t : ℕ) :
    pathProb ε t f = pathProb ε t (truncate ε f) := by
  classical
  unfold pathProb upSucc downSucc
  congr 1
  apply Finset.sum_congr rfl; intro x _
  congr 2
  · apply Finset.sum_congr rfl; intro S _
    congr 1
    by_cases h1 : InBand ε x <;> by_cases h2 : InBand ε (setOnes x S)
    · rw [trunc_in h1, trunc_in h2]
    all_goals simp [h1, h2]
  · apply Finset.sum_congr rfl; intro S _
    congr 1
    by_cases h1 : InBand ε x <;> by_cases h2 : InBand ε (setZeros x S)
    · rw [trunc_in h1, trunc_in h2]
    all_goals simp [h1, h2]

open Classical in
theorem trunc_dist (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (f : Qubits n → Bool) :
    relDist f (truncate ε f) ≤ ε / 50 := by
  refine le_trans ?_ ((hoeffding hn ε).trans (tail_small hn ε hε hε'))
  unfold relDist
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.2
  apply Finset.card_le_card
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro h h1; exact h (trunc_in h1).symm

theorem relDist_tri (f g h : Qubits n → Bool) : relDist f h ≤ relDist f g + relDist g h := by
  unfold relDist
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  intro h1; by_contra h2; push Not at h2; exact h1 (h2.1.trans h2.2)

theorem trunc_far (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (f : Qubits n → Bool)
    (h : IsFar ε f) : IsFar (49 * ε / 50) (truncate ε f) := by
  intro g hg
  have h1 := h g hg
  have h2 := relDist_tri f (truncate ε f) g
  have h3 := trunc_dist hn ε hε hε' f
  linarith

theorem infl_eq (f : Qubits n → Bool) :
    influence f = (∑ x, ((Finset.univ.filter fun i => f x ≠ f (QCopyMono.flip x i)).card : ℝ)) / 2 ^ n := by
  unfold influence
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]

theorem layer_sum (n c : ℕ) (a : ℝ) :
    (∑ x : Qubits n, if hammingWeight x = c then a else 0) = n.choose c * a := by
  rw [← Finset.sum_filter, Finset.sum_const, card_layer, nsmul_eq_mul]

theorem edge_layer (hn : 1 ≤ n) (c : ℕ) :
    (∑ x : Qubits n, if hammingWeight x = c then ((n - c : ℕ) : ℝ) else 0) +
      (∑ x : Qubits n, if hammingWeight x = c + 1 then ((c + 1 : ℕ) : ℝ) else 0) ≤
        Real.sqrt n * 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [layer_sum, layer_sum]
  have h1 := Nat.choose_mul_succ_eq m c
  have h2 := Nat.add_one_mul_choose_eq m c
  have h1' : ((m + 1).choose c : ℝ) * ((m + 1 - c : ℕ) : ℝ) = m.choose c * (m + 1) := by
    exact_mod_cast h1.symm
  have h2' : ((m + 1).choose (c + 1) : ℝ) * ((c + 1 : ℕ) : ℝ) = (m + 1) * m.choose c := by
    exact_mod_cast h2.symm
  rw [h1', h2']
  have h3 := layer_bound m c
  have h4 : Real.sqrt (m + 1) * Real.sqrt (m + 1) = m + 1 := Real.mul_self_sqrt (by positivity)
  push_cast
  calc (m.choose c : ℝ) * (m + 1) + (m + 1) * m.choose c
      = 2 * Real.sqrt (m + 1) * (m.choose c * Real.sqrt (m + 1)) := by
        linear_combination (-2 * (m.choose c : ℝ)) * h4
    _ ≤ 2 * Real.sqrt (m + 1) * 2 ^ m := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem bandW_pos (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : 1 ≤ bandW ε n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < Real.log (100 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have : 0 < Real.sqrt ((n : ℝ) / 2 * Real.log (100 / ε)) := Real.sqrt_pos.2 (by positivity)
  exact Nat.ceil_pos.2 this

theorem trunc_infl (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (f : Qubits n → Bool) :
    influence (truncate ε f) ≤ influence f + 8 * Real.sqrt n := by
  classical
  have hw1 := bandW_pos hn ε hε hε'
  set w := bandW ε n with hw
  let a := (n + 2 * w) / 2
  let b := (n - 1) / 2 - w
  let L : ℕ → Qubits n → ℝ := fun c x => (if hammingWeight x = c then ((n - c : ℕ) : ℝ) else 0) +
    (if hammingWeight x = c + 1 then ((c + 1 : ℕ) : ℝ) else 0)
  have hL0 : ∀ c x, 0 ≤ L c x := by intro c x; simp only [L]; positivity
  have key : ∀ x, ((Finset.univ.filter fun i =>
        truncate ε f x ≠ truncate ε f (QCopyMono.flip x i)).card : ℝ) ≤
      ((Finset.univ.filter fun i => f x ≠ f (QCopyMono.flip x i)).card : ℝ) + (L a x + L b x) := by
    intro x
    let B : Finset (Fin n) := Finset.univ.filter fun i => ¬ (InBand ε x ↔ InBand ε (QCopyMono.flip x i))
    have h1 : (Finset.univ.filter fun i => truncate ε f x ≠ truncate ε f (QCopyMono.flip x i)) ⊆
        (Finset.univ.filter fun i => f x ≠ f (QCopyMono.flip x i)) ∪ B := by
      intro i
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      intro h
      by_cases h1 : InBand ε x <;> by_cases h2 : InBand ε (QCopyMono.flip x i)
      · left; rwa [trunc_in h1, trunc_in h2] at h
      · right; simp [h1, h2]
      · right; simp [h1, h2]
      · exfalso; apply h
        rw [trunc_out h1, trunc_out h2]
        rw [inBand_iff, ← hw] at h1 h2
        cases hx : x i
        · have := hw_flip_false x i hx
          rw [decide_eq_decide]; constructor <;> intro _ <;> omega
        · have := hw_flip_true x i hx
          rw [decide_eq_decide]; constructor <;> intro _ <;> omega
    have h2 : (B.card : ℝ) ≤ L a x + L b x := by
      have h3 : B ⊆ (if hammingWeight x = a ∨ hammingWeight x = b then zeros x else ∅) ∪
          (if hammingWeight x = a + 1 ∨ hammingWeight x = b + 1 then ones x else ∅) := by
        intro i
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        intro h
        rw [inBand_iff, inBand_iff, ← hw] at h
        have hle := hw_le x
        have hle' := hw_le (QCopyMono.flip x i)
        cases hx : x i
        · left
          have h5 := hw_flip_false x i hx
          rw [if_pos]
          · simp [zeros, hx]
          · simp only [a, b]; omega
        · right
          have h5 := hw_flip_true x i hx
          rw [if_pos]
          · simp [ones, hx]
          · simp only [a, b]; omega
      have h4 : (B.card : ℝ) ≤ ((if hammingWeight x = a ∨ hammingWeight x = b then zeros x else ∅).card : ℝ) +
          ((if hammingWeight x = a + 1 ∨ hammingWeight x = b + 1 then ones x else ∅).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
      refine h4.trans ?_
      have g1 : ((if hammingWeight x = a ∨ hammingWeight x = b then zeros x else ∅).card : ℝ) ≤
          (if hammingWeight x = a then ((n - a : ℕ) : ℝ) else 0) +
          (if hammingWeight x = b then ((n - b : ℕ) : ℝ) else 0) := by
        have e := card_zeros x
        by_cases c1 : hammingWeight x = a
        · rw [if_pos (Or.inl c1), if_pos c1, e, c1]
          have : (0 : ℝ) ≤ (if a = b then ((n - b : ℕ) : ℝ) else 0) := by positivity
          linarith
        · by_cases c2 : hammingWeight x = b
          · rw [if_pos (Or.inr c2), if_neg c1, if_pos c2, e, c2, zero_add]
          · rw [if_neg (by tauto), if_neg c1, if_neg c2]; simp
      have g2 : ((if hammingWeight x = a + 1 ∨ hammingWeight x = b + 1 then ones x else ∅).card : ℝ) ≤
          (if hammingWeight x = a + 1 then ((a + 1 : ℕ) : ℝ) else 0) +
          (if hammingWeight x = b + 1 then ((b + 1 : ℕ) : ℝ) else 0) := by
        have e := hw_ones x
        by_cases c1 : hammingWeight x = a + 1
        · rw [if_pos (Or.inl c1), if_pos c1, ← e, c1]
          have : (0 : ℝ) ≤ (if a + 1 = b + 1 then ((b + 1 : ℕ) : ℝ) else 0) := by positivity
          linarith
        · by_cases c2 : hammingWeight x = b + 1
          · rw [if_pos (Or.inr c2), if_neg c1, if_pos c2, ← e, c2, zero_add]
          · rw [if_neg (by tauto), if_neg c1, if_neg c2]; simp
      simp only [L]; linarith
    have h5 : ((Finset.univ.filter fun i =>
        truncate ε f x ≠ truncate ε f (QCopyMono.flip x i)).card : ℝ) ≤
        ((Finset.univ.filter fun i => f x ≠ f (QCopyMono.flip x i)).card : ℝ) + B.card := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith
  rw [infl_eq, infl_eq, div_add' _ _ _ (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have k1 : ∀ c, ∑ x : Qubits n, L c x ≤ Real.sqrt n * 2 ^ n := by
    intro c; simp only [L, Finset.sum_add_distrib]; exact edge_layer hn c
  have k2 := k1 a
  have k3 := k1 b
  have : 0 ≤ Real.sqrt n * 2 ^ n := by positivity
  nlinarith

end Pth

end
section

open QAlgorithms QCopyMono

namespace Pth

/-! ### Ratios of binomial coefficients -/

theorem ratio_bound (a b : ℕ) (N D : ℝ) (hN : 0 < N) (hD : |(a : ℝ) - b| ≤ D) :
    ∀ t : ℕ, (∀ j : ℕ, j < t → N ≤ (b : ℝ) - j) →
      |(a.choose t : ℝ) / (b.choose t : ℝ) - 1| ≤ Real.exp (t * (D / N)) - 1 := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro hb
    have ih' := ih fun j hj => hb j (by omega)
    have hbt := hb t (by omega)
    have hbt0 : (0 : ℝ) < b - t := lt_of_lt_of_le hN hbt
    have htb : t < b := by
      have : (t : ℝ) < b := by linarith
      exact_mod_cast this
    have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
    have h1 : (a.choose (t + 1) : ℝ) * (t + 1) = a.choose t * ((a - t : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq a t
    have h2 : (b.choose (t + 1) : ℝ) * (t + 1) = b.choose t * ((b : ℝ) - t) := by
      rw [← Nat.cast_sub htb.le]; exact_mod_cast Nat.choose_succ_right_eq b t
    have hc : (0 : ℝ) < b.choose t := by exact_mod_cast Nat.choose_pos htb.le
    have hc' : (0 : ℝ) < b.choose (t + 1) := by exact_mod_cast Nat.choose_pos htb
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    set q : ℝ := ((a - t : ℕ) : ℝ) / ((b : ℝ) - t) with hq
    set R : ℝ := (a.choose t : ℝ) / (b.choose t : ℝ) with hR
    have hRq : (a.choose (t + 1) : ℝ) / (b.choose (t + 1) : ℝ) = R * q := by
      rw [hR, hq, div_mul_div_comm, ← h1, ← h2, mul_div_mul_right _ _ ht1.ne']
    have hq1 : |q - 1| ≤ D / N := by
      have e : q - 1 = (((a - t : ℕ) : ℝ) - ((b : ℝ) - t)) / ((b : ℝ) - t) := by
        rw [hq]; field_simp
      rw [e, abs_div, abs_of_pos hbt0]
      apply div_le_div₀ hD0 _ hN hbt
      rcases le_total t a with h | h
      · rw [Nat.cast_sub h, show (a : ℝ) - t - (b - t) = a - b by ring]; exact hD
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hbt0]
        have : (a : ℝ) ≤ t := by exact_mod_cast h
        have := (neg_le_abs ((a : ℝ) - b)).trans hD
        linarith
    have hE : 0 ≤ Real.exp (t * (D / N)) - 1 := (abs_nonneg _).trans ih'
    have hδ : 0 ≤ D / N := by positivity
    have hq2 : |q| ≤ 1 + D / N := by
      have := abs_add_le (q - 1) 1
      rw [sub_add_cancel, abs_one] at this; linarith
    rw [hRq, show R * q - 1 = (R - 1) * q + (q - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h3 := mul_le_mul ih' hq2 (abs_nonneg _) hE
    have h4 : 1 + D / N ≤ Real.exp (D / N) := by linarith [Real.add_one_le_exp (D / N)]
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (t * (D / N))).le
    have h6 : Real.exp (((t + 1 : ℕ) : ℝ) * (D / N)) = Real.exp (t * (D / N)) * Real.exp (D / N) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [h6]; nlinarith

structure Good (n : ℕ) (ε : ℝ) : Prop where
  hn : (4000000 : ℝ) ≤ n
  hε : 0 < ε
  one : 1 ≤ ε * Real.sqrt n
  w16 : (bandW ε n : ℝ) ≤ n / 16
  iw : ∀ i : ℕ, (i : ℝ) ≤ ε * Real.sqrt n → (i : ℝ) * bandW ε n ≤ 6 * n
  ii : ∀ i : ℕ, (i : ℝ) ≤ ε * Real.sqrt n → (i : ℝ) * i ≤ n
  i16 : ∀ i : ℕ, (i : ℝ) ≤ ε * Real.sqrt n → (i : ℝ) ≤ n / 16

theorem good (n : ℕ) (hn : 4000000 ≤ n) (ε : ℝ) (h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε)
    (h2 : ε ≤ 1 / 2) : Good n ε := by
  have hn' : (4000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set r := Real.sqrt n with hr
  have hrr : r * r = n := Real.mul_self_sqrt hn0.le
  have hr2 : (2000 : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hr0 : 0 < r := by linarith
  rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, ← hr] at h1
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) h1
  have hone : 1 ≤ ε * r := by
    have := mul_le_mul_of_nonneg_right h1 hr0.le
    rwa [inv_mul_cancel₀ hr0.ne'] at this
  set L := Real.log (100 / ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hw : (bandW ε n : ℝ) ≤ Real.sqrt ((n : ℝ) / 2 * L) + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hL1 : L ≤ 100 / ε := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hL2 : L ≤ 2 * r := by
    have : 100 / ε ≤ 100 * r := by
      rw [div_le_iff₀ hε]; nlinarith
    have h3 := Real.log_le_log (by positivity) this
    rw [Real.log_mul (by norm_num) hr0.ne'] at h3
    have h4 := Real.log_le_sub_one_of_pos hr0
    have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
    linarith
  have hiε : ∀ i : ℕ, (i : ℝ) ≤ ε * r → (i : ℝ) ≤ r / 2 := fun i hi => by nlinarith
  refine ⟨hn', hε, hone, ?_, ?_, ?_, ?_⟩
  · have : Real.sqrt ((n : ℝ) / 2 * L) ≤ n / 32 := by
      apply Real.sqrt_le_iff.2
      refine ⟨by positivity, ?_⟩
      have a1 : (n : ℝ) / 2 * L ≤ n / 2 * (2 * r) := mul_le_mul_of_nonneg_left hL2 (by positivity)
      have a2 : (n : ℝ) * r * 1024 ≤ n * n := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hn0.le
        rw [← hrr, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hr0.le
      nlinarith
    linarith
  · intro i hi
    have a1 : ε * r * Real.sqrt ((n : ℝ) / 2 * L) ≤ 5 * n := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : (ε * r) ^ 2 * (n / 2 * L) = (n * n) / 2 * (ε * (ε * L)) := by
        rw [mul_pow, sq r, hrr]; ring
      rw [this]
      have b1 : ε * L ≤ 100 := by
        have := mul_le_mul_of_nonneg_left hL1 hε.le
        rwa [mul_div_cancel₀ _ hε.ne'] at this
      have b2 : ε * (ε * L) ≤ 1 / 2 * 100 := mul_le_mul h2 b1 (by positivity) (by norm_num)
      have := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ n * n / 2 by positivity)
      nlinarith
    have a2 : (i : ℝ) * bandW ε n ≤ ε * r * (Real.sqrt ((n : ℝ) / 2 * L) + 1) :=
      mul_le_mul hi hw (Nat.cast_nonneg _) (by positivity)
    have a3 : ε * r ≤ n := by nlinarith
    linarith
  · intro i hi
    have := hiε i hi
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    nlinarith
  · intro i hi
    have := hiε i hi
    nlinarith

/-- the ratio bound in the band -/
theorem ratio_band {n : ℕ} {ε : ℝ} (g : Good n ε) (i : ℕ) (hi : (i : ℝ) ≤ ε * Real.sqrt n) (k : ℕ)
    (h1 : 2 * k ≤ n + 2 * bandW ε n) (h2 : n ≤ 2 * k + 2 * bandW ε n) :
    |((k + i).choose i : ℝ) / ((n - k).choose i : ℝ) - 1| ≤
      Real.exp (i * ((|2 * (k : ℝ) - n| + i) / (n / 4))) - 1 ∧
    (i : ℝ) * ((|2 * (k : ℝ) - n| + i) / (n / 4)) ≤ 52 := by
  have hn0 : (0 : ℝ) < n := by linarith [g.hn]
  have h1' : 2 * (k : ℝ) ≤ n + 2 * bandW ε n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2 * k + 2 * bandW ε n := by exact_mod_cast h2
  have hw := g.w16
  have hi1 := g.i16 i hi
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  constructor
  · apply ratio_bound (k + i) (n - k) (n / 4) _ (by positivity)
    · rw [Nat.cast_sub hkn, Nat.cast_add]
      calc |(k : ℝ) + i - (n - k)| = |(2 * (k : ℝ) - n) + i| := by congr 1; ring
        _ ≤ |2 * (k : ℝ) - n| + |(i : ℝ)| := abs_add_le _ _
        _ = _ := by rw [abs_of_nonneg hi0]
    · intro j hj
      have : (j : ℝ) ≤ i := by exact_mod_cast hj.le
      rw [Nat.cast_sub hkn]; linarith
  · have a : |2 * (k : ℝ) - n| ≤ 2 * bandW ε n := by rw [abs_le]; constructor <;> linarith
    have b1 := g.iw i hi
    have b2 := g.ii i hi
    have : (i : ℝ) * ((|2 * (k : ℝ) - n| + i) / (n / 4)) =
        4 * (i * |2 * (k : ℝ) - n| + i * i) / n := by field_simp
    rw [this, div_le_iff₀ hn0]
    have := mul_le_mul_of_nonneg_left a hi0
    linarith

/-! ### One step of the walk -/

variable {n : ℕ}

/-- number of upward edges at `u` on which `h` changes -/
noncomputable def chg (h : Qubits n → Bool) (u : Qubits n) : ℝ :=
  (((zeros u).filter fun k => h u ≠ h (QCopyMono.flip u k)).card : ℝ)

theorem chg_nonneg (h : Qubits n → Bool) (u) : 0 ≤ chg h u := Nat.cast_nonneg _

theorem chg_sum (h : Qubits n → Bool) : (∑ u, chg h u) / 2 ^ n ≤ influence h := by
  rw [infl_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro u _
  unfold chg
  apply Nat.cast_le.2
  apply Finset.card_le_card
  intro k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => h.2

theorem zeros_setOnes (y : Qubits n) (S : Finset (Fin n)) : zeros (setOnes y S) = zeros y \ S := by
  ext k
  simp only [zeros, setOnes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  by_cases hk : k ∈ S <;> simp [hk]

theorem setOnes_insert (y : Qubits n) (S : Finset (Fin n)) (k : Fin n) (hk : k ∈ zeros y \ S) :
    setOnes y (insert k S) = QCopyMono.flip (setOnes y S) k := by
  simp only [zeros, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  ext j
  simp only [setOnes, QCopyMono.flip, Function.update_apply, Finset.mem_insert]
  by_cases hj : j = k
  · subst hj; simp [hk.1, hk.2]
  · simp [hj]

open Classical in
theorem upStep_eq (ε : ℝ) (i : ℕ) (h : Qubits n → Bool) :
    upStepChange ε i h = (∑ u, (((zeros u).card : ℝ)⁻¹ * chg h u) *
      ∑ y, if y ≤ u ∧ hammingWeight u = hammingWeight y + i then
        (if InBand ε y then (((n - hammingWeight y).choose i : ℕ) : ℝ)⁻¹ else 0) else 0) / 2 ^ n := by
  unfold upStepChange
  congr 1
  conv_rhs => enter [2, u]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  have h1 : ∀ S ∈ (zeros y).powersetCard i, (((zeros y \ S).card : ℕ) : ℝ)⁻¹ *
          (((zeros y \ S).filter fun k => h (setOnes y S) ≠ h (setOnes y (insert k S))).card : ℝ) =
        (fun u => ((zeros u).card : ℝ)⁻¹ * chg h u) (setOnes y S) := by
    intro S _
    simp only [chg, zeros_setOnes]
    congr 2
    apply congrArg
    apply Finset.filter_congr
    intro k hk
    rw [setOnes_insert y S k hk]
  rw [Finset.sum_congr rfl h1, up_sum y i (fun u => ((zeros u).card : ℝ)⁻¹ * chg h u), card_zeros]
  split_ifs with hb
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    split_ifs <;> ring
  · symm; apply Finset.sum_eq_zero; intro u _; split_ifs <;> simp

theorem up_step {ε : ℝ} (g : Good n ε) (i : ℕ) (hi : (i : ℝ) ≤ ε * Real.sqrt n)
    (h : Qubits n → Bool) :
    upStepChange ε i h ≤ 4 * Real.exp 52 * influence h / n := by
  classical
  have hn0 : (0 : ℝ) < n := by linarith [g.hn]
  rw [upStep_eq]
  have key : ∀ u, (((zeros u).card : ℝ)⁻¹ * chg h u) *
      (∑ y, if y ≤ u ∧ hammingWeight u = hammingWeight y + i then
        (if InBand ε y then (((n - hammingWeight y).choose i : ℕ) : ℝ)⁻¹ else 0) else 0) ≤
      4 * Real.exp 52 / n * chg h u := by
    intro u
    by_cases hex : ∃ y : Qubits n, (y ≤ u ∧ hammingWeight u = hammingWeight y + i) ∧ InBand ε y
    · obtain ⟨y₀, ⟨_, hu⟩, hb⟩ := hex
      set k := hammingWeight y₀ with hk
      rw [inBand_iff] at hb
      obtain ⟨r1, r2⟩ := ratio_band g i hi k hb.1 hb.2
      have h1' : 2 * (k : ℝ) ≤ n + 2 * bandW ε n := by exact_mod_cast hb.1
      have e1 : (∑ y, if y ≤ u ∧ hammingWeight u = hammingWeight y + i then
          (if InBand ε y then (((n - hammingWeight y).choose i : ℕ) : ℝ)⁻¹ else 0) else 0) ≤
          ∑ y, if y ≤ u ∧ hammingWeight u = hammingWeight y + i then
          (((n - k).choose i : ℕ) : ℝ)⁻¹ else 0 := by
        apply Finset.sum_le_sum; intro y _
        split_ifs with c1 c2
        · rw [show hammingWeight y = k by omega]
        · positivity
        · exact le_rfl
      rw [← down_sum u i (fun _ => (((n - k).choose i : ℕ) : ℝ)⁻¹), Finset.sum_const,
        Finset.card_powersetCard, ← hw_ones, nsmul_eq_mul, ← div_eq_mul_inv] at e1
      have e2 : ((hammingWeight u).choose i : ℝ) / ((n - k).choose i : ℝ) ≤ Real.exp 52 := by
        rw [hu]
        have := (le_abs_self _).trans r1
        have := Real.exp_le_exp.2 r2
        linarith
      have e3 : ((zeros u).card : ℝ)⁻¹ ≤ 4 / n := by
        have hle := hw_le u
        rw [card_zeros, hu, Nat.cast_sub (by omega), Nat.cast_add, ← inv_div]
        apply inv_anti₀ (by positivity)
        linarith [g.w16, g.i16 i hi]
      calc _ ≤ (4 / n * chg h u) * Real.exp 52 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right e3 (chg_nonneg h u)) (e1.trans e2)
            · apply Finset.sum_nonneg; intro y _; positivity
            · have := chg_nonneg h u; positivity
        _ = _ := by ring
    · rw [Finset.sum_eq_zero, mul_zero]
      · have := chg_nonneg h u; positivity
      · intro y _
        split_ifs with c1 c2
        · exact absurd ⟨y, c1, c2⟩ hex
        · rfl
        · rfl
  calc _ ≤ (∑ u, 4 * Real.exp 52 / n * chg h u) / 2 ^ n := by
        apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => key u) (by positivity)
    _ = 4 * Real.exp 52 / n * ((∑ u, chg h u) / 2 ^ n) := by rw [← Finset.mul_sum]; ring
    _ ≤ 4 * Real.exp 52 / n * influence h :=
        mul_le_mul_of_nonneg_left (chg_sum h) (by positivity)
    _ = _ := by ring

/-! ### Union bound -/

theorem double_count {α : Type*} [DecidableEq α] (Z : Finset α) (j : ℕ) (φ : Finset α → ℝ) :
    ∑ S ∈ Z.powersetCard j, ∑ k ∈ Z \ S, φ (insert k S) =
      ∑ T ∈ Z.powersetCard (j + 1), ∑ _k ∈ T, φ T := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    refine ⟨⟨Finset.insert_subset h.2.1 h.1.1, ?_⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem h.2.2, h.1.2]
  · rintro ⟨T, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    refine ⟨⟨(Finset.erase_subset _ _).trans h.1.1, ?_⟩, h.1.1 h.2, Finset.notMem_erase _ _⟩
    rw [Finset.card_erase_of_mem h.2, h.1.2]; rfl
  · rintro ⟨S, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨T, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h
    simp [Finset.insert_erase h.2]
  · intros; rfl

theorem union_step {α : Type*} [DecidableEq α] (Z : Finset α) (j : ℕ) (p : Finset α → Prop)
    (q : Finset α → α → Prop) [DecidablePred p] [∀ S, DecidablePred (q S)]
    (hpq : ∀ S k, k ∈ Z \ S → p (insert k S) → p S ∨ q S k) :
    ((Z.card.choose (j + 1) : ℕ) : ℝ)⁻¹ * (((Z.powersetCard (j + 1)).filter p).card : ℝ) ≤
      ((Z.card.choose j : ℕ) : ℝ)⁻¹ * (((Z.powersetCard j).filter p).card : ℝ) +
      ((Z.card.choose j : ℕ) : ℝ)⁻¹ * ∑ S ∈ Z.powersetCard j, (((Z \ S).card : ℕ) : ℝ)⁻¹ *
        (((Z \ S).filter (q S)).card : ℝ) := by
  rcases Nat.lt_or_ge j Z.card with hj | hj
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, inv_zero, zero_mul]; positivity
  have hc := double_count Z j (fun T => if p T then (1 : ℝ) else 0)
  have h1 : ∑ T ∈ Z.powersetCard (j + 1), ∑ _k ∈ T, (if p T then (1 : ℝ) else 0) =
      (j + 1) * (((Z.powersetCard (j + 1)).filter p).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T hT
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 hT).2, nsmul_eq_mul]; push_cast; rfl
  have hz : (0 : ℝ) < (Z.card : ℝ) - j := by
    have : (j : ℝ) < Z.card := by exact_mod_cast hj
    linarith
  have hcard : ∀ S ∈ Z.powersetCard j, (((Z \ S).card : ℕ) : ℝ) = (Z.card : ℝ) - j := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.card_sdiff_of_subset hS.1, hS.2, Nat.cast_sub hj.le]
  have h2 : ∑ S ∈ Z.powersetCard j, ∑ k ∈ Z \ S, (if p (insert k S) then (1 : ℝ) else 0) ≤
      ((Z.card : ℝ) - j) * (((Z.powersetCard j).filter p).card : ℝ) +
        ∑ S ∈ Z.powersetCard j, (((Z \ S).filter (q S)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro S hS
    calc ∑ k ∈ Z \ S, (if p (insert k S) then (1 : ℝ) else 0)
        ≤ ∑ k ∈ Z \ S, ((if p S then (1 : ℝ) else 0) + (if q S k then 1 else 0)) := by
          apply Finset.sum_le_sum; intro k hk
          have := hpq S k hk
          by_cases a : p (insert k S) <;> by_cases b : p S <;> by_cases c : q S k <;>
            simp [a, b, c] <;> tauto
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard S hS,
            Finset.sum_boole]
          push_cast; rfl
  have h3 : ((Z.card.choose (j + 1) : ℕ) : ℝ) * (j + 1) = (Z.card.choose j : ℕ) * ((Z.card : ℝ) - j) := by
    rw [← Nat.cast_sub hj.le]; exact_mod_cast Nat.choose_succ_right_eq Z.card j
  have hc0 : (0 : ℝ) < (Z.card.choose j : ℕ) := by exact_mod_cast Nat.choose_pos hj.le
  have hc1 : (0 : ℝ) < (Z.card.choose (j + 1) : ℕ) := by exact_mod_cast Nat.choose_pos hj
  have h4 : ∑ S ∈ Z.powersetCard j, (((Z \ S).card : ℕ) : ℝ)⁻¹ * (((Z \ S).filter (q S)).card : ℝ) =
      ((Z.card : ℝ) - j)⁻¹ * ∑ S ∈ Z.powersetCard j, (((Z \ S).filter (q S)).card : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S hS; rw [hcard S hS]
  rw [h4]
  rw [hc, h1] at h2
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  set A := (((Z.powersetCard (j + 1)).filter p).card : ℝ)
  set B := (((Z.powersetCard j).filter p).card : ℝ)
  set Q := ∑ S ∈ Z.powersetCard j, (((Z \ S).filter (q S)).card : ℝ)
  have h5 : ((Z.card.choose (j + 1) : ℕ) : ℝ)⁻¹ * A =
      ((j + 1) * A) / ((Z.card.choose j : ℕ) * ((Z.card : ℝ) - j)) := by
    rw [← h3]; field_simp
  rw [h5, div_le_iff₀ (by positivity)]
  refine h2.trans (le_of_eq ?_)
  field_simp

theorem upChange_succ (ε : ℝ) (j : ℕ) (h : Qubits n → Bool) :
    upChange ε (j + 1) h ≤ upChange ε j h + upStepChange ε j h := by
  classical
  unfold upChange upStepChange
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro y _
  split_ifs with hb
  · have := union_step (zeros y) j (fun S => h y ≠ h (setOnes y S))
      (fun S k => h (setOnes y S) ≠ h (setOnes y (insert k S))) (by
        intro S k _ h1; by_contra h2; push Not at h2; exact h1 (h2.1.trans h2.2))
    convert this using 2
  · simp

theorem upChange_zero (ε : ℝ) (h : Qubits n → Bool) : upChange ε 0 h = 0 := by
  classical
  unfold upChange
  rw [Finset.sum_eq_zero, zero_div]
  intro y _
  have : setOnes y ∅ = y := by ext; simp [setOnes]
  simp [Finset.filter_singleton, this]

theorem up_change {ε : ℝ} (g : Good n ε) (h : Qubits n → Bool) (j : ℕ)
    (hj : (j : ℝ) ≤ ε * Real.sqrt n) :
    upChange ε j h ≤ j * (4 * Real.exp 52 * influence h / n) := by
  induction j with
  | zero => rw [upChange_zero]; simp
  | succ j ih =>
    push_cast at hj
    have h1 := ih (by linarith)
    have h2 := up_step g j (by linarith) h
    have h3 := upChange_succ ε j h
    push_cast; linarith

/-! ### Complementation -/

def co (x : Qubits n) : Qubits n := fun i => !x i

theorem co_co (x : Qubits n) : co (co x) = x := by ext i; simp [co]

def coE : Qubits n ≃ Qubits n := ⟨co, co, co_co, co_co⟩

theorem zeros_co (x : Qubits n) : zeros (co x) = ones x := by ext i; simp [zeros, ones, co]

theorem hw_co (x : Qubits n) : hammingWeight (co x) = n - hammingWeight x := by
  have h1 := card_zeros (co x)
  rw [zeros_co, ← hw_ones] at h1
  have := hw_le (co x); have := hw_le x; omega

theorem inBand_co (ε : ℝ) (x : Qubits n) : InBand ε (co x) ↔ InBand ε x := by
  rw [inBand_iff, inBand_iff, hw_co]; have := hw_le x; omega

theorem setOnes_co (x : Qubits n) (S) : co (setOnes (co x) S) = setZeros x S := by
  ext i; by_cases h : i ∈ S <;> simp [co, setOnes, setZeros, h]

theorem flip_co (x : Qubits n) (i) : QCopyMono.flip (co x) i = co (QCopyMono.flip x i) := by
  ext j; by_cases h : j = i
  · subst h; simp [QCopyMono.flip, co]
  · simp [QCopyMono.flip, co, h]

theorem infl_co (h : Qubits n → Bool) : influence (fun x => h (co x)) = influence h := by
  rw [infl_eq, infl_eq]
  congr 1
  refine Fintype.sum_equiv coE _ _ fun x => ?_
  simp only [coE, Equiv.coe_fn_mk, flip_co]

theorem downStep_eq (ε : ℝ) (i : ℕ) (h : Qubits n → Bool) :
    downStepChange ε i h = upStepChange ε i (fun x => h (co x)) := by
  classical
  unfold downStepChange upStepChange
  congr 1
  refine Fintype.sum_equiv coE _ _ fun x => ?_
  simp only [coE, Equiv.coe_fn_mk, zeros_co, setOnes_co, inBand_co]

theorem downChange_eq (ε : ℝ) (i : ℕ) (h : Qubits n → Bool) :
    downChange ε i h = upChange ε i (fun x => h (co x)) := by
  classical
  unfold downChange upChange
  congr 1
  refine Fintype.sum_equiv coE _ _ fun x => ?_
  simp only [coE, Equiv.coe_fn_mk, zeros_co, setOnes_co, inBand_co, co_co]

theorem down_step {ε : ℝ} (g : Good n ε) (i : ℕ) (hi : (i : ℝ) ≤ ε * Real.sqrt n)
    (h : Qubits n → Bool) :
    downStepChange ε i h ≤ 4 * Real.exp 52 * influence h / n := by
  rw [downStep_eq, ← infl_co h]; exact up_step g i hi _

theorem down_change {ε : ℝ} (g : Good n ε) (h : Qubits n → Bool) (j : ℕ)
    (hj : (j : ℝ) ≤ ε * Real.sqrt n) :
    downChange ε j h ≤ j * (4 * Real.exp 52 * influence h / n) := by
  rw [downChange_eq, ← infl_co h]; exact up_change g _ j hj

theorem pathLen_le {c₀ ε : ℝ} {n j : ℕ} (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (h1 : 1 ≤ ε * Real.sqrt n) :
    (pathLen c₀ ε n ((2 : ℝ) ^ j) : ℝ) ≤ ε * Real.sqrt n := by
  unfold pathLen
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le h1
  have h2 : ((2 : ℝ) ^ j) ^ (-(5 / 8 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by norm_num)
  have h3 : 0 ≤ ((2 : ℝ) ^ j) ^ (-(5 / 8 : ℝ)) := by positivity
  have h4 : c₀ * ε * Real.sqrt n * ((2 : ℝ) ^ j) ^ (-(5 / 8 : ℝ)) ≤ ε * Real.sqrt n := by
    have : c₀ * ((2 : ℝ) ^ j) ^ (-(5 / 8 : ℝ)) ≤ 1 := mul_le_one₀ hc1 h3 h2
    calc _ = (c₀ * ((2 : ℝ) ^ j) ^ (-(5 / 8 : ℝ))) * (ε * Real.sqrt n) := by ring
      _ ≤ 1 * (ε * Real.sqrt n) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = _ := one_mul _
  refine (Nat.floor_le ?_).trans h4
  have : 0 ≤ (c₀ * ((2 : ℝ) ^ j) ^ (-(5 / 8 : ℝ))) * (ε * Real.sqrt n) := by
    apply mul_nonneg <;> positivity
  linarith [this, show c₀ * ε * Real.sqrt n * ((2 : ℝ) ^ j) ^ (-(5 / 8 : ℝ)) =
    (c₀ * ((2 : ℝ) ^ j) ^ (-(5 / 8 : ℝ))) * (ε * Real.sqrt n) by ring]

theorem pathLen_le' {c₀ ε : ℝ} {n j : ℕ} (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (h1 : 1 ≤ ε * Real.sqrt n) :
    (pathLen c₀ ε n ((2 : ℝ) ^ j) : ℝ) ≤ ε * Real.sqrt n := pathLen_le hc hc1 h1

end Pth

end
section

open QAlgorithms QCopyMono

namespace Eq3

variable {n : ℕ}

theorem flip_flip (x : Qubits n) (i : Fin n) : QCopyMono.flip (QCopyMono.flip x i) i = x := by
  ext j; by_cases h : j = i
  · subst h; simp [QCopyMono.flip]
  · simp [QCopyMono.flip, h]

theorem flip_comm (x : Qubits n) (i j : Fin n) :
    QCopyMono.flip (QCopyMono.flip x i) j = QCopyMono.flip (QCopyMono.flip x j) i := by
  ext k
  by_cases hij : i = j
  · subst hij; rfl
  by_cases h : k = i <;> by_cases h' : k = j <;> simp_all [QCopyMono.flip, Function.update_apply]

theorem flip_same (x : Qubits n) (i : Fin n) : QCopyMono.flip x i i = !x i := by
  simp [QCopyMono.flip]

theorem flip_ne (x : Qubits n) {i j : Fin n} (h : j ≠ i) : QCopyMono.flip x i j = x j := by
  simp [QCopyMono.flip, h]

theorem sum_flip (i : Fin n) (φ : Qubits n → ℕ) : ∑ x, φ (QCopyMono.flip x i) = ∑ x, φ x :=
  Fintype.sum_equiv ⟨fun x => QCopyMono.flip x i, fun x => QCopyMono.flip x i,
    fun x => flip_flip x i, fun x => flip_flip x i⟩ _ _ (fun _ => rfl)

/-- pair violation: value b of coordinate, u = f x, v = f (flip x) -/
def pv (b u v : Bool) : ℕ :=
  if (b = false ∧ u = true ∧ v = false) ∨ (b = true ∧ u = false ∧ v = true) then 1 else 0

def cnt (f : Qubits n → Bool) (i : Fin n) : ℕ := ∑ x, pv (x i) (f x) (f (QCopyMono.flip x i))

def srt (i : Fin n) (f : Qubits n → Bool) (x : Qubits n) : Bool :=
  if x i then f x || f (QCopyMono.flip x i) else f x && f (QCopyMono.flip x i)

theorem cnt_srt_self (f : Qubits n → Bool) (i : Fin n) : cnt (srt i f) i = 0 := by
  unfold cnt
  apply Finset.sum_eq_zero
  intro x _
  simp only [srt, flip_same, flip_flip]
  generalize f x = a; generalize f (QCopyMono.flip x i) = b; generalize x i = c
  revert a b c; decide

theorem four (i j : Fin n) (φ : Qubits n → ℕ) :
    4 * ∑ x, φ x = ∑ x, (φ x + φ (QCopyMono.flip x i) + φ (QCopyMono.flip x j)
      + φ (QCopyMono.flip (QCopyMono.flip x i) j)) := by
  simp only [Finset.sum_add_distrib]
  rw [sum_flip i (fun x => φ (QCopyMono.flip x j)), sum_flip, sum_flip]
  ring

theorem key : ∀ a b c d p q : Bool,
    let s : Bool → Bool → Bool → Bool := fun p u v => if p then u || v else u && v
    pv q (s p a b) (s p c d) + pv q (s (!p) b a) (s (!p) d c)
      + pv (!q) (s p c d) (s p a b) + pv (!q) (s (!p) d c) (s (!p) b a) ≤
    pv q a c + pv q b d + pv (!q) c a + pv (!q) d b := by decide

theorem cnt_srt_le (f : Qubits n → Bool) (i j : Fin n) : cnt (srt i f) j ≤ cnt f j := by
  by_cases hij : j = i
  · subst hij; rw [cnt_srt_self]; exact Nat.zero_le _
  have hji : i ≠ j := fun h => hij h.symm
  suffices h : 4 * cnt (srt i f) j ≤ 4 * cnt f j by omega
  unfold cnt
  rw [four i j, four i j (fun x => pv (x j) (f x) (f (QCopyMono.flip x j)))]
  apply Finset.sum_le_sum
  intro x _
  simp only [srt, flip_same, flip_flip, flip_ne _ hij, flip_ne _ hji]
  have e1 : QCopyMono.flip (QCopyMono.flip x j) i = QCopyMono.flip (QCopyMono.flip x i) j :=
    flip_comm x j i
  have e2 : QCopyMono.flip (QCopyMono.flip (QCopyMono.flip x i) j) i = QCopyMono.flip x j := by
    rw [flip_comm x i j, flip_flip]
  simp only [e1, e2]
  exact key (f x) (f (QCopyMono.flip x i)) (f (QCopyMono.flip x j))
    (f (QCopyMono.flip (QCopyMono.flip x i) j)) (x i) (x j)

def dcnt (f g : Qubits n → Bool) : ℕ := (Finset.univ.filter fun x => f x ≠ g x).card

theorem dcnt_tri (f g h : Qubits n → Bool) : dcnt f h ≤ dcnt f g + dcnt g h := by
  unfold dcnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  intro h1
  by_contra h2
  push Not at h2
  exact h1 (h2.1.trans h2.2)

theorem dcnt_srt (f : Qubits n → Bool) (i : Fin n) : dcnt f (srt i f) = cnt f i := by
  unfold dcnt cnt
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  have H : ∀ a b c s : Bool, s = (if c = true then a || b else a && b) →
      (if a ≠ s then 1 else 0) = pv c a b := by decide
  exact H _ _ _ _ rfl

theorem exists_sorted (f : Qubits n → Bool) (T : Finset (Fin n)) :
    ∃ g : Qubits n → Bool, (∀ i ∈ T, cnt g i = 0) ∧ (∀ i, cnt g i ≤ cnt f i) ∧
      dcnt f g ≤ ∑ i ∈ T, cnt f i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨f, by simp, fun _ => le_rfl, by simp [dcnt]⟩
  | insert a T ha ih =>
    obtain ⟨g, h1, h2, h3⟩ := ih
    refine ⟨srt a g, ?_, fun i => (cnt_srt_le g a i).trans (h2 i), ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact cnt_srt_self _ _
      · have := cnt_srt_le g a i
        rw [h1 i hi] at this; omega
    · rw [Finset.sum_insert ha]
      have := dcnt_tri f g (srt a g)
      rw [dcnt_srt] at this
      have := h2 a
      omega

theorem mono_of_cnt (g : Qubits n → Bool) (h : ∀ i, cnt g i = 0) : Monotone g := by
  have step : ∀ (x : Qubits n) (i : Fin n), x i = false → g x ≤ g (QCopyMono.flip x i) := by
    intro x i hx
    have h1 := (Finset.sum_eq_zero_iff.1 (h i)) x (Finset.mem_univ _)
    rw [hx] at h1
    revert h1
    generalize g x = a; generalize g (QCopyMono.flip x i) = b
    revert a b; decide
  have main : ∀ (T : Finset (Fin n)) (x : Qubits n), (∀ i ∈ T, x i = false) →
      g x ≤ g (fun i => if i ∈ T then true else x i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro x _; simp
    | insert a T ha ih =>
      intro x hx
      refine (ih x fun i hi => hx i (Finset.mem_insert_of_mem hi)).trans ?_
      refine (step _ a ?_).trans (le_of_eq ?_)
      · simp [ha, hx a (Finset.mem_insert_self _ _)]
      · congr 1
        ext i
        by_cases hi : i = a
        · subst hi; simp [flip_same, ha, hx _ (Finset.mem_insert_self _ _)]
        · simp [flip_ne _ hi, hi]
  intro x y hxy
  refine (main (Finset.univ.filter fun i => x i = false ∧ y i = true) x
    (by intro i hi; exact (Finset.mem_filter.1 hi).2.1)).trans
    (le_of_eq ?_)
  congr 1
  ext i
  have := hxy i
  revert this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> cases y i <;> simp

theorem edge_eq (f : Qubits n → Bool) :
    edgeViolProb f = ((∑ i, cnt f i : ℕ) : ℝ) / (2 ^ n * n) := by
  unfold edgeViolProb
  congr 2
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem far_bound (f : Qubits n → Bool) (ε : ℝ) (h : IsFar ε f) :
    ε ≤ ((∑ i, cnt f i : ℕ) : ℝ) / 2 ^ n := by
  obtain ⟨g, h1, h2, h3⟩ := exists_sorted f Finset.univ
  refine (h g (mono_of_cnt g fun i => h1 i (Finset.mem_univ _))).trans ?_
  unfold relDist
  gcongr
  exact h3

end Eq3

end
section

open QAlgorithms QCopyMono

namespace Tal
open Pth (b01)
variable {n : ℕ}

/-- average over the cube -/
noncomputable def av (φ : Qubits n → ℝ) : ℝ := (∑ m, φ m) / 2 ^ n

theorem av_mono {φ ψ : Qubits n → ℝ} (h : ∀ m, φ m ≤ ψ m) : av φ ≤ av ψ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => h m) (by positivity)
theorem av_nonneg {φ : Qubits n → ℝ} (h : ∀ m, 0 ≤ φ m) : 0 ≤ av φ :=
  div_nonneg (Finset.sum_nonneg fun m _ => h m) (by positivity)
theorem av_add (φ ψ : Qubits n → ℝ) : av (fun m => φ m + ψ m) = av φ + av ψ := by
  unfold av; rw [Finset.sum_add_distrib, add_div]
theorem av_mul (c : ℝ) (φ : Qubits n → ℝ) : av (fun m => c * φ m) = c * av φ := by
  unfold av; rw [← Finset.mul_sum, mul_div_assoc]
theorem av_const (c : ℝ) : av (fun _ : Qubits n => c) = c := by
  unfold av; simp
theorem av_comm {k : ℕ} (φ : Qubits n → Qubits k → ℝ) :
    av (fun m => av (fun x => φ m x)) = av (fun x => av (fun m => φ m x)) := by
  unfold av; rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_right_comm]
theorem av_co (φ : Qubits n → ℝ) : av (fun m => φ (fun i => !m i)) = av φ := by
  unfold av; congr 1
  exact Fintype.sum_equiv ⟨fun m i => !m i, fun m i => !m i, fun m => by ext; simp, fun m => by ext; simp⟩
    _ _ fun _ => rfl
theorem av_flip (i : Fin n) (φ : Qubits n → ℝ) : av (fun m => φ (QCopyMono.flip m i)) = av φ := by
  unfold av; congr 1
  exact Fintype.sum_equiv ⟨fun x => QCopyMono.flip x i, fun x => QCopyMono.flip x i,
    fun x => Eq3.flip_flip x i, fun x => Eq3.flip_flip x i⟩ _ _ (fun _ => rfl)

theorem av_succ (φ : Qubits (n + 1) → ℝ) :
    av φ = (av (fun y => φ (Fin.cons false y)) + av (fun y => φ (Fin.cons true y))) / 2 := by
  unfold av
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  rw [pow_succ]; field_simp; ring

/-- number of charged sensitive directions of `g` at `m` -/
noncomputable def ct (g : Qubits n → Bool) (C : Qubits n → Fin n → Bool) (m : Qubits n) : ℝ :=
  ∑ i, if g m ≠ g (QCopyMono.flip m i) ∧ C m i = g m then (1 : ℝ) else 0

theorem ct_nonneg (g : Qubits n → Bool) (C m) : 0 ≤ ct g C m :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem mink {ι : Type*} [Fintype ι] (s D : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    Real.sqrt ((∑ i, Real.sqrt (s i)) ^ 2 + (∑ i, D i) ^ 2) ≤ ∑ i, Real.sqrt (s i + D i ^ 2) := by
  have h := norm_sum_le (Finset.univ : Finset ι)
    (fun i => ((Real.sqrt (s i) : ℝ) : ℂ) + ((D i : ℝ) : ℂ) * Complex.I)
  simp only [Complex.norm_add_mul_I, Real.sq_sqrt (hs _)] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    Complex.norm_add_mul_I] at h
  exact h

theorem mink_av (s D : Qubits n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    Real.sqrt (av (fun i => Real.sqrt (s i)) ^ 2 + av D ^ 2) ≤ av (fun i => Real.sqrt (s i + D i ^ 2)) := by
  have h := mink s D hs
  unfold av
  rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem flip_cons_zero (b : Bool) (y : Qubits n) :
    QCopyMono.flip (Fin.cons b y : Qubits (n + 1)) 0 = Fin.cons (!b) y := by
  unfold QCopyMono.flip; rw [Fin.update_cons_zero]; rfl
theorem flip_cons_succ (b : Bool) (y : Qubits n) (i : Fin n) :
    QCopyMono.flip (Fin.cons b y : Qubits (n + 1)) i.succ = Fin.cons b (QCopyMono.flip y i) := by
  unfold QCopyMono.flip; rw [Fin.cons_succ, Fin.cons_update]

theorem ct_cons (g : Qubits (n + 1) → Bool) (C) (b : Bool) (y : Qubits n) :
    ct g C (Fin.cons b y) = ct (fun y => g (Fin.cons b y)) (fun y i => C (Fin.cons b y) i.succ) y +
      (if g (Fin.cons b y) ≠ g (Fin.cons (!b) y) ∧ C (Fin.cons b y) 0 = g (Fin.cons b y) then (1 : ℝ) else 0) ^ 2 := by
  unfold ct
  rw [Fin.sum_univ_succ, add_comm]
  simp only [flip_cons_zero, flip_cons_succ]
  congr 1
  split_ifs <;> norm_num

theorem sqrt_gain (φ δ : ℝ) (h0 : 0 ≤ φ) (h1 : φ ≤ 1 / 8) (h2 : 0 ≤ δ) (h3 : δ ≤ 1) :
    φ + δ ^ 2 / 2 ≤ Real.sqrt (φ ^ 2 + δ ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h4 : δ ^ 2 ≤ 1 := by nlinarith
  have h5 : φ * δ ^ 2 ≤ 1 / 8 * δ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have h6 : δ ^ 2 * δ ^ 2 ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  nlinarith

theorem b01_mem (b : Bool) : 0 ≤ b01 b ∧ b01 b ≤ 1 := by cases b <;> simp [b01]

/-- robust undirected Talagrand inequality, linear variance form -/
theorem und : ∀ (n : ℕ) (g : Qubits n → Bool) (C : Qubits n → Fin n → Bool),
    (∀ m i, C (QCopyMono.flip m i) i = C m i) →
      av (fun m => b01 (g m)) * (1 - av (fun m => b01 (g m))) / 2 ≤ av (fun m => Real.sqrt (ct g C m)) := by
  intro n
  induction n with
  | zero =>
    intro g C _
    have h1 : av (fun m => b01 (g m)) = b01 (g default) := by
      simp [av]
      exact congrArg (fun z => b01 (g z)) (Subsingleton.elim _ _)
    have h2 : b01 (g default) * (1 - b01 (g default)) = 0 := by cases g default <;> simp [b01]
    rw [h1, h2, zero_div]
    exact av_nonneg fun _ => Real.sqrt_nonneg _
  | succ n ih =>
    intro g C hC
    let gg : Bool → Qubits n → Bool := fun b y => g (Fin.cons b y)
    let CC : Bool → Qubits n → Fin n → Bool := fun b y i => C (Fin.cons b y) i.succ
    let D : Bool → Qubits n → ℝ := fun b y =>
      if g (Fin.cons b y) ≠ g (Fin.cons (!b) y) ∧ C (Fin.cons b y) 0 = g (Fin.cons b y) then (1 : ℝ) else 0
    let μ : Bool → ℝ := fun b => av (fun y => b01 (gg b y))
    have hμ : ∀ b, 0 ≤ μ b ∧ μ b ≤ 1 := fun b =>
      ⟨av_nonneg fun _ => (b01_mem _).1, (av_mono fun _ => (b01_mem _).2).trans (av_const 1).le⟩
    have hD : ∀ b, 0 ≤ av (D b) ∧ av (D b) ≤ 1 := fun b =>
      ⟨av_nonneg fun y => by simp only [D]; positivity,
        (av_mono fun y => by simp only [D]; split_ifs <;> norm_num).trans (av_const 1).le⟩
    have hih : ∀ b, μ b * (1 - μ b) / 2 ≤ av (fun y => Real.sqrt (ct (gg b) (CC b) y)) := fun b =>
      ih (gg b) (CC b) (by
        intro y i
        have := hC (Fin.cons b y) i.succ
        rwa [flip_cons_succ] at this)
    have hφ : ∀ b, 0 ≤ μ b * (1 - μ b) / 2 ∧ μ b * (1 - μ b) / 2 ≤ 1 / 8 := fun b => by
      constructor
      · have := hμ b; have : 0 ≤ μ b * (1 - μ b) := mul_nonneg this.1 (by linarith)
        linarith
      · nlinarith [sq_nonneg (μ b - 1 / 2)]
    have hstep : ∀ b, μ b * (1 - μ b) / 2 + av (D b) ^ 2 / 2 ≤
        av (fun y => Real.sqrt (ct g C (Fin.cons b y))) := by
      intro b
      have e : (fun y => Real.sqrt (ct g C (Fin.cons b y))) =
          fun y => Real.sqrt (ct (gg b) (CC b) y + D b y ^ 2) := by
        ext y; rw [ct_cons]
      rw [e]
      refine le_trans ?_ (mink_av _ (D b) fun y => ct_nonneg _ _ _)
      refine (sqrt_gain _ _ (hφ b).1 (hφ b).2 (hD b).1 (hD b).2).trans ?_
      apply Real.sqrt_le_sqrt
      have := pow_le_pow_left₀ (hφ b).1 (hih b) 2
      linarith
    have hdiff : |μ false - μ true| ≤ av (D false) + av (D true) := by
      have h1 : ∀ y, |b01 (gg false y) - b01 (gg true y)| ≤ D false y + D true y := by
        intro y
        have hc := hC (Fin.cons false y) 0
        rw [flip_cons_zero] at hc
        simp only [D, gg, Bool.not_false, Bool.not_true] at hc ⊢
        rw [hc]
        cases g (Fin.cons false y) <;> cases g (Fin.cons true y) <;> cases C (Fin.cons false y) 0 <;>
          simp [b01]
      rw [← av_add, abs_le]
      constructor
      · have : μ true ≤ μ false + av (fun y => D false y + D true y) := by
          rw [← av_add]; exact av_mono fun y => by have := (abs_le.1 (h1 y)).1; linarith
        linarith
      · have : μ false ≤ μ true + av (fun y => D false y + D true y) := by
          rw [← av_add]; exact av_mono fun y => by have := (abs_le.1 (h1 y)).2; linarith
        linarith
    have e1 : av (fun m => b01 (g m)) = (μ false + μ true) / 2 := av_succ _
    rw [e1, av_succ (fun m => Real.sqrt (ct g C m))]
    have a0 := hstep false
    have a1 := hstep true
    have a2 : (μ false - μ true) ^ 2 ≤ (av (D false) + av (D true)) ^ 2 := by
      rw [← sq_abs (μ false - μ true)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    nlinarith [sq_nonneg (av (D false) - av (D true))]

theorem und2 (g : Qubits n → Bool) (C : Qubits n → Fin n → Bool)
    (hC : ∀ m i, C (QCopyMono.flip m i) i = C m i) :
    av (fun m => if g m ≠ g (fun i => !m i) then (1 : ℝ) else 0) ≤
      8 * av (fun m => Real.sqrt (ct g C m)) := by
  have h := und n g C hC
  set μ := av (fun m => b01 (g m)) with hμ
  have h0 : 0 ≤ μ := av_nonneg fun _ => (b01_mem _).1
  have h1 : μ ≤ 1 := (av_mono fun _ => (b01_mem _).2).trans (av_const 1).le
  have h2 : av (fun m : Qubits n => b01 (g (fun i => !m i))) = μ := av_co (fun m => b01 (g m))
  have e1 : av (fun m => if g m ≠ g (fun i => !m i) then (1 : ℝ) else 0) ≤ 2 * μ := by
    have : av (fun m => b01 (g m) + b01 (g (fun i => !m i))) = 2 * μ := by rw [av_add, h2]; ring
    rw [← this]
    apply av_mono; intro m
    cases g m <;> cases g (fun i => !m i) <;> simp [b01]
  have e2 : av (fun m => if g m ≠ g (fun i => !m i) then (1 : ℝ) else 0) ≤ 2 * (1 - μ) := by
    have : av (fun m => (2 : ℝ) + (-1) * (b01 (g m) + b01 (g (fun i => !m i)))) = 2 * (1 - μ) := by
      rw [av_add, av_const, av_mul, av_add, h2]; ring
    rw [← this]
    apply av_mono; intro m
    cases g m <;> cases g (fun i => !m i) <;> simp [b01] <;> norm_num
  rcases le_total μ (1 / 2) with h3 | h3 <;> nlinarith

end Tal

end
section

open QAlgorithms QCopyMono
open Eq3 (srt cnt dcnt)

namespace Tal
variable {n : ℕ}

/-- sort along the coordinates of a word, from left to right -/
def W : List (Fin n) → (Qubits n → Bool) → (Qubits n → Bool)
  | [], f => f
  | a :: w, f => W w (srt a f)

theorem W_append (u v : List (Fin n)) (f) : W (u ++ v) f = W v (W u f) := by
  induction u generalizing f with
  | nil => rfl
  | cons a u ih => exact ih _

theorem dcnt_srt_srt (i : Fin n) (f g : Qubits n → Bool) : dcnt (srt i f) (srt i g) ≤ dcnt f g := by
  have e : ∀ f g : Qubits n → Bool, dcnt f g = ∑ x, if f x ≠ g x then 1 else 0 := by
    intro f g; unfold dcnt; rw [Finset.card_filter]
  suffices h : 2 * dcnt (srt i f) (srt i g) ≤ 2 * dcnt f g by omega
  have two : ∀ φ : Qubits n → ℕ, 2 * ∑ x, φ x = ∑ x, (φ x + φ (QCopyMono.flip x i)) := by
    intro φ; rw [Finset.sum_add_distrib, Eq3.sum_flip]; ring
  rw [e, e, two, two]
  apply Finset.sum_le_sum; intro x _
  simp only [srt, Eq3.flip_same, Eq3.flip_flip]
  rcases Bool.eq_false_or_eq_true (x i) with hp | hp <;>
  rcases Bool.eq_false_or_eq_true (f x) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (f (QCopyMono.flip x i)) with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (g x) with h3 | h3 <;>
  rcases Bool.eq_false_or_eq_true (g (QCopyMono.flip x i)) with h4 | h4 <;>
  simp [hp, h1, h2, h3, h4]

theorem dcnt_W (w : List (Fin n)) (f g : Qubits n → Bool) : dcnt (W w f) (W w g) ≤ dcnt f g := by
  induction w generalizing f g with
  | nil => exact le_rfl
  | cons a w ih => exact (ih _ _).trans (dcnt_srt_srt a f g)

theorem cnt_W_le (w : List (Fin n)) (f) (i) : cnt (W w f) i ≤ cnt f i := by
  induction w generalizing f with
  | nil => exact le_rfl
  | cons a w ih => exact (ih _).trans (Eq3.cnt_srt_le f a i)

theorem cnt_W (w : List (Fin n)) (f) (i) (hi : i ∈ w) : cnt (W w f) i = 0 := by
  induction w generalizing f with
  | nil => simp at hi
  | cons a w ih =>
    rcases List.mem_cons.1 hi with h | h
    · subst h
      have := cnt_W_le w (srt i f) i
      rw [Eq3.cnt_srt_self] at this; exact Nat.le_zero.1 this
    · exact ih _ h

theorem eq_of_dcnt {f g : Qubits n → Bool} (h : dcnt f g = 0) : f = g := by
  unfold dcnt at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  ext x; have := h (Finset.mem_univ x); push Not at this; rw [this]

theorem W_fix (w : List (Fin n)) (f) (h : ∀ i ∈ w, cnt f i = 0) : W w f = f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h1 : srt a f = f := by
      symm; apply eq_of_dcnt; rw [Eq3.dcnt_srt]; exact h a (by simp)
    show W w (srt a f) = f
    rw [h1]; exact ih fun i hi => h i (by simp [hi])

theorem W_idem (w : List (Fin n)) (f) : W w (W w f) = W w f := W_fix w _ fun i hi => cnt_W w f i hi

theorem W_mono (w : List (Fin n)) (h : ∀ i, i ∈ w) (f) : Monotone (W w f) :=
  Eq3.mono_of_cnt _ fun i => cnt_W w f i (h i)

/-- distance to monotone (count) -/
noncomputable def dm (f : Qubits n → Bool) : ℕ := sInf {k | ∃ g, Monotone g ∧ dcnt f g = k}

theorem dm_spec (f : Qubits n → Bool) : ∃ g, Monotone g ∧ dcnt f g = dm f := by
  have h : {k | ∃ g, Monotone g ∧ dcnt f g = k}.Nonempty :=
    ⟨_, fun _ => true, fun _ _ _ => le_rfl, rfl⟩
  exact Nat.sInf_mem h

theorem dm_le (f g : Qubits n → Bool) (h : Monotone g) : dm f ≤ dcnt f g := Nat.sInf_le ⟨g, h, rfl⟩

theorem dm_tri (f g : Qubits n → Bool) : dm f ≤ dcnt f g + dm g := by
  obtain ⟨h, h1, h2⟩ := dm_spec g
  rw [← h2]; exact (dm_le f h h1).trans (Eq3.dcnt_tri f g h)

theorem dm_mono (f : Qubits n → Bool) (h : Monotone f) : dm f = 0 := by
  have := dm_le f f h
  have e : dcnt f f = 0 := by simp [dcnt]
  omega

theorem dm_split (A B : List (Fin n)) (f) :
    dm (W B f) ≤ dcnt (W A f) (W B f) + dm (W (A ++ B) f) := by
  have h1 := dm_tri (W B f) (W B (W A f))
  have h2 := dcnt_W B (W B f) (W A f)
  rw [W_idem] at h2
  have h3 : dcnt (W B f) (W A f) = dcnt (W A f) (W B f) := by
    unfold dcnt; congr 1; ext x; simp [ne_comm]
  rw [W_append]; omega

theorem dcnt_W_self (w : List (Fin n)) (f) : dcnt f (W w f) ≤ w.length * 2 ^ n := by
  induction w generalizing f with
  | nil => simp [W, dcnt]
  | cons a w ih =>
    have h1 := Eq3.dcnt_tri f (srt a f) (W w (srt a f))
    have h2 := ih (srt a f)
    have h3 : dcnt f (srt a f) ≤ 2 ^ n := by
      refine (Finset.card_le_univ _).trans ?_
      simp
    show dcnt f (W w (srt a f)) ≤ _
    rw [List.length_cons, Nat.succ_mul]; omega

end Tal

end
section

open QAlgorithms QCopyMono
open Eq3 (srt cnt dcnt flip_same flip_ne flip_comm)

namespace Tal
variable {n : ℕ}

/-- a charged token -/
def tk (fut : Bool) (u v b c : Bool) : Bool :=
  if fut then (u == !b) && (v == b) && (c == u) else (u != v) && (c == u)

/-- recolouring after sorting a line -/
def nc (u0 u1 v0 v1 c0 c1 lev : Bool) : Bool :=
  if (u0 != v0) && (u1 != v1) then (if lev then c0 && c1 else c0 || c1)
  else if u0 != v0 then c0 else c1

theorem nc_symm : ∀ u0 u1 v0 v1 c0 c1 lev, nc u0 u1 v0 v1 c0 c1 lev = nc v0 v1 u0 u1 c0 c1 lev := by
  decide

/-- how the tokens of a line move when the line is sorted -/
def Rel (u0 u1 t0 t1 s0 s1 : Bool) : Prop :=
  (u0 = true → u1 = true → s0 = (t0 || t1) ∧ s1 = (t0 && t1)) ∧
  (u0 = false → u1 = false → s1 = (t0 || t1) ∧ s0 = (t0 && t1)) ∧
  (u0 = true → u1 = false → (s1 = true → t0 = true) ∧ (s0 = true → t1 = true)) ∧
  (u0 = false → u1 = true → (s0 = true → t0 = true) ∧ (s1 = true → t1 = true))

instance (a b c d e f) : Decidable (Rel a b c d e f) := by unfold Rel; infer_instance

theorem rel_line : ∀ fut b u0 u1 v0 v1 c0 c1 : Bool,
    Rel u0 u1 (tk fut u0 v0 b c0) (tk fut u1 v1 b c1)
      (tk fut (u0 && u1) (v0 && v1) b (nc u0 u1 v0 v1 c0 c1 false))
      (tk fut (u1 || u0) (v1 || v0) b (nc u0 u1 v0 v1 c0 c1 true)) := by decide

theorem rel_self : ∀ u0 u1 c : Bool,
    Rel u0 u1 (tk true u0 u1 false c) (tk true u1 u0 true c)
      (tk false (u0 && u1) u0 false c) (tk false (u1 || u0) u1 true c) := by decide

theorem sqrt_exch {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : a + b = c + d)
    (h1 : c ≤ a) (h2 : c ≤ b) : Real.sqrt c + Real.sqrt d ≤ Real.sqrt a + Real.sqrt b := by
  have ha : 0 ≤ a := hc.trans h1
  have hb : 0 ≤ b := hc.trans h2
  apply le_of_sq_le_sq _ (by positivity)
  have e1 : Real.sqrt c * Real.sqrt d ≤ Real.sqrt a * Real.sqrt b := by
    rw [← Real.sqrt_mul hc, ← Real.sqrt_mul ha]
    apply Real.sqrt_le_sqrt
    have : d = a + b - c := by linarith
    subst this
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  nlinarith [Real.sq_sqrt hc, Real.sq_sqrt hd, Real.sq_sqrt ha, Real.sq_sqrt hb]

noncomputable def num (t : Fin n → Bool) : ℝ := ((Finset.univ.filter fun i => t i = true).card : ℝ)

theorem num_nonneg (t : Fin n → Bool) : 0 ≤ num t := Nat.cast_nonneg _

theorem num_mono {t s : Fin n → Bool} (h : ∀ i, t i = true → s i = true) : num t ≤ num s := by
  unfold num; apply Nat.cast_le.2; apply Finset.card_le_card
  intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h i

theorem num_or_and (t s : Fin n → Bool) :
    num (fun i => t i || s i) + num (fun i => t i && s i) = num t + num s := by
  unfold num
  rw [← Nat.cast_add, ← Nat.cast_add]
  congr 1
  rw [← Finset.card_union_add_card_inter (Finset.univ.filter fun i => t i = true)
    (Finset.univ.filter fun i => s i = true)]
  congr 2 <;> ext i <;> simp

theorem line_ineq (u0 u1 : Bool) (t0 t1 s0 s1 : Fin n → Bool)
    (h : ∀ i, Rel u0 u1 (t0 i) (t1 i) (s0 i) (s1 i)) :
    Real.sqrt (num s0) + Real.sqrt (num s1) ≤ Real.sqrt (num t0) + Real.sqrt (num t1) := by
  have hs := num_or_and t0 t1
  have i1 : num (fun i => t0 i && t1 i) ≤ num t0 := num_mono fun i h => by
    simp at h; exact h.1
  have i2 : num (fun i => t0 i && t1 i) ≤ num t1 := num_mono fun i h => by
    simp at h; exact h.2
  have key := sqrt_exch (num_nonneg (fun i => t0 i && t1 i)) (num_nonneg (fun i => t0 i || t1 i))
    (by linarith) i1 i2
  cases u0 <;> cases u1
  · have e1 : s1 = fun i => t0 i || t1 i := funext fun i => ((h i).2.1 rfl rfl).1
    have e0 : s0 = fun i => t0 i && t1 i := funext fun i => ((h i).2.1 rfl rfl).2
    rw [e0, e1]; exact key
  · have e1 := Real.sqrt_le_sqrt (num_mono fun i => ((h i).2.2.2 rfl rfl).1)
    have e2 := Real.sqrt_le_sqrt (num_mono fun i => ((h i).2.2.2 rfl rfl).2)
    linarith
  · have e1 := Real.sqrt_le_sqrt (num_mono fun i => ((h i).2.2.1 rfl rfl).1)
    have e2 := Real.sqrt_le_sqrt (num_mono fun i => ((h i).2.2.1 rfl rfl).2)
    linarith
  · have e1 : s0 = fun i => t0 i || t1 i := funext fun i => ((h i).1 rfl rfl).1
    have e0 : s1 = fun i => t0 i && t1 i := funext fun i => ((h i).1 rfl rfl).2
    rw [e0, e1, add_comm]; exact key

abbrev Fam (n : ℕ) := Qubits n → Qubits n → Bool
abbrev Col (n : ℕ) := Qubits n → Qubits n → Fin n → Bool

/-- the value compared with `F m x` in direction `i` -/
def nb (w : List (Fin n)) (F : Fam n) (m x : Qubits n) (i : Fin n) : Bool :=
  if i ∈ w then F m (QCopyMono.flip x i) else F (QCopyMono.flip m i) x

def tok (w : List (Fin n)) (F : Fam n) (C : Col n) (m x : Qubits n) (i : Fin n) : Bool :=
  tk (decide (i ∈ w)) (F m x) (nb w F m x i) (x i) (C m x i)

def lo (a : Fin n) (x : Qubits n) : Qubits n := if x a then QCopyMono.flip x a else x
def hi (a : Fin n) (x : Qubits n) : Qubits n := if x a then x else QCopyMono.flip x a

theorem lo_flip (a : Fin n) (x : Qubits n) : lo a (QCopyMono.flip x a) = lo a x := by
  unfold lo; rw [flip_same]; cases x a <;> simp [Eq3.flip_flip]
theorem hi_flip (a : Fin n) (x : Qubits n) : hi a (QCopyMono.flip x a) = hi a x := by
  unfold hi; rw [flip_same]; cases x a <;> simp [Eq3.flip_flip]
theorem lo_flip_ne {a j : Fin n} (h : j ≠ a) (x : Qubits n) :
    lo a (QCopyMono.flip x j) = QCopyMono.flip (lo a x) j := by
  unfold lo; rw [flip_ne x (Ne.symm h)]; cases x a <;> simp [flip_comm x j a]
theorem hi_flip_ne {a j : Fin n} (h : j ≠ a) (x : Qubits n) :
    hi a (QCopyMono.flip x j) = QCopyMono.flip (hi a x) j := by
  unfold hi; rw [flip_ne x (Ne.symm h)]; cases x a <;> simp [flip_comm x j a]

/-- one sorting step on families -/
def Fs (a : Fin n) (F : Fam n) : Fam n := fun m => if m a then srt a (F m) else F m

def Cs (a : Fin n) (w : List (Fin n)) (F : Fam n) (C : Col n) : Col n := fun m x i =>
  if m a = true ∧ i ≠ a then
    nc (F m (lo a x)) (F m (hi a x)) (nb w F m (lo a x) i) (nb w F m (hi a x) i)
      (C m (lo a x) i) (C m (hi a x) i) (x a)
  else C m x i

structure Hyp (w : List (Fin n)) (F : Fam n) (C : Col n) : Prop where
  h1 : ∀ i ∈ w, ∀ m, F (QCopyMono.flip m i) = F m
  h2 : ∀ i ∈ w, ∀ m, C (QCopyMono.flip m i) = C m
  h3 : ∀ i ∈ w, ∀ m x, C m (QCopyMono.flip x i) i = C m x i
  h4 : ∀ i, i ∉ w → ∀ m x, C (QCopyMono.flip m i) x i = C m x i

theorem hyp_step {a : Fin n} {w : List (Fin n)} (hw : (a :: w).Nodup) {F : Fam n} {C : Col n}
    (h : Hyp (a :: w) F C) : Hyp w (Fs a F) (Cs a w F C) := by
  have haw : a ∉ w := (List.nodup_cons.1 hw).1
  have hne : ∀ i ∈ w, i ≠ a := fun i hi e => haw (e ▸ hi)
  constructor
  · intro i hi m
    unfold Fs
    rw [flip_ne m (Ne.symm (hne i hi)), h.h1 i (by simp [hi]) m]
  · intro i hi m
    funext x j
    unfold Cs
    rw [flip_ne m (Ne.symm (hne i hi)), h.h1 i (by simp [hi]) m, h.h2 i (by simp [hi]) m]
    have : ∀ y, nb w F (QCopyMono.flip m i) y j = nb w F m y j := by
      intro y; unfold nb
      rw [h.h1 i (by simp [hi]) m, flip_comm m i j, h.h1 i (by simp [hi])]
    simp only [this]
  · intro i hi m x
    unfold Cs
    have hia := hne i hi
    have e : ∀ y, nb w F m y i = F m (QCopyMono.flip y i) := by intro y; unfold nb; rw [if_pos hi]
    simp only [e, lo_flip_ne hia, hi_flip_ne hia, Eq3.flip_flip, h.h3 i (by simp [hi]),
      flip_ne x (Ne.symm hia)]
    rw [nc_symm]
  · intro i hi m x
    by_cases hia : i = a
    · subst hia
      unfold Cs
      simp only [ne_eq, not_true_eq_false, and_false, if_false]
      rw [h.h2 i (by simp) m]
    · have hi' : i ∉ a :: w := by simp [hia, hi]
      unfold Cs
      have e : ∀ m y, nb w F m y i = F (QCopyMono.flip m i) y := by intro m y; unfold nb; rw [if_neg hi]
      simp only [e, Eq3.flip_flip, h.h4 i hi', flip_ne m (Ne.symm hia)]
      rw [nc_symm]

theorem num_lines (a : Fin n) (φ ψ : Qubits n → ℝ)
    (h : ∀ x, x a = false → φ x + φ (QCopyMono.flip x a) ≤ ψ x + ψ (QCopyMono.flip x a)) :
    av φ ≤ av ψ := by
  have e : ∀ φ : Qubits n → ℝ, 2 * av φ = av (fun x => φ x + φ (QCopyMono.flip x a)) := by
    intro φ; rw [av_add, av_flip]; ring
  suffices 2 * av φ ≤ 2 * av ψ by linarith
  rw [e, e]
  apply av_mono; intro x
  cases hx : x a
  · exact h x hx
  · have := h (QCopyMono.flip x a) (by rw [flip_same, hx]; rfl)
    rw [Eq3.flip_flip] at this; linarith

theorem step_ineq {a : Fin n} {w : List (Fin n)} (hw : (a :: w).Nodup) {F : Fam n} {C : Col n}
    (h : Hyp (a :: w) F C) (m : Qubits n) :
    av (fun x => Real.sqrt (num (tok w (Fs a F) (Cs a w F C) m x))) ≤
      av (fun x => Real.sqrt (num (tok (a :: w) F C m x))) := by
  have haw : a ∉ w := (List.nodup_cons.1 hw).1
  cases hm : m a
  · apply le_of_eq
    congr 1; funext x; congr 2; funext i
    have hF : Fs a F m = F m := by unfold Fs; rw [hm]; rfl
    have hC : Cs a w F C m x i = C m x i := by unfold Cs; rw [hm]; simp
    unfold tok
    rw [hF, hC]
    by_cases hia : i = a
    · subst hia
      have e1 : nb w (Fs i F) m x i = srt i (F m) x := by
        unfold nb; rw [if_neg haw]; unfold Fs
        rw [flip_same, hm, h.h1 i (by simp) m]; rfl
      have e2 : nb (i :: w) F m x i = F m (QCopyMono.flip x i) := by
        unfold nb; rw [if_pos (by simp)]
      rw [e1, e2, decide_eq_false haw, decide_eq_true (by simp : i ∈ i :: w)]
      unfold srt
      generalize F m x = u; generalize F m (QCopyMono.flip x i) = v
      generalize C m x i = c; generalize x i = b
      revert u v c b; decide
    · have e0 : decide (i ∈ a :: w) = decide (i ∈ w) := by simp [hia]
      have e1 : nb w (Fs a F) m x i = nb (a :: w) F m x i := by
        unfold nb
        by_cases hi : i ∈ w
        · rw [if_pos hi, if_pos (by simp [hi]), hF]
        · rw [if_neg hi, if_neg (by simp [hia, hi])]
          unfold Fs; rw [flip_ne m (Ne.symm hia), hm]; rfl
      rw [e0, e1]
  · apply num_lines a
    intro x hx
    have hx' : (QCopyMono.flip x a) a = true := by rw [flip_same, hx]; rfl
    have hF : ∀ m', m' a = true → Fs a F m' = srt a (F m') := by
      intro m' h'; unfold Fs; rw [h']; rfl
    have s0 : ∀ f : Qubits n → Bool, ∀ y : Qubits n, y a = false →
        srt a f y = (f y && f (QCopyMono.flip y a)) := by
      intro f y hy; unfold srt; rw [hy]; rfl
    have s1 : ∀ f : Qubits n → Bool, ∀ y : Qubits n, y a = false →
        srt a f (QCopyMono.flip y a) = (f (QCopyMono.flip y a) || f y) := by
      intro f y hy; unfold srt; rw [flip_same, hy, Eq3.flip_flip]; rfl
    refine line_ineq (F m x) (F m (QCopyMono.flip x a)) _ _ _ _ fun i => ?_
    by_cases hia : i = a
    · subst hia
      have := rel_self (F m x) (F m (QCopyMono.flip x i)) (C m x i)
      convert this using 1
      · unfold tok nb
        rw [if_pos (by simp), decide_eq_true (by simp : i ∈ i :: w), hx]
      · unfold tok nb
        rw [if_pos (by simp), decide_eq_true (by simp : i ∈ i :: w), hx', Eq3.flip_flip,
          h.h3 i (by simp)]
      · unfold tok nb Cs
        rw [if_neg haw, decide_eq_false haw, hF m hm, s0 _ x hx, hx]
        have : Fs i F (QCopyMono.flip m i) = F m := by
          unfold Fs; rw [flip_same, hm, h.h1 i (by simp) m]; rfl
        rw [this]; simp
      · unfold tok nb Cs
        rw [if_neg haw, decide_eq_false haw, hF m hm, s1 _ x hx, hx']
        have : Fs i F (QCopyMono.flip m i) = F m := by
          unfold Fs; rw [flip_same, hm, h.h1 i (by simp) m]; rfl
        rw [this]; simp [h.h3 i (by simp : i ∈ i :: w)]
    · have e0 : decide (i ∈ a :: w) = decide (i ∈ w) := by simp [hia]
      have en : ∀ y, nb (a :: w) F m y i = nb w F m y i := by
        intro y; unfold nb
        by_cases hi : i ∈ w
        · rw [if_pos hi, if_pos (by simp [hi])]
        · rw [if_neg hi, if_neg (by simp [hia, hi])]
      have hxi : (QCopyMono.flip x a) i = x i := flip_ne x hia
      have := rel_line (decide (i ∈ w)) (x i) (F m x) (F m (QCopyMono.flip x a)) (nb w F m x i)
        (nb w F m (QCopyMono.flip x a) i) (C m x i) (C m (QCopyMono.flip x a) i)
      convert this using 1
      · unfold tok; rw [e0, en]
      · unfold tok; rw [e0, en, hxi]
      · have c1 : Cs a w F C m x i = nc (F m x) (F m (QCopyMono.flip x a)) (nb w F m x i)
            (nb w F m (QCopyMono.flip x a) i) (C m x i) (C m (QCopyMono.flip x a) i) false := by
          unfold Cs lo hi; simp [hm, hia, hx]
        have c2 : nb w (Fs a F) m x i = (nb w F m x i && nb w F m (QCopyMono.flip x a) i) := by
          unfold nb
          by_cases hi : i ∈ w
          · simp only [if_pos hi]
            rw [hF m hm, s0 _ _ (by rw [flip_ne x (Ne.symm hia), hx]), flip_comm x i a]
          · simp only [if_neg hi]
            rw [hF _ (by rw [flip_ne m (Ne.symm hia), hm]), s0 _ _ hx]
        unfold tok; rw [c1, c2, hF m hm, s0 _ _ hx]
      · have c1 : Cs a w F C m (QCopyMono.flip x a) i = nc (F m x) (F m (QCopyMono.flip x a)) (nb w F m x i)
            (nb w F m (QCopyMono.flip x a) i) (C m x i) (C m (QCopyMono.flip x a) i) true := by
          unfold Cs; rw [lo_flip, hi_flip]; unfold lo hi; simp [hm, hia, hx, hx']
        have c2 : nb w (Fs a F) m (QCopyMono.flip x a) i =
            (nb w F m (QCopyMono.flip x a) i || nb w F m x i) := by
          unfold nb
          by_cases hi : i ∈ w
          · simp only [if_pos hi]
            rw [hF m hm, ← flip_comm x i a, s1 _ _ (by rw [flip_ne x (Ne.symm hia), hx])]
          · simp only [if_neg hi]
            rw [hF _ (by rw [flip_ne m (Ne.symm hia), hm]), s1 _ _ hx]
        unfold tok; rw [c1, c2, hF m hm, s1 _ _ hx, hxi]

theorem track (w : List (Fin n)) : w.Nodup → ∀ (F : Fam n) (C : Col n), Hyp w F C →
    ∃ C' : Col n, (∀ m x i, C' (QCopyMono.flip m i) x i = C' m x i) ∧
      ∀ m, av (fun x => Real.sqrt (num (tok [] (fun m => W (w.filter fun i => m i) (F m)) C' m x))) ≤
        av (fun x => Real.sqrt (num (tok w F C m x))) := by
  induction w with
  | nil => intro _ F C h; exact ⟨C, fun m x i => h.h4 i (by simp) m x, fun m => le_rfl⟩
  | cons a w ih =>
    intro hw F C h
    obtain ⟨C', h1, h2⟩ := ih (List.nodup_cons.1 hw).2 _ _ (hyp_step hw h)
    refine ⟨C', h1, fun m => ?_⟩
    refine le_trans (le_of_eq ?_) ((h2 m).trans (step_ineq hw h m))
    have : (fun m : Qubits n => W ((a :: w).filter fun i => m i) (F m)) =
        fun m => W (w.filter fun i => m i) (Fs a F m) := by
      funext m
      cases hm : m a <;> simp [hm, Fs, W]
    rw [this]

end Tal

end
section

open QAlgorithms QCopyMono
open Eq3 (srt cnt dcnt flip_same flip_ne flip_comm)

namespace Tal
open Pth (b01)
variable {n : ℕ}

theorem upd_flip (x : Qubits n) (i : Fin n) (b : Bool) :
    Function.update (QCopyMono.flip x i) i b = Function.update x i b := by
  unfold QCopyMono.flip; rw [Function.update_idem]

def c0 (col : Qubits n → Qubits n → Bool) : Col n := fun _ x i =>
  col (Function.update x i false) (Function.update x i true)

def Vt (f : Qubits n → Bool) (col : Qubits n → Qubits n → Bool) (x : Qubits n) (i : Fin n) : Bool :=
  tk true (f x) (f (QCopyMono.flip x i)) (x i) (c0 col x x i)

noncomputable def T (f : Qubits n → Bool) (col : Qubits n → Qubits n → Bool) (w : List (Fin n)) : ℝ :=
  av (fun x => Real.sqrt (num fun i => decide (i ∈ w) && Vt f col x i))

theorem T_nonneg (f : Qubits n → Bool) (col) (w) : 0 ≤ T f col w := av_nonneg fun _ => Real.sqrt_nonneg _

theorem tok_init (f : Qubits n → Bool) (col) (w : List (Fin n)) (m x : Qubits n) (i : Fin n) :
    tok w (fun _ => f) (c0 col) m x i = (decide (i ∈ w) && Vt f col x i) := by
  unfold tok nb Vt
  by_cases hi : i ∈ w
  · simp [hi]; rfl
  · simp [hi, tk]

theorem hyp_init (f : Qubits n → Bool) (col) (w : List (Fin n)) : Hyp w (fun _ => f) (c0 col) := by
  constructor
  · intros; rfl
  · intros; rfl
  · intro i _ m x; unfold c0; rw [upd_flip, upd_flip]
  · intros; rfl

theorem dcnt_av (f g : Qubits n → Bool) :
    (dcnt f g : ℝ) / 2 ^ n = av (fun x => if f x ≠ g x then (1 : ℝ) else 0) := by
  unfold dcnt av; rw [Finset.card_filter]; push_cast; rfl

theorem err_le (f : Qubits n → Bool) (col) (w : List (Fin n)) (hw : w.Nodup) :
    av (fun m => (dcnt (W (w.filter fun i => m i) f) (W (w.filter fun i => !m i) f) : ℝ) / 2 ^ n) ≤
      8 * T f col w := by
  obtain ⟨C, h1, h2⟩ := track w hw (fun _ => f) (c0 col) (hyp_init f col w)
  simp only [dcnt_av]
  rw [av_comm]
  have key : ∀ x, av (fun m : Qubits n => if W (w.filter fun i => m i) f x ≠ W (w.filter fun i => !m i) f x
      then (1 : ℝ) else 0) ≤
      8 * av (fun m => Real.sqrt (num (tok [] (fun m => W (w.filter fun i => m i) f) C m x))) := by
    intro x
    have h := und2 (fun m : Qubits n => W (w.filter fun i => m i) f x) (fun m i => C m x i)
      (fun m i => h1 m x i)
    refine h.trans (le_of_eq ?_)
    congr 2; funext m; congr 1
    unfold ct num
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro i _
    apply if_congr _ rfl rfl
    unfold tok nb tk
    simp
  refine (av_mono key).trans ?_
  rw [av_mul, av_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (av_mono h2).trans (le_of_eq ?_)
  have : ∀ m, av (fun x => Real.sqrt (num (tok w (fun _ => f) (c0 col) m x))) = T f col w := by
    intro m; unfold T; congr 1; funext x; congr 2; funext i; exact tok_init f col w m x i
  simp only [this, av_const]

/-! ### Halving operators on words -/

noncomputable def Rr (Φ : List (Fin n) → ℝ) (w : List (Fin n)) : ℝ :=
  av (fun m : Qubits n => Φ (w.filter fun i => m i))
noncomputable def Pp (Φ : List (Fin n) → ℝ) (w : List (Fin n)) : ℝ :=
  av (fun m : Qubits n => Φ ((w.filter fun i => m i) ++ (w.filter fun i => !m i)))

theorem RP (Φ : List (Fin n) → ℝ) : Rr (Pp Φ) = Pp (Rr Φ) := by
  funext w
  unfold Rr Pp
  rw [av_comm]
  congr 1; funext m; congr 1; funext m'
  rw [List.filter_append, List.filter_filter, List.filter_filter, List.filter_filter, List.filter_filter]
  congr 2 <;> · congr 1; funext i; rw [Bool.and_comm]

theorem mem_split (w : List (Fin n)) (m : Qubits n) (i : Fin n) :
    i ∈ (w.filter fun i => m i) ++ (w.filter fun i => !m i) ↔ i ∈ w := by
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  cases m i <;> simp

theorem nodup_split {w : List (Fin n)} (hw : w.Nodup) (m : Qubits n) :
    ((w.filter fun i => m i) ++ (w.filter fun i => !m i)).Nodup := by
  rw [List.nodup_append']
  refine ⟨hw.filter _, hw.filter _, ?_⟩
  intro i h1 h2
  rw [List.mem_filter] at h1 h2
  rw [h1.2] at h2; simp at h2

theorem T_split (f : Qubits n → Bool) (col) (w) (m : Qubits n) :
    T f col ((w.filter fun i => m i) ++ (w.filter fun i => !m i)) = T f col w := by
  unfold T; congr 1; funext x; congr 2; funext i; congr 1
  exact decide_eq_decide.2 (mem_split w m i)

theorem av_sqrt (φ : Qubits n → ℝ) (h : ∀ m, 0 ≤ φ m) :
    av (fun m => Real.sqrt (φ m)) ≤ Real.sqrt (av φ) := by
  apply Real.le_sqrt_of_sq_le
  unfold av
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Qubits n)))
    (f := fun m => Real.sqrt (φ m))
  simp only [Real.sq_sqrt (h _), Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h1
  push_cast at h1
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

theorem av_bit (i : Fin n) : av (fun m => b01 (m i)) = 1 / 2 := by
  have h1 := av_flip i (fun m => b01 (m i))
  have h2 : av (fun m : Qubits n => b01 (m i) + b01 (QCopyMono.flip m i i)) = 1 := by
    rw [← av_const (n := n) 1]; congr 1; funext m; rw [flip_same]; cases m i <;> simp [b01]
  rw [av_add, h1] at h2; linarith

theorem num_sum (t : Fin n → Bool) : num t = ∑ i, b01 (t i) := by
  unfold num b01; rw [Finset.card_filter]; push_cast; rfl

theorem av_num (t : Fin n → Bool) : av (fun m : Qubits n => num fun i => m i && t i) = num t / 2 := by
  have e : ∀ m : Qubits n, (num fun i => m i && t i) = ∑ i, b01 (t i) * b01 (m i) := by
    intro m; rw [num_sum]; apply Finset.sum_congr rfl; intro i _
    cases m i <;> cases t i <;> simp [b01]
  simp only [e]
  have : av (fun m : Qubits n => ∑ i, b01 (t i) * b01 (m i)) = ∑ i, av (fun m : Qubits n => b01 (t i) * b01 (m i)) := by
    unfold av; rw [Finset.sum_comm, Finset.sum_div]
  rw [this]
  simp only [av_mul, av_bit]
  rw [num_sum, ← Finset.sum_mul]; ring

theorem RT (f : Qubits n → Bool) (col) (w) : Rr (T f col) w ≤ 3 / 4 * T f col w := by
  unfold Rr T
  rw [av_comm, ← av_mul]
  apply av_mono; intro x
  set t : Fin n → Bool := fun i => decide (i ∈ w) && Vt f col x i with ht
  have e : ∀ m : Qubits n, (num fun i => decide (i ∈ w.filter fun i => m i) && Vt f col x i) =
      num fun i => m i && t i := by
    intro m; congr 1; funext i; rw [ht]
    by_cases h1 : i ∈ w <;> cases h2 : m i <;> simp [h1, h2]
  simp only [e]
  refine (av_sqrt _ fun m => num_nonneg _).trans ?_
  rw [av_num]
  apply Real.sqrt_le_iff.2
  have h0 := num_nonneg t
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt h0]; linarith

theorem Rr_mono {Φ Ψ : List (Fin n) → ℝ} (h : ∀ w, w.Nodup → Φ w ≤ Ψ w) (w) (hw : w.Nodup) :
    Rr Φ w ≤ Rr Ψ w := av_mono fun m => h _ (hw.filter _)

theorem Pk_mono (f : Qubits n → Bool) (col) (c : ℝ) {Φ Ψ : List (Fin n) → ℝ}
    (h : ∀ w, w.Nodup → Φ w ≤ Ψ w + c * T f col w) (k : ℕ) :
    ∀ w, w.Nodup → (Pp^[k] Φ) w ≤ (Pp^[k] Ψ) w + c * T f col w := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro w hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    show av _ ≤ av _ + _
    rw [← av_const (n := n) (c * T f col w), ← av_add]
    apply av_mono; intro m
    have := ih _ (nodup_split hw m)
    rwa [T_split] at this

noncomputable def HH (f : Qubits n → Bool) (w : List (Fin n)) : ℝ := (dm (W w f) : ℝ) / 2 ^ n

theorem base_step (f : Qubits n → Bool) (col) (w) (hw : w.Nodup) :
    Rr (HH f) w ≤ Pp (HH f) w + 8 * T f col w := by
  have h1 : Rr (HH f) w = av (fun m : Qubits n => HH f (w.filter fun i => !m i)) :=
    (av_co (fun m : Qubits n => HH f (w.filter fun i => m i))).symm
  rw [h1]
  refine le_trans ?_ (add_le_add_right (err_le f col w hw) _)
  unfold Pp
  rw [← av_add]
  apply av_mono; intro m
  unfold HH
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := dm_split (w.filter fun i => m i) (w.filter fun i => !m i) f
  rw [add_comm]; exact_mod_cast this

noncomputable def sg : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 + 3 / 4 * sg k

theorem sg_le (k : ℕ) : 0 ≤ sg k ∧ sg k ≤ 4 := by
  induction k with
  | zero => simp [sg]
  | succ k ih => simp only [sg]; constructor <;> linarith [ih.1, ih.2]

theorem claim (f : Qubits n → Bool) (col) (k : ℕ) : ∀ w, w.Nodup →
    (Rr^[k] (HH f)) w ≤ (Pp^[k] (HH f)) w + 8 * sg k * T f col w := by
  induction k with
  | zero => intro w _; simp [sg]
  | succ k ih =>
    intro w hw
    rw [Function.iterate_succ_apply']
    have h1 := Rr_mono ih w hw
    have h2 : Rr (fun w => (Pp^[k] (HH f)) w + 8 * sg k * T f col w) w =
        Rr (Pp^[k] (HH f)) w + 8 * sg k * Rr (T f col) w := by
      unfold Rr; rw [av_add, av_mul]
    have hc : Function.Commute (Rr (n := n)) Pp := RP
    have h3 : Rr (Pp^[k] (HH f)) = Pp^[k] (Rr (HH f)) := (hc.iterate_right k) (HH f)
    have h4 := Pk_mono f col 8 (fun w hw => base_step f col w hw) k w hw
    have h5 := RT f col w
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 8 * sg k by have := (sg_le k).1; positivity)
    rw [h2, h3] at h1
    have e : Pp^[k + 1] (HH f) = Pp^[k] (Pp (HH f)) := Function.iterate_succ_apply _ _ _
    rw [e]
    simp only [sg]
    linarith

theorem Pp_full (k : ℕ) (Φ : List (Fin n) → ℝ) (h : ∀ w : List (Fin n), (∀ i, i ∈ w) → Φ w = 0) :
    ∀ w : List (Fin n), (∀ i, i ∈ w) → (Pp^[k] Φ) w = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro w hw
    rw [Function.iterate_succ_apply']
    show av _ = 0
    rw [← av_const (n := n) 0]
    congr 1; funext m
    exact ih _ fun i => (mem_split w m i).2 (hw i)

theorem av_len (w : List (Fin n)) :
    av (fun m : Qubits n => ((w.filter fun i => m i).length : ℝ)) = w.length / 2 := by
  induction w with
  | nil => simp [av]
  | cons a w ih =>
    have e : ∀ m : Qubits n, (((a :: w).filter fun i => m i).length : ℝ) =
        b01 (m a) + ((w.filter fun i => m i).length : ℝ) := by
      intro m; cases h : m a <;> simp [h, b01, add_comm]
    simp only [e]
    rw [av_add, ih, av_bit, List.length_cons]; push_cast; ring

theorem Rr_lower (c a : ℝ) (Φ : List (Fin n) → ℝ) (h : ∀ w, c - a * w.length ≤ Φ w) (k : ℕ) :
    ∀ w, c - a / 2 ^ k * w.length ≤ (Rr^[k] Φ) w := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro w
    rw [Function.iterate_succ_apply']
    have : av (fun m : Qubits n => c + (-(a / 2 ^ k)) * ((w.filter fun i => m i).length : ℝ)) ≤
        Rr (Rr^[k] Φ) w := av_mono fun m => by have := ih (w.filter fun i => m i); linarith
    rw [av_add, av_const, av_mul, av_len] at this
    refine le_trans (le_of_eq ?_) this
    rw [pow_succ]; field_simp; ring

theorem dm_le_T (f : Qubits n → Bool) (col) : (dm f : ℝ) / 2 ^ n ≤ 32 * T f col (List.finRange n) := by
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) / e)
  have hk2 : (n : ℝ) / 2 ^ k ≤ e := by
    have h2 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at hk
    nlinarith
  have h1 := claim f col k (List.finRange n) (List.nodup_finRange n)
  have h2 := Pp_full k (HH f) (fun w hw => by
    unfold HH; rw [dm_mono _ (W_mono w hw f)]; simp) (List.finRange n) List.mem_finRange
  have h3 := Rr_lower ((dm f : ℝ) / 2 ^ n) 1 (HH f) (fun w => by
    have a1 := dm_tri f (W w f)
    have a2 := dcnt_W_self w f
    have a3 : (dm f : ℝ) ≤ w.length * 2 ^ n + dm (W w f) := by exact_mod_cast a1.trans (by omega)
    unfold HH
    rw [sub_le_iff_le_add, div_add' _ _ _ (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith) k (List.finRange n)
  rw [h2] at h1
  rw [List.length_finRange] at h3
  have h4 := mul_le_mul_of_nonneg_right (sg_le k).2 (T_nonneg f col (List.finRange n))
  have h5 : 1 / 2 ^ k * (n : ℝ) = n / 2 ^ k := by ring
  linarith

theorem num_le_infl (f : Qubits n → Bool) (col) (x : Qubits n) :
    (num fun i => decide (i ∈ List.finRange n) && Vt f col x i) ≤ (inflMinus f col x : ℝ) := by
  classical
  unfold num
  apply Nat.cast_le.2
  have hinj : Function.Injective (fun i => QCopyMono.flip x i) := by
    intro i j h
    by_contra hij
    have := congrFun h i
    simp only [flip_same, flip_ne x hij] at this
    cases hx : x i <;> rw [hx] at this <;> exact absurd this (by decide)
  have hle : ∀ (y : Qubits n) i, y i = false → y ≤ QCopyMono.flip y i := by
    intro y i hy
    rw [Pth.le_iff]; intro j hj
    by_cases h : j = i
    · subst h; rw [hy] at hj; exact absurd hj (by decide)
    · rwa [flip_ne y h]
  unfold inflMinus
  rw [← Finset.card_image_of_injective _ hinj]
  split_ifs with hf
  · apply Finset.card_le_card
    intro y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i, hi, rfl⟩
    simp only [List.mem_finRange, decide_true, Bool.true_and, Vt, tk, if_true, c0, hf,
      Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    have hx : x i = false := by revert h1; cases x i <;> decide
    have u1 : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
    have u2 : Function.update x i true = QCopyMono.flip x i := by unfold QCopyMono.flip; rw [hx]; rfl
    rw [u1, u2] at h3
    exact ⟨⟨hle x i hx, Pth.hw_flip_false x i hx, hf, by rw [h2, hx]⟩, h3⟩
  · have hf' : f x = false := by simpa using hf
    apply Finset.card_le_card
    intro y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i, hi, rfl⟩
    simp only [List.mem_finRange, decide_true, Bool.true_and, Vt, tk, if_true, c0, hf',
      Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    have hx : x i = true := by revert h1; cases x i <;> decide
    have u1 : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
    have u2 : Function.update x i false = QCopyMono.flip x i := by unfold QCopyMono.flip; rw [hx]; rfl
    rw [u1, u2] at h3
    have hy : QCopyMono.flip x i i = false := by rw [flip_same, hx]; rfl
    have := hle (QCopyMono.flip x i) i hy
    rw [Eq3.flip_flip] at this
    exact ⟨⟨this, Pth.hw_flip_true x i hx, by rw [h2, hx], hf'⟩, h3⟩

theorem talagrand (f : Qubits n → Bool) (ε : ℝ) (col : Qubits n → Qubits n → Bool) (h : IsFar ε f) :
    1 / 32 * ε ≤ (∑ x : Qubits n, Real.sqrt (inflMinus f col x)) / 2 ^ n := by
  obtain ⟨g, h1, h2⟩ := dm_spec f
  have h3 : ε ≤ (dm f : ℝ) / 2 ^ n := by rw [← h2]; exact h g h1
  have h4 := dm_le_T f col
  have h5 : T f col (List.finRange n) ≤ (∑ x : Qubits n, Real.sqrt (inflMinus f col x)) / 2 ^ n :=
    av_mono fun x => Real.sqrt_le_sqrt (num_le_infl f col x)
  linarith

end Tal

end
section

open QAlgorithms QCopyMono

namespace L5
open Classical
variable {n : ℕ}

abbrev Ed (n : ℕ) := Qubits n × Qubits n

noncomputable def deg (E : Finset (Ed n)) (v : Qubits n) : ℕ := (E.filter fun e => e.1 = v ∨ e.2 = v).card

theorem deg_mono {E F : Finset (Ed n)} (h : E ⊆ F) (v) : deg E v ≤ deg F v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

noncomputable def ch (E : Finset (Ed n)) (col : Qubits n → Qubits n → Bool) (v : Qubits n) : ℕ :=
  (E.filter fun e => (e.1 = v ∧ col e.1 e.2 = true) ∨ (e.2 = v ∧ col e.1 e.2 = false)).card

noncomputable def Vio (f : Qubits n → Bool) : Finset (Ed n) := Finset.univ.filter fun e => ViolatedEdge f e.1 e.2

theorem viol_flip {f : Qubits n → Bool} {x y : Qubits n} (h : ViolatedEdge f x y) :
    ∃ i, x i = false ∧ y = QCopyMono.flip x i := by
  obtain ⟨h1, h2, _, _⟩ := h
  have h3 := Pth.card_diff h1
  have h4 : (Pth.diff x y).card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h4
  have hm : i ∈ Pth.diff x y := by rw [hi]; simp
  simp only [Pth.diff, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  refine ⟨i, hm.1, ?_⟩
  rw [← Pth.setOnes_diff h1, hi]
  ext j
  by_cases hj : j = i
  · subst hj; simp [setOnes, QCopyMono.flip, hm.1]
  · simp [setOnes, QCopyMono.flip, hj]

theorem deg_le_n (f : Qubits n → Bool) (E : Finset (Ed n)) (hE : ∀ e ∈ E, ViolatedEdge f e.1 e.2) (v) :
    deg E v ≤ n := by
  unfold deg
  have h1 : (E.filter fun e => e.1 = v ∨ e.2 = v).card ≤
      ((Finset.univ : Finset (Fin n)).image fun i => QCopyMono.flip v i).card := by
    refine Finset.card_le_card_of_injOn (fun e => if e.1 = v then e.2 else e.1) ?_ ?_
    · intro e he
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at he
      obtain ⟨i, hi, hy⟩ := viol_flip (hE e he.1)
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      by_cases h : e.1 = v
      · exact ⟨i, by rw [if_pos h, hy, h]⟩
      · have h2 : e.2 = v := he.2.resolve_left h
        exact ⟨i, by rw [if_neg h, ← h2, hy, Eq3.flip_flip]⟩
    · intro e he e' he' heq
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at he he'
      have k := hE e he.1; have k' := hE e' he'.1
      have t1 := k.2.2.1; have t2 := k.2.2.2; have t1' := k'.2.2.1; have t2' := k'.2.2.2
      dsimp only at heq
      by_cases h : e.1 = v <;> by_cases h' : e'.1 = v
      · rw [if_pos h, if_pos h'] at heq; exact Prod.ext (h.trans h'.symm) heq
      · have h2 : e'.2 = v := he'.2.resolve_left h'
        rw [h] at t1; rw [h2] at t2'; rw [t1] at t2'; exact absurd t2' (by decide)
      · have h2 : e.2 = v := he.2.resolve_left h
        rw [h'] at t1'; rw [h2] at t2; rw [t1'] at t2; exact absurd t2 (by decide)
      · rw [if_neg h, if_neg h'] at heq
        exact Prod.ext heq ((he.2.resolve_left h).trans (he'.2.resolve_left h').symm)
  refine h1.trans (Finset.card_image_le.trans ?_)
  simp

theorem sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem peel (f : Qubits n → Bool) (β : ℕ → ℝ)
    (hβ : ∀ (t : ℕ) (E : Finset (Ed n)), (∀ e ∈ E, ViolatedEdge f e.1 e.2) →
      (∀ v, deg E v ≤ 2 ^ (t + 1)) → ∀ b : Bool,
        ((Finset.univ.filter fun v => f v = b ∧ 2 ^ t ≤ deg E v).card : ℝ) ≤ β t) :
    ∀ (s : ℕ) (E : Finset (Ed n)), (∀ e ∈ E, ViolatedEdge f e.1 e.2) → (∀ v, deg E v < 2 ^ s) →
      ∃ col : Qubits n → Qubits n → Bool, ∑ v, Real.sqrt (ch E col v) ≤
        ∑ t ∈ Finset.range s, 2 * β t * Real.sqrt (2 ^ (t + 1)) := by
  intro s
  induction s with
  | zero =>
    intro E _ hd
    refine ⟨fun _ _ => true, le_of_eq ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    apply Finset.sum_eq_zero; intro v _
    have h1 : ch E (fun _ _ => true) v ≤ deg E v := by
      apply Finset.card_le_card; intro e
      simp only [Finset.mem_filter]; rintro ⟨a, b⟩; exact ⟨a, by tauto⟩
    have h2 := hd v
    have : ch E (fun _ _ => true) v = 0 := by rw [pow_zero] at h2; omega
    rw [this]; simp
  | succ s ih =>
    intro E hE hd
    let B : Finset (Qubits n) := Finset.univ.filter fun v => 2 ^ s ≤ deg E v
    let E' : Finset (Ed n) := E.filter fun e => e.1 ∉ B ∧ e.2 ∉ B
    have hE' : E' ⊆ E := Finset.filter_subset _ _
    have hd' : ∀ v, deg E' v < 2 ^ s := by
      intro v
      by_cases hv : v ∈ B
      · have : deg E' v = 0 := by
          unfold deg
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he
          simp only [E', Finset.mem_filter] at he
          rintro (h | h)
          · exact he.2.1 (h ▸ hv)
          · exact he.2.2 (h ▸ hv)
        rw [this]; positivity
      · have : deg E v < 2 ^ s := by
          by_contra h; exact hv (by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        exact (deg_mono hE' v).trans_lt this
    obtain ⟨col', hc⟩ := ih E' (fun e he => hE e (hE' he)) hd'
    let col : Qubits n → Qubits n → Bool := fun x y => if (x, y) ∈ E' then col' x y else decide (x ∈ B)
    refine ⟨col, ?_⟩
    have key : ∀ v, ch E col v ≤ ch E' col' v + (if v ∈ B then 2 ^ (s + 1) else 0) := by
      intro v
      have h1 : (E.filter fun e => (e.1 = v ∧ col e.1 e.2 = true) ∨ (e.2 = v ∧ col e.1 e.2 = false)) ⊆
          (E'.filter fun e => (e.1 = v ∧ col' e.1 e.2 = true) ∨ (e.2 = v ∧ col' e.1 e.2 = false)) ∪
          (if v ∈ B then E.filter (fun e => e.1 = v ∨ e.2 = v) else ∅) := by
        intro e he
        rw [Finset.mem_filter] at he
        rw [Finset.mem_union]
        by_cases hin : e ∈ E'
        · left
          rw [Finset.mem_filter]
          refine ⟨hin, ?_⟩
          have : col e.1 e.2 = col' e.1 e.2 := by simp only [col]; rw [if_pos hin]
          rw [this] at he; exact he.2
        · right
          have hcol : col e.1 e.2 = decide (e.1 ∈ B) := by simp only [col]; rw [if_neg hin]
          have hvB : v ∈ B := by
            rcases he.2 with ⟨a, b⟩ | ⟨a, b⟩
            · rw [hcol, decide_eq_true_eq, a] at b; exact b
            · rw [hcol, decide_eq_false_iff_not] at b
              by_contra hv
              exact hin (Finset.mem_filter.2 ⟨he.1, b, by rw [a]; exact hv⟩)
          rw [if_pos hvB, Finset.mem_filter]
          exact ⟨he.1, by tauto⟩
      refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
      apply Nat.add_le_add le_rfl
      split_ifs with hv
      · exact (hd v).le
      · simp
    have hsq : ∀ v, Real.sqrt (ch E col v) ≤ Real.sqrt (ch E' col' v) +
        (if v ∈ B then Real.sqrt (2 ^ (s + 1)) else 0) := by
      intro v
      have h1 : (ch E col v : ℝ) ≤ ch E' col' v + (if v ∈ B then (2 : ℝ) ^ (s + 1) else 0) := by
        have := key v
        split_ifs at this ⊢ <;> exact_mod_cast this
      refine (Real.sqrt_le_sqrt h1).trans ((sqrt_add_le' (Nat.cast_nonneg _) (by positivity)).trans ?_)
      split_ifs <;> simp
    refine (Finset.sum_le_sum fun v _ => hsq v).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_succ]
    apply add_le_add hc
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have b1 := hβ s E hE (fun v => (hd v).le) true
    have b2 := hβ s E hE (fun v => (hd v).le) false
    have b3 : ((Finset.univ.filter fun v => v ∈ B).card : ℝ) ≤
        ((Finset.univ.filter fun v => f v = true ∧ 2 ^ s ≤ deg E v).card : ℝ) +
        ((Finset.univ.filter fun v => f v = false ∧ 2 ^ s ≤ deg E v).card : ℝ) := by
      rw [← Nat.cast_add]
      apply Nat.cast_le.2
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro v
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      intro h; cases f v <;> simp [h]
    linarith

theorem infl_le_ch (f : Qubits n → Bool) (col) (x : Qubits n) : inflMinus f col x ≤ ch (Vio f) col x := by
  unfold inflMinus ch
  split_ifs with hf
  · refine Finset.card_le_card_of_injOn (fun y => (x, y)) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Vio, Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, Or.inl hy.2⟩
    · intro y _ y' _ h; exact (Prod.ext_iff.1 h).2
  · refine Finset.card_le_card_of_injOn (fun y => (y, x)) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Vio, Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, Or.inr hy.2⟩
    · intro y _ y' _ h; exact (Prod.ext_iff.1 h).1

/-- the graph of Lemma 5 -/
def Graph (f : Qubits n → Bool) (r : ℝ) : Prop :=
  ∃ (j : ℕ) (b : Bool) (A B : Finset (Qubits n)) (E : Finset (Qubits n × Qubits n)),
        2 ^ j ≤ n ∧
        (∀ x ∈ A, f x = b) ∧ (∀ y ∈ B, f y = !b) ∧
        (∀ e ∈ E, ViolatedEdge f e.1 e.2) ∧
        (∀ e ∈ E, (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A)) ∧
        (∀ y ∈ B, (E.filter fun e => e.1 = y ∨ e.2 = y).card = 2 ^ j) ∧
        (∀ x ∈ A, (E.filter fun e => e.1 = x ∨ e.2 = x).card ≤ 2 * 2 ^ j) ∧
        r * ((2 : ℝ) ^ j) ^ (-(5 / 8 : ℝ)) ≤ (B.card : ℝ) / 2 ^ n

theorem build (f : Qubits n → Bool) (t : ℕ) (E : Finset (Ed n)) (hE : ∀ e ∈ E, ViolatedEdge f e.1 e.2)
    (hd : ∀ v, deg E v ≤ 2 ^ (t + 1)) (b : Bool) (r : ℝ) (hr : 0 < r)
    (h : r * ((2 : ℝ) ^ t) ^ (-(5 / 8 : ℝ)) * 2 ^ n <
      ((Finset.univ.filter fun v => f v = b ∧ 2 ^ t ≤ deg E v).card : ℝ)) : Graph f r := by
  let S : Finset (Qubits n) := Finset.univ.filter fun v => f v = b ∧ 2 ^ t ≤ deg E v
  have hS : ∀ y ∈ S, f y = b ∧ 2 ^ t ≤ deg E y := fun y hy => by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hy
  have hch : ∀ y : Qubits n, ∃ F : Finset (Ed n), y ∈ S →
      F ⊆ (E.filter fun e => e.1 = y ∨ e.2 = y) ∧ F.card = 2 ^ t := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨F, h1, h2⟩ := Finset.exists_subset_card_eq (hS y hy).2
      exact ⟨F, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose F hF using hch
  let G : Finset (Ed n) := S.biUnion F
  have hG : ∀ e ∈ G, ∃ y ∈ S, e ∈ F y ∧ e ∈ E ∧ (e.1 = y ∨ e.2 = y) := by
    intro e he
    obtain ⟨y, hy, hey⟩ := Finset.mem_biUnion.1 he
    have := Finset.mem_filter.1 ((hF y hy).1 hey)
    exact ⟨y, hy, hey, this.1, this.2⟩
  have hGE : G ⊆ E := fun e he => by obtain ⟨_, _, _, h, _⟩ := hG e he; exact h
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < S.card := lt_of_le_of_lt (by positivity) h
    exact_mod_cast this
  obtain ⟨y0, hy0⟩ := hne
  refine ⟨t, !b, Finset.univ.filter (fun x => f x = !b), S, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hS y0 hy0).2.trans (deg_le_n f E hE y0)
  · intro x hx; simpa using hx
  · intro y hy; rw [(hS y hy).1, Bool.not_not]
  · intro e he; exact hE e (hGE he)
  · intro e he
    obtain ⟨y, hy, _, heE, hi⟩ := hG e he
    have hv := hE e heE
    have h1 := hv.2.2.1; have h2 := hv.2.2.2
    have h3 := (hS y hy).1
    rcases hi with hi | hi
    · right
      rw [hi] at h1
      refine ⟨by rw [hi]; exact hy, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h2, ← h3, h1]; rfl
    · left
      rw [hi] at h2
      refine ⟨?_, by rw [hi]; exact hy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h1, ← h3, h2]; rfl
  · intro y hy
    have : (G.filter fun e => e.1 = y ∨ e.2 = y) = F y := by
      ext e
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨he, hi⟩
        obtain ⟨y', hy', hey, heE, hi'⟩ := hG e he
        have hv := hE e heE
        have h1 := hv.2.2.1; have h2 := hv.2.2.2
        have h3 := (hS y hy).1; have h4 := (hS y' hy').1
        have : y = y' := by
          rcases hi with hi | hi <;> rcases hi' with hi' | hi'
          · rw [← hi, ← hi']
          · rw [hi, h3] at h1; rw [hi', h4] at h2; rw [h1] at h2; exact absurd h2 (by decide)
          · rw [hi, h3] at h2; rw [hi', h4] at h1; rw [h1] at h2; exact absurd h2 (by decide)
          · rw [← hi, ← hi']
        rw [this]; exact hey
      · intro he
        exact ⟨Finset.mem_biUnion.2 ⟨y, hy, he⟩, (Finset.mem_filter.1 ((hF y hy).1 he)).2⟩
    convert (hF y hy).2 using 2
  · intro x _
    have := (deg_mono hGE x).trans (hd x)
    rw [pow_succ, mul_comm] at this
    refine le_trans (le_of_eq ?_) this
    first
      | rfl
      | (unfold deg; congr)
  · rw [le_div_iff₀ (by positivity)]
    convert h.le using 1

theorem q_facts : ∃ q : ℝ, 0 < q ∧ q ≤ 12 / 13 ∧ ∀ t : ℕ,
    ((2 : ℝ) ^ t) ^ (-(5 / 8 : ℝ)) * Real.sqrt (2 ^ (t + 1)) = Real.sqrt 2 * q ^ t := by
  refine ⟨(2 : ℝ) ^ (-(1 / 8 : ℝ)), by positivity, ?_, ?_⟩
  · have h : ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ 8 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hc
    push Not at hc
    have := pow_lt_pow_left₀ hc (by norm_num) (show 8 ≠ 0 by norm_num)
    rw [h] at this; norm_num at this
  · intro t
    rw [pow_succ, mul_comm ((2 : ℝ) ^ t) 2, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((2 : ℝ) ^ t),
      mul_left_comm, ← Real.rpow_add (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2; ring

theorem lemma5 (f : Qubits n → Bool) (ε : ℝ) (hε : 0 < ε) (hf : IsFar ε f) :
    Graph f (1 / 2000 * ε) := by
  by_contra hno
  let r := 1 / 2000 * ε
  have hr : 0 < r := by positivity
  obtain ⟨col, hcol⟩ := peel f (fun t => r * ((2 : ℝ) ^ t) ^ (-(5 / 8 : ℝ)) * 2 ^ n) (by
    intro t E hE hd b
    by_contra h
    push Not at h
    exact hno (build f t E hE hd b r hr h)) (n + 1) (Vio f)
    (fun e he => (Finset.mem_filter.1 he).2) (fun v => by
      have h1 := deg_le_n f (Vio f) (fun e he => (Finset.mem_filter.1 he).2) v
      have h2 : n < 2 ^ n := Nat.lt_two_pow_self
      have h3 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  have h1 := Tal.talagrand f ε col hf
  obtain ⟨q, q0, q1, hq⟩ := q_facts
  have h2 : ∑ x : Qubits n, Real.sqrt (inflMinus f col x) ≤ ∑ v, Real.sqrt (ch (Vio f) col v) :=
    Finset.sum_le_sum fun x _ => Real.sqrt_le_sqrt (Nat.cast_le.2 (infl_le_ch f col x))
  have h3 : ∑ t ∈ Finset.range (n + 1), 2 * (r * ((2 : ℝ) ^ t) ^ (-(5 / 8 : ℝ)) * 2 ^ n) * Real.sqrt (2 ^ (t + 1)) =
      2 * r * 2 ^ n * Real.sqrt 2 * ∑ t ∈ Finset.range (n + 1), q ^ t := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
    linear_combination (2 * r * 2 ^ n) * hq t
  have h4 : ∑ t ∈ Finset.range (n + 1), q ^ t ≤ 13 := by
    have hg := geom_sum_eq (show q ≠ 1 by linarith) (n + 1)
    rw [hg, div_le_iff_of_neg (by linarith)]
    have : 0 < q ^ (n + 1) := by positivity
    linarith
  have h5 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [h3] at hcol
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h6 : (∑ x : Qubits n, Real.sqrt (inflMinus f col x)) / 2 ^ n ≤ 39 * r := by
    rw [div_le_iff₀ h2n]
    refine (h2.trans hcol).trans ?_
    calc 2 * r * 2 ^ n * Real.sqrt 2 * ∑ t ∈ Finset.range (n + 1), q ^ t
        ≤ 2 * r * 2 ^ n * (3 / 2) * 13 := by
          apply mul_le_mul _ h4 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 39 * r * 2 ^ n := by ring
  have h7 : r = 1 / 2000 * ε := rfl
  linarith

end L5

end
section

open QAlgorithms QCopyMono

namespace L6
open Classical
variable {n : ℕ}

/-- one step of the upward walk -/
noncomputable def U (φ : Qubits n → ℝ) (x : Qubits n) : ℝ :=
  ((zeros x).card : ℝ)⁻¹ * ∑ i ∈ zeros x, φ (QCopyMono.flip x i)

theorem U_mono {φ ψ : Qubits n → ℝ} (x) (h : ∀ i ∈ zeros x, φ (QCopyMono.flip x i) ≤ ψ (QCopyMono.flip x i)) :
    U φ x ≤ U ψ x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
theorem U_nonneg {φ : Qubits n → ℝ} (h : ∀ y, 0 ≤ φ y) (x) : 0 ≤ U φ x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => h _)
theorem U_add (φ ψ : Qubits n → ℝ) (x) : U (fun y => φ y + ψ y) x = U φ x + U ψ x := by
  unfold U; rw [Finset.sum_add_distrib, mul_add]
theorem U_mul (a : ℝ) (φ : Qubits n → ℝ) (x) : U (fun y => a * φ y) x = a * U φ x := by
  unfold U; rw [← Finset.mul_sum]; ring
theorem U_const_le (a : ℝ) (ha : 0 ≤ a) (x : Qubits n) : U (fun _ => a) x ≤ a := by
  unfold U
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  by_cases h : ((zeros x).card : ℝ) = 0
  · rw [h]; simpa using ha
  · rw [inv_mul_cancel₀ h, one_mul]

theorem Uk_nonneg {φ : Qubits n → ℝ} (h : ∀ y, 0 ≤ φ y) (k : ℕ) : ∀ x, 0 ≤ (U^[k] φ) x := by
  induction k with
  | zero => exact h
  | succ k ih => intro x; rw [Function.iterate_succ_apply']; exact U_nonneg ih x

noncomputable def CS (t : ℕ) (φ : Qubits n → ℝ) (x : Qubits n) : ℝ := ∑ j ∈ Finset.range t, (U^[j] φ) x

theorem CS_succ (t : ℕ) (φ : Qubits n → ℝ) (x) : CS (t + 1) φ x = φ x + U (CS t φ) x := by
  unfold CS
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  unfold U
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Function.iterate_succ_apply']
  first
    | done
    | rfl

theorem CS_nonneg {φ : Qubits n → ℝ} (h : ∀ y, 0 ≤ φ y) (t) (x) : 0 ≤ CS t φ x :=
  Finset.sum_nonneg fun j _ => Uk_nonneg h j x

theorem CS_mono_t {φ : Qubits n → ℝ} (h : ∀ y, 0 ≤ φ y) {s t : ℕ} (hst : s ≤ t) (x) : CS s φ x ≤ CS t φ x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hst) fun j _ _ => Uk_nonneg h j x

theorem Uk_eq (φ : Qubits n → ℝ) (x : Qubits n) (k : ℕ) : ∀ φ : Qubits n → ℝ, (U^[k] φ) x =
    (((zeros x).card.choose k : ℕ) : ℝ)⁻¹ * ∑ S ∈ (zeros x).powersetCard k, φ (setOnes x S) := by
  induction k with
  | zero =>
    intro φ
    have : setOnes x ∅ = x := by ext; simp [setOnes]
    simp [this]
  | succ k ih =>
    intro φ
    rw [Function.iterate_succ_apply, ih]
    set Z := zeros x with hZ
    rcases Nat.lt_or_ge k Z.card with hk | hk
    · have hz : (0 : ℝ) < (Z.card : ℝ) - k := by
        have : (k : ℝ) < Z.card := by exact_mod_cast hk
        linarith
      have h1 : ∑ S ∈ Z.powersetCard k, U φ (setOnes x S) =
          ((Z.card : ℝ) - k)⁻¹ * ∑ S ∈ Z.powersetCard k, ∑ i ∈ Z \ S, φ (setOnes x (insert i S)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro S hS
        rw [Finset.mem_powersetCard] at hS
        unfold U
        rw [Pth.zeros_setOnes, ← hZ, Finset.card_sdiff_of_subset hS.1, hS.2, Nat.cast_sub hk.le]
        congr 1
        apply Finset.sum_congr rfl; intro i hi
        rw [Pth.setOnes_insert x S i hi]
      rw [h1, Pth.double_count Z k (fun T => φ (setOnes x T))]
      have h2 : ∑ T ∈ Z.powersetCard (k + 1), ∑ _i ∈ T, φ (setOnes x T) =
          (k + 1) * ∑ T ∈ Z.powersetCard (k + 1), φ (setOnes x T) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro T hT
        rw [Finset.sum_const, (Finset.mem_powersetCard.1 hT).2, nsmul_eq_mul]; push_cast; rfl
      rw [h2]
      have h3 : ((Z.card.choose (k + 1) : ℕ) : ℝ) * (k + 1) = (Z.card.choose k : ℕ) * ((Z.card : ℝ) - k) := by
        rw [← Nat.cast_sub hk.le]; exact_mod_cast Nat.choose_succ_right_eq Z.card k
      have hc0 : (0 : ℝ) < (Z.card.choose k : ℕ) := by exact_mod_cast Nat.choose_pos hk.le
      have hc1 : (0 : ℝ) < (Z.card.choose (k + 1) : ℕ) := by exact_mod_cast Nat.choose_pos hk
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      rw [← mul_inv, ← h3]; field_simp
    · rw [Finset.powersetCard_eq_empty.2 (show Z.card < k + 1 by omega), Finset.sum_empty, mul_zero]
      rw [Finset.sum_eq_zero, mul_zero]
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have : S = Z := Finset.eq_of_subset_of_card_le hS.1 (by omega)
      unfold U
      rw [Pth.zeros_setOnes, ← hZ, this, Finset.sdiff_self]; simp

noncomputable def rho (n j k : ℕ) : ℝ := (k.choose j : ℝ) / ((n - k + j).choose j : ℝ)

/-- transport of mass by the walk -/
theorem transport (φ : Qubits n → ℝ) (j : ℕ) :
    ∑ x, (U^[j] φ) x = ∑ u, φ u * rho n j (hammingWeight u) := by
  have h1 : ∀ x, (U^[j] φ) x = ∑ u, if x ≤ u ∧ hammingWeight u = hammingWeight x + j then
      (((n - hammingWeight u + j).choose j : ℕ) : ℝ)⁻¹ * φ u else 0 := by
    intro x
    rw [Uk_eq φ x j φ, Pth.up_sum x j φ, Pth.card_zeros, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    split_ifs with h
    · have := Pth.hw_le u
      rw [show n - hammingWeight u + j = n - hammingWeight x by omega]
    · rw [mul_zero]
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [← Pth.down_sum u j (fun _ => (((n - hammingWeight u + j).choose j : ℕ) : ℝ)⁻¹ * φ u),
    Finset.sum_const, Finset.card_powersetCard, ← Pth.hw_ones, nsmul_eq_mul, rho]
  ring

noncomputable def K : ℝ := Real.exp 53
theorem K_pos : 0 < K := Real.exp_pos _
theorem K_one : 1 ≤ K := Real.one_le_exp (by norm_num)

def NB (ε : ℝ) (x : Qubits n) : Prop :=
  2 * hammingWeight x ≤ n + 2 * bandW ε n + 2 ∧ n ≤ 2 * hammingWeight x + 2 * bandW ε n + 2

theorem rho_bounds {ε : ℝ} (g : Pth.Good n ε) (j : ℕ) (hj : (j : ℝ) ≤ ε * Real.sqrt n) (x : Qubits n)
    (hx : NB ε x) : K⁻¹ ≤ rho n j (hammingWeight x) ∧ rho n j (hammingWeight x) ≤ K := by
  set k := hammingWeight x with hk
  have hkn : k ≤ n := Pth.hw_le x
  have hn := g.hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1' : 2 * (k : ℝ) ≤ n + 2 * bandW ε n + 2 := by exact_mod_cast hx.1
  have h2' : (n : ℝ) ≤ 2 * k + 2 * bandW ε n + 2 := by exact_mod_cast hx.2
  have hw := g.w16
  have hi1 := g.i16 j hj
  have b1 := g.iw j hj
  have b2 := g.ii j hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hD : |(k : ℝ) - ((n - k + j : ℕ) : ℝ)| ≤ 2 * bandW ε n + 2 + j := by
    rw [Nat.cast_add, Nat.cast_sub hkn, abs_le]; constructor <;> linarith
  have hexp : (j : ℝ) * ((2 * bandW ε n + 2 + j) / (n / 4)) ≤ 53 := by
    have : (j : ℝ) * ((2 * bandW ε n + 2 + j) / (n / 4)) =
        4 * (2 * (j * bandW ε n) + 2 * j + j * j) / n := by field_simp
    rw [this, div_le_iff₀ hn0]; linarith
  have r1 := Pth.ratio_bound k (n - k + j) (n / 4) _ (by positivity) hD j (by
    intro i hi
    have : (i : ℝ) ≤ j := by exact_mod_cast hi.le
    rw [Nat.cast_add, Nat.cast_sub hkn]; linarith)
  have r2 := Pth.ratio_bound (n - k + j) k (n / 4) (2 * (bandW ε n : ℝ) + 2 + j) (by positivity) (by rw [abs_sub_comm]; exact hD) j (by
    intro i hi
    have : (i : ℝ) ≤ j := by exact_mod_cast hi.le
    linarith)
  have hE := Real.exp_le_exp.2 hexp
  have s1 := (le_abs_self _).trans r1
  have s2 := (le_abs_self _).trans r2
  have hjk : j ≤ k := by
    have : (j : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have c1 : (0 : ℝ) < k.choose j := by exact_mod_cast Nat.choose_pos hjk
  have c2 : (0 : ℝ) < (n - k + j).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  unfold rho K
  constructor
  · rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]; linarith
  · linarith

theorem transport_le {ε : ℝ} (g : Pth.Good n ε) (j : ℕ) (hj : (j : ℝ) ≤ ε * Real.sqrt n)
    (φ : Qubits n → ℝ) (h0 : ∀ x, 0 ≤ φ x) (hs : ∀ x, φ x ≠ 0 → NB ε x) :
    ∑ x, (U^[j] φ) x ≤ K * ∑ x, φ x := by
  rw [transport, Finset.mul_sum]
  apply Finset.sum_le_sum; intro x _
  by_cases h : φ x = 0
  · rw [h]; simp
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (rho_bounds g j hj x (hs x h)).2 (h0 x)

theorem transport_ge {ε : ℝ} (g : Pth.Good n ε) (j : ℕ) (hj : (j : ℝ) ≤ ε * Real.sqrt n)
    (φ : Qubits n → ℝ) (h0 : ∀ x, 0 ≤ φ x) (hs : ∀ x, φ x ≠ 0 → NB ε x) :
    K⁻¹ * ∑ x, φ x ≤ ∑ x, (U^[j] φ) x := by
  rw [transport, Finset.mul_sum]
  apply Finset.sum_le_sum; intro x _
  by_cases h : φ x = 0
  · rw [h]; simp
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (rho_bounds g j hj x (hs x h)).1 (h0 x)

theorem CS_le {ε : ℝ} (g : Pth.Good n ε) (t : ℕ) (hj : (t : ℝ) ≤ ε * Real.sqrt n)
    (φ : Qubits n → ℝ) (h0 : ∀ x, 0 ≤ φ x) (hs : ∀ x, φ x ≠ 0 → NB ε x) :
    ∑ x, CS t φ x ≤ t * (K * ∑ x, φ x) := by
  unfold CS
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j hj' => transport_le g j ?_ φ h0 hs).trans (le_of_eq (by simp))
  have : (j : ℝ) ≤ t := by exact_mod_cast (Finset.mem_range.1 hj').le
  linarith

theorem CS_ge {ε : ℝ} (g : Pth.Good n ε) (t : ℕ) (hj : (t : ℝ) ≤ ε * Real.sqrt n)
    (φ : Qubits n → ℝ) (h0 : ∀ x, 0 ≤ φ x) (hs : ∀ x, φ x ≠ 0 → NB ε x) :
    t * (K⁻¹ * ∑ x, φ x) ≤ ∑ x, CS t φ x := by
  unfold CS
  rw [Finset.sum_comm]
  refine (le_of_eq (by simp)).trans (Finset.sum_le_sum fun j hj' => transport_ge g j ?_ φ h0 hs)
  have : (j : ℝ) ≤ t := by exact_mod_cast (Finset.mem_range.1 hj').le
  linarith

end L6

end
section

open QAlgorithms QCopyMono

namespace L6
open Classical
variable {n : ℕ}

noncomputable def uu (h : Qubits n → Bool) (x : Qubits n) : ℝ := if h x = true then 1 else 0
noncomputable def vv (h : Qubits n → Bool) (x : Qubits n) : ℝ := if h x = false then 1 else 0
theorem uu_nonneg (h : Qubits n → Bool) (x) : 0 ≤ uu h x := by unfold uu; split_ifs <;> norm_num
theorem vv_nonneg (h : Qubits n → Bool) (x) : 0 ≤ vv h x := by unfold vv; split_ifs <;> norm_num
theorem uu_le (h : Qubits n → Bool) (x) : uu h x ≤ 1 := by unfold uu; split_ifs <;> norm_num
theorem vv_le (h : Qubits n → Bool) (x) : vv h x ≤ 1 := by unfold vv; split_ifs <;> norm_num

/-- probability that the next upward step changes `h` -/
noncomputable def cc (h : Qubits n → Bool) : Qubits n → ℝ :=
  fun x => ((zeros x).card : ℝ)⁻¹ * ∑ i ∈ zeros x, if h x ≠ h (QCopyMono.flip x i) then (1 : ℝ) else 0

noncomputable def gE (E : Finset (L5.Ed n)) (ψ : Qubits n → ℝ) : Qubits n → ℝ :=
  fun x => ((zeros x).card : ℝ)⁻¹ * ∑ i ∈ zeros x,
    if (x, QCopyMono.flip x i) ∈ E then ψ (QCopyMono.flip x i) else 0

noncomputable def ee (E : Finset (L5.Ed n)) : Qubits n → ℝ := gE E fun _ => 1

theorem cc_nonneg (h : Qubits n → Bool) (x) : 0 ≤ cc h x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
theorem gE_nonneg (E : Finset (L5.Ed n)) {ψ : Qubits n → ℝ} (hψ : ∀ y, 0 ≤ ψ y) (x) : 0 ≤ gE E ψ x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by split_ifs; exacts [hψ _, le_rfl])
theorem ee_nonneg (E : Finset (L5.Ed n)) (x) : 0 ≤ ee E x := gE_nonneg E (fun _ => zero_le_one) x

noncomputable def st (h : Qubits n → Bool) : ℕ → Qubits n → ℝ
  | 0 => vv h
  | s + 1 => fun x => vv h x * U (st h s) x

noncomputable def JJ (h : Qubits n → Bool) (E : Finset (L5.Ed n)) : ℕ → Qubits n → ℝ
  | 0 => fun _ => 0
  | s + 1 => fun x => uu h x * (U (JJ h E s) x + gE E (st h s) x)

theorem st_nonneg (h : Qubits n → Bool) (s) : ∀ x, 0 ≤ st h s x := by
  induction s with
  | zero => exact vv_nonneg h
  | succ s ih => intro x; exact mul_nonneg (vv_nonneg h x) (U_nonneg ih x)

theorem JJ_nonneg (h : Qubits n → Bool) (E) (s) : ∀ x, 0 ≤ JJ h E s x := by
  induction s with
  | zero => intro x; exact le_rfl
  | succ s ih =>
    intro x; exact mul_nonneg (uu_nonneg h x) (add_nonneg (U_nonneg ih x) (gE_nonneg E (st_nonneg h s) x))

theorem st_le (h : Qubits n → Bool) (s) : ∀ x, st h s x ≤ (U^[s] (vv h)) x := by
  induction s with
  | zero => intro x; exact le_rfl
  | succ s ih =>
    intro x
    rw [Function.iterate_succ_apply']
    have h1 : U (st h s) x ≤ U (U^[s] (vv h)) x := U_mono x fun i _ => ih _
    have h2 := U_nonneg (st_nonneg h s) x
    show vv h x * U (st h s) x ≤ _
    nlinarith [vv_le h x, vv_nonneg h x]

theorem JJ_zero (h : Qubits n → Bool) (E) (s) (x) (hx : h x = false) : JJ h E s x = 0 := by
  cases s with
  | zero => rfl
  | succ s => show uu h x * _ = 0; unfold uu; simp [hx]

theorem JJ_le (h : Qubits n → Bool) (E : Finset (L5.Ed n)) (hE : ∀ e ∈ E, h e.1 = true ∧ h e.2 = false) (s) :
    ∀ x, JJ h E s x ≤ uu h x * (U^[s] (vv h)) x := by
  induction s with
  | zero => intro x; exact mul_nonneg (uu_nonneg h x) (vv_nonneg h x)
  | succ s ih =>
    intro x
    show uu h x * (U (JJ h E s) x + gE E (st h s) x) ≤ _
    apply mul_le_mul_of_nonneg_left _ (uu_nonneg h x)
    rw [Function.iterate_succ_apply']
    unfold U gE
    rw [← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro i _
    set y := QCopyMono.flip x i
    have hn := Uk_nonneg (vv_nonneg h) s y
    cases hy : h y
    · rw [JJ_zero h E s y hy, zero_add]
      split_ifs
      · exact st_le h s y
      · exact hn
    · rw [if_neg (fun he => by have := (hE _ he).2; simp only at this; rw [hy] at this; exact absurd this (by decide)),
        add_zero]
      have h3 := mul_le_mul_of_nonneg_right (uu_le h y) hn
      rw [one_mul] at h3
      exact (ih y).trans h3

theorem card_zeros_flip (x : Qubits n) (i) (hi : i ∈ zeros x) :
    (zeros x).card = (zeros (QCopyMono.flip x i)).card + 1 := by
  have h1 : x i = false := by simpa [zeros] using hi
  have h2 := Pth.hw_flip_false x i h1
  have h3 := Pth.hw_le (QCopyMono.flip x i)
  rw [Pth.card_zeros, Pth.card_zeros]; omega

theorem st_ge (h : Qubits n → Bool) (s) : ∀ x, s ≤ (zeros x).card →
    vv h x ≤ st h s x + CS s (cc h) x := by
  induction s with
  | zero => intro x _; simp [st, CS]
  | succ s ih =>
    intro x hz
    have hC := CS_nonneg (cc_nonneg h) (s + 1) x
    cases hx : h x
    swap
    · have : vv h x = 0 := by unfold vv; simp [hx]
      rw [this]; exact add_nonneg (st_nonneg h _ x) hC
    have hv : vv h x = 1 := by unfold vv; simp [hx]
    show vv h x ≤ vv h x * U (st h s) x + _
    rw [hv, one_mul, CS_succ]
    have hpos : (0 : ℝ) < (zeros x).card := by exact_mod_cast (by omega : 0 < (zeros x).card)
    have key : (1 : ℝ) = ((zeros x).card : ℝ)⁻¹ * ∑ _i ∈ zeros x, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne']
    have e1 : cc h x = ((zeros x).card : ℝ)⁻¹ *
      ∑ i ∈ zeros x, if h x ≠ h (QCopyMono.flip x i) then (1 : ℝ) else 0 := rfl
    have e2 : U (st h s) x = ((zeros x).card : ℝ)⁻¹ * ∑ i ∈ zeros x, st h s (QCopyMono.flip x i) := rfl
    have e3 : U (CS s (cc h)) x = ((zeros x).card : ℝ)⁻¹ * ∑ i ∈ zeros x, CS s (cc h) (QCopyMono.flip x i) := rfl
    refine key.le.trans ?_
    rw [e1, e2, e3, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg _))
    apply Finset.sum_le_sum; intro i hi
    have hz' : s ≤ (zeros (QCopyMono.flip x i)).card := by have := card_zeros_flip x i hi; omega
    have h1 := ih _ hz'
    have h2 := st_nonneg h s (QCopyMono.flip x i)
    have h3 := CS_nonneg (cc_nonneg h) s (QCopyMono.flip x i)
    rw [hx]
    cases hy : h (QCopyMono.flip x i)
    · have : vv h (QCopyMono.flip x i) = 1 := by unfold vv; simp [hy]
      rw [this] at h1; rw [if_neg (by decide)]; linarith
    · rw [if_pos (by decide)]; linarith

theorem Uu_le (h : Qubits n → Bool) (x) : U (uu h) x ≤ uu h x + cc h x := by
  cases hx : h x
  · have : uu h x = 0 := by unfold uu; simp [hx]
    rw [this, zero_add]
    unfold U cc
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro i _
    unfold uu; rw [hx]; cases h (QCopyMono.flip x i) <;> simp
  · have : uu h x = 1 := by unfold uu; simp [hx]
    rw [this]
    have h1 : U (uu h) x ≤ U (fun _ => 1) x := U_mono x fun i _ => uu_le h _
    have h2 := U_const_le 1 zero_le_one x
    have h3 := cc_nonneg h x
    linarith

theorem Uk_e (h : Qubits n → Bool) (E : Finset (L5.Ed n)) (M : ℝ) (hM : 0 ≤ M)
    (he : ∀ x, ee E x ≤ M * uu h x) (i : ℕ) :
    ∀ x, (U^[i] (ee E)) x ≤ M * (uu h x + CS i (cc h) x) := by
  induction i with
  | zero => intro x; simpa [CS] using he x
  | succ i ih =>
    intro x
    rw [Function.iterate_succ_apply', CS_succ]
    have h1 : U (U^[i] (ee E)) x ≤ U (fun y => M * (uu h y + CS i (cc h) y)) x := U_mono x fun j _ => ih _
    rw [U_mul, U_add] at h1
    have h2 := Uu_le h x
    refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM)

theorem Uk_e_le (h : Qubits n → Bool) (E : Finset (L5.Ed n)) (M : ℝ) (hM : 0 ≤ M)
    (he : ∀ x, ee E x ≤ M * uu h x) (i : ℕ) : ∀ x, (U^[i] (ee E)) x ≤ M := by
  induction i with
  | zero => intro x; have := he x; have := uu_le h x; show ee E x ≤ M; nlinarith
  | succ i ih =>
    intro x
    rw [Function.iterate_succ_apply']
    exact (U_mono x fun j _ => ih _).trans (U_const_le M hM x)

noncomputable def gg (h : Qubits n → Bool) (E : Finset (L5.Ed n)) (M : ℝ) (T : ℕ) (x : Qubits n) : ℝ :=
  T * M * cc h x + gE E (CS T (cc h)) x

theorem gg_nonneg (h : Qubits n → Bool) (E) (M : ℝ) (hM : 0 ≤ M) (T) (x) : 0 ≤ gg h E M T x :=
  add_nonneg (mul_nonneg (by positivity) (cc_nonneg h x)) (gE_nonneg E (CS_nonneg (cc_nonneg h) T) x)

theorem JJ_ge (h : Qubits n → Bool) (E : Finset (L5.Ed n)) (hE : ∀ e ∈ E, h e.1 = true ∧ h e.2 = false)
    (M : ℝ) (hM : 0 ≤ M) (he : ∀ x, ee E x ≤ M * uu h x) (T : ℕ) (s : ℕ) : s ≤ T → ∀ x,
    s ≤ (zeros x).card → h x = true → CS s (ee E) x ≤ JJ h E s x + CS s (gg h E M T) x := by
  induction s with
  | zero => intro _ x _ _; simp [CS, JJ]
  | succ s ih =>
    intro hsT x hz hx
    have hu : uu h x = 1 := by unfold uu; simp [hx]
    show CS (s + 1) (ee E) x ≤ uu h x * (U (JJ h E s) x + gE E (st h s) x) + _
    rw [hu, one_mul, CS_succ, CS_succ]
    -- the averaged recursion
    have h1 : U (CS s (ee E)) x ≤ U (JJ h E s) x + U (CS s (gg h E M T)) x + T * M * cc h x := by
      have e1 : U (CS s (ee E)) x = ((zeros x).card : ℝ)⁻¹ *
        ∑ i ∈ zeros x, CS s (ee E) (QCopyMono.flip x i) := rfl
      have e2 : U (JJ h E s) x = ((zeros x).card : ℝ)⁻¹ * ∑ i ∈ zeros x, JJ h E s (QCopyMono.flip x i) := rfl
      have e3 : U (CS s (gg h E M T)) x = ((zeros x).card : ℝ)⁻¹ *
        ∑ i ∈ zeros x, CS s (gg h E M T) (QCopyMono.flip x i) := rfl
      have e4 : T * M * cc h x = ((zeros x).card : ℝ)⁻¹ *
          ∑ i ∈ zeros x, T * M * (if h x ≠ h (QCopyMono.flip x i) then (1 : ℝ) else 0) := by
        unfold cc; rw [← Finset.mul_sum]; ring
      rw [e1, e2, e3, e4, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg _))
      apply Finset.sum_le_sum; intro i hi
      have hz' : s ≤ (zeros (QCopyMono.flip x i)).card := by have := card_zeros_flip x i hi; omega
      cases hy : h (QCopyMono.flip x i)
      · rw [hx]
        have a1 := JJ_nonneg h E s (QCopyMono.flip x i)
        have a2 := CS_nonneg (gg_nonneg h E M hM T) s (QCopyMono.flip x i)
        have a3 : CS s (ee E) (QCopyMono.flip x i) ≤ T * M := by
          unfold CS
          refine (Finset.sum_le_sum fun j _ => Uk_e_le h E M hM he j _).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hM
          exact_mod_cast (by omega : s ≤ T)
        rw [if_pos (by decide), mul_one]; linarith
      · have := ih (by omega) _ hz' hy
        rw [hx, if_neg (by decide), mul_zero, add_zero]; exact this
    have h2 : ee E x ≤ gE E (st h s) x + gE E (CS T (cc h)) x := by
      unfold ee gE
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro i hi
      have hz' : s ≤ (zeros (QCopyMono.flip x i)).card := by have := card_zeros_flip x i hi; omega
      split_ifs with hin
      · have hy : h (QCopyMono.flip x i) = false := (hE _ hin).2
        have b1 := st_ge h s _ hz'
        have b2 : vv h (QCopyMono.flip x i) = 1 := by unfold vv; simp [hy]
        have b3 := CS_mono_t (cc_nonneg h) (by omega : s ≤ T) (QCopyMono.flip x i)
        rw [b2] at b1; linarith
      · simp
    unfold gg at *
    linarith

theorem JJ_ge' (h : Qubits n → Bool) (E : Finset (L5.Ed n)) (hE : ∀ e ∈ E, h e.1 = true ∧ h e.2 = false)
    (M : ℝ) (hM : 0 ≤ M) (he : ∀ x, ee E x ≤ M * uu h x) (T : ℕ) (x : Qubits n)
    (hz : T ≤ (zeros x).card) :
    CS T (ee E) x ≤ JJ h E T x + CS T (gg h E M T) x + T * M * CS T (cc h) x := by
  have c0 := CS_nonneg (cc_nonneg h) T x
  cases hx : h x
  · have a1 := JJ_nonneg h E T x
    have a2 := CS_nonneg (gg_nonneg h E M hM T) T x
    have a3 : CS T (ee E) x ≤ T * M * CS T (cc h) x := by
      have : ∀ i ∈ Finset.range T, (U^[i] (ee E)) x ≤ M * CS T (cc h) x := by
        intro i hi
        refine (Uk_e h E M hM he i x).trans ?_
        apply mul_le_mul_of_nonneg_left _ hM
        have : uu h x = 0 := by unfold uu; simp [hx]
        rw [this, zero_add]
        exact CS_mono_t (cc_nonneg h) (Finset.mem_range.1 hi).le x
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  · have := JJ_ge h E hE M hM he T T le_rfl x hz hx
    have : 0 ≤ T * M * CS T (cc h) x := by positivity
    linarith

/-! ### Counting edges -/

theorem flip_inj (x : Qubits n) : Function.Injective fun i => QCopyMono.flip x i := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp only [Eq3.flip_same, Eq3.flip_ne x hij] at this
  cases hx : x i <;> rw [hx] at this <;> exact absurd this (by decide)

theorem sum_edges_le (E : Finset (L5.Ed n)) (ψ : Qubits n → ℝ) (h0 : ∀ y, 0 ≤ ψ y) (x : Qubits n) :
    ∑ i ∈ zeros x, (if (x, QCopyMono.flip x i) ∈ E then ψ (QCopyMono.flip x i) else 0) ≤
      ∑ y, if (x, y) ∈ E then ψ y else 0 := by
  have hn : ∀ y, 0 ≤ (if (x, y) ∈ E then ψ y else 0) := fun y => by split_ifs; exacts [h0 y, le_rfl]
  rw [← Finset.sum_image (s := zeros x) (g := fun i => QCopyMono.flip x i)
    (f := fun y => if (x, y) ∈ E then ψ y else 0) (fun i _ j _ hh => flip_inj x hh)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hn y

theorem out_deg (E : Finset (L5.Ed n)) (x : Qubits n) :
    (∑ y, if (x, y) ∈ E then (1 : ℝ) else 0) ≤ L5.deg E x := by
  rw [Finset.sum_boole]
  apply Nat.cast_le.2
  unfold L5.deg
  refine Finset.card_le_card_of_injOn (fun y => (x, y)) ?_ ?_
  · intro y hy; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    exact ⟨hy, by simp⟩
  · intro y _ y' _ h; exact (Prod.ext_iff.1 h).2

theorem in_deg (E : Finset (L5.Ed n)) (y : Qubits n) :
    (∑ x, if (x, y) ∈ E then (1 : ℝ) else 0) ≤ L5.deg E y := by
  rw [Finset.sum_boole]
  apply Nat.cast_le.2
  unfold L5.deg
  refine Finset.card_le_card_of_injOn (fun x => (x, y)) ?_ ?_
  · intro y hy; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    exact ⟨hy, by simp⟩
  · intro y _ y' _ h; exact (Prod.ext_iff.1 h).1

/-- if all lower endpoints of `E` have at least `n/4` zeros -/
theorem gE_sum (E : Finset (L5.Ed n)) (hn : 0 < n) (hz : ∀ e ∈ E, (n : ℝ) / 4 ≤ (zeros e.1).card)
    (D : ℕ) (hD : ∀ v, L5.deg E v ≤ D) (ψ : Qubits n → ℝ) (h0 : ∀ y, 0 ≤ ψ y) :
    ∑ x, gE E ψ x ≤ 4 * D / n * ∑ y, ψ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ x, gE E ψ x ≤ 4 / n * ∑ y, if (x, y) ∈ E then ψ y else 0 := by
    intro x
    unfold gE
    by_cases hx : ∃ y, (x, y) ∈ E
    · obtain ⟨y, hy⟩ := hx
      have := hz _ hy
      apply mul_le_mul _ (sum_edges_le E ψ h0 x)
        (Finset.sum_nonneg fun i _ => by split_ifs; exacts [h0 _, le_rfl]) (by positivity)
      rw [← inv_div]; exact inv_anti₀ (by positivity) this
    · push Not at hx
      rw [Finset.sum_eq_zero, mul_zero]
      · apply mul_nonneg (by positivity); exact Finset.sum_nonneg fun y _ => by split_ifs; exacts [h0 _, le_rfl]
      · intro i _; rw [if_neg (hx _)]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ y, (∑ x, if (x, y) ∈ E then ψ y else 0) ≤ D * ψ y := by
    intro y
    have : (∑ x, if (x, y) ∈ E then ψ y else 0) = (∑ x, if (x, y) ∈ E then (1 : ℝ) else 0) * ψ y := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
    rw [this]
    exact mul_le_mul_of_nonneg_right ((in_deg E y).trans (by exact_mod_cast hD y)) (h0 y)
  calc _ ≤ 4 / (n : ℝ) * ∑ y, D * ψ y :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h2 y) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem ee_le (h : Qubits n → Bool) (E : Finset (L5.Ed n)) (hE : ∀ e ∈ E, h e.1 = true ∧ h e.2 = false)
    (hn : 0 < n) (hz : ∀ e ∈ E, (n : ℝ) / 4 ≤ (zeros e.1).card)
    (D : ℕ) (hD : ∀ v, L5.deg E v ≤ D) (x : Qubits n) : ee E x ≤ 4 * D / n * uu h x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hx : ∃ y, (x, y) ∈ E
  · obtain ⟨y, hy⟩ := hx
    have h1 : uu h x = 1 := by unfold uu; rw [if_pos (hE _ hy).1]
    rw [h1, mul_one]
    unfold ee gE
    have h2 := (sum_edges_le E (fun _ => 1) (fun _ => zero_le_one) x).trans
      ((out_deg E x).trans (Nat.cast_le.2 (hD x)))
    have h3 : ((zeros x).card : ℝ)⁻¹ ≤ 4 / n := by
      rw [← inv_div]; exact inv_anti₀ (by positivity) (hz _ hy)
    calc _ ≤ 4 / (n : ℝ) * D := mul_le_mul h3 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  · push Not at hx
    have : ee E x = 0 := by
      unfold ee gE; rw [Finset.sum_eq_zero, mul_zero]; intro i _; rw [if_neg (hx _)]
    rw [this]; exact mul_nonneg (by positivity) (uu_nonneg h x)

theorem ee_sum (f : Qubits n → Bool) (E : Finset (L5.Ed n)) (hE : ∀ e ∈ E, ViolatedEdge f e.1 e.2)
    (hn : 0 < n) : (E.card : ℝ) / n ≤ ∑ x, ee E x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ x : Qubits n, (n : ℝ)⁻¹ * ∑ i ∈ zeros x, (if (x, QCopyMono.flip x i) ∈ E then (1 : ℝ) else 0) ≤
      ee E x := by
    intro x
    unfold ee gE
    by_cases h0 : (zeros x).card = 0
    · rw [Finset.card_eq_zero.1 h0]; simp
    · apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => by positivity)
      apply inv_anti₀ (by exact_mod_cast Nat.pos_of_ne_zero h0)
      rw [Pth.card_zeros]; exact_mod_cast Nat.sub_le _ _
  refine le_trans ?_ (Finset.sum_le_sum fun x _ => h1 x)
  rw [← Finset.mul_sum, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 : ∑ x : Qubits n, ∑ i ∈ zeros x, (if (x, QCopyMono.flip x i) ∈ E then (1 : ℝ) else 0) =
      ((Finset.univ.sigma fun x : Qubits n => (zeros x).filter fun i => (x, QCopyMono.flip x i) ∈ E).card : ℝ) := by
    rw [Finset.card_sigma]; push_cast
    apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_boole]
  rw [h2]
  apply Nat.cast_le.2
  apply Finset.card_le_card_of_surjOn (fun p : (_ : Qubits n) × Fin n => (p.1, QCopyMono.flip p.1 p.2))
  rintro ⟨x, y⟩ he
  obtain ⟨i, hi, hy⟩ := L5.viol_flip (hE _ he)
  refine ⟨⟨x, i⟩, ?_, by simp only at hy ⊢; rw [hy]⟩
  simp only [Finset.coe_sigma, Finset.coe_univ, Set.mem_sigma_iff, Set.mem_univ, true_and,
    Finset.coe_filter, Set.mem_setOf_eq]
  refine ⟨by simpa [zeros] using hi, ?_⟩
  simp only at hy; rw [← hy]; exact he

end L6

end
section

open QAlgorithms QCopyMono

namespace L6
open Classical
variable {n : ℕ}

theorem path_ge (ε : ℝ) (t : ℕ) (f : Qubits n → Bool) :
    (∑ x, uu (truncate ε f) x * (U^[t] (vv (truncate ε f))) x) / 2 / 2 ^ n ≤ pathProb ε t f := by
  rw [Pth.trunc_path]
  set h := truncate ε f with hh
  unfold pathProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum; intro x _
  have h1 : 0 ≤ downSucc ε t h x := by
    unfold downSucc
    exact Finset.sum_nonneg fun S _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have h2 : uu h x * (U^[t] (vv h)) x ≤ upSucc ε t h x := by
    rw [Uk_eq (vv h) x t]
    unfold upSucc
    rw [← Finset.mul_sum, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro S _
    unfold uu vv
    by_cases a : h x = true
    · by_cases b : h (setOnes x S) = false
      · have := Pth.trunc_viol ε f x (setOnes x S) (Pth.le_setOnes x S) a b
        rw [if_pos a, if_pos b, if_pos ⟨this.1, this.2.1, a, b⟩, mul_one]
      · rw [if_neg b, mul_zero]; split_ifs <;> norm_num
    · rw [if_neg a, zero_mul]; split_ifs <;> norm_num
  linarith

theorem trunc_const (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (f : Qubits n → Bool)
    (x : Qubits n) (i : Fin n) (hx : x i = false)
    (hne : truncate ε f x ≠ truncate ε f (QCopyMono.flip x i)) : NB ε x := by
  have h5 := Pth.hw_flip_false x i hx
  have hw1 := Pth.bandW_pos hn ε hε hε'
  by_contra hc
  apply hne
  have h1 : ¬ InBand ε x := by
    intro h; rw [Pth.inBand_iff] at h; apply hc; unfold NB; omega
  have h2 : ¬ InBand ε (QCopyMono.flip x i) := by
    intro h; rw [Pth.inBand_iff] at h; apply hc; unfold NB; omega
  rw [Pth.trunc_out h1, Pth.trunc_out h2, decide_eq_decide]
  rw [Pth.inBand_iff] at h1 h2
  constructor <;> intro _ <;> omega

theorem NB_zeros {ε : ℝ} (g : Pth.Good n ε) {x : Qubits n} (h : NB ε x) :
    (n : ℝ) / 4 ≤ (zeros x).card := by
  have h1 : 2 * (hammingWeight x : ℝ) ≤ n + 2 * bandW ε n + 2 := by exact_mod_cast h.1
  rw [Pth.card_zeros, Nat.cast_sub (Pth.hw_le x)]
  linarith [g.w16, g.hn]

theorem band_NB {ε : ℝ} {x : Qubits n} (h : InBand ε x) : NB ε x := by
  rw [Pth.inBand_iff] at h; unfold NB; omega

theorem numeric {t d r n N S Bc p ε e J L1 L2 M K : ℝ} (ht : 0 ≤ t) (hd : 0 < d) (hr : 0 < r) (hn : r * r = n)
    (hN : 0 < N) (hK : 1 ≤ K) (hp : 0 < p) (hε : 0 < ε) (hS0 : 0 ≤ S) (hS : S ≤ 40 * N / r)
    (hB : 1 / 2000 * (ε / 2) * p * N ≤ Bc) (hM : M = 4 * (2 * d) / n)
    (ht2 : t ≤ 1 / (7680000 * K ^ 3) * ε * r * p)
    (he : t * (K⁻¹ * (d * Bc / n)) ≤ e) (hJ : e ≤ J + L1 + t * M * L2)
    (h2 : L2 ≤ t * (K * S)) (h1 : L1 ≤ t * (K * (t * M * S + M * (t * (K * S))))) :
    1 / (16000 * K) * ε * t * (d * p) / n ≤ J / 2 / N := by
  have hK0 : 0 < K := by linarith
  have hn0 : 0 < n := by rw [← hn]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have a1 : L1 + t * M * L2 ≤ 3 * t ^ 2 * M * K ^ 2 * S := by
    have b1 : t * M * L2 ≤ t * M * (t * (K * S)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have q : 0 ≤ t ^ 2 * M * S := by positivity
    have k1 : t ^ 2 * M * S * K ≤ t ^ 2 * M * S * K ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) q
    nlinarith
  have a2 : 3 * t ^ 2 * M * K ^ 2 * S ≤ 3 * t ^ 2 * M * K ^ 2 * (40 * N / r) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have a3 : 3 * t ^ 2 * M * K ^ 2 * (40 * N / r) = (960 * t * d * K ^ 2 * N / (n * r)) * t := by
    rw [hM]; field_simp; ring
  have a4 : (960 * t * d * K ^ 2 * N / (n * r)) * t ≤
      (960 * t * d * K ^ 2 * N / (n * r)) * (1 / (7680000 * K ^ 3) * ε * r * p) :=
    mul_le_mul_of_nonneg_left ht2 (by positivity)
  have a5 : (960 * t * d * K ^ 2 * N / (n * r)) * (1 / (7680000 * K ^ 3) * ε * r * p) =
      t * d * N * ε * p / (8000 * K * n) := by field_simp; ring
  have a6 : t * (K⁻¹ * (d * (1 / 2000 * (ε / 2) * p * N) / n)) ≤ t * (K⁻¹ * (d * Bc / n)) := by gcongr
  have a7 : t * (K⁻¹ * (d * (1 / 2000 * (ε / 2) * p * N) / n)) = 2 * (t * d * N * ε * p / (8000 * K * n)) := by
    field_simp; ring
  have a8 : t * d * N * ε * p / (8000 * K * n) ≤ J := by linarith
  rw [le_div_iff₀ hN, le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) a8
  field_simp; ring

theorem lemma6 (hn : 4000000 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (f : Qubits n → Bool)
    (hf : IsFar ε f) (hI : influence f ≤ 2 * Real.sqrt n) :
    ∃ j : ℕ, 2 ^ j ≤ n ∧
      1 / (16000 * K) * ε * (pathLen (1 / (7680000 * K ^ 3)) ε n ((2 : ℝ) ^ j) : ℝ) * ((2 : ℝ) ^ j) ^ (3 / 8 : ℝ) / n ≤
        pathProb ε (pathLen (1 / (7680000 * K ^ 3)) ε n ((2 : ℝ) ^ j)) f := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (4000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set h := truncate ε f with hh
  have hfar : IsFar (ε / 2) h := by
    intro g hg
    have := Pth.trunc_far hn1 ε hε hε' f hf g hg
    linarith
  have hIh : influence h ≤ 10 * Real.sqrt n := by
    have := Pth.trunc_infl hn1 ε hε hε' f; linarith
  obtain ⟨j, b, A, B, E, h1, h2, h3, h4, h5, h6, h7, h8⟩ := L5.lemma5 h (ε / 2) (by positivity) hfar
  refine ⟨j, h1, ?_⟩
  set c₀ : ℝ := 1 / (7680000 * K ^ 3) with hc₀
  have hK := K_one
  have hK0 := K_pos
  have hc0 : 0 < c₀ := by positivity
  have hc1 : c₀ ≤ 1 := by
    rw [hc₀, div_le_one (by positivity)]
    nlinarith [one_le_pow₀ hK (n := 3)]
  set t := pathLen c₀ ε n ((2 : ℝ) ^ j) with ht
  set d : ℝ := (2 : ℝ) ^ j with hd
  have hd0 : 0 < d := by positivity
  set p : ℝ := d ^ (-(5 / 8 : ℝ)) with hp
  have hp0 : 0 < p := by positivity
  have hdp : d ^ (3 / 8 : ℝ) = d * p := by
    rw [hp]; nth_rewrite 2 [← Real.rpow_one d]
    rw [← Real.rpow_add hd0]; norm_num
  set r := Real.sqrt n with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hn0
  have hrr : r * r = n := Real.mul_self_sqrt hn0.le
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hEv : ∀ e ∈ E, h e.1 = true ∧ h e.2 = false := fun e he => ⟨(h4 e he).2.2.1, (h4 e he).2.2.2⟩
  have hAB : ∀ v, v ∈ A → v ∈ B → False := by
    intro v ha hb
    have := h2 v ha; rw [h3 v hb] at this; cases b <;> simp at this
  have hdeg : ∀ v, L5.deg E v ≤ 2 * 2 ^ j := by
    intro v
    unfold L5.deg
    by_cases ha : v ∈ A
    · exact h7 v ha
    · by_cases hb : v ∈ B
      · rw [h6 v hb]; omega
      · rw [Finset.card_eq_zero.2, ]
        · exact Nat.zero_le _
        · rw [Finset.filter_eq_empty_iff]
          intro e he
          rintro (q | q) <;> rcases h5 e he with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rw [q] at * <;> tauto
  have hcard : 2 ^ j * B.card ≤ E.card := by
    have e1 : ∑ y ∈ B, (E.filter fun e => e.1 = y ∨ e.2 = y).card = 2 ^ j * B.card := by
      rw [Finset.sum_congr rfl h6, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← e1, ← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro e he
      obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.1 he
      exact (Finset.mem_filter.1 hy).1
    · intro y hy y' hy' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he he'
      rw [Finset.mem_filter] at he he'
      apply hne
      rcases h5 e he.1 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · have a1 : e.2 = y := he.2.resolve_left fun q => hAB _ q1 (q ▸ hy)
        have a2 : e.2 = y' := he'.2.resolve_left fun q => hAB _ q1 (q ▸ hy')
        rw [← a1, ← a2]
      · have a1 : e.1 = y := he.2.resolve_right fun q => hAB _ q2 (q ▸ hy)
        have a2 : e.1 = y' := he'.2.resolve_right fun q => hAB _ q2 (q ▸ hy')
        rw [← a1, ← a2]
  have hcard' : d * B.card ≤ E.card := by rw [hd]; exact_mod_cast hcard
  have hBc : 1 / 2000 * (ε / 2) * p * 2 ^ n ≤ B.card := by
    rwa [le_div_iff₀ hN] at h8
  have hee : d * B.card / n ≤ ∑ x, ee E x :=
    (div_le_div_of_nonneg_right hcard' hn0.le).trans (ee_sum h E h4 (by omega))
  rw [hdp]
  have ht1 : 1 ≤ t := by rw [ht]; exact le_max_left _ _
  refine le_trans ?_ (path_ge ε t f)
  rw [← hh]
  rcases Nat.lt_or_ge t 2 with hlt | hge
  · have : t = 1 := by omega
    rw [this]
    have k1 : ∀ x, ee E x ≤ uu h x * (U^[1] (vv h)) x := by
      intro x
      rw [Function.iterate_one]
      cases hx : h x
      · have : ee E x = 0 := by
          unfold ee gE; rw [Finset.sum_eq_zero, mul_zero]
          intro i _; rw [if_neg]; intro q
          have := (hEv _ q).1; simp only at this; rw [hx] at this; exact absurd this (by decide)
        rw [this]; exact mul_nonneg (uu_nonneg h x) (U_nonneg (vv_nonneg h) x)
      · have : uu h x = 1 := by unfold uu; simp [hx]
        rw [this, one_mul]
        unfold ee gE U
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro i _
        split_ifs with q
        · unfold vv; rw [if_pos (hEv _ q).2]
        · exact vv_nonneg h _
    have k2 := hee.trans (Finset.sum_le_sum fun x _ => k1 x)
    rw [le_div_iff₀ hN, le_div_iff₀ (by norm_num)]
    refine le_trans ?_ k2
    rw [Nat.cast_one, mul_one, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hn0.le
    have k3 : d * (1 / 2000 * (ε / 2) * p * 2 ^ n) ≤ d * B.card := mul_le_mul_of_nonneg_left hBc hd0.le
    refine le_trans ?_ k3
    have k4 : 1 / (16000 * K) ≤ 1 / 16000 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    have k5 : 0 ≤ ε * (d * p) * 2 ^ n := by positivity
    have k6 := mul_le_mul_of_nonneg_right k4 k5
    nlinarith
  · -- long walks: `ε ≥ n^{-1/2}`
    have hY : (t : ℝ) ≤ c₀ * ε * r * p := by
      have e0 : t = max 1 ⌊c₀ * ε * r * p⌋₊ := rfl
      have e1 : t = ⌊c₀ * ε * r * p⌋₊ := by
        rcases le_total 1 ⌊c₀ * ε * r * p⌋₊ with q | q
        · rw [e0, max_eq_right q]
        · rw [max_eq_left q] at e0; omega
      rw [e1]; exact Nat.floor_le (by positivity)
    have hp1 : p ≤ 1 := by
      rw [hp, hd]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by norm_num)
    have hεr : 1 ≤ ε * r := by
      have a : (2 : ℝ) ≤ t := by exact_mod_cast hge
      have b1 : c₀ * p ≤ 1 := mul_le_one₀ hc1 hp0.le hp1
      have b2 : (c₀ * p) * (ε * r) ≤ 1 * (ε * r) := mul_le_mul_of_nonneg_right b1 (by positivity)
      nlinarith
    have hεn : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε := by
      rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, ← hr, inv_le_iff_one_le_mul₀ hr0]
      exact hεr
    have g := Pth.good n hn ε hεn hε'
    have htε : (t : ℝ) ≤ ε * Real.sqrt n := Pth.pathLen_le' hc0 hc1 hεr
    -- supports
    have sE : ∀ x y, (x, y) ∈ E → InBand ε x := fun x y q =>
      (Pth.trunc_viol ε f x y (h4 _ q).1 (h4 _ q).2.2.1 (h4 _ q).2.2.2).1
    have sg : ∀ (ψ : Qubits n → ℝ) x, gE E ψ x ≠ 0 → InBand ε x := by
      intro ψ x q
      by_contra hc
      apply q
      unfold gE; rw [Finset.sum_eq_zero, mul_zero]
      intro i _; rw [if_neg]; exact fun q => hc (sE _ _ q)
    have sc : ∀ x, cc h x ≠ 0 → NB ε x := by
      intro x q
      by_contra hc
      apply q
      unfold cc; rw [Finset.sum_eq_zero, mul_zero]
      intro i hi; rw [if_neg]
      intro q; exact hc (trunc_const hn1 hε hε' f x i (by simpa [zeros] using hi) q)
    have hz : ∀ e ∈ E, (n : ℝ) / 4 ≤ (zeros e.1).card := fun e he => NB_zeros g (band_NB (sE e.1 e.2 he))
    set D : ℕ := 2 * 2 ^ j with hD
    have hDd : (D : ℝ) = 2 * d := by rw [hD, hd]; push_cast; ring
    set M : ℝ := 4 * D / n with hM
    have hM0 : 0 ≤ M := by positivity
    have he := ee_le h E hEv (by omega) hz D hdeg
    have hc0' := cc_nonneg h
    have hgg0 := gg_nonneg h E M hM0 t
    have sgg : ∀ x, gg h E M t x ≠ 0 → NB ε x := by
      intro x q
      by_contra hc
      apply q
      have q1 : cc h x = 0 := by by_contra q; exact hc (sc x q)
      have q2 : gE E (CS t (cc h)) x = 0 := by by_contra q; exact hc (band_NB (sg _ x q))
      unfold gg; rw [q1, q2]; simp
    have hall : ∀ x, CS t (ee E) x ≤ JJ h E t x + CS t (gg h E M t) x + t * M * CS t (cc h) x := by
      intro x
      by_cases hzx : t ≤ (zeros x).card
      · exact JJ_ge' h E hEv M hM0 he t x hzx
      · have : CS t (ee E) x = 0 := by
          unfold CS
          apply Finset.sum_eq_zero; intro i _
          rw [Uk_eq (ee E) x i, Finset.sum_eq_zero, mul_zero]
          intro S _
          by_contra q
          have q1 := NB_zeros g (band_NB (sg _ _ q))
          rw [Pth.zeros_setOnes] at q1
          have q2 : ((zeros x \ S).card : ℝ) ≤ (zeros x).card :=
            Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)
          have q3 : ((zeros x).card : ℝ) < t := by exact_mod_cast (by omega : (zeros x).card < t)
          have := g.i16 t htε
          linarith
        rw [this]
        have a1 := JJ_nonneg h E t x
        have a2 := CS_nonneg hgg0 t x
        have a3 := CS_nonneg hc0' t x
        positivity
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Qubits n))) => hall x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hlow := CS_ge g t htε (ee E) (ee_nonneg E) (fun x q => band_NB (sg _ x q))
    have hSc : ∑ x, cc h x ≤ 40 * 2 ^ n / r := by
      have q1 : ∀ x, cc h x ≤ 4 / n * Pth.chg h x := by
        intro x
        have q0 : cc h x = ((zeros x).card : ℝ)⁻¹ * Pth.chg h x := by
          unfold cc Pth.chg; rw [Finset.sum_boole]
        by_cases q : cc h x = 0
        · rw [q]; exact mul_nonneg (by positivity) (Pth.chg_nonneg h x)
        · rw [q0]
          apply mul_le_mul_of_nonneg_right _ (Pth.chg_nonneg h x)
          rw [← inv_div]; exact inv_anti₀ (by positivity) (NB_zeros g (sc x q))
      refine (Finset.sum_le_sum fun x _ => q1 x).trans ?_
      rw [← Finset.mul_sum]
      have q2 := Pth.chg_sum h
      rw [div_le_iff₀ hN] at q2
      calc 4 / (n : ℝ) * ∑ x, Pth.chg h x ≤ 4 / n * (10 * r * 2 ^ n) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact q2.trans (mul_le_mul_of_nonneg_right hIh hN.le)
        _ = _ := by rw [← hrr]; field_simp; ring
    have hC := CS_le g t htε (cc h) hc0' sc
    have hG := gE_sum E (by omega) hz D hdeg (CS t (cc h)) (CS_nonneg hc0' t)
    have hgs : ∑ x, gg h E M t x ≤ t * M * ∑ x, cc h x + M * (t * (K * ∑ x, cc h x)) := by
      unfold gg
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add le_rfl (hG.trans (mul_le_mul_of_nonneg_left hC hM0))
    have hL := (CS_le g t htε (gg h E M t) hgg0 sgg).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs hK0.le) (Nat.cast_nonneg t))
    have hlow' : (t : ℝ) * (K⁻¹ * (d * B.card / n)) ≤ ∑ x, CS t (ee E) x := by
      refine le_trans ?_ hlow
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
      exact mul_le_mul_of_nonneg_left hee (by positivity)
    have fin := numeric (Nat.cast_nonneg t) hd0 hr0 hrr hN hK hp0 hε
      (Finset.sum_nonneg fun x _ => hc0' x) hSc hBc (by rw [hM, hDd]) hY hlow' hsum hC hL
    refine fin.trans ?_
    apply div_le_div_of_nonneg_right _ hN.le
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.sum_le_sum fun x _ => JJ_le h E hEv t x

end L6

end
section

open QAlgorithms QCopyMono

theorem solution :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ f : Qubits n → Bool,
        IsFar ε f → influence f ≤ 2 * Real.sqrt n →
          ∃ j : ℕ, 2 ^ j ≤ n ∧
            c₁ * ε * (pathLen c₀ ε n ((2 : ℝ) ^ j) : ℝ) * ((2 : ℝ) ^ j) ^ (3 / 8 : ℝ) / n ≤
              pathProb ε (pathLen c₀ ε n ((2 : ℝ) ^ j)) f := by
  have hK := L6.K_one
  have hK0 := L6.K_pos
  refine ⟨1 / (7680000 * L6.K ^ 3), 1 / (16000 * L6.K), by positivity, ?_, by positivity, 4000000, by norm_num, ?_⟩
  · rw [div_le_one (by positivity)]; nlinarith [one_le_pow₀ hK (n := 3)]
  · intro n hn ε hε hε' f hf hI
    exact L6.lemma6 hn ε hε hε' f hf hI

end
