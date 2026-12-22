import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_PathExperiment
import Definitions.Def_QCopyMono_PathObservables
import Definitions.Def_QCopyMono_ObsLaw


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


open QAlgorithms QCopyMono Matrix MeasureTheory

theorem solution (n : ℕ) (ε : ℝ) (t : ℕ) (ht : 1 ≤ t) (f : Qubits n → Bool) :
    pathProb ε t f = (∑ x : Qubits n, ∑ y : Qubits n, kappa ε t x y *
      ((if f x = true then 1 else 0) * (1 - if f y = true then 1 else 0))) / 2 ^ n ∧
    (∀ x y : Qubits n, PathPair ε t x y →
      Complex.normSq (star (xi x y) ⬝ᵥ fnState f) = (if f x ≠ f y then 1 else 0) / 2 ^ n) ∧
    star (fnState f) ⬝ᵥ (pathQ n ε t *ᵥ fnState f) = ((qd ε t f : ℝ) : ℂ) ∧
    ∑ x : Qubits n, hFun ε t x = 0 ∧
    star (fnState f) ⬝ᵥ (pathHZ n ε t *ᵥ fnState f) =
      (((∑ x : Qubits n, hFun ε t x * (1 - 2 * if f x = true then 1 else 0)) / 2 ^ n : ℝ) : ℂ) ∧
    (∑ x : Qubits n, hFun ε t x * (1 - 2 * if f x = true then 1 else 0)) / 2 ^ n =
      -2 * (∑ x : Qubits n, hFun ε t x * (if f x = true then 1 else 0)) / 2 ^ n ∧
    -2 * (∑ x : Qubits n, hFun ε t x * (if f x = true then 1 else 0)) / 2 ^ n =
      -2 * (∑ x : Qubits n, ∑ y : Qubits n, kappa ε t x y *
        ((if f x = true then 1 else 0) - (if f y = true then 1 else 0))) / 2 ^ n ∧
    (∫ u, u ∂(obsLaw (pathQ n ε t) (pathQ_isHermitian n ε t) (fnVec f))) / 2 -
      (∫ v, v ∂(obsLaw (pathHZ n ε t) (pathHZ_isHermitian n ε t) (fnVec f))) / 4 =
        pathProb ε t f := by
  refine ⟨Pth.eq16 ε t f, fun x y _ => Pth.xi_prob x y f, Pth.eq19 ε t f, Pth.h_sum ε t,
    Pth.HZ_form ε t f, ?_, ?_, Pth.expectation ε t f⟩
  · congr 1
    have h : ∀ x : Qubits n, hFun ε t x * (1 - 2 * if f x = true then 1 else 0) =
        hFun ε t x - 2 * (hFun ε t x * (if f x = true then 1 else 0)) := by intro x; ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Pth.h_sum]
    ring
  · congr 2
    exact Pth.h_mul ε t (fun x => if f x = true then 1 else 0)

