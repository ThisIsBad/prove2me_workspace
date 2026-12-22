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


open QAlgorithms QCopyMono

open Classical in
theorem solution (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (f : Qubits n → Bool) :
    (∀ x y : Qubits n, x ≤ y → truncate ε f x = true → truncate ε f y = false →
      InBand ε x ∧ InBand ε y ∧ f x = true ∧ f y = false) ∧
    (∀ t : ℕ, 1 ≤ t → pathProb ε t f = pathProb ε t (truncate ε f)) ∧
    ((Finset.univ.filter fun x : Qubits n => ¬ InBand ε x).card : ℝ) / 2 ^ n ≤
      2 * Real.exp (-2 * (bandW ε n : ℝ) ^ 2 / n) ∧
    2 * Real.exp (-2 * (bandW ε n : ℝ) ^ 2 / n) ≤ ε / 50 ∧
    relDist f (truncate ε f) ≤ ε / 50 ∧
    (IsFar ε f → IsFar (49 * ε / 50) (truncate ε f) ∧ IsFar (ε / 2) (truncate ε f)) ∧
    influence (truncate ε f) ≤ influence f + 8 * Real.sqrt n ∧
    (influence f ≤ 2 * Real.sqrt n → influence (truncate ε f) ≤ 10 * Real.sqrt n) := by
  have h5 := Pth.trunc_infl hn ε hε hε' f
  refine ⟨Pth.trunc_viol ε f, fun t _ => Pth.trunc_path ε f t, Pth.hoeffding hn ε,
    Pth.tail_small hn ε hε hε', Pth.trunc_dist hn ε hε hε' f, fun h => ?_, h5, fun h => by linarith⟩
  have h6 := Pth.trunc_far hn ε hε hε' f h
  exact ⟨h6, fun g hg => (by linarith : ε / 2 ≤ 49 * ε / 50).trans (h6 g hg)⟩

