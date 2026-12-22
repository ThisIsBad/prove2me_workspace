import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_PathExperiment
import Definitions.Def_QCopyMono_PathObservables
import Definitions.Def_QCopyMono_ObsLaw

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

namespace Pth
variable {n : ℕ}

noncomputable def KK : ℝ := Real.exp 52
theorem KK_pos : 0 < KK := Real.exp_pos _
theorem KK_one : 1 ≤ KK := Real.one_le_exp (by norm_num)

noncomputable def arg (n k t : ℕ) : ℝ := t * ((|2 * (k : ℝ) - n| + t) / (n / 4))

theorem arg_nonneg (n k t : ℕ) : 0 ≤ arg n k t := by unfold arg; positivity

theorem exp_arg {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 52) : Real.exp x - 1 ≤ KK * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp x ≤ KK := Real.exp_le_exp.2 h
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  have h5 := mul_le_mul_of_nonneg_right h3 h0
  nlinarith

/-- `r₁ = C(n-k,t)/C(k+t,t)` for `k` in the band -/
theorem ratio1 {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) (k : ℕ)
    (h1 : 2 * k ≤ n + 2 * bandW ε n) (h2 : n ≤ 2 * k + 2 * bandW ε n) :
    |((n - k).choose t : ℝ) / ((k + t).choose t : ℝ) - 1| ≤ Real.exp (arg n k t) - 1 ∧
      arg n k t ≤ 52 := by
  refine ⟨?_, (ratio_band g t hi k h1 h2).2⟩
  have hn0 : (0 : ℝ) < n := by linarith [g.hn]
  have h1' : 2 * (k : ℝ) ≤ n + 2 * bandW ε n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2 * k + 2 * bandW ε n := by exact_mod_cast h2
  have hw := g.w16
  have hi0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  apply ratio_bound (n - k) (k + t) (n / 4) _ (by positivity)
  · rw [Nat.cast_sub hkn, Nat.cast_add]
    calc |(n : ℝ) - k - (k + t)| = |(2 * (k : ℝ) - n) + t| := by rw [← abs_neg]; congr 1; ring
      _ ≤ |2 * (k : ℝ) - n| + |(t : ℝ)| := abs_add_le _ _
      _ = _ := by rw [abs_of_nonneg hi0]
  · intro j hj
    have : (j : ℝ) ≤ t := by exact_mod_cast hj.le
    rw [Nat.cast_add]; linarith

theorem ratio2 {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) (k : ℕ)
    (h1 : 2 * k ≤ n + 2 * bandW ε n) (h2 : n ≤ 2 * k + 2 * bandW ε n) (hkn : k ≤ n) :
    |(k.choose t : ℝ) / ((n - k + t).choose t : ℝ) - 1| ≤ Real.exp (arg n k t) - 1 := by
  have h := (ratio1 g t hi (n - k) (by omega) (by omega)).1
  rw [show n - (n - k) = k by omega] at h
  have e : arg n (n - k) t = arg n k t := by
    unfold arg
    rw [Nat.cast_sub hkn, ← abs_neg (2 * (k : ℝ) - n)]
    congr 4; ring
  rwa [e] at h

noncomputable def outd (ε : ℝ) (t : ℕ) (x : Qubits n) : ℝ := ∑ y, kappa ε t x y
noncomputable def ind (ε : ℝ) (t : ℕ) (x : Qubits n) : ℝ := ∑ y, kappa ε t y x

/-- weight-`k` layer in the band -/
def LB (n : ℕ) (ε : ℝ) (k : ℕ) : Prop :=
  2 * k ≤ n + 2 * bandW ε n ∧ n ≤ 2 * k + 2 * bandW ε n

theorem kappa_nonneg (ε : ℝ) (t : ℕ) (x y : Qubits n) : 0 ≤ kappa ε t x y := by
  unfold kappa; split_ifs <;> positivity

theorem small_t {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) {k : ℕ}
    (h : LB n ε k) : t ≤ k ∧ t ≤ n - k ∧ k ≤ n := by
  have hw := g.w16
  have ht := g.i16 t hi
  have h1 : 16 * bandW ε n ≤ n := by
    have : (16 : ℝ) * bandW ε n ≤ n := by linarith
    exact_mod_cast this
  have h2 : 16 * t ≤ n := by
    have : (16 : ℝ) * t ≤ n := by linarith
    exact_mod_cast this
  unfold LB at h; omega

open Classical in
theorem out_eq {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) (x : Qubits n) :
    outd ε t x = if LB n ε (hammingWeight x) ∧ LB n ε (hammingWeight x + t) then
      (1 + ((n - hammingWeight x).choose t : ℝ) / ((hammingWeight x + t).choose t : ℝ)) / 2 else 0 := by
  unfold outd
  split_ifs with h
  · have h0 := small_t g t hi h.1
    have h1 : ∀ y, kappa ε t x y = if x ≤ y ∧ hammingWeight y = hammingWeight x + t then
        ((((n - hammingWeight x).choose t : ℕ) : ℝ)⁻¹ +
          (((hammingWeight x + t).choose t : ℕ) : ℝ)⁻¹) / 2 else 0 := by
      intro y
      unfold kappa
      by_cases c : x ≤ y ∧ hammingWeight y = hammingWeight x + t
      · rw [if_pos c, if_pos, c.2]
        refine ⟨(inBand_iff ε x).2 h.1, (inBand_iff ε y).2 ?_, c.1, c.2⟩
        rw [c.2]; exact h.2
      · rw [if_neg c, if_neg]; rintro ⟨_, _, a, b⟩; exact c ⟨a, b⟩
    simp only [h1]
    rw [← up_sum x t (fun _ => _), Finset.sum_const, Finset.card_powersetCard, card_zeros, nsmul_eq_mul]
    have hc : (0 : ℝ) < ((n - hammingWeight x).choose t : ℕ) := by
      exact_mod_cast Nat.choose_pos h0.2.1
    field_simp
  · apply Finset.sum_eq_zero; intro y _
    unfold kappa
    rw [if_neg]
    rintro ⟨a, b, _, d⟩
    rw [inBand_iff] at a b
    rw [d] at b
    exact h ⟨a, b⟩

open Classical in
theorem in_eq {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) (x : Qubits n) :
    ind ε t x = if LB n ε (hammingWeight x) ∧ LB n ε (hammingWeight x - t) then
      ((hammingWeight x).choose t / ((n - hammingWeight x + t).choose t : ℝ) + 1) / 2 else 0 := by
  unfold ind
  split_ifs with h
  · have h0 := small_t g t hi h.1
    have h1 : ∀ y, kappa ε t y x = if y ≤ x ∧ hammingWeight x = hammingWeight y + t then
        ((((n - hammingWeight x + t).choose t : ℕ) : ℝ)⁻¹ +
          (((hammingWeight x).choose t : ℕ) : ℝ)⁻¹) / 2 else 0 := by
      intro y
      unfold kappa
      by_cases c : y ≤ x ∧ hammingWeight x = hammingWeight y + t
      · rw [if_pos c, if_pos, show n - hammingWeight y = n - hammingWeight x + t by omega]
        refine ⟨(inBand_iff ε y).2 ?_, (inBand_iff ε x).2 h.1, c.1, c.2⟩
        have := h.2
        rwa [show hammingWeight x - t = hammingWeight y by omega] at this
      · rw [if_neg c, if_neg]; rintro ⟨_, _, a, b⟩; exact c ⟨a, b⟩
    simp only [h1]
    rw [← down_sum x t (fun _ => _), Finset.sum_const, Finset.card_powersetCard, ← hw_ones, nsmul_eq_mul]
    have hc : (0 : ℝ) < ((hammingWeight x).choose t : ℕ) := by
      exact_mod_cast Nat.choose_pos h0.1
    field_simp
  · apply Finset.sum_eq_zero; intro y _
    unfold kappa
    rw [if_neg]
    rintro ⟨a, b, _, d⟩
    rw [inBand_iff] at a b
    apply h
    refine ⟨b, ?_⟩
    rw [show hammingWeight x - t = hammingWeight y by omega]; exact a

theorem out_nonneg (ε : ℝ) (t : ℕ) (x : Qubits n) : 0 ≤ outd ε t x :=
  Finset.sum_nonneg fun _ _ => kappa_nonneg _ _ _ _
theorem in_nonneg (ε : ℝ) (t : ℕ) (x : Qubits n) : 0 ≤ ind ε t x :=
  Finset.sum_nonneg fun _ _ => kappa_nonneg _ _ _ _

theorem out_le {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) (x : Qubits n) :
    outd ε t x ≤ KK := by
  rw [out_eq g t hi]
  split_ifs with h
  · obtain ⟨a, b⟩ := ratio1 g t hi _ h.1.1 h.1.2
    have := (le_abs_self _).trans a
    have h3 : Real.exp (arg n (hammingWeight x) t) ≤ KK := Real.exp_le_exp.2 b
    linarith [KK_one]
  · exact KK_pos.le

theorem in_le {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) (x : Qubits n) :
    ind ε t x ≤ KK := by
  rw [in_eq g t hi]
  split_ifs with h
  · obtain ⟨_, b⟩ := ratio1 g t hi _ h.1.1 h.1.2
    have a := ratio2 g t hi _ h.1.1 h.1.2 (hw_le x)
    have := (le_abs_self _).trans a
    have h3 : Real.exp (arg n (hammingWeight x) t) ≤ KK := Real.exp_le_exp.2 b
    linarith [KK_one]
  · exact KK_pos.le

theorem sum_hw_sq (n : ℕ) : (∑ x : Qubits n, (2 * (hammingWeight x : ℝ) - (n : ℝ)) ^ 2 : ℝ) = (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_zero]
    · simp
    · intro x _
      have h : hammingWeight x = 0 := by have := hw_le x; omega
      rw [h]; simp
  | succ n ih =>
    have hw : ∀ (b : Bool) (x : Qubits n), hammingWeight (Fin.cons b x : Qubits (n + 1)) =
        (if b then 1 else 0) + hammingWeight x := by
      intro b x
      simp only [hammingWeight, Finset.card_filter]
      rw [Fin.sum_univ_succ]; simp
    have hs : ∑ x : Qubits n, (2 * (hammingWeight x : ℝ) - n) = 0 := by
      have h1 : ∑ x : Qubits n, (2 * (hammingWeight x : ℝ) - n) =
          ∑ x : Qubits n, -(2 * (hammingWeight x : ℝ) - n) := by
        refine Fintype.sum_equiv coE _ _ fun x => ?_
        simp only [coE, Equiv.coe_fn_mk, hw_co]
        rw [Nat.cast_sub (hw_le x)]; ring
      rw [Finset.sum_neg_distrib] at h1; linarith
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have e1 : ∀ x : Qubits n, (2 * ((hammingWeight (Fin.cons true x : Qubits (n + 1)) : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 =
        (2 * (hammingWeight x : ℝ) - n) ^ 2 + 2 * (2 * (hammingWeight x : ℝ) - n) + 1 := by
      intro x; rw [hw, if_pos rfl]; push_cast; ring
    have e2 : ∀ x : Qubits n, (2 * ((hammingWeight (Fin.cons false x : Qubits (n + 1)) : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 =
        (2 * (hammingWeight x : ℝ) - n) ^ 2 - 2 * (2 * (hammingWeight x : ℝ) - n) + 1 := by
      intro x; rw [hw, if_neg (by decide)]; push_cast; ring
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => e1 x) (Finset.sum_congr rfl fun x _ => e2 x)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ih, hs]
    simp; ring

theorem arg_sq (hn : 0 < n) (k t : ℕ) : arg n k t ^ 2 ≤
    32 * (t : ℝ) ^ 2 / (n : ℝ) ^ 2 * ((2 * (k : ℝ) - n) ^ 2 + (t : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : arg n k t ^ 2 = 16 * (t : ℝ) ^ 2 / (n : ℝ) ^ 2 * (|2 * (k : ℝ) - n| + t) ^ 2 := by
    unfold arg; field_simp; ring
  have h2 : (|2 * (k : ℝ) - n| + t) ^ 2 ≤ 2 * ((2 * (k : ℝ) - n) ^ 2 + (t : ℝ) ^ 2) := by
    rw [← sq_abs (2 * (k : ℝ) - n)]
    nlinarith [sq_nonneg (|2 * (k : ℝ) - n| - t)]
  rw [e]
  calc _ ≤ 16 * (t : ℝ) ^ 2 / (n : ℝ) ^ 2 * (2 * ((2 * (k : ℝ) - n) ^ 2 + (t : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- pointwise bound on `h²` -/
theorem h_sq_le {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) (x : Qubits n) :
    hFun ε t x ^ 2 ≤ KK ^ 2 * arg n (hammingWeight x) t ^ 2 + KK ^ 2 *
      ∑ j ∈ Finset.range t, ((if hammingWeight x = (n + 2 * bandW ε n) / 2 - j then (1 : ℝ) else 0) +
        (if hammingWeight x = (n + 1) / 2 - bandW ε n + j then 1 else 0)) := by
  classical
  have hh : hFun ε t x = outd ε t x - ind ε t x := rfl
  have hS : (0 : ℝ) ≤ ∑ j ∈ Finset.range t, ((if hammingWeight x = (n + 2 * bandW ε n) / 2 - j then (1 : ℝ) else 0) +
        (if hammingWeight x = (n + 1) / 2 - bandW ε n + j then 1 else 0)) :=
    Finset.sum_nonneg fun j _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hK := KK_pos
  have hA := arg_nonneg n (hammingWeight x) t
  set k := hammingWeight x with hk
  by_cases h0 : LB n ε k
  swap
  · have : hFun ε t x = 0 := by
      rw [hh, out_eq g t hi, in_eq g t hi, if_neg (fun h => h0 h.1), if_neg (fun h => h0 h.1), sub_zero]
    rw [this, zero_pow two_ne_zero]; exact add_nonneg (by positivity) (mul_nonneg (by positivity) hS)
  have hst := small_t g t hi h0
  by_cases h1 : LB n ε (k + t) ∧ LB n ε (k - t)
  · have e : hFun ε t x = (((n - k).choose t : ℝ) / ((k + t).choose t : ℝ) - 1 -
        ((k.choose t : ℝ) / ((n - k + t).choose t : ℝ) - 1)) / 2 := by
      rw [hh, out_eq g t hi, in_eq g t hi, if_pos ⟨h0, h1.1⟩, if_pos ⟨h0, h1.2⟩]; ring
    obtain ⟨a, b⟩ := ratio1 g t hi k h0.1 h0.2
    have c := ratio2 g t hi k h0.1 h0.2 hst.2.2
    have d := exp_arg hA b
    have f : |hFun ε t x| ≤ KK * arg n k t := by
      rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have := abs_sub ((((n - k).choose t : ℝ) / ((k + t).choose t : ℝ) - 1)) ((k.choose t : ℝ) / ((n - k + t).choose t : ℝ) - 1)
      linarith
    have f2 : hFun ε t x ^ 2 ≤ (KK * arg n k t) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) f 2
    rw [mul_pow] at f2
    have : 0 ≤ KK ^ 2 * ∑ j ∈ Finset.range t, ((if k = (n + 2 * bandW ε n) / 2 - j then (1 : ℝ) else 0) +
        (if k = (n + 1) / 2 - bandW ε n + j then 1 else 0)) := by positivity
    linarith
  · have f : |hFun ε t x| ≤ KK := by
      rw [hh, abs_le]
      have := out_nonneg ε t x; have := in_nonneg ε t x
      have := out_le g t hi x; have := in_le g t hi x
      constructor <;> linarith
    have f2 : hFun ε t x ^ 2 ≤ KK ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) f 2
    have hex : ∃ j ∈ Finset.range t, k = (n + 2 * bandW ε n) / 2 - j ∨ k = (n + 1) / 2 - bandW ε n + j := by
      by_cases c : LB n ε (k + t)
      · have c2 : ¬ LB n ε (k - t) := fun h => h1 ⟨c, h⟩
        refine ⟨k - ((n + 1) / 2 - bandW ε n), ?_, Or.inr ?_⟩ <;>
          simp only [Finset.mem_range, LB] at * <;> omega
      · refine ⟨(n + 2 * bandW ε n) / 2 - k, ?_, Or.inl ?_⟩ <;>
          simp only [Finset.mem_range, LB] at * <;> omega
    obtain ⟨j, hj, hj2⟩ := hex
    have g1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range t, ((if k = (n + 2 * bandW ε n) / 2 - j then (1 : ℝ) else 0) +
        (if k = (n + 1) / 2 - bandW ε n + j then 1 else 0)) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ((if k = (n + 2 * bandW ε n) / 2 - j then (1 : ℝ) else 0) +
        (if k = (n + 1) / 2 - bandW ε n + j then 1 else 0))) (fun j _ => by positivity) hj)
      rcases hj2 with h | h
      · simp only [if_pos h]
        have : (0 : ℝ) ≤ (if k = (n + 1) / 2 - bandW ε n + j then 1 else 0) := by positivity
        linarith
      · simp only [if_pos h]
        have : (0 : ℝ) ≤ (if k = (n + 2 * bandW ε n) / 2 - j then 1 else 0) := by positivity
        linarith
    have g2 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ KK ^ 2 by positivity)
    have : 0 ≤ KK ^ 2 * arg n k t ^ 2 := by positivity
    linarith

theorem h_sq_sum {ε : ℝ} (g : Good n ε) (hε' : ε ≤ 1 / 2) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) :
    (∑ x : Qubits n, hFun ε t x ^ 2) / 2 ^ n ≤ 66 * KK ^ 2 * t / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by linarith [g.hn]
  have hnn : 0 < n := by exact_mod_cast hn0
  set r := Real.sqrt n with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hn0
  have hrr : r * r = n := Real.mul_self_sqrt hn0.le
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have htr : (t : ℝ) ≤ r := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hK := KK_pos
  have h1 : ∑ x : Qubits n, arg n (hammingWeight x) t ^ 2 ≤ 64 * t / r * 2 ^ n := by
    refine (Finset.sum_le_sum fun x _ => arg_sq hnn (hammingWeight x) t).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_hw_sq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h2 : (t : ℝ) ^ 2 ≤ n := by rw [← hrr, sq]; exact mul_le_mul htr htr ht0 hr0.le
    calc 32 * (t : ℝ) ^ 2 / (n : ℝ) ^ 2 * (n * 2 ^ n + 2 ^ n * (t : ℝ) ^ 2)
        = 32 * (t : ℝ) ^ 2 / (n : ℝ) ^ 2 * (n + (t : ℝ) ^ 2) * 2 ^ n := by ring
      _ ≤ 32 * (t * r) / (n : ℝ) ^ 2 * (n + n) * 2 ^ n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [sq]; nlinarith
      _ = _ := by rw [← hrr]; field_simp; ring
  have h2 : ∑ x : Qubits n, ∑ j ∈ Finset.range t, ((if hammingWeight x = (n + 2 * bandW ε n) / 2 - j then (1 : ℝ) else 0) +
        (if hammingWeight x = (n + 1) / 2 - bandW ε n + j then 1 else 0)) ≤ 2 * t / r * 2 ^ n := by
    have hl : ∀ c : ℕ, (n.choose c : ℝ) ≤ 1 / r * 2 ^ n := by
      intro c
      have h3 := layer_bound n c
      have h4 : r ≤ Real.sqrt (n + 1) := Real.sqrt_le_sqrt (by linarith)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hr0]
      exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans h3
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, layer_sum, mul_one]
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun j _ => add_le_add (hl _) (hl _)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  refine (Finset.sum_le_sum fun x _ => h_sq_le g t hi x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have a1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ KK ^ 2 by positivity)
  have a2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ KK ^ 2 by positivity)
  refine (add_le_add a1 a2).trans (le_of_eq ?_)
  ring

/-! ### `q_d` is controlled by the walk -/

theorem qd_le (ε : ℝ) (t : ℕ) (f : Qubits n → Bool) :
    qd ε t f ≤ (upChange ε t f + downChange ε t f) / 2 := by
  classical
  have hu : upChange ε t f = (∑ x : Qubits n, ∑ y : Qubits n,
      if x ≤ y ∧ hammingWeight y = hammingWeight x + t then
        (if InBand ε x then (((n - hammingWeight x).choose t : ℕ) : ℝ)⁻¹ * (if f x ≠ f y then 1 else 0)
          else 0) else 0) / 2 ^ n := by
    unfold upChange
    congr 1; apply Finset.sum_congr rfl; intro x _
    rw [← up_sum x t (fun y => if InBand ε x then (((n - hammingWeight x).choose t : ℕ) : ℝ)⁻¹ *
      (if f x ≠ f y then 1 else 0) else 0), card_zeros]
    split_ifs with h
    · rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
      congr 1; apply Finset.sum_congr rfl; intro S _; push_cast; rfl
    · simp
  have hd : downChange ε t f = (∑ x : Qubits n, ∑ y : Qubits n,
      if x ≤ y ∧ hammingWeight y = hammingWeight x + t then
        (if InBand ε y then (((hammingWeight y).choose t : ℕ) : ℝ)⁻¹ * (if f x ≠ f y then 1 else 0)
          else 0) else 0) / 2 ^ n := by
    unfold downChange
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    congr 1; apply Finset.sum_congr rfl; intro x _
    rw [← down_sum x t (fun y => if InBand ε x then (((hammingWeight x).choose t : ℕ) : ℝ)⁻¹ *
      (if f y ≠ f x then 1 else 0) else 0), ← hw_ones]
    split_ifs with h
    · rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
      congr 1; apply Finset.sum_congr rfl; intro S _
      push_cast; congr 1; exact propext ne_comm
    · simp
  rw [hu, hd, qd, ← add_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum; intro x _
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum; intro y _
  unfold kappa
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
    | (exfalso; unfold PathPair at *; tauto)
    | (simp; done)
    | (simp; positivity)
    | (rw [mul_one, mul_one, mul_one])
    | positivity

end Pth

end
section

open QAlgorithms QCopyMono Matrix MeasureTheory ProbabilityTheory

namespace Pth
variable {n : ℕ}

theorem fn_norm (f : Qubits n → Bool) : star (fnState f) ⬝ᵥ fnState f = 1 := by
  have h3 : ∀ x, star (fnState f) (x, f x) = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
    intro x; simp [fnState]
  rw [dotProduct, fn_sum]
  simp only [h3]
  have : (Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ = 1 / 2 ^ n := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  rw [Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_mul, this]
  simp

theorem hz_second (ε : ℝ) (t : ℕ) (f : Qubits n → Bool) :
    ∫ u, u ^ 2 ∂(obsLaw (pathHZ n ε t) (pathHZ_isHermitian n ε t) (fnVec f)) =
      (∑ x : Qubits n, hFun ε t x ^ 2) / 2 ^ n := by
  have h := second_eq (pathHZ n ε t) (pathHZ_isHermitian n ε t) (fnState f)
  have h1 : ∀ a, (pathHZ n ε t *ᵥ fnState f) a =
      ((hFun ε t a.1 * (if a.2 then -1 else 1) : ℝ) : ℂ) * fnState f a := by
    intro a; rw [pathHZ, mulVec_diagonal]
  apply Complex.ofReal_injective
  refine h.trans ?_
  rw [dotProduct]
  simp only [Pi.star_apply, h1, ← mul_assoc]
  rw [fn_sum f (fun a => star (((hFun ε t a.1 * (if a.2 then -1 else 1) : ℝ) : ℂ) * fnState f a) *
    ((hFun ε t a.1 * (if a.2 then -1 else 1) : ℝ) : ℂ)), Finset.sum_div, Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro x _
  have : (Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ = 1 / 2 ^ n := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  have h3 : fnState f (x, f x) = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by simp [fnState]
  rw [h3, ← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  rw [div_eq_mul_one_div, ← this]
  cases f x <;> simp <;> ring

/-- `|⟨ξ_xy, φ⟩|² ≤ N(x) + N(y)` -/
noncomputable def NN (φ : X n → ℂ) (x : Qubits n) : ℝ := ‖φ (x, false)‖ ^ 2 + ‖φ (x, true)‖ ^ 2

theorem xi_dot_gen (x y : Qubits n) (φ : X n → ℂ) :
    star (xi x y) ⬝ᵥ φ = (φ (x, false) - φ (x, true) - φ (y, false) + φ (y, true)) / 2 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  have hi : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, hs, one_div]
  have h : ∀ z c, star (xi x y) (z, c) = ((if z = x then (1 : ℂ) else 0) - (if z = y then 1 else 0)) *
      (if c then -(1 / 2) else 1 / 2) := by
    intro z c
    rw [Pi.star_apply]
    unfold xi ketMinus
    simp only [star_mul', star_div₀, star_sub, apply_ite star, star_one, star_zero, star_neg,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv, map_inv₀]
    rw [div_eq_mul_inv, mul_assoc]
    congr 1
    cases c
    · simpa using hi
    · simpa using hi
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, h, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp
  ring

theorem xi_bound (x y : Qubits n) (φ : X n → ℂ) :
    ‖star (xi x y) ⬝ᵥ φ‖ ^ 2 ≤ NN φ x + NN φ y := by
  rw [xi_dot_gen, norm_div, div_pow]
  unfold NN
  set a := ‖φ (x, false)‖
  set b := ‖φ (x, true)‖
  set c := ‖φ (y, false)‖
  set d := ‖φ (y, true)‖
  have h : ‖φ (x, false) - φ (x, true) - φ (y, false) + φ (y, true)‖ ≤ a + b + c + d := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h3, div_le_iff₀ (by norm_num)]
  refine h2.trans ?_
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

noncomputable def BB (ε : ℝ) (t : ℕ) (φ : X n → ℂ) : ℝ :=
  ∑ x, ∑ y, kappa ε t x y * ‖star (xi x y) ⬝ᵥ φ‖ ^ 2

theorem BB_le {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) (φ : X n → ℂ) :
    BB ε t φ ≤ 2 * KK * ∑ x, NN φ x := by
  have hN : ∀ x, 0 ≤ NN φ x := fun x => by unfold NN; positivity
  calc BB ε t φ ≤ ∑ x, ∑ y, kappa ε t x y * (NN φ x + NN φ y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (xi_bound x y φ) (kappa_nonneg _ _ _ _)
    _ = ∑ x, (outd ε t x + ind ε t x) * NN φ x := by
        simp only [mul_add, Finset.sum_add_distrib, add_mul]
        congr 1
        · apply Finset.sum_congr rfl; intro x _; rw [outd, Finset.sum_mul]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _; rw [ind, Finset.sum_mul]
    _ ≤ ∑ x, 2 * KK * NN φ x := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (by linarith [out_le g t hi x, in_le g t hi x]) (hN x)
    _ = _ := by rw [Finset.mul_sum]

theorem norm_NN (φ : X n → ℂ) : star φ ⬝ᵥ φ = ((∑ x, NN φ x : ℝ) : ℂ) := by
  rw [dotProduct, Fintype.sum_prod_type]
  push_cast
  apply Finset.sum_congr rfl; intro x _
  simp only [Fintype.sum_bool, Pi.star_apply, NN, Complex.star_def, Complex.conj_mul']
  push_cast; ring

theorem q_second {ε : ℝ} (g : Good n ε) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n) (f : Qubits n → Bool) :
    ∫ u, u ^ 2 ∂(obsLaw (pathQ n ε t) (pathQ_isHermitian n ε t) (fnVec f)) ≤ 2 * KK * qd ε t f := by
  have h := second_eq (pathQ n ε t) (pathQ_isHermitian n ε t) (fnState f)
  set χ := pathQ n ε t *ᵥ fnState f with hχ
  rw [norm_NN] at h
  have h' := Complex.ofReal_injective h
  change ∫ u, u ^ 2 ∂(obsLaw (pathQ n ε t) (pathQ_isHermitian n ε t) (WithLp.toLp 2 (fnState f))) ≤ _
  rw [h']
  set M := ∑ x, NN χ x with hM
  have hq : BB ε t (fnState f) = qd ε t f := by
    unfold BB qd
    simp only [← Complex.normSq_eq_norm_sq, xi_prob, Finset.sum_div, mul_div_assoc]
  -- expand the norm
  have e1 : ((M : ℝ) : ℂ) = ∑ x, ∑ y, (kappa ε t x y : ℂ) *
      (star (star (xi x y) ⬝ᵥ χ) * (star (xi x y) ⬝ᵥ fnState f)) := by
    rw [hM, ← norm_NN, dotProduct]
    have : ∀ a, χ a = ∑ x, ∑ y, (kappa ε t x y : ℂ) * xi x y a * (star (xi x y) ⬝ᵥ fnState f) :=
      fun a => Q_mulVec ε t (fnState f) a
    calc ∑ a, star χ a * χ a = ∑ a, star χ a * ∑ x, ∑ y, (kappa ε t x y : ℂ) * xi x y a *
          (star (xi x y) ⬝ᵥ fnState f) := by
          apply Finset.sum_congr rfl; intro a _; rw [← this a]
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        have h2 : star (star (xi x y) ⬝ᵥ χ) = star χ ⬝ᵥ xi x y := by
          rw [star_dotProduct, star_star, dotProduct_comm]
        have h3 : star χ ⬝ᵥ xi x y = ∑ a, star χ a * xi x y a := rfl
        rw [h2, h3, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
  have hK := KK_pos
  have e2 : M ≤ ∑ x, ∑ y, kappa ε t x y *
      (‖star (xi x y) ⬝ᵥ χ‖ ^ 2 / (4 * KK) + KK * ‖star (xi x y) ⬝ᵥ fnState f‖ ^ 2) := by
    have h1 : M ≤ ‖((M : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
    refine h1.trans ?_
    rw [e1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun y _ => ?_))
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (kappa_nonneg _ _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (kappa_nonneg _ _ _ _)
    set a := ‖star (xi x y) ⬝ᵥ χ‖
    set b := ‖star (xi x y) ⬝ᵥ fnState f‖
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - 2 * KK * b)]
  have e3 : ∑ x, ∑ y, kappa ε t x y *
      (‖star (xi x y) ⬝ᵥ χ‖ ^ 2 / (4 * KK) + KK * ‖star (xi x y) ⬝ᵥ fnState f‖ ^ 2) =
      BB ε t χ / (4 * KK) + KK * BB ε t (fnState f) := by
    unfold BB
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _; ring
  have e4 := BB_le g t hi χ
  rw [e3, hq] at e2
  have e5 : BB ε t χ / (4 * KK) ≤ M / 2 := by
    rw [div_le_iff₀ (by positivity)]; refine e4.trans (le_of_eq ?_); ring
  linarith

theorem obs_integrable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ ι) (g : ℝ → ℝ) : Integrable g (obsLaw A hA ψ) := by
  unfold obsLaw
  apply integrable_finset_sum_measure.2
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem obs_prob (A : Matrix (X n) (X n) ℂ) (hA : A.IsHermitian) (f : Qubits n → Bool) :
    IsProbabilityMeasure (obsLaw A hA (fnVec f)) := by
  have h := total_eq A hA (fnState f)
  rw [fn_norm] at h
  have h' : ∫ _u, (1 : ℝ) ∂(obsLaw A hA (fnVec f)) = 1 := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_one]; exact h
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h'
  constructor
  rw [← ENNReal.ofReal_toReal (measure_ne_top (obsLaw A hA (fnVec f)) Set.univ), h', ENNReal.ofReal_one]

theorem est_var (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun u : ℝ => u) 2 μ) (hν : MemLp (fun u : ℝ => u) 2 ν) (m : ℕ) (hm : 1 ≤ m) :
    variance (pathEstimate m) ((Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin m => ν)) ≤
      ((∫ u, u ^ 2 ∂μ) / 4 + (∫ u, u ^ 2 ∂ν) / 16) / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], MemLp (fun u : ℝ => u) 2 ρ → ∀ c : ℝ,
      MemLp (fun p : Fin m → ℝ => ∑ j, c * p j) 2 (Measure.pi fun _ : Fin m => ρ) ∧
      variance (fun p : Fin m → ℝ => ∑ j, c * p j) (Measure.pi fun _ : Fin m => ρ) ≤
        m * (c ^ 2 * ∫ u, u ^ 2 ∂ρ) := by
    intro ρ _ hρ c
    have hc : MemLp (fun u : ℝ => c * u) 2 ρ := hρ.const_mul c
    constructor
    · exact memLp_finset_sum Finset.univ fun j _ =>
        hc.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => ρ) j)
    · have h := variance_sum_pi (μ := fun _ : Fin m => ρ) (X := fun _ (u : ℝ) => c * u) (fun _ => hc)
      have e : (∑ i : Fin m, fun ω : Fin m → ℝ => c * ω i) = fun p : Fin m → ℝ => ∑ j, c * p j := by
        ext p; simp
      rw [e] at h
      rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ hm0.le
      rw [variance_const_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      exact variance_le_expectation_sq hρ.aestronglyMeasurable
  obtain ⟨a1, a2⟩ := hs μ hμ (1 / (2 * m))
  obtain ⟨b1, b2⟩ := hs ν hν (-(1 / (4 * m)))
  have h := variance_add_prod a1 b1
  have e : (fun p : (Fin m → ℝ) × (Fin m → ℝ) => (∑ j, 1 / (2 * (m : ℝ)) * p.1 j) +
      ∑ j, -(1 / (4 * (m : ℝ))) * p.2 j) = pathEstimate m := by
    ext p
    unfold pathEstimate
    rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp; ring
  rw [e] at h
  rw [h]
  refine (add_le_add a2 b2).trans (le_of_eq ?_)
  field_simp; ring

theorem second_total {ε : ℝ} (g : Good n ε) (hε' : ε ≤ 1 / 2) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n)
    (f : Qubits n → Bool) (hI : influence f ≤ 2 * Real.sqrt n) :
    (∫ u, u ^ 2 ∂(obsLaw (pathQ n ε t) (pathQ_isHermitian n ε t) (fnVec f))) / 4 +
      (∫ u, u ^ 2 ∂(obsLaw (pathHZ n ε t) (pathHZ_isHermitian n ε t) (fnVec f))) / 16 ≤
        9 * KK ^ 2 * t / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by linarith [g.hn]
  set r := Real.sqrt n with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hn0
  have hrr : r * r = n := Real.mul_self_sqrt hn0.le
  have hK := KK_pos
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have h1 := q_second g t hi f
  have h2 := h_sq_sum g hε' t hi
  rw [← hz_second ε t f] at h2
  have h3 := qd_le ε t f
  have h4 := up_change g f t hi
  have h5 := down_change g f t hi
  have h6 : (t : ℝ) * (4 * Real.exp 52 * influence f / n) ≤ 8 * KK * t / r := by
    rw [mul_div_assoc', div_le_div_iff₀ hn0 hr0]
    have : (t : ℝ) * (4 * Real.exp 52 * influence f) * r ≤ t * (4 * Real.exp 52 * (2 * r)) * r := by
      apply mul_le_mul_of_nonneg_right _ hr0.le
      apply mul_le_mul_of_nonneg_left _ ht0
      exact mul_le_mul_of_nonneg_left hI (by positivity)
    refine this.trans (le_of_eq ?_)
    rw [← hrr]; unfold KK; ring
  have h7 : 2 * KK * qd ε t f ≤ 2 * KK * (8 * KK * t / r) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h9 : 2 * KK * (8 * KK * t / r) / 4 + (66 * KK ^ 2 * t / r) / 16 ≤ 9 * KK ^ 2 * t / r := by
    have : 0 ≤ KK ^ 2 * t / r := by positivity
    have e1 : 2 * KK * (8 * KK * t / r) = 16 * (KK ^ 2 * t / r) := by ring
    have e2 : 66 * KK ^ 2 * t / r = 66 * (KK ^ 2 * t / r) := by ring
    have e3 : 9 * KK ^ 2 * t / r = 9 * (KK ^ 2 * t / r) := by ring
    rw [e1, e2, e3]; linarith
  linarith


theorem lemma7_main {ε : ℝ} (g : Good n ε) (hε' : ε ≤ 1 / 2) (t : ℕ) (hi : (t : ℝ) ≤ ε * Real.sqrt n)
    (m : ℕ) (hm : 1 ≤ m) (f : Qubits n → Bool) (hI : influence f ≤ 2 * Real.sqrt n) :
    variance (pathEstimate m) (pathSampleLaw n ε t m f) ≤ 9 * KK ^ 2 * t / (m * Real.sqrt n) := by
  have hn0 : (0 : ℝ) < n := by linarith [g.hn]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hr0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  haveI := obs_prob (pathQ n ε t) (pathQ_isHermitian n ε t) f
  haveI := obs_prob (pathHZ n ε t) (pathHZ_isHermitian n ε t) f
  have L2 : ∀ (A : Matrix (X n) (X n) ℂ) (hA : A.IsHermitian),
      MemLp (fun u : ℝ => u) 2 (obsLaw A hA (fnVec f)) := fun A hA =>
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      (obs_integrable A hA _ fun u => u ^ 2)
  have h := est_var _ _ (L2 (pathQ n ε t) (pathQ_isHermitian n ε t))
    (L2 (pathHZ n ε t) (pathHZ_isHermitian n ε t)) m hm
  refine h.trans ?_
  have h8 : 9 * KK ^ 2 * t / (m * Real.sqrt n) = (9 * KK ^ 2 * t / Real.sqrt n) / m := by field_simp
  rw [h8]
  exact div_le_div_of_nonneg_right (second_total g hε' t hi f hI) hm0.le

end Pth

end
section

open QAlgorithms QCopyMono

theorem solution :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ Cest : ℝ, 0 < Cest ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 →
      ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε → ε ≤ 1 / 2 →
        ∀ j : ℕ, 2 ^ j ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ f : Qubits n → Bool,
          influence f ≤ 2 * Real.sqrt n →
            ProbabilityTheory.variance (pathEstimate m)
                (pathSampleLaw n ε (pathLen c₀ ε n ((2 : ℝ) ^ j)) m f) ≤
              Cest * (pathLen c₀ ε n ((2 : ℝ) ^ j) : ℝ) / (m * Real.sqrt n) := by
  refine ⟨4000000, by norm_num, 9 * Pth.KK ^ 2, by have := Pth.KK_pos; positivity, ?_⟩
  intro c₀ h0 h1 n hn ε hε hε' j _ m hm f hI
  have g := Pth.good n hn ε hε hε'
  exact Pth.lemma7_main g hε' _ (Pth.pathLen_le h0 h1 g.one) m hm f hI

end
