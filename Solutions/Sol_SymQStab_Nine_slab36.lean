import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure
import Theorems.Thm_SymQStab_Half_fullBounded

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

set_option autoImplicit false
set_option linter.all false

namespace OneNode

open SymQStab.Spec SymQStab.Structure


theorem chi_mul {N : ℕ} (S T : Finset (Fin N)) (x : Fin N → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∀ U : Finset (Fin N), (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then 1 else -1) else 1 := by
    intro U
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [hs, ht, Finset.mem_symmDiff] <;> cases x i <;> norm_num

theorem expect_chi {N : ℕ} (U : Finset (Fin N)) :
    expect (chi U) = if U = ∅ then 1 else 0 := by
  unfold expect chi
  have h1 : ∀ x : Fin N → Bool, (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then (1 : ℝ) else -1) else 1 := by
    intro x
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if i ∈ U then (if b then (1 : ℝ) else -1) else 1)).symm
  rw [hps]
  by_cases hU : U = ∅
  · subst hU
    simp only [Finset.notMem_empty, ↓reduceIte, Fintype.sum_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    norm_num
  · rw [if_neg hU]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    have hzero : (∏ j : Fin N, ∑ b : Bool, if j ∈ U then (if b then (1 : ℝ) else -1) else 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi, Fintype.sum_bool]
    rw [hzero, zero_div]

theorem expect_chi_mul {N : ℕ} (S T : Finset (Fin N)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have hsd : ∀ A B : Finset (Fin N), (symmDiff A B = ∅ ↔ A = B) := by
    intro A B
    simp only [Finset.ext_iff, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_or,
      not_and, Classical.not_not]
    exact forall_congr' fun _ => by tauto
  simp_rw [chi_mul, expect_chi, hsd]

theorem sum_chi_mul_chi {N : ℕ} (x y : Fin N → Bool) :
    ∑ S : Finset (Fin N), chi S x * chi S y = if x = y then (2 : ℝ) ^ N else 0 := by
  have h1 : ∀ S : Finset (Fin N), chi S x * chi S y =
      ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> norm_num
  simp_rw [h1]
  have hpow : (Finset.univ : Finset (Fin N)).powerset = Finset.univ := by ext S; simp
  rw [← hpow, ← Finset.prod_one_add]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
  · rw [if_neg hxy]
    have hne : ∃ i, x i ≠ y i := by by_contra h; push_neg at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem walsh_expansion {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    f x = ∑ S : Finset (Fin N), fc f S * chi S x := by
  unfold fc expect
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin N → Bool,
      (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * (if x = y then (2 : ℝ) ^ N else 0) := by
    intro y
    have hmul : (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * ∑ S : Finset (Fin N), chi S x * chi S y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hmul, sum_chi_mul_chi]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

theorem noiseOp_chi {N : ℕ} (ρ : ℝ) (S : Finset (Fin N)) (x : Fin N → Bool) :
    noiseOp ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold noiseOp noiseKernel chi
  have h1 : ∀ y : Fin N → Bool,
      (∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) * (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
      ∏ i : Fin N, (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if y i then (1 : ℝ) else -1) else 1) := by
    intro y
    have hS : (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
        ∏ i : Fin N, if i ∈ S then (if y i then (1 : ℝ) else -1) else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
    rw [hS, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
    (if i ∈ S then (if b then (1 : ℝ) else -1) else 1))).symm
  rw [hps]
  have hcoord : ∀ i : Fin N,
      (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if b then (1 : ℝ) else -1) else 1)) =
      if i ∈ S then ρ * (if x i then (1 : ℝ) else -1) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> cases hx : x i <;> simp [hi, hx] <;> ring
  simp_rw [hcoord]
  rw [← Finset.prod_filter]
  have hfil : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp
  rw [hfil, Finset.prod_mul_distrib, Finset.prod_const]

theorem noiseOp_walsh {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ f x = ∑ S : Finset (Fin N), ρ ^ S.card * fc f S * chi S x := by
  have hf : f = fun y => ∑ S : Finset (Fin N), fc f S * chi S y := funext (walsh_expansion f)
  conv_lhs => rw [hf]
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : (∑ y, noiseKernel ρ x y * (fc f S * chi S y)) = fc f S * noiseOp ρ (chi S) x := by
    unfold noiseOp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hS, noiseOp_chi]
  ring

theorem noiseOp_comp {N : ℕ} (r₁ r₂ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp r₁ (noiseOp r₂ f) x = noiseOp (r₁ * r₂) f x := by
  have h1 : ∀ y, noiseOp r₂ f y = ∑ S : Finset (Fin N), r₂ ^ S.card * fc f S * chi S y :=
    noiseOp_walsh r₂ f
  change ∑ y, noiseKernel r₁ x y * noiseOp r₂ f y = noiseOp (r₁ * r₂) f x
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ S : Finset (Fin N), ∑ y : Fin N → Bool,
      noiseKernel r₁ x y * (r₂ ^ S.card * fc f S * chi S y) =
      ∑ S : Finset (Fin N), (r₁ * r₂) ^ S.card * fc f S * chi S x := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS : (∑ y, noiseKernel r₁ x y * (r₂ ^ S.card * fc f S * chi S y)) =
        r₂ ^ S.card * fc f S * noiseOp r₁ (chi S) x := by
      unfold noiseOp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hS, noiseOp_chi, mul_pow]
    ring
  rw [h2, ← noiseOp_walsh]

theorem expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Fin N → Bool => c) = c := by
  unfold expect
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

theorem expect_add {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  unfold expect; rw [Finset.sum_add_distrib, add_div]

theorem expect_sub {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  unfold expect; rw [Finset.sum_sub_distrib, sub_div]

theorem expect_smul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  unfold expect; rw [← Finset.mul_sum, mul_div_assoc]

theorem expect_mono {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g := by
  unfold expect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem expect_nonneg {N : ℕ} {f : (Fin N → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ expect f := by
  unfold expect
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem expect_congr {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x = g x) :
    expect f = expect g := by
  rw [show f = g from funext h]

theorem expect_sum {N : ℕ} {κ : Type*} (s : Finset κ) (g : κ → (Fin N → Bool) → ℝ) :
    expect (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, expect (g k) := by
  unfold expect; rw [Finset.sum_comm, Finset.sum_div]

theorem plancherel {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x * g x) = ∑ S : Finset (Fin N), fc f S * fc g S := by
  have h1 : ∀ x, f x * g x =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N), fc f S * fc g T * (chi S x * chi T x) := by
    intro x
    conv_lhs => rw [walsh_expansion f x, walsh_expansion g x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [h1, expect_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_smul, expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

theorem fc_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (S : Finset (Fin N)) :
    fc (noiseOp ρ f) S = ρ ^ S.card * fc f S := by
  unfold fc
  have h1 : ∀ x, noiseOp ρ f x * chi S x =
      ∑ T : Finset (Fin N), ρ ^ T.card * fc f T * (chi T x * chi S x) := by
    intro x
    rw [noiseOp_walsh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp only [h1, expect_sum, expect_smul, expect_chi_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold fc; rfl

theorem expect_sq_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => (noiseOp ρ f x) ^ 2) =
      ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 := by
  have h := plancherel (noiseOp ρ f) (noiseOp ρ f)
  simp_rw [← sq, fc_noiseOp, mul_pow, ← pow_mul, mul_comm _ 2] at h
  exact h

theorem noiseOp_add {N : ℕ} (ρ : ℝ) (f g : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun y => f y + g y) x = noiseOp ρ f x + noiseOp ρ g x := by
  unfold noiseOp
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem noiseOp_smul {N : ℕ} (ρ c : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun y => c * f y) x = c * noiseOp ρ f x := by
  unfold noiseOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

theorem noiseOp_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) := by
  unfold noiseOp noiseKernel
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] <;> ring

theorem expect_comp_not {N : ℕ} (F : (Fin N → Bool) → ℝ) :
    expect (fun x => F (fun i => !x i)) = expect F := by
  unfold expect
  congr 1
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  exact Equiv.sum_comp e F

theorem noiseKernel_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Fin N → Bool) :
    0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : -1 ≤ ρ := (abs_le.mp hρ).1
  have h2 : ρ ≤ 1 := (abs_le.mp hρ).2
  split_ifs <;> linarith

theorem sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y : Fin N → Bool, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  have h := Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)
  rw [← h]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp <;> ring

theorem abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} {g : (Fin N → Bool) → ℝ}
    (hρ : |ρ| ≤ 1) (hg : IsBounded g) (x : Fin N → Bool) :
    |noiseOp ρ g x| ≤ 1 := by
  unfold noiseOp
  calc |∑ y, noiseKernel ρ x y * g y|
      ≤ ∑ y, |noiseKernel ρ x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |g y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hg y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

/-! ## Coordinate decomposition and Bonami (2 → 4) and (2 → 6) -/
theorem W1_eq_filter {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    W1 g = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), fc g S ^ 2 := by
  unfold W1
  refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i _ j _ h; simpa using h
  · intro S hS
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
    exact ⟨i, Finset.mem_univ i, hi.symm⟩
  · intro i _; rfl

theorem D_abs (t : ℝ) : D |t| = D t := by unfold D; rw [sq_abs]

/-- Tangent bound for the concave profile. -/
theorem D_le {v s w : ℝ} (hs : 0 < s) (hw : 0 < w) (hv : v ^ 2 ≤ 1) :
    D v ≤ ((1 + ((1 - v ^ 2) / s + s) / 2) / w + w) / 2 := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 < b → Real.sqrt a ≤ (a / b + b) / 2 := by
    intro a b ha hb
    have h1 := Real.sq_sqrt ha
    have h2 := sq_nonneg (Real.sqrt a - b)
    have h3 : a / b * b = a := div_mul_cancel₀ a hb.ne'
    have h4 : 0 ≤ (a / b + b - 2 * Real.sqrt a) * b := by nlinarith
    have h5 := nonneg_of_mul_nonneg_left h4 hb
    linarith
  have h1 := key (1 - v ^ 2) s (by linarith) hs
  have h0 := Real.sqrt_nonneg (1 - v ^ 2)
  unfold D
  have h2 := key (1 + Real.sqrt (1 - v ^ 2)) w (by linarith) hw
  have h3 : (1 + Real.sqrt (1 - v ^ 2)) / w ≤ (1 + ((1 - v ^ 2) / s + s) / 2) / w :=
    div_le_div_of_nonneg_right (by linarith) hw.le
  linarith

theorem lin_le {v c : ℝ} (hc : 0 < c) : v ≤ (v ^ 2 / c + c) / 2 := by
  have h2 := sq_nonneg (v - c)
  have h3 : v ^ 2 / c * c = v ^ 2 := div_mul_cancel₀ _ hc.ne'
  have h4 : 0 ≤ (v ^ 2 / c + c - 2 * v) * c := by nlinarith
  have h5 := nonneg_of_mul_nonneg_left h4 hc
  linarith

theorem bern4 {x y c0 c1 c2 c3 c4 : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ c0) (h1 : 0 ≤ c1)
    (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) :
    0 ≤ c0 * y ^ 4 + c1 * (x * y ^ 3) + c2 * (x ^ 2 * y ^ 2) + c3 * (x ^ 3 * y) + c4 * x ^ 4 := by
  positivity

theorem fc_empty {N : ℕ} {g : (Fin N → Bool) → ℝ} (hb : IsBalanced g) : fc g ∅ = 0 := by
  unfold fc expect chi
  have : ∑ x, g x = 0 := hb
  simp [this]

/-- Second moment bound through the level-one weight. -/
theorem sq_le {N : ℕ} {g : (Fin N → Bool) → ℝ} (hb : IsBalanced g) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) :
    expect (fun x => noiseOp ρ g x ^ 2) ≤
      ρ ^ 2 * expect (fun x => g x * noiseOp ρ g x) + W1 g * (ρ ^ 2 - ρ ^ 3) := by
  have e1 := expect_sq_noiseOp ρ g
  have e2 : expect (fun x => g x * noiseOp ρ g x) = ∑ S : Finset (Fin N), ρ ^ S.card * fc g S ^ 2 := by
    rw [plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fc_noiseOp]; ring
  rw [e1, e2, W1_eq_filter, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have hsq := sq_nonneg (fc g S)
  by_cases hc : S.card = 1
  · rw [if_pos hc, hc]; apply le_of_eq; ring
  · rw [if_neg hc, add_zero]
    by_cases hz : S.card = 0
    · have : S = ∅ := Finset.card_eq_zero.mp hz
      subst this
      rw [fc_empty hb]; simp
    · have h2 : 2 ≤ S.card := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
      have hp : 0 ≤ ρ ^ (2 + k) := pow_nonneg h0 _
      have hle : ρ ^ (2 * S.card) ≤ ρ ^ 2 * ρ ^ S.card := by
        rw [hk, ← pow_add]
        exact pow_le_pow_of_le_one h0 h1 (by omega)
      calc ρ ^ (2 * S.card) * fc g S ^ 2 ≤ (ρ ^ 2 * ρ ^ S.card) * fc g S ^ 2 :=
            mul_le_mul_of_nonneg_right hle hsq
        _ = ρ ^ 2 * (ρ ^ S.card * fc g S ^ 2) := by ring

theorem corr_nonneg {N : ℕ} (g : (Fin N → Bool) → ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) :
    0 ≤ expect (fun x => g x * noiseOp ρ g x) := by
  rw [plancherel]
  refine Finset.sum_nonneg fun S _ => ?_
  rw [fc_noiseOp]
  have := pow_nonneg h0 S.card
  have := sq_nonneg (fc g S)
  have e : fc g S * (ρ ^ S.card * fc g S) = ρ ^ S.card * fc g S ^ 2 := by ring
  rw [e]; positivity

theorem half_low {N : ℕ} {g : (Fin N → Bool) → ℝ} (hb : IsBalanced g) (hB : IsBounded g) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : D ρ ≤ expect (fun x => D (noiseOp ρ g x)) := by
  have habs : |ρ| = ρ := abs_of_nonneg h0
  have a := SymQStab.Half.fullBounded N g ρ hb hB (by rw [habs]; exact h1)
  unfold deficit at a
  rw [habs] at a; linarith

theorem bool_bdd {N : ℕ} {f : (Fin N → Bool) → ℝ} (h : IsBoolean f) : IsBounded f := fun x => by
  rcases h x with h | h <;> simp [h]

/-- Averaging a one-variable pointwise inequality. -/
theorem node_avg {lD lW ka C : ℝ}
    (hpt : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → F9 v + lD * D v - lW * v ^ 2 + ka * v ≤ C) (hka : 0 ≤ ka)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} (hB : IsBoolean g) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    expect (fun x => F9 (noiseOp ρ g x)) + lD * expect (fun x => D (noiseOp ρ g x))
      - lW * expect (fun x => noiseOp ρ g x ^ 2)
      + ka * expect (fun x => g x * noiseOp ρ g x) ≤ C := by
  have h : expect (fun x => F9 (noiseOp ρ g x) + lD * D (noiseOp ρ g x)
      - lW * noiseOp ρ g x ^ 2 + ka * (g x * noiseOp ρ g x)) ≤ C := by
    rw [← expect_const (N := N) C]
    apply expect_mono
    intro x
    have hv : |noiseOp ρ g x| ≤ 1 :=
      abs_noiseOp_le_one (by rw [abs_of_nonneg h0]; exact h1) (bool_bdd hB) x
    have := hpt _ (abs_nonneg (noiseOp ρ g x)) hv
    rw [D_abs, sq_abs] at this
    have e : F9 |noiseOp ρ g x| = F9 (noiseOp ρ g x) := by
      unfold F9
      rw [show |noiseOp ρ g x| ^ 4 = (|noiseOp ρ g x| ^ 2) ^ 2 by ring,
        show |noiseOp ρ g x| ^ 6 = (|noiseOp ρ g x| ^ 2) ^ 3 by ring,
        show |noiseOp ρ g x| ^ 8 = (|noiseOp ρ g x| ^ 2) ^ 4 by ring, sq_abs]; ring
    rw [e] at this
    have h2 : g x * noiseOp ρ g x ≤ |noiseOp ρ g x| := by
      rcases hB x with h | h <;> rw [h]
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    have := mul_le_mul_of_nonneg_left h2 hka
    linarith
  rw [expect_add, expect_sub, expect_add, expect_smul, expect_smul, expect_smul] at h
  exact h

theorem bern8 {x y c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) (h4 : 0 < c4) (h5 : 0 < c5)
    (h6 : 0 < c6) (h7 : 0 < c7) (h8 : 0 < c8) :
    0 < c0 * (x ^ 0 * y ^ 8) + c1 * (x ^ 1 * y ^ 7) + c2 * (x ^ 2 * y ^ 6) + c3 * (x ^ 3 * y ^ 5)
      + c4 * (x ^ 4 * y ^ 4) + c5 * (x ^ 5 * y ^ 3) + c6 * (x ^ 6 * y ^ 2) + c7 * (x ^ 7 * y ^ 1)
      + c8 * (x ^ 8 * y ^ 0) := by
  rcases hy.eq_or_lt with h | h
  · subst h
    have hx' : 0 < x := by linarith
    have : 0 < c8 * x ^ 8 := by positivity
    simpa using this
  · positivity

theorem bern3 {x y c0 c1 c2 c3 : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ c0) (h1 : 0 ≤ c1)
    (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    0 ≤ c0 * (x ^ 0 * y ^ 3) + c1 * (x ^ 1 * y ^ 2) + c2 * (x ^ 2 * y ^ 1)
      + c3 * (x ^ 3 * y ^ 0) := by
  positivity

/-! ### Splitting off one coordinate -/

def consEquiv (N : ℕ) : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := Fin.cons_self_tail x

theorem expect_succ {N : ℕ} (F : (Fin (N + 1) → Bool) → ℝ) :
    expect F = expect (fun x' => (F (Fin.cons true x') + F (Fin.cons false x')) / 2) := by
  unfold expect
  have hsum : ∑ x : Fin (N + 1) → Bool, F x =
      ∑ x' : Fin N → Bool, (F (Fin.cons true x') + F (Fin.cons false x')) := by
    rw [← Equiv.sum_comp (consEquiv N)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Fintype.sum_bool]
    rfl
  rw [hsum, pow_succ, ← Finset.sum_div]
  ring

noncomputable def g0 {N : ℕ} (f : (Fin (N + 1) → Bool) → ℝ) (y : Fin N → Bool) : ℝ :=
  (f (Fin.cons true y) + f (Fin.cons false y)) / 2

noncomputable def g1 {N : ℕ} (f : (Fin (N + 1) → Bool) → ℝ) (y : Fin N → Bool) : ℝ :=
  (f (Fin.cons true y) - f (Fin.cons false y)) / 2

theorem noiseOp_cons {N : ℕ} (r : ℝ) (v : (Fin (N + 1) → Bool) → ℝ) (b : Bool)
    (x' : Fin N → Bool) :
    noiseOp r v (Fin.cons b x') = noiseOp r (g0 v) x' + (if b then r else -r) * noiseOp r (g1 v) x' := by
  unfold noiseOp
  have hsum : ∑ y : Fin (N + 1) → Bool, noiseKernel r (Fin.cons b x') y * v y =
      ∑ y' : Fin N → Bool,
        (noiseKernel r (Fin.cons b x') (Fin.cons true y') * v (Fin.cons true y') +
         noiseKernel r (Fin.cons b x') (Fin.cons false y') * v (Fin.cons false y')) := by
    rw [← Equiv.sum_comp (consEquiv N)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Fintype.sum_bool]
    rfl
  have hker : ∀ (b' : Bool) (y' : Fin N → Bool),
      noiseKernel r (Fin.cons b x') (Fin.cons b' y') =
        (if b = b' then (1 + r) / 2 else (1 - r) / 2) * noiseKernel r x' y' := by
    intro b' y'
    unfold noiseKernel
    rw [Fin.prod_univ_succ]
    simp
  rw [hsum]
  simp_rw [hker]
  have hterm : ∀ y' : Fin N → Bool,
      ((if b = true then (1 + r) / 2 else (1 - r) / 2) * noiseKernel r x' y' * v (Fin.cons true y') +
       (if b = false then (1 + r) / 2 else (1 - r) / 2) * noiseKernel r x' y' * v (Fin.cons false y')) =
      noiseKernel r x' y' * g0 v y' + (if b then r else -r) * (noiseKernel r x' y' * g1 v y') := by
    intro y'
    unfold g0 g1
    cases b <;> simp <;> ring
  rw [Finset.sum_congr rfl (fun y' _ => hterm y'), Finset.sum_add_distrib, ← Finset.mul_sum]

theorem g_cases {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} (hB : IsBoolean f) (hm : IsMonotone f)
    (y : Fin N → Bool) :
    (g1 f y = 0 ∧ (g0 f y = 1 ∨ g0 f y = -1)) ∨ (g1 f y = 1 ∧ g0 f y = 0) := by
  have hle : f (Fin.cons false y) ≤ f (Fin.cons true y) := by
    apply hm
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  unfold g0 g1
  rcases hB (Fin.cons true y) with h | h <;> rcases hB (Fin.cons false y) with h' | h' <;>
    rw [h, h'] at hle <;> rw [h, h'] <;> first | (exfalso; linarith) | norm_num

theorem expect_g1 {N : ℕ} (f : (Fin (N + 1) → Bool) → ℝ) : expect (g1 f) = fc f {0} := by
  unfold fc
  rw [expect_succ]
  refine expect_congr fun x' => ?_
  unfold g1 chi; simp; ring

theorem expect_g0 {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} (hb : IsBalanced f) :
    IsBalanced (g0 f) := by
  have h1 : expect f = 0 := by unfold expect; rw [show ∑ x, f x = 0 from hb, zero_div]
  rw [expect_succ] at h1
  have h2 : expect (g0 f) = 0 := h1
  unfold expect at h2
  exact (div_eq_zero_iff.mp h2).resolve_right (by positivity)

theorem noiseOp_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (Fin N → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x)
    (x : Fin N → Bool) : 0 ≤ noiseOp ρ g x := by
  unfold noiseOp
  exact Finset.sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ x y) (hg y)

theorem sect_bound {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} (hB : IsBoolean f) (hm : IsMonotone f)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (x : Fin N → Bool) :
    0 ≤ noiseOp ρ (g1 f) x ∧ |noiseOp ρ (g0 f) x| + noiseOp ρ (g1 f) x ≤ 1 := by
  refine ⟨noiseOp_nonneg hρ (fun y => ?_) x, ?_⟩
  · rcases g_cases hB hm y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; norm_num
  · have k1 : noiseOp ρ (g0 f) x + noiseOp ρ (g1 f) x ≤ 1 := by
      rw [← noiseOp_add]
      refine le_trans (le_abs_self _) (abs_noiseOp_le_one hρ (fun y => ?_) x)
      rcases g_cases hB hm y with ⟨h, h' | h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
    have k2 : (-1) * noiseOp ρ (g0 f) x + noiseOp ρ (g1 f) x ≤ 1 := by
      rw [← noiseOp_smul, ← noiseOp_add]
      refine le_trans (le_abs_self _) (abs_noiseOp_le_one hρ (fun y => ?_) x)
      rcases g_cases hB hm y with ⟨h, h' | h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
    rcases abs_cases (noiseOp ρ (g0 f) x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem F9_neg (t : ℝ) : F9 (-t) = F9 t := by unfold F9; ring
theorem D_neg (t : ℝ) : D (-t) = D t := by unfold D; rw [neg_sq]

/-- The averaged two-state inequality. -/
theorem sect_avg {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} (hB : IsBoolean f) (hm : IsMonotone f)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {C C1 lD lW ka lb m n : ℝ} (hka : 0 ≤ ka)
    (hI : ∀ a y : ℝ, 0 ≤ a → 0 ≤ y → ρ * a + y ≤ ρ →
      0 ≤ C - (F9 (a + y) + F9 (a - y)) / 2 - lD * ((D (a + y) + D (a - y)) / 2)
        + lW * a ^ 2 + lb * y ^ 2 + (-ka) * a + m * y)
    (hII : ∀ a y : ℝ, 0 ≤ a → 0 ≤ y → ρ * a + y ≤ ρ →
      0 ≤ C1 - (F9 (a + y) + F9 (a - y)) / 2 - lD * ((D (a + y) + D (a - y)) / 2)
        + lW * a ^ 2 + lb * y ^ 2 + 0 * a + (-n) * y) :
    expect (fun x => F9 (noiseOp ρ f x)) + lD * expect (fun x => D (noiseOp ρ f x)) ≤
      C * (1 - fc f {0}) + C1 * fc f {0}
        + lW * expect (fun x => noiseOp ρ (g0 f) x ^ 2)
        - ka * expect (fun x => g0 f x * noiseOp ρ (g0 f) x)
        + lb * ρ ^ 2 * expect (fun x => noiseOp ρ (g1 f) x ^ 2)
        + m * ρ * fc f {0} - (m + n) * ρ * expect (fun x => g1 f x * noiseOp ρ (g1 f) x) := by
  have habs : |ρ| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hEB : expect (noiseOp ρ (g1 f)) = fc f {0} := by
    have e1 := plancherel (noiseOp ρ (g1 f)) (fun _ => 1)
    have e2 := fc_noiseOp ρ (g1 f) ∅
    have e3 : ∀ h : (Fin N → Bool) → ℝ, fc h ∅ = expect h := by
      intro h; unfold fc chi; simp
    rw [e3, e3, Finset.card_empty, pow_zero, one_mul] at e2
    rw [e2, expect_g1]
  rw [expect_succ, expect_succ (fun x => D (noiseOp ρ f x)), ← expect_smul, ← expect_add]
  have hpt : ∀ x : Fin N → Bool,
      (F9 (noiseOp ρ f (Fin.cons true x)) + F9 (noiseOp ρ f (Fin.cons false x))) / 2
        + lD * ((D (noiseOp ρ f (Fin.cons true x)) + D (noiseOp ρ f (Fin.cons false x))) / 2) ≤
      C + (C1 - C) * g1 f x + lW * noiseOp ρ (g0 f) x ^ 2
        + (-ka) * (g0 f x * noiseOp ρ (g0 f) x) + lb * ρ ^ 2 * noiseOp ρ (g1 f) x ^ 2
        + m * ρ * noiseOp ρ (g1 f) x + (-((m + n) * ρ)) * (g1 f x * noiseOp ρ (g1 f) x) := by
    intro x
    obtain ⟨b0, b1⟩ := sect_bound hB hm habs x
    have hy : 0 ≤ ρ * noiseOp ρ (g1 f) x := mul_nonneg h0 b0
    have hr : ρ * |noiseOp ρ (g0 f) x| + ρ * noiseOp ρ (g1 f) x ≤ ρ := by
      have := mul_le_mul_of_nonneg_left b1 h0
      linarith
    have i1 := hI _ _ (abs_nonneg (noiseOp ρ (g0 f) x)) hy hr
    have i2 := hII _ _ (abs_nonneg (noiseOp ρ (g0 f) x)) hy hr
    rw [noiseOp_cons, noiseOp_cons]
    simp only [if_true, Bool.false_eq_true, if_false]
    set A := noiseOp ρ (g0 f) x
    set B := noiseOp ρ (g1 f) x
    have hF : F9 (|A| + ρ * B) + F9 (|A| - ρ * B) = F9 (A + ρ * B) + F9 (A + -ρ * B) := by
      rcases abs_cases A with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [show A + -ρ * B = A - ρ * B by ring]
      · rw [show -A + ρ * B = -(A + -ρ * B) by ring, show -A - ρ * B = -(A + ρ * B) by ring,
          F9_neg, F9_neg, add_comm]
    have hD : D (|A| + ρ * B) + D (|A| - ρ * B) = D (A + ρ * B) + D (A + -ρ * B) := by
      rcases abs_cases A with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [show A + -ρ * B = A - ρ * B by ring]
      · rw [show -A + ρ * B = -(A + -ρ * B) by ring, show -A - ρ * B = -(A + ρ * B) by ring,
          D_neg, D_neg, add_comm]
    rw [hF, hD, sq_abs] at i1 i2
    rcases g_cases hB hm x with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]
      have hs : g0 f x * A ≤ |A| := by
        rcases h' with h' | h' <;> rw [h']
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      have := mul_le_mul_of_nonneg_left hs hka
      linarith
    · rw [h, h']; linarith
  refine le_trans (expect_mono hpt) (le_of_eq ?_)
  simp only [expect_add, expect_smul, expect_const]
  rw [hEB, expect_g1]; ring

theorem sect_mom {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} (hb : IsBalanced f) (hB : IsBoolean f)
    (hm : IsMonotone f) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    expect (fun x => noiseOp ρ (g0 f) x ^ 2) ≤
        ρ ^ 2 * expect (fun x => g0 f x * noiseOp ρ (g0 f) x) + (1 - fc f {0}) * (ρ ^ 2 - ρ ^ 3) ∧
    expect (fun x => noiseOp ρ (g1 f) x ^ 2) ≤
        ρ * expect (fun x => g1 f x * noiseOp ρ (g1 f) x) + fc f {0} ^ 2 * (1 - ρ) := by
  constructor
  · refine (sq_le (expect_g0 hb) h0 h1).trans ?_
    have hW : W1 (g0 f) ≤ 1 - fc f {0} := by
      have e := plancherel (g0 f) (g0 f)
      have e2 : expect (fun x => g0 f x * g0 f x) = 1 - fc f {0} := by
        rw [← expect_g1, ← expect_const (N := N) 1, ← expect_sub]
        refine expect_congr fun x => ?_
        rcases g_cases hB hm x with ⟨h, h' | h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
      rw [e2] at e
      rw [W1_eq_filter, e]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun S _ _ => sq_nonneg _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun S _ => by ring
    have : 0 ≤ ρ ^ 2 - ρ ^ 3 := by nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 h1)]
    have := mul_le_mul_of_nonneg_right hW this
    linarith
  · have e1 := expect_sq_noiseOp ρ (g1 f)
    have e2 : expect (fun x => g1 f x * noiseOp ρ (g1 f) x)
        = ∑ S : Finset (Fin N), ρ ^ S.card * fc (g1 f) S ^ 2 := by
      rw [plancherel]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [fc_noiseOp]; ring
    have e3 : fc f {0} = fc (g1 f) ∅ := by rw [← expect_g1]; unfold fc chi; simp
    rw [e1, e2, e3, Finset.mul_sum]
    have e4 : fc (g1 f) ∅ ^ 2 * (1 - ρ) =
        ∑ S : Finset (Fin N), if S = ∅ then fc (g1 f) S ^ 2 * (1 - ρ) else 0 := by simp
    rw [e4, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have hsq := sq_nonneg (fc (g1 f) S)
    by_cases hS : S = ∅
    · subst hS; simp; linarith
    · rw [if_neg hS, add_zero]
      have hc : 1 ≤ S.card := Finset.one_le_card.2 (Finset.nonempty_iff_ne_empty.2 hS)
      have hle : ρ ^ (2 * S.card) ≤ ρ * ρ ^ S.card := by
        rw [← pow_succ']
        exact pow_le_pow_of_le_one h0 h1 (by omega)
      calc ρ ^ (2 * S.card) * fc (g1 f) S ^ 2 ≤ (ρ * ρ ^ S.card) * fc (g1 f) S ^ 2 :=
            mul_le_mul_of_nonneg_right hle hsq
        _ = ρ * (ρ ^ S.card * fc (g1 f) S ^ 2) := by ring


noncomputable def radSum {N : ℕ} (b : Fin N → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ i, b i * (if x i then 1 else -1)

noncomputable def pow_sum {N : ℕ} (b : Fin N → ℝ) (p : ℕ) : ℝ :=
  ∑ i, b i ^ p

theorem radSum_cons {N : ℕ} (b : Fin (N + 1) → ℝ) (c : Bool) (x' : Fin N → Bool) :
    radSum b (Fin.cons c x') =
      radSum (fun i => b i.succ) x' + b 0 * (if c then 1 else -1) := by
  unfold radSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

theorem pow_sum_succ {N : ℕ} (b : Fin (N + 1) → ℝ) (p : ℕ) :
    pow_sum b p = b 0 ^ p + pow_sum (fun i => b i.succ) p := by
  unfold pow_sum
  rw [Fin.sum_univ_succ]

theorem expect_radSum_pow_succ {N : ℕ} (b : Fin (N + 1) → ℝ) (k : ℕ) :
    expect (fun x => radSum b x ^ k) =
      expect (fun x' => ((radSum (fun i => b i.succ) x' + b 0) ^ k +
        (radSum (fun i => b i.succ) x' - b 0) ^ k) / 2) := by
  rw [expect_succ]
  refine expect_congr fun x' => ?_
  simp only [radSum_cons, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg,
    ← sub_eq_add_neg]

theorem E_radSum_pow_two :
    ∀ (N : ℕ) (b : Fin N → ℝ), expect (fun x => radSum b x ^ 2) = pow_sum b 2 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    rw [expect_radSum_pow_succ, pow_sum_succ, ← ih (fun i => b i.succ)]
    generalize radSum (fun i => b i.succ) = z
    rw [show (fun x' => ((z x' + b 0) ^ 2 + (z x' - b 0) ^ 2) / 2) =
      (fun x' => z x' ^ 2 + b 0 ^ 2) from funext fun x' => by ring, expect_add, expect_const]
    ring

theorem E_radSum_pow_four :
    ∀ (N : ℕ) (b : Fin N → ℝ),
      expect (fun x => radSum b x ^ 4) = 3 * pow_sum b 2 ^ 2 - 2 * pow_sum b 4 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    have h2 := E_radSum_pow_two N (fun i => b i.succ)
    rw [expect_radSum_pow_succ, pow_sum_succ, pow_sum_succ]
    generalize hzd : radSum (fun i => b i.succ) = z at h2 ⊢
    have ih' : expect (fun x => z x ^ 4) =
        3 * pow_sum (fun i => b i.succ) 2 ^ 2 - 2 * pow_sum (fun i => b i.succ) 4 := by
      rw [← hzd]; exact ih (fun i => b i.succ)
    rw [show (fun x' => ((z x' + b 0) ^ 4 + (z x' - b 0) ^ 4) / 2) =
      (fun x' => z x' ^ 4 + 6 * b 0 ^ 2 * z x' ^ 2 + b 0 ^ 4) from funext fun x' => by ring]
    simp only [expect_add, expect_smul, expect_const, ih', h2]
    ring

theorem E_radSum_pow_six :
    ∀ (N : ℕ) (b : Fin N → ℝ),
      expect (fun x => radSum b x ^ 6) =
        15 * pow_sum b 2 ^ 3 - 30 * pow_sum b 2 * pow_sum b 4 + 16 * pow_sum b 6 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    have h2 := E_radSum_pow_two N (fun i => b i.succ)
    have h4 := E_radSum_pow_four N (fun i => b i.succ)
    rw [expect_radSum_pow_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ]
    generalize hzd : radSum (fun i => b i.succ) = z at h2 h4 ⊢
    have ih' : expect (fun x => z x ^ 6) =
        15 * pow_sum (fun i => b i.succ) 2 ^ 3 -
          30 * pow_sum (fun i => b i.succ) 2 * pow_sum (fun i => b i.succ) 4 +
          16 * pow_sum (fun i => b i.succ) 6 := by
      rw [← hzd]; exact ih (fun i => b i.succ)
    rw [show (fun x' => ((z x' + b 0) ^ 6 + (z x' - b 0) ^ 6) / 2) =
      (fun x' => z x' ^ 6 + 15 * b 0 ^ 2 * z x' ^ 4 + 15 * b 0 ^ 4 * z x' ^ 2 + b 0 ^ 6) from
      funext fun x' => by ring]
    simp only [expect_add, expect_smul, expect_const, ih', h2, h4]
    ring

theorem E_radSum_pow_eight :
    ∀ (N : ℕ) (b : Fin N → ℝ),
      expect (fun x => radSum b x ^ 8) =
        105 * pow_sum b 2 ^ 4 - 420 * pow_sum b 2 ^ 2 * pow_sum b 4 + 140 * pow_sum b 4 ^ 2 +
          448 * pow_sum b 2 * pow_sum b 6 - 272 * pow_sum b 8 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    have h2 := E_radSum_pow_two N (fun i => b i.succ)
    have h4 := E_radSum_pow_four N (fun i => b i.succ)
    have h6 := E_radSum_pow_six N (fun i => b i.succ)
    rw [expect_radSum_pow_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ]
    generalize hzd : radSum (fun i => b i.succ) = z at h2 h4 h6 ⊢
    have ih' : expect (fun x => z x ^ 8) =
        105 * pow_sum (fun i => b i.succ) 2 ^ 4 -
          420 * pow_sum (fun i => b i.succ) 2 ^ 2 * pow_sum (fun i => b i.succ) 4 +
          140 * pow_sum (fun i => b i.succ) 4 ^ 2 +
          448 * pow_sum (fun i => b i.succ) 2 * pow_sum (fun i => b i.succ) 6 -
          272 * pow_sum (fun i => b i.succ) 8 := by
      rw [← hzd]; exact ih (fun i => b i.succ)
    rw [show (fun x' => ((z x' + b 0) ^ 8 + (z x' - b 0) ^ 8) / 2) =
      (fun x' => z x' ^ 8 + 28 * b 0 ^ 2 * z x' ^ 6 + 70 * b 0 ^ 4 * z x' ^ 4 +
        28 * b 0 ^ 6 * z x' ^ 2 + b 0 ^ 8) from funext fun x' => by ring]
    simp only [expect_add, expect_smul, expect_const, ih', h2, h4, h6]
    ring

theorem E_radSum_pow_ten :
    ∀ (N : ℕ) (b : Fin N → ℝ),
      expect (fun x => radSum b x ^ 10) =
        945 * pow_sum b 2 ^ 5 - 6300 * pow_sum b 2 ^ 3 * pow_sum b 4 +
          6300 * pow_sum b 2 * pow_sum b 4 ^ 2 + 10080 * pow_sum b 2 ^ 2 * pow_sum b 6 -
          6720 * pow_sum b 4 * pow_sum b 6 - 12240 * pow_sum b 2 * pow_sum b 8 +
          7936 * pow_sum b 10 := by
  intro N
  induction N with
  | zero => intro b; unfold expect radSum pow_sum; simp
  | succ N ih =>
    intro b
    have h2 := E_radSum_pow_two N (fun i => b i.succ)
    have h4 := E_radSum_pow_four N (fun i => b i.succ)
    have h6 := E_radSum_pow_six N (fun i => b i.succ)
    have h8 := E_radSum_pow_eight N (fun i => b i.succ)
    rw [expect_radSum_pow_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ, pow_sum_succ,
      pow_sum_succ]
    generalize hzd : radSum (fun i => b i.succ) = z at h2 h4 h6 h8 ⊢
    have ih' : expect (fun x => z x ^ 10) =
        945 * pow_sum (fun i => b i.succ) 2 ^ 5 -
          6300 * pow_sum (fun i => b i.succ) 2 ^ 3 * pow_sum (fun i => b i.succ) 4 +
          6300 * pow_sum (fun i => b i.succ) 2 * pow_sum (fun i => b i.succ) 4 ^ 2 +
          10080 * pow_sum (fun i => b i.succ) 2 ^ 2 * pow_sum (fun i => b i.succ) 6 -
          6720 * pow_sum (fun i => b i.succ) 4 * pow_sum (fun i => b i.succ) 6 -
          12240 * pow_sum (fun i => b i.succ) 2 * pow_sum (fun i => b i.succ) 8 +
          7936 * pow_sum (fun i => b i.succ) 10 := by
      rw [← hzd]; exact ih (fun i => b i.succ)
    rw [show (fun x' => ((z x' + b 0) ^ 10 + (z x' - b 0) ^ 10) / 2) =
      (fun x' => z x' ^ 10 + 45 * b 0 ^ 2 * z x' ^ 8 + 210 * b 0 ^ 4 * z x' ^ 6 +
        210 * b 0 ^ 6 * z x' ^ 4 + 45 * b 0 ^ 8 * z x' ^ 2 + b 0 ^ 10) from
      funext fun x' => by ring]
    simp only [expect_add, expect_smul, expect_const, ih', h2, h4, h6, h8]
    ring

theorem E_radSum_pow_four_le {N : ℕ} (b : Fin N → ℝ) :
    expect (fun x => radSum b x ^ 4) ≤ 3 * pow_sum b 2 ^ 2 := by
  rw [E_radSum_pow_four]
  have h4 : 0 ≤ pow_sum b 4 := Finset.sum_nonneg fun i _ => Even.pow_nonneg ⟨2, rfl⟩ _
  linarith

theorem E_radSum_pow_six_le {N : ℕ} (b : Fin N → ℝ) :
    expect (fun x => radSum b x ^ 6) ≤ 15 * pow_sum b 2 ^ 3 := by
  rw [E_radSum_pow_six]
  have h2 : 0 ≤ pow_sum b 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : 0 ≤ pow_sum b 4 := Finset.sum_nonneg fun i _ => Even.pow_nonneg ⟨2, rfl⟩ _
  have h6_le : pow_sum b 6 ≤ pow_sum b 2 * pow_sum b 4 := by
    unfold pow_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : b i ^ 2 ≤ ∑ j : Fin N, b j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)
    calc b i ^ 6 = b i ^ 2 * b i ^ 4 := by ring
      _ ≤ (∑ j : Fin N, b j ^ 2) * b i ^ 4 := mul_le_mul_of_nonneg_right hi (Even.pow_nonneg ⟨2, rfl⟩ _)
  nlinarith [mul_nonneg h2 h4]

theorem E_radSum_pow_ten_le {N : ℕ} (b : Fin N → ℝ) :
    expect (fun x => radSum b x ^ 10) ≤ 945 * pow_sum b 2 ^ 5 := by
  have hgen : ∀ (M : ℕ) (c : Fin M → ℝ) (m : ℕ), m ≤ 5 →
      expect (fun x => radSum c x ^ (2 * m)) ≤
        ((Nat.doubleFactorial (2 * m - 1)) : ℝ) * pow_sum c 2 ^ m := by
    intro M
    induction M with
    | zero =>
      intro c m _; rcases m with _ | m <;> unfold expect radSum pow_sum <;> simp
    | succ M ih =>
      intro c m hm
      rw [expect_radSum_pow_succ, pow_sum_succ]
      have h0_nn : 0 ≤ c 0 ^ 2 := sq_nonneg _
      have hs_nn : 0 ≤ pow_sum (fun i => c i.succ) 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      generalize hzd : radSum (fun i => c i.succ) = z
      have ih_m : ∀ k ≤ 5, expect (fun x => z x ^ (2 * k)) ≤
          ((Nat.doubleFactorial (2 * k - 1)) : ℝ) * pow_sum (fun i => c i.succ) 2 ^ k := by
        intro k hk; rw [← hzd]; exact ih (fun i => c i.succ) k hk
      rcases m with _ | m
      · simp [expect_const]
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 2 + (z x' - c 0) ^ 2) / 2) =
          (fun x' => z x' ^ 2 + c 0 ^ 2) from funext fun _ => by ring]
        simp only [expect_add, expect_const]
        have h1 := ih_m 1 (by omega)
        norm_num [Nat.doubleFactorial] at h1 ⊢; linarith
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 4 + (z x' - c 0) ^ 4) / 2) =
          (fun x' => z x' ^ 4 + 6 * c 0 ^ 2 * z x' ^ 2 + c 0 ^ 4) from funext fun _ => by ring]
        simp only [expect_add, expect_smul, expect_const]
        have h1 := ih_m 1 (by omega)
        have h2 := ih_m 2 (by omega)
        norm_num [Nat.doubleFactorial] at h1 h2 ⊢
        nlinarith [sq_nonneg (c 0), sq_nonneg (pow_sum (fun i => c i.succ) 2)]
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 6 + (z x' - c 0) ^ 6) / 2) =
          (fun x' => z x' ^ 6 + 15 * c 0 ^ 2 * z x' ^ 4 + 15 * c 0 ^ 4 * z x' ^ 2 + c 0 ^ 6) from
          funext fun _ => by ring]
        simp only [expect_add, expect_smul, expect_const]
        have h1 := ih_m 1 (by omega)
        have h2 := ih_m 2 (by omega)
        have h3 := ih_m 3 (by omega)
        norm_num [Nat.doubleFactorial] at h1 h2 h3 ⊢
        nlinarith [sq_nonneg (c 0), pow_nonneg h0_nn 2, pow_nonneg hs_nn 2]
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 8 + (z x' - c 0) ^ 8) / 2) =
          (fun x' => z x' ^ 8 + 28 * c 0 ^ 2 * z x' ^ 6 + 70 * c 0 ^ 4 * z x' ^ 4 +
            28 * c 0 ^ 6 * z x' ^ 2 + c 0 ^ 8) from funext fun _ => by ring]
        simp only [expect_add, expect_smul, expect_const]
        have h1 := ih_m 1 (by omega)
        have h2 := ih_m 2 (by omega)
        have h3 := ih_m 3 (by omega)
        have h4 := ih_m 4 (by omega)
        norm_num [Nat.doubleFactorial] at h1 h2 h3 h4 ⊢
        nlinarith [sq_nonneg (c 0), pow_nonneg h0_nn 2, pow_nonneg h0_nn 3,
          pow_nonneg hs_nn 2, pow_nonneg hs_nn 3]
      rcases m with _ | m
      · rw [show (fun x' => ((z x' + c 0) ^ 10 + (z x' - c 0) ^ 10) / 2) =
          (fun x' => z x' ^ 10 + 45 * c 0 ^ 2 * z x' ^ 8 + 210 * c 0 ^ 4 * z x' ^ 6 +
            210 * c 0 ^ 6 * z x' ^ 4 + 45 * c 0 ^ 8 * z x' ^ 2 + c 0 ^ 10) from
          funext fun _ => by ring]
        simp only [expect_add, expect_smul, expect_const]
        have h1 := ih_m 1 (by omega)
        have h2 := ih_m 2 (by omega)
        have h3 := ih_m 3 (by omega)
        have h4 := ih_m 4 (by omega)
        have h5 := ih_m 5 (by omega)
        norm_num [Nat.doubleFactorial] at h1 h2 h3 h4 h5 ⊢
        nlinarith [sq_nonneg (c 0), pow_nonneg h0_nn 2, pow_nonneg h0_nn 3, pow_nonneg h0_nn 4,
          pow_nonneg hs_nn 2, pow_nonneg hs_nn 3, pow_nonneg hs_nn 4]
      · omega
  have h5 := hgen N b 5 (le_refl 5)
  norm_num [Nat.doubleFactorial] at h5
  exact h5

/-! ### A cap on the level-one weight under low influences -/

theorem hermite_bound (z : ℝ) :
    4042912500 * |z| ≤ 1260006516 + 3660186285 * z ^ 2 + (-1008169920) * z ^ 4 +
      191446315 * z ^ 6 + (-17928800) * z ^ 8 + 637696 * z ^ 10 := by
  have key : (1260006516 : ℝ) + 3660186285 * |z| ^ 2 + (-1008169920) * |z| ^ 4 +
      191446315 * |z| ^ 6 + (-17928800) * |z| ^ 8 + 637696 * |z| ^ 10 - 4042912500 * |z| =
      (|z| - 3 / 4) ^ 2 * (|z| - 2) ^ 2 * (|z| - 3) ^ 2 *
        (637696 * |z| ^ 4 + 7333504 * |z| ^ 3 + 32887600 * |z| ^ 2 + 69981024 * |z| + 62222544) := by
    ring
  have hpos : 0 ≤ (|z| - 3 / 4) ^ 2 * (|z| - 2) ^ 2 * (|z| - 3) ^ 2 *
      (637696 * |z| ^ 4 + 7333504 * |z| ^ 3 + 32887600 * |z| ^ 2 + 69981024 * |z| + 62222544) := by
    positivity
  have h : 4042912500 * |z| ≤ 1260006516 + 3660186285 * |z| ^ 2 + (-1008169920) * |z| ^ 4 +
      191446315 * |z| ^ 6 + (-17928800) * |z| ^ 8 + 637696 * |z| ^ 10 := by
    linarith
  rwa [Even.pow_abs (⟨1, rfl⟩ : Even 2), Even.pow_abs (⟨2, rfl⟩ : Even 4),
    Even.pow_abs (⟨3, rfl⟩ : Even 6), Even.pow_abs (⟨4, rfl⟩ : Even 8),
    Even.pow_abs (⟨5, rfl⟩ : Even 10)] at h

theorem W1_le_of_low_influence {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hf : IsBounded f) (hW : 151 / 200 < W1 f) (hc0 : ∀ i : Fin N, |fc f {i}| < 7 / 20) :
    False := by
  set W := W1 f with hWdef
  have hWpos : 0 < W := by linarith
  set s := Real.sqrt W with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hWpos
  have hss : s * s = W := Real.mul_self_sqrt hWpos.le
  set b : Fin N → ℝ := fun j => fc f {j} / s
  have hb2 : ∀ j, b j ^ 2 = fc f {j} ^ 2 / W := fun j => by
    dsimp [b]; rw [div_pow, sq s, hss]
  have hσ2 : pow_sum b 2 = 1 := by
    unfold pow_sum
    simp_rw [hb2, ← Finset.sum_div]
    change W / W = 1
    exact div_self hWpos.ne'
  have hbβ : ∀ j, b j ^ 2 ≤ 13 / 80 := fun j => by
    rw [hb2, div_le_iff₀ hWpos]
    have h1 : fc f {j} ^ 2 < (7 / 20) ^ 2 := by
      have := hc0 j
      rw [← sq_abs]
      nlinarith [abs_nonneg (fc f {j})]
    linarith
  have hstep : ∀ p : ℕ, Even p → pow_sum b (p + 2) ≤ (13 / 80 : ℝ) * pow_sum b p := by
    intro p hp
    unfold pow_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 0 ≤ b j ^ p := hp.pow_nonneg _
    calc b j ^ (p + 2) = b j ^ 2 * b j ^ p := by ring
      _ ≤ (13 / 80) * b j ^ p := mul_le_mul_of_nonneg_right (hbβ j) h1
  set t := pow_sum b 4
  set σ6 := pow_sum b 6
  set σ8 := pow_sum b 8
  set σ10 := pow_sum b 10
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => Even.pow_nonneg ⟨2, rfl⟩ _
  have hσ8nn : 0 ≤ σ8 := Finset.sum_nonneg fun j _ => Even.pow_nonneg ⟨4, rfl⟩ _
  have htβ : t ≤ 13 / 80 := by
    have := hstep 2 ⟨1, rfl⟩
    rw [hσ2, mul_one] at this; exact this
  have hσ6 : σ6 ≤ (13 / 80 : ℝ) * t := hstep 4 ⟨2, rfl⟩
  have hσ10 : σ10 ≤ (13 / 80 : ℝ) * σ8 := hstep 8 ⟨4, rfl⟩
  have hcs1 : t ^ 2 ≤ σ6 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => b j ^ 3)
    have e1 : ∑ i, b i * b i ^ 3 = t := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (b i ^ 3) ^ 2 = σ6 := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2] at h
    change t ^ 2 ≤ pow_sum b 2 * σ6 at h
    rw [hσ2, one_mul] at h; exact h
  have hcs2 : σ6 ^ 2 ≤ t * σ8 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => b j ^ 2) (fun j => b j ^ 4)
    have e1 : ∑ i, b i ^ 2 * b i ^ 4 = σ6 := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (b i ^ 2) ^ 2 = t := Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, (b i ^ 4) ^ 2 = σ8 := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3] at h; exact h
  have hσ8 : t ^ 3 ≤ σ8 := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; simpa using hσ8nn
    · have h4 : t * t ^ 3 ≤ t * σ8 := by
        have : (t ^ 2) ^ 2 ≤ σ6 ^ 2 := pow_le_pow_left₀ (sq_nonneg t) hcs1 2
        nlinarith
      exact le_of_mul_le_mul_left h4 h
  have hEFZ : expect (fun x => f x * radSum b x) = W / s := by
    have hfun : (fun x => f x * radSum b x) = fun x => ∑ j, b j * (f x * chi {j} x) := by
      funext x
      simp only [radSum, chi, Finset.prod_singleton, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, expect_sum]
    simp only [expect_smul]
    change ∑ j, b j * fc f {j} = W / s
    rw [hWdef, W1, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by dsimp [b]; ring
  have hWs : W / s = s := by rw [div_eq_iff hs0.ne', hss]
  have hFZ : ∀ x, f x * radSum b x ≤ |radSum b x| := fun x => by
    calc f x * radSum b x ≤ |f x * radSum b x| := le_abs_self _
      _ = |f x| * |radSum b x| := abs_mul _ _
      _ ≤ 1 * |radSum b x| := mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
      _ = |radSum b x| := one_mul _
  have h1 : s ≤ expect (fun x => |radSum b x|) := by
    rw [← hWs, ← hEFZ]; exact expect_mono hFZ
  have h2 : 4042912500 * expect (fun x => |radSum b x|) ≤
      expect (fun x => 1260006516 + 3660186285 * radSum b x ^ 2 + (-1008169920) * radSum b x ^ 4 +
        191446315 * radSum b x ^ 6 + (-17928800) * radSum b x ^ 8 + 637696 * radSum b x ^ 10) := by
    rw [← expect_smul]; exact expect_mono fun x => hermite_bound _
  rw [expect_add, expect_add, expect_add, expect_add, expect_add, expect_const,
    expect_smul, expect_smul, expect_smul, expect_smul, expect_smul,
    E_radSum_pow_two, E_radSum_pow_four, E_radSum_pow_six, E_radSum_pow_eight,
    E_radSum_pow_ten, hσ2] at h2
  have f1 : 0 ≤ (13 / 80 * t - σ6) * (1459014320 + (-4285317120) * t) :=
    mul_nonneg (sub_nonneg.2 hσ6) (by linarith)
  have f2 : 0 ≤ 5060755456 * (13 / 80 * σ8 - σ10) :=
    mul_nonneg (by norm_num) (sub_nonneg.2 hσ10)
  have f3 : 0 ≤ (-((-2928765440) + 5060755456 * (13 / 80 : ℝ))) * (σ8 - t ^ 3) :=
    mul_nonneg (by norm_num) (sub_nonneg.2 hσ8)
  have hK : 4042912500 * s ≤ 3487476486 + (-214438410) * t + 1507452800 * t ^ 2 +
      (13 / 80 : ℝ) * t * (1459014320 + (-4285317120) * t) +
      ((-2928765440) + 5060755456 * (13 / 80 : ℝ)) * t ^ 3 := by
    nlinarith [f1, f2, f3, h1, h2]
  have hK_ub : 4042912500 * s ≤ 3512600000 := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 htβ), mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.2 htβ),
      pow_nonneg ht0 3, ht0, htβ]
  have hs_sq : s ^ 2 ≤ (3512600000 / 4042912500 : ℝ) ^ 2 := by
    have hs_le : s ≤ 3512600000 / 4042912500 := by linarith
    exact pow_le_pow_left₀ hs0.le hs_le 2
  rw [sq, hss] at hs_sq
  norm_num at hs_sq
  linarith

theorem eq_zero_of_expect_le_zero {N : ℕ} {F : (Fin N → Bool) → ℝ}
    (hnn : ∀ x, 0 ≤ F x) (hle : expect F ≤ 0) (x : Fin N → Bool) : F x = 0 := by
  have hsum : ∑ y : Fin N → Bool, F y ≤ 0 := by
    unfold expect at hle
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    linarith [(div_le_iff₀ h2N).mp hle]
  have hsingle : F x ≤ ∑ y : Fin N → Bool, F y :=
    Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)
  linarith [hnn x]



theorem expect_sq_le_one {N : ℕ} {f : (Fin N → Bool) → ℝ} (hbdd : IsBounded f) :
    expect (fun x => f x ^ 2) ≤ 1 := by
  calc expect (fun x => f x ^ 2) ≤ expect (fun _ => (1 : ℝ)) :=
        expect_mono fun x => by have := abs_le.mp (hbdd x); nlinarith
    _ = 1 := expect_const 1


theorem dictator_of_abs_fc_eq_one {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbdd : IsBounded f) {i0 : Fin N} (h1 : |fc f {i0}| = 1) : IsDictator f := by
  set c := fc f {i0}
  have hc2 : c ^ 2 = 1 := by rw [← sq_abs c, h1, one_pow]
  have hf2 : expect (fun x => f x ^ 2) ≤ 1 := expect_sq_le_one hbdd
  have hchi2 : expect (fun x => chi {i0} x ^ 2) = 1 := by
    have := expect_chi_mul (N := N) {i0} {i0}
    simpa [← sq] using this
  have hexp_diff : expect (fun x => (f x - c * chi {i0} x) ^ 2) =
      expect (fun x => f x ^ 2) - 2 * c * fc f {i0} + c ^ 2 * expect (fun x => chi {i0} x ^ 2) := by
    have hfun : (fun x => (f x - c * chi {i0} x) ^ 2) =
        fun x => f x ^ 2 + (-2 * c) * (f x * chi {i0} x) + c ^ 2 * chi {i0} x ^ 2 := by
      funext x; ring
    rw [hfun, expect_add, expect_add, expect_smul, expect_smul]
    unfold fc; ring
  have hle0 : expect (fun x => (f x - c * chi {i0} x) ^ 2) ≤ 0 := by
    rw [hexp_diff, hchi2]
    change expect (fun x => f x ^ 2) - 2 * c * c + c ^ 2 * 1 ≤ 0
    linarith [hc2]
  have hzero : ∀ x, f x = c * chi {i0} x := by
    intro x
    have hpt := eq_zero_of_expect_le_zero (fun y => sq_nonneg (f y - c * chi {i0} y)) hle0 x
    have hsq : f x - c * chi {i0} x = 0 := sq_eq_zero_iff.mp hpt
    linarith
  rcases sq_eq_one_iff.mp hc2 with hc_pos | hc_neg
  · refine ⟨i0, Or.inl fun x => ?_⟩
    rw [hzero x, hc_pos, one_mul]
    unfold chi; cases hx : x i0 <;> simp [hx]
  · refine ⟨i0, Or.inr fun x => ?_⟩
    rw [hzero x, hc_neg]
    unfold chi; cases hx : x i0 <;> simp [hx]



/-! ### Piecewise quadratic certificates on the triangle -/

/-- A segment `[p/100,q/100]` with a chord bound `F9 v ≤ al + be v²` and a tangent bound
`D v ≤ d0 + d1 v²`, the four coefficients being given in units of `10⁻⁸`. -/
structure Sg where
  (p q al be d0 d1 : ℤ)
  (s w : ℚ)

def Sg.ok (x : Sg) : Bool :=
  let p : ℚ := x.p / 100
  let q : ℚ := x.q / 100
  let be : ℚ := 36 + 126 * (q ^ 2 + p ^ 2) + 84 * (q ^ 4 + q ^ 2 * p ^ 2 + p ^ 4)
    + 9 * (q ^ 6 + q ^ 4 * p ^ 2 + q ^ 2 * p ^ 4 + p ^ 6)
  decide (0 ≤ x.p) && (decide (x.p < x.q) && (decide (0 < x.s) && (decide (0 < x.w) &&
  (decide (be * 100000000 ≤ x.be) &&
  (decide ((36 * p ^ 2 + 126 * p ^ 4 + 84 * p ^ 6 + 9 * p ^ 8 - be * p ^ 2) * 100000000 ≤ x.al) &&
  (decide (-1 / (4 * x.s * x.w) * 100000000 ≤ x.d1) &&
    decide (((1 + (1 / x.s + x.s) / 2) / x.w + x.w) / 2 * 100000000 ≤ x.d0)))))))

theorem Sg.facts {x : Sg} (h : x.ok = true) :
    (0 : ℝ) ≤ (x.p : ℝ) / 100 ∧ (x.p : ℝ) / 100 < (x.q : ℝ) / 100 ∧
    (∀ v : ℝ, ((x.p : ℝ) / 100) ^ 2 ≤ v ^ 2 → v ^ 2 ≤ ((x.q : ℝ) / 100) ^ 2 →
      F9 v * 100000000 ≤ x.al + x.be * v ^ 2) ∧
    (∀ v : ℝ, v ^ 2 ≤ 1 → D v * 100000000 ≤ x.d0 + x.d1 * v ^ 2) := by
  simp only [Sg.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have r1 : (0 : ℝ) ≤ x.p := by exact_mod_cast h1
  have r2 : (x.p : ℝ) < x.q := by exact_mod_cast h2
  have r3 : (0 : ℝ) < x.s := by exact_mod_cast h3
  have r4 : (0 : ℝ) < x.w := by exact_mod_cast h4
  have r5 := (Rat.cast_le (K := ℝ)).2 h5
  have r6 := (Rat.cast_le (K := ℝ)).2 h6
  have r7 := (Rat.cast_le (K := ℝ)).2 h7
  have r8 := (Rat.cast_le (K := ℝ)).2 h8
  push_cast at r5 r6 r7 r8
  refine ⟨by positivity, by linarith, ?_, ?_⟩
  · intro v hlo hhi
    generalize (x.p : ℝ) / 100 = p at *
    generalize (x.q : ℝ) / 100 = q at *
    have hK : 0 ≤ (v ^ 2 - p ^ 2) * (q ^ 2 - v ^ 2) *
        (126 + 84 * (v ^ 2 + p ^ 2 + q ^ 2)
          + 9 * (v ^ 4 + v ^ 2 * p ^ 2 + v ^ 2 * q ^ 2 + p ^ 4 + p ^ 2 * q ^ 2 + q ^ 4)) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hhi)) (by positivity)
    have hb := mul_le_mul_of_nonneg_right r5 (sq_nonneg v)
    unfold F9
    linarith
  · intro v hv
    have h := D_le r3 r4 hv
    have e : ((1 + ((1 - v ^ 2) / (x.s : ℝ) + x.s) / 2) / x.w + x.w) / 2 =
        ((1 + (1 / (x.s : ℝ) + x.s) / 2) / x.w + x.w) / 2 + -1 / (4 * x.s * x.w) * v ^ 2 := by
      field_simp; ring
    have hb := mul_le_mul_of_nonneg_right r7 (sq_nonneg v)
    rw [e] at h
    linarith

/-- The nine Bernstein values of a quadratic on a rectangle (scaled to integers). -/
def rect9 (A1 A2 B E1 E2 E0 p1 q1 p2 q2 : ℤ) : Bool :=
  let v := fun (X x Y y : ℤ) => decide (0 ≤ A1 * (4 * X) + A2 * (4 * Y) + B * (x * y)
    + E1 * (200 * x) + E2 * (200 * y) + E0 * 40000)
  v (p1 * p1) (p1 + p1) (p2 * p2) (p2 + p2) && (v (p1 * p1) (p1 + p1) (p2 * q2) (p2 + q2) &&
  (v (p1 * p1) (p1 + p1) (q2 * q2) (q2 + q2) && (v (p1 * q1) (p1 + q1) (p2 * p2) (p2 + p2) &&
  (v (p1 * q1) (p1 + q1) (p2 * q2) (p2 + q2) && (v (p1 * q1) (p1 + q1) (q2 * q2) (q2 + q2) &&
  (v (q1 * q1) (q1 + q1) (p2 * p2) (p2 + p2) && (v (q1 * q1) (q1 + q1) (p2 * q2) (p2 + q2) &&
  v (q1 * q1) (q1 + q1) (q2 * q2) (q2 + q2))))))))

theorem rect_real {A1 A2 B E1 E2 E0 p1 q1 p2 q2 v1 v2 : ℝ} (hpq1 : p1 < q1) (hpq2 : p2 < q2)
    (hl1 : p1 ≤ v1) (hu1 : v1 ≤ q1) (hl2 : p2 ≤ v2) (hu2 : v2 ≤ q2)
    (h00 : 0 ≤ A1 * (p1 * p1) + A2 * (p2 * p2) + B * (p1 * p2) + E1 * p1 + E2 * p2 + E0)
    (h01 : 0 ≤ A1 * (p1 * p1) + A2 * (p2 * q2) + B * (p1 * ((p2 + q2) / 2)) + E1 * p1
      + E2 * ((p2 + q2) / 2) + E0)
    (h02 : 0 ≤ A1 * (p1 * p1) + A2 * (q2 * q2) + B * (p1 * q2) + E1 * p1 + E2 * q2 + E0)
    (h10 : 0 ≤ A1 * (p1 * q1) + A2 * (p2 * p2) + B * ((p1 + q1) / 2 * p2) + E1 * ((p1 + q1) / 2)
      + E2 * p2 + E0)
    (h11 : 0 ≤ A1 * (p1 * q1) + A2 * (p2 * q2) + B * ((p1 + q1) / 2 * ((p2 + q2) / 2))
      + E1 * ((p1 + q1) / 2) + E2 * ((p2 + q2) / 2) + E0)
    (h12 : 0 ≤ A1 * (p1 * q1) + A2 * (q2 * q2) + B * ((p1 + q1) / 2 * q2) + E1 * ((p1 + q1) / 2)
      + E2 * q2 + E0)
    (h20 : 0 ≤ A1 * (q1 * q1) + A2 * (p2 * p2) + B * (q1 * p2) + E1 * q1 + E2 * p2 + E0)
    (h21 : 0 ≤ A1 * (q1 * q1) + A2 * (p2 * q2) + B * (q1 * ((p2 + q2) / 2)) + E1 * q1
      + E2 * ((p2 + q2) / 2) + E0)
    (h22 : 0 ≤ A1 * (q1 * q1) + A2 * (q2 * q2) + B * (q1 * q2) + E1 * q1 + E2 * q2 + E0) :
    0 ≤ A1 * v1 ^ 2 + A2 * v2 ^ 2 + B * (v1 * v2) + E1 * v1 + E2 * v2 + E0 := by
  have hx : 0 ≤ v1 - p1 := sub_nonneg.2 hl1
  have hx' : 0 ≤ q1 - v1 := sub_nonneg.2 hu1
  have hy : 0 ≤ v2 - p2 := sub_nonneg.2 hl2
  have hy' : 0 ≤ q2 - v2 := sub_nonneg.2 hu2
  have hd : 0 < (q1 - p1) ^ 2 * (q2 - p2) ^ 2 := by
    have := sub_pos.2 hpq1; have := sub_pos.2 hpq2; positivity
  refine nonneg_of_mul_nonneg_right ?_ hd
  have e : (q1 - p1) ^ 2 * (q2 - p2) ^ 2 *
      (A1 * v1 ^ 2 + A2 * v2 ^ 2 + B * (v1 * v2) + E1 * v1 + E2 * v2 + E0) =
      (A1 * (p1 * p1) + A2 * (p2 * p2) + B * (p1 * p2) + E1 * p1 + E2 * p2 + E0)
          * ((q1 - v1) ^ 2 * (q2 - v2) ^ 2)
      + (A1 * (p1 * p1) + A2 * (p2 * q2) + B * (p1 * ((p2 + q2) / 2)) + E1 * p1
        + E2 * ((p2 + q2) / 2) + E0) * (2 * ((q1 - v1) ^ 2 * ((q2 - v2) * (v2 - p2))))
      + (A1 * (p1 * p1) + A2 * (q2 * q2) + B * (p1 * q2) + E1 * p1 + E2 * q2 + E0)
          * ((q1 - v1) ^ 2 * (v2 - p2) ^ 2)
      + (A1 * (p1 * q1) + A2 * (p2 * p2) + B * ((p1 + q1) / 2 * p2) + E1 * ((p1 + q1) / 2)
        + E2 * p2 + E0) * (2 * ((q1 - v1) * (v1 - p1) * (q2 - v2) ^ 2))
      + (A1 * (p1 * q1) + A2 * (p2 * q2) + B * ((p1 + q1) / 2 * ((p2 + q2) / 2))
        + E1 * ((p1 + q1) / 2) + E2 * ((p2 + q2) / 2) + E0)
          * (4 * ((q1 - v1) * (v1 - p1) * ((q2 - v2) * (v2 - p2))))
      + (A1 * (p1 * q1) + A2 * (q2 * q2) + B * ((p1 + q1) / 2 * q2) + E1 * ((p1 + q1) / 2)
        + E2 * q2 + E0) * (2 * ((q1 - v1) * (v1 - p1) * (v2 - p2) ^ 2))
      + (A1 * (q1 * q1) + A2 * (p2 * p2) + B * (q1 * p2) + E1 * q1 + E2 * p2 + E0)
          * ((v1 - p1) ^ 2 * (q2 - v2) ^ 2)
      + (A1 * (q1 * q1) + A2 * (p2 * q2) + B * (q1 * ((p2 + q2) / 2)) + E1 * q1
        + E2 * ((p2 + q2) / 2) + E0) * (2 * ((v1 - p1) ^ 2 * ((q2 - v2) * (v2 - p2))))
      + (A1 * (q1 * q1) + A2 * (q2 * q2) + B * (q1 * q2) + E1 * q1 + E2 * q2 + E0)
          * ((v1 - p1) ^ 2 * (v2 - p2) ^ 2) := by ring
  rw [e]
  positivity

theorem rect9_sound {A1 A2 B E1 E2 E0 p1 q1 p2 q2 : ℤ} (h : rect9 A1 A2 B E1 E2 E0 p1 q1 p2 q2 = true)
    {v1 v2 : ℝ} (hpq1 : (p1 : ℝ) / 100 < q1 / 100) (hpq2 : (p2 : ℝ) / 100 < q2 / 100)
    (hl1 : (p1 : ℝ) / 100 ≤ v1) (hu1 : v1 ≤ q1 / 100) (hl2 : (p2 : ℝ) / 100 ≤ v2) (hu2 : v2 ≤ q2 / 100) :
    0 ≤ (A1 : ℝ) * v1 ^ 2 + A2 * v2 ^ 2 + B * (v1 * v2) + E1 * v1 + E2 * v2 + E0 := by
  simp only [rect9, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h
  have h00 := (Int.cast_le (R := ℝ)).2 h00
  have h01 := (Int.cast_le (R := ℝ)).2 h01
  have h02 := (Int.cast_le (R := ℝ)).2 h02
  have h10 := (Int.cast_le (R := ℝ)).2 h10
  have h11 := (Int.cast_le (R := ℝ)).2 h11
  have h12 := (Int.cast_le (R := ℝ)).2 h12
  have h20 := (Int.cast_le (R := ℝ)).2 h20
  have h21 := (Int.cast_le (R := ℝ)).2 h21
  have h22 := (Int.cast_le (R := ℝ)).2 h22
  push_cast at h00 h01 h02 h10 h11 h12 h20 h21 h22
  refine rect_real hpq1 hpq2 hl1 hu1 hl2 hu2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith

/-- One cell of the certificate, with multiplier `15 k` for the constraint `a + 16/15 y ≤ 1`;
`C`, `la`, `ly` are in units of `10⁻⁸`. -/
def cell (C lD lW lb la ly : ℤ) (s1 s2 : Sg) (p2 q2 k : ℤ) : Bool :=
  decide (0 ≤ k) && rect9 (100000000 * (lW + lb) - 2 * (s1.be + lD * s1.d1))
    (100000000 * (lW + lb) - 2 * (s2.be + lD * s2.d1)) (200000000 * (lW - lb))
    (2 * (la + ly) + 6200000000 * k) (2 * (la - ly) - 200000000 * k)
    (4 * C - 2 * (s1.al + s2.al) - 2 * (lD * (s1.d0 + s2.d0)) - 6000000000 * k) s1.p s1.q p2 q2

theorem cell_sound {C lD lW lb la ly : ℤ} {s1 s2 : Sg} {p2 q2 l : ℤ} (hD : (0 : ℝ) ≤ lD)
    (h1 : s1.ok = true) (h2 : s2.ok = true)
    (h : cell C lD lW lb la ly s1 s2 p2 q2 l = true) (hpq : (p2 : ℝ) / 100 < q2 / 100)
    {a y : ℝ} (hl1 : (s1.p : ℝ) / 100 ≤ a + y) (hu1 : a + y ≤ s1.q / 100)
    (hl2 : (p2 : ℝ) / 100 ≤ a - y) (hu2 : a - y ≤ q2 / 100)
    (hs2 : ((s2.p : ℝ) / 100) ^ 2 ≤ (a - y) ^ 2) (hs2' : (a - y) ^ 2 ≤ ((s2.q : ℝ) / 100) ^ 2)
    (hv1 : (a + y) ^ 2 ≤ 1) (hv2 : (a - y) ^ 2 ≤ 1) (hreg : a + 16 / 15 * y ≤ 1) :
    0 ≤ (C : ℝ) / 100000000 - (F9 (a + y) + F9 (a - y)) / 2 - lD * ((D (a + y) + D (a - y)) / 2)
      + lW * a ^ 2 + lb * y ^ 2 + la / 100000000 * a + ly / 100000000 * y := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hr⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := Sg.facts h1
  obtain ⟨g1, g2, g3, g4⟩ := Sg.facts h2
  have hl' : (0 : ℝ) ≤ l := by exact_mod_cast hl
  have hq := rect9_sound hr f2 hpq hl1 hu1 hl2 hu2
  push_cast at hq
  have a1 := f3 (a + y) (pow_le_pow_left₀ f1 hl1 2) (pow_le_pow_left₀ (f1.trans hl1) hu1 2)
  have a2 := g3 (a - y) hs2 hs2'
  have b1 := mul_le_mul_of_nonneg_left (f4 (a + y) hv1) hD
  have b2 := mul_le_mul_of_nonneg_left (g4 (a - y) hv2) hD
  have c1 := mul_nonneg hl' (sub_nonneg.2 hreg)
  linarith

def chk (S : List Sg) (ls : List ℤ) (C lD lW lb la ly : ℤ) : Bool :=
  S.all fun s1 => S.all fun s2 => decide (s1.q ≤ s2.p) ||
    (ls.any (fun l => cell C lD lW lb la ly s1 s2 s2.p s2.q l) &&
      ls.any (fun l => cell C lD lW lb la ly s1 s2 (-s2.q) (-s2.p) l))

theorem chk_sound {S : List Sg} {ls : List ℤ} {C lD lW lb la ly : ℤ}
    (hS : ∀ s ∈ S, s.ok = true)
    (hcov : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∃ s ∈ S, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100)
    (hD : (0 : ℝ) ≤ lD) (h : chk S ls C lD lW lb la ly = true) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hay : a + y ≤ 1) (hreg : a + 16 / 15 * y ≤ 1) :
    0 ≤ (C : ℝ) / 100000000 - (F9 (a + y) + F9 (a - y)) / 2 - lD * ((D (a + y) + D (a - y)) / 2)
      + lW * a ^ 2 + lb * y ^ 2 + la / 100000000 * a + ly / 100000000 * y := by
  simp only [chk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨s1, m1, l1, u1⟩ := hcov (a + y) (by linarith) hay
  have hab : |a - y| ≤ a + y := abs_le.2 ⟨by linarith, by linarith⟩
  have habs1 : |a - y| ≤ 1 := hab.trans hay
  have hv1 : (a + y) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hay
  have hv2 : (a - y) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) habs1
  have key : ∃ s2 ∈ S, ¬ s1.q ≤ s2.p ∧ (s2.p : ℝ) / 100 ≤ |a - y| ∧ |a - y| ≤ s2.q / 100 := by
    obtain ⟨s2, m2, l2, u2⟩ := hcov |a - y| (abs_nonneg _) habs1
    by_cases hq : s1.q ≤ s2.p
    · have hq' : (s1.q : ℝ) ≤ s2.p := by exact_mod_cast hq
      have hpq := (Sg.facts (hS s1 m1)).2.1
      have hpq' : (s1.p : ℝ) < s1.q := by linarith
      refine ⟨s1, m1, not_le.2 (by exact_mod_cast hpq'), ?_, ?_⟩ <;> linarith
    · exact ⟨s2, m2, hq, l2, u2⟩
  obtain ⟨s2, m2, hq, l2, u2⟩ := key
  have hf2 := Sg.facts (hS s2 m2)
  have hs2 : ((s2.p : ℝ) / 100) ^ 2 ≤ (a - y) ^ 2 := by
    rw [← sq_abs (a - y)]; exact pow_le_pow_left₀ hf2.1 l2 2
  have hs2' : (a - y) ^ 2 ≤ ((s2.q : ℝ) / 100) ^ 2 := by
    rw [← sq_abs (a - y)]; exact pow_le_pow_left₀ (abs_nonneg _) u2 2
  rcases h s1 m1 s2 m2 with h | ⟨⟨l, _, hp⟩, ⟨l', _, hn⟩⟩
  · exact absurd h hq
  · rcases le_total 0 (a - y) with h0 | h0
    · rw [abs_of_nonneg h0] at l2 u2
      exact cell_sound hD (hS s1 m1) (hS s2 m2) hp hf2.2.1 l1 u1 l2 u2 hs2 hs2' hv1 hv2 hreg
    · rw [abs_of_nonpos h0] at l2 u2
      refine cell_sound hD (hS s1 m1) (hS s2 m2) hn ?_ l1 u1 ?_ ?_ hs2 hs2' hv1 hv2 hreg
      · push_cast; linarith [hf2.2.1]
      · push_cast; linarith
      · push_cast; linarith

def chain : List Sg → ℤ → Bool
  | [], lo => decide (100 ≤ lo)
  | s :: S, lo => decide (s.p ≤ lo) && chain S s.q

theorem chain_cover : ∀ (S : List Sg) (lo : ℤ), chain S lo = true → ∀ v : ℝ, (lo : ℝ) / 100 ≤ v →
    v < 1 → ∃ s ∈ S, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100
  | [], lo, h, v, h0, h1 => by
      simp only [chain, decide_eq_true_eq] at h
      have : (100 : ℝ) ≤ lo := by exact_mod_cast h
      linarith
  | s :: S, lo, h, v, h0, h1 => by
      simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 : (s.p : ℝ) ≤ lo := by exact_mod_cast h.1
      rcases le_total v (s.q / 100) with hv | hv
      · exact ⟨s, List.mem_cons_self, by linarith, hv⟩
      · obtain ⟨t, ht, h3⟩ := chain_cover S s.q h.2 v hv h1
        exact ⟨t, List.mem_cons_of_mem _ ht, h3⟩

def SS : List Sg :=
  [⟨0, 25, 0, 4420532227, 141429223, (-18092343), (49/50), (141/100)⟩,
   ⟨25, 40, (-145045556), 6741261127, 141511328, (-19133629), (47/50), (139/100)⟩,
   ⟨40, 50, (-646371600), 9874548900, 141740794, (-20503567), (89/100), (137/100)⟩,
   ⟨50, 60, (-1618010100), 13761102900, 142218876, (-22311468), (83/100), (27/20)⟩,
   ⟨60, 70, (-3568834836), 19180060500, 143112585, (-24732884), (19/25), (133/100)⟩,
   ⟨70, 80, (-7199932992), 26590464900, 145413790, (-29363401), (33/50), (129/100)⟩,
   ⟨80, 85, (-11698537641), 33619534665, 149414286, (-35714285), (14/25), (5/4)⟩,
   ⟨85, 90, (-15836187402), 39346385546, 154510929, (-42691256), (12/25), (61/50)⟩,
   ⟨90, 94, (-20586531852), 45211008323, 163959801, (-54324206), (39/100), (59/50)⟩,
   ⟨94, 97, (-25085603963), 50302760373, 180538012, (-73099415), (3/10), (57/50)⟩,
   ⟨97, 99, (-28797399940), 54247702425, 218636364, (-113636363), (1/5), (11/10)⟩,
   ⟨99, 100, (-31245065027), 56745065028, 402480770, (-300480769), (2/25), (26/25)⟩]

theorem SS_ok : ∀ s ∈ SS, s.ok = true := by
  intro s hs
  simp only [SS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Sg.ok]

theorem SS_cov : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∃ s ∈ SS, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100 := by
  intro v h0 h1
  rcases h1.lt_or_eq with h | h
  · exact chain_cover SS 0 (by decide +kernel) v (by simpa using h0) h
  · subst h
    exact ⟨SS.getLast (by simp [SS]), List.getLast_mem _, by simp only [SS]; norm_num [List.getLast],
      by simp only [SS]; norm_num [List.getLast]⟩

def LL : List ℤ := [0, 1, (8/3), (16/3), 10, 20, 40, 80, 200]

theorem cB0I : chk SS LL 64575000000 422 312 308 (-25272000000) 100000000 = true := by decide +kernel

theorem cB0II : chk SS LL 64450000000 422 312 308 0 (-24848000000) = true := by decide +kernel

theorem cB1I : chk SS LL 66662500000 422 312 308 (-27421875000) 100000000 = true := by decide +kernel

theorem cB1II : chk SS LL 66437500000 422 312 308 0 (-26970312500) = true := by decide +kernel

theorem cC0I : chk SS LL 13800000000 0 665 619 (-53865000000) (-4400000000) = true := by decide +kernel

theorem cC1I : chk SS LL 17450000000 0 665 619 (-58447265625) (-4400000000) = true := by decide +kernel

theorem interp {C0 C1 X A la0 la1 a M τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (n0 : 0 ≤ C0 - X + A + la0 * a + M) (n1 : 0 ≤ C1 - X + A + la1 * a + M) :
    0 ≤ (C0 + (C1 - C0) * τ) - X + A + (la0 + (la1 - la0) * τ) * a + M := by
  have k0 := mul_nonneg (sub_nonneg.2 h1) n0
  have k1 := mul_nonneg h0 n1
  linarith

theorem region {ρ a y : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : ρ * a + y ≤ ρ) : a ≤ 1 ∧ a + y ≤ 1 ∧ a + 16 / 15 * y ≤ 1 := by
  have hρ : 0 < ρ := by linarith
  have h1 : a ≤ 1 := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hρ
    linarith
  have h2 : ρ * (1 - a) ≤ 15 / 16 * (1 - a) := mul_le_mul_of_nonneg_right hr (sub_nonneg.2 h1)
  refine ⟨h1, ?_, ?_⟩ <;> linarith

theorem tau_mem {ρ : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) :
    0 ≤ (ρ ^ 2 - (9 / 10) ^ 2) / (441/6400) ∧ (ρ ^ 2 - (9 / 10) ^ 2) / (441/6400) ≤ 1 := by
  have h1 : (9 / 10 : ℝ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
  have h2 : ρ ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hr 2
  constructor
  · exact div_nonneg (by linarith) (by norm_num)
  · rw [div_le_one (by norm_num)]; norm_num at h2 ⊢; linarith

theorem ptB1 {ρ : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : ρ * a + y ≤ ρ) :
    0 ≤ ((2583/4:ℝ) + (167/8:ℝ) * ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400))) - (F9 (a + y) + F9 (a - y)) / 2
      - (422:ℝ) * ((D (a + y) + D (a - y)) / 2) + (312:ℝ) * a ^ 2 + (308:ℝ) * y ^ 2 + (-((312:ℝ) * ρ ^ 2)) * a + ((1:ℝ)) * y := by
  obtain ⟨g1, g2, g3⟩ := region hl hr ha hy h
  obtain ⟨t0, t1⟩ := tau_mem hl hr
  have n0 := chk_sound SS_ok SS_cov (by norm_num) cB0I ha hy g2 g3
  have n1 := chk_sound SS_ok SS_cov (by norm_num) cB1I ha hy g2 g3
  push_cast at n0 n1
  have k0 := mul_nonneg (sub_nonneg.2 t1) n0
  have k1 := mul_nonneg t0 n1
  have e : ρ ^ 2 = (9 / 10) ^ 2 + (441/6400:ℝ) * ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400)) := by ring
  generalize ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400)) = τ at *
  rw [e]
  linarith

theorem ptB2 {ρ : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : ρ * a + y ≤ ρ) :
    0 ≤ ((1289/2:ℝ) + (159/8:ℝ) * ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400))) - (F9 (a + y) + F9 (a - y)) / 2
      - (422:ℝ) * ((D (a + y) + D (a - y)) / 2) + (312:ℝ) * a ^ 2 + (308:ℝ) * y ^ 2 + 0 * a + (-((308:ℝ) * ρ ^ 2 - (1:ℝ))) * y := by
  obtain ⟨g1, g2, g3⟩ := region hl hr ha hy h
  obtain ⟨t0, t1⟩ := tau_mem hl hr
  have n0 := chk_sound SS_ok SS_cov (by norm_num) cB0II ha hy g2 g3
  have n1 := chk_sound SS_ok SS_cov (by norm_num) cB1II ha hy g2 g3
  push_cast at n0 n1
  have k0 := mul_nonneg (sub_nonneg.2 t1) n0
  have k1 := mul_nonneg t0 n1
  have e : ρ ^ 2 = (9 / 10) ^ 2 + (441/6400:ℝ) * ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400)) := by ring
  generalize ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400)) = τ at *
  rw [e]
  linarith

theorem ptC1 {ρ : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : ρ * a + y ≤ ρ) :
    0 ≤ ((138:ℝ) + (73/2:ℝ) * ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400))) - (F9 (a + y) + F9 (a - y)) / 2
      - (0:ℝ) * ((D (a + y) + D (a - y)) / 2) + (665:ℝ) * a ^ 2 + (619:ℝ) * y ^ 2 + (-((665:ℝ) * ρ ^ 2)) * a + ((-44:ℝ)) * y := by
  obtain ⟨g1, g2, g3⟩ := region hl hr ha hy h
  obtain ⟨t0, t1⟩ := tau_mem hl hr
  have n0 := chk_sound SS_ok SS_cov (by norm_num) cC0I ha hy g2 g3
  have n1 := chk_sound SS_ok SS_cov (by norm_num) cC1I ha hy g2 g3
  push_cast at n0 n1
  have k0 := mul_nonneg (sub_nonneg.2 t1) n0
  have k1 := mul_nonneg t0 n1
  have e : ρ ^ 2 = (9 / 10) ^ 2 + (441/6400:ℝ) * ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400)) := by ring
  generalize ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400)) = τ at *
  rw [e]
  linarith

theorem bern8' {x y c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (h5 : 0 ≤ c5)
    (h6 : 0 ≤ c6) (h7 : 0 ≤ c7) (h8 : 0 ≤ c8) :
    0 ≤ c0 * (x ^ 0 * y ^ 8) + c1 * (x ^ 1 * y ^ 7) + c2 * (x ^ 2 * y ^ 6) + c3 * (x ^ 3 * y ^ 5)
      + c4 * (x ^ 4 * y ^ 4) + c5 * (x ^ 5 * y ^ 3) + c6 * (x ^ 6 * y ^ 2) + c7 * (x ^ 7 * y ^ 1)
      + c8 * (x ^ 8 * y ^ 0) := by
  positivity

theorem bern7' {x y c0 c1 c2 c3 c4 c5 c6 c7 : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (h5 : 0 ≤ c5)
    (h6 : 0 ≤ c6) (h7 : 0 ≤ c7) :
    0 ≤ c0 * (x ^ 0 * y ^ 7) + c1 * (x ^ 1 * y ^ 6) + c2 * (x ^ 2 * y ^ 5) + c3 * (x ^ 3 * y ^ 4)
      + c4 * (x ^ 4 * y ^ 3) + c5 * (x ^ 5 * y ^ 2) + c6 * (x ^ 6 * y ^ 1) + c7 * (x ^ 7 * y ^ 0) := by
  positivity

theorem powb {ρ : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) :
    ((-529/625:ℝ) + (46/25:ℝ) * ρ ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ (-27/32:ℝ) + (147/80:ℝ) * ρ) ∧
    ((-24334/15625:ℝ) + (1587/625:ℝ) * ρ ≤ ρ ^ 3 ∧ ρ ^ 3 ≤ (-3969/2560:ℝ) + (16209/6400:ℝ) * ρ) ∧
    ((-839523/390625:ℝ) + (48668/15625:ℝ) * ρ ≤ ρ ^ 4 ∧ ρ ^ 4 ≤ (-437643/204800:ℝ) + (1588923/512000:ℝ) * ρ) ∧
    ((-25745372/9765625:ℝ) + (279841/78125:ℝ) * ρ ≤ ρ ^ 5 ∧ ρ ^ 5 ≤ (-42900921/16384000:ℝ) + (146043081/40960000:ℝ) * ρ) ∧
    ((-148035889/48828125:ℝ) + (38618058/9765625:ℝ) * ρ ≤ ρ ^ 6 ∧ ρ ^ 6 ≤ (-3943163187/1310720000:ℝ) + (12888148707/3276800000:ℝ) * ρ) ∧
    ((-20428952682/6103515625:ℝ) + (1036251223/244140625:ℝ) * ρ ≤ ρ ^ 7 ∧ ρ ^ 7 ≤ (-347980015089/104857600000:ℝ) + (1105925222529/262144000000:ℝ) * ρ) ∧
    ((-548176896967/152587890625:ℝ) + (27238603576/6103515625:ℝ) * ρ ≤ ρ ^ 8 ∧ ρ ^ 8 ≤ (-29859981008283/8388608000000:ℝ) + (92975004693963/20971520000000:ℝ) * ρ) := by
  have h0 : 0 ≤ ρ := by linarith
  have hx : 0 ≤ (ρ - 9 / 10) * (15 / 16 - ρ) := mul_nonneg (by linarith) (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := mul_nonneg (sq_nonneg (ρ - (23/25:ℝ))) (show 0 ≤ (1:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg (sq_nonneg (ρ - (23/25:ℝ))) (show 0 ≤ (1:ℝ) * ρ ^ 1 + (46/25:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 1 + (147/80:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg (sq_nonneg (ρ - (23/25:ℝ))) (show 0 ≤ (1:ℝ) * ρ ^ 2 + (46/25:ℝ) * ρ ^ 1 + (1587/625:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 2 + (147/80:ℝ) * ρ ^ 1 + (16209/6400:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg (sq_nonneg (ρ - (23/25:ℝ))) (show 0 ≤ (1:ℝ) * ρ ^ 3 + (46/25:ℝ) * ρ ^ 2 + (1587/625:ℝ) * ρ ^ 1 + (48668/15625:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 3 + (147/80:ℝ) * ρ ^ 2 + (16209/6400:ℝ) * ρ ^ 1 + (1588923/512000:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg (sq_nonneg (ρ - (23/25:ℝ))) (show 0 ≤ (1:ℝ) * ρ ^ 4 + (46/25:ℝ) * ρ ^ 3 + (1587/625:ℝ) * ρ ^ 2 + (48668/15625:ℝ) * ρ ^ 1 + (279841/78125:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 4 + (147/80:ℝ) * ρ ^ 3 + (16209/6400:ℝ) * ρ ^ 2 + (1588923/512000:ℝ) * ρ ^ 1 + (146043081/40960000:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg (sq_nonneg (ρ - (23/25:ℝ))) (show 0 ≤ (1:ℝ) * ρ ^ 5 + (46/25:ℝ) * ρ ^ 4 + (1587/625:ℝ) * ρ ^ 3 + (48668/15625:ℝ) * ρ ^ 2 + (279841/78125:ℝ) * ρ ^ 1 + (38618058/9765625:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 5 + (147/80:ℝ) * ρ ^ 4 + (16209/6400:ℝ) * ρ ^ 3 + (1588923/512000:ℝ) * ρ ^ 2 + (146043081/40960000:ℝ) * ρ ^ 1 + (12888148707/3276800000:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg (sq_nonneg (ρ - (23/25:ℝ))) (show 0 ≤ (1:ℝ) * ρ ^ 6 + (46/25:ℝ) * ρ ^ 5 + (1587/625:ℝ) * ρ ^ 4 + (48668/15625:ℝ) * ρ ^ 3 + (279841/78125:ℝ) * ρ ^ 2 + (38618058/9765625:ℝ) * ρ ^ 1 + (1036251223/244140625:ℝ) * ρ ^ 0 by positivity)
    linarith
  · have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 6 + (147/80:ℝ) * ρ ^ 5 + (16209/6400:ℝ) * ρ ^ 4 + (1588923/512000:ℝ) * ρ ^ 3 + (146043081/40960000:ℝ) * ρ ^ 2 + (12888148707/3276800000:ℝ) * ρ ^ 1 + (1105925222529/262144000000:ℝ) * ρ ^ 0 by positivity)
    linarith

theorem p1a {c ρ : ℝ} (h0 : (0:ℝ) ≤ c) (h1 : c ≤ (1:ℝ)) (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) :
    0 ≤ (-9:ℝ) * (c ^ 7 * ρ ^ 8) + (72:ℝ) * (c ^ 6 * ρ ^ 8) + (-252:ℝ) * (c ^ 5 * ρ ^ 8) + (-84:ℝ) * (c ^ 5 * ρ ^ 6) + (504:ℝ) * (c ^ 4 * ρ ^ 8) + (504:ℝ) * (c ^ 4 * ρ ^ 6) + (-630:ℝ) * (c ^ 3 * ρ ^ 8) + (-1260:ℝ) * (c ^ 3 * ρ ^ 6) + (-126:ℝ) * (c ^ 3 * ρ ^ 4) + (504:ℝ) * (c ^ 2 * ρ ^ 8) + (1680:ℝ) * (c ^ 2 * ρ ^ 6) + (504:ℝ) * (c ^ 2 * ρ ^ 4) + (-252:ℝ) * (c ^ 1 * ρ ^ 8) + (-1260:ℝ) * (c ^ 1 * ρ ^ 6) + (-756:ℝ) * (c ^ 1 * ρ ^ 4) + (583:ℝ) * (c ^ 1 * ρ ^ 2) + (72:ℝ) * (c ^ 0 * ρ ^ 8) + (504:ℝ) * (c ^ 0 * ρ ^ 6) + (504:ℝ) * (c ^ 0 * ρ ^ 4) + (619:ℝ) * (c ^ 0 * ρ ^ 3) + (-1166:ℝ) * (c ^ 0 * ρ ^ 2) + (44:ℝ) * (c ^ 0 * ρ ^ 1) := by
  obtain ⟨⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩, ⟨l5, u5⟩, ⟨l6, u6⟩, ⟨l7, u7⟩, ⟨l8, u8⟩⟩ := powb hl hr
  have a0 : 0 ≤ ((44:ℝ) * ρ ^ 1 + (-1166:ℝ) * ρ ^ 2 + (619:ℝ) * ρ ^ 3 + (504:ℝ) * ρ ^ 4 + (504:ℝ) * ρ ^ 6 + (72:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a1 : 0 ≤ ((308:ℝ) * ρ ^ 1 + (-7579:ℝ) * ρ ^ 2 + (4333:ℝ) * ρ ^ 3 + (2772:ℝ) * ρ ^ 4 + (2268:ℝ) * ρ ^ 6 + (252:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a2 : 0 ≤ ((924:ℝ) * ρ ^ 1 + (-20988:ℝ) * ρ ^ 2 + (12999:ℝ) * ρ ^ 3 + (6552:ℝ) * ρ ^ 4 + (4704:ℝ) * ρ ^ 6 + (504:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a3 : 0 ≤ ((1540:ℝ) * ρ ^ 1 + (-32065:ℝ) * ρ ^ 2 + (21665:ℝ) * ρ ^ 3 + (8694:ℝ) * ρ ^ 4 + (5880:ℝ) * ρ ^ 6 + (630:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a4 : 0 ≤ ((1540:ℝ) * ρ ^ 1 + (-29150:ℝ) * ρ ^ 2 + (21665:ℝ) * ρ ^ 3 + (7056:ℝ) * ρ ^ 4 + (4704:ℝ) * ρ ^ 6 + (504:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a5 : 0 ≤ ((924:ℝ) * ρ ^ 1 + (-15741:ℝ) * ρ ^ 2 + (12999:ℝ) * ρ ^ 3 + (3528:ℝ) * ρ ^ 4 + (2352:ℝ) * ρ ^ 6 + (252:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a6 : 0 ≤ ((308:ℝ) * ρ ^ 1 + (-4664:ℝ) * ρ ^ 2 + (4333:ℝ) * ρ ^ 3 + (1008:ℝ) * ρ ^ 4 + (672:ℝ) * ρ ^ 6 + (72:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a7 : 0 ≤ ((44:ℝ) * ρ ^ 1 + (-583:ℝ) * ρ ^ 2 + (619:ℝ) * ρ ^ 3 + (126:ℝ) * ρ ^ 4 + (84:ℝ) * ρ ^ 6 + (9:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have b := bern7' (sub_nonneg.2 h0) (sub_nonneg.2 h1) a0 a1 a2 a3 a4 a5 a6 a7
  exact b.trans_eq (by ring)

theorem p2a {c ρ : ℝ} (h0 : (0:ℝ) ≤ c) (h1 : c ≤ (1/2:ℝ)) (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) :
    0 ≤ (-9:ℝ) * (c ^ 7 * ρ ^ 8) + (-252:ℝ) * (c ^ 7 * ρ ^ 6) + (-630:ℝ) * (c ^ 7 * ρ ^ 4) + (-252:ℝ) * (c ^ 7 * ρ ^ 2) + (-9:ℝ) * (c ^ 7 * ρ ^ 0) + (72:ℝ) * (c ^ 6 * ρ ^ 8) + (1512:ℝ) * (c ^ 6 * ρ ^ 6) + (2520:ℝ) * (c ^ 6 * ρ ^ 4) + (504:ℝ) * (c ^ 6 * ρ ^ 2) + (-252:ℝ) * (c ^ 5 * ρ ^ 8) + (-3864:ℝ) * (c ^ 5 * ρ ^ 6) + (-5040:ℝ) * (c ^ 5 * ρ ^ 4) + (-1512:ℝ) * (c ^ 5 * ρ ^ 2) + (-84:ℝ) * (c ^ 5 * ρ ^ 0) + (504:ℝ) * (c ^ 4 * ρ ^ 8) + (5544:ℝ) * (c ^ 4 * ρ ^ 6) + (7560:ℝ) * (c ^ 4 * ρ ^ 4) + (2520:ℝ) * (c ^ 4 * ρ ^ 2) + (-630:ℝ) * (c ^ 3 * ρ ^ 8) + (-5040:ℝ) * (c ^ 3 * ρ ^ 6) + (-8316:ℝ) * (c ^ 3 * ρ ^ 4) + (-2016:ℝ) * (c ^ 3 * ρ ^ 2) + (-126:ℝ) * (c ^ 3 * ρ ^ 0) + (504:ℝ) * (c ^ 2 * ρ ^ 8) + (3192:ℝ) * (c ^ 2 * ρ ^ 6) + (5544:ℝ) * (c ^ 2 * ρ ^ 4) + (1512:ℝ) * (c ^ 2 * ρ ^ 2) + (-252:ℝ) * (c ^ 1 * ρ ^ 8) + (-1512:ℝ) * (c ^ 1 * ρ ^ 6) + (-2016:ℝ) * (c ^ 1 * ρ ^ 4) + (-173:ℝ) * (c ^ 1 * ρ ^ 2) + (629:ℝ) * (c ^ 1 * ρ ^ 0) + (72:ℝ) * (c ^ 0 * ρ ^ 8) + (504:ℝ) * (c ^ 0 * ρ ^ 6) + (504:ℝ) * (c ^ 0 * ρ ^ 4) + (619:ℝ) * (c ^ 0 * ρ ^ 3) + (-1166:ℝ) * (c ^ 0 * ρ ^ 2) + (44:ℝ) * (c ^ 0 * ρ ^ 1) := by
  obtain ⟨⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩, ⟨l5, u5⟩, ⟨l6, u6⟩, ⟨l7, u7⟩, ⟨l8, u8⟩⟩ := powb hl hr
  have a0 : 0 ≤ ((44:ℝ) * ρ ^ 1 + (-1166:ℝ) * ρ ^ 2 + (619:ℝ) * ρ ^ 3 + (504:ℝ) * ρ ^ 4 + (504:ℝ) * ρ ^ 6 + (72:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a1 : 0 ≤ ((629/2:ℝ) * ρ ^ 0 + (308:ℝ) * ρ ^ 1 + (-16497/2:ℝ) * ρ ^ 2 + (4333:ℝ) * ρ ^ 3 + (2520:ℝ) * ρ ^ 4 + (2772:ℝ) * ρ ^ 6 + (378:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a2 : 0 ≤ ((1887:ℝ) * ρ ^ 0 + (924:ℝ) * ρ ^ 1 + (-24627:ℝ) * ρ ^ 2 + (12999:ℝ) * ρ ^ 3 + (5922:ℝ) * ρ ^ 4 + (6846:ℝ) * ρ ^ 6 + (882:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a3 : 0 ≤ ((18807/4:ℝ) * ρ ^ 0 + (1540:ℝ) * ρ ^ 1 + (-80939/2:ℝ) * ρ ^ 2 + (21665:ℝ) * ρ ^ 3 + (16821/2:ℝ) * ρ ^ 4 + (9660:ℝ) * ρ ^ 6 + (4725/4:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a4 : 0 ≤ ((6227:ℝ) * ρ ^ 0 + (1540:ℝ) * ρ ^ 1 + (-79221/2:ℝ) * ρ ^ 2 + (21665:ℝ) * ρ ^ 3 + (15309/2:ℝ) * ρ ^ 4 + (16653/2:ℝ) * ρ ^ 6 + (1953/2:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a5 : 0 ≤ ((36963/8:ℝ) * ρ ^ 0 + (924:ℝ) * ρ ^ 1 + (-92361/4:ℝ) * ρ ^ 2 + (12999:ℝ) * ρ ^ 3 + (4347:ℝ) * ρ ^ 4 + (17451/4:ℝ) * ρ ^ 6 + (3969/8:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a6 : 0 ≤ ((7275/4:ℝ) * ρ ^ 0 + (308:ℝ) * ρ ^ 1 + (-59305/8:ℝ) * ρ ^ 2 + (4333:ℝ) * ρ ^ 3 + (11151/8:ℝ) * ρ ^ 4 + (10269/8:ℝ) * ρ ^ 6 + (1143/8:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a7 : 0 ≤ ((37895/128:ℝ) * ρ ^ 0 + (44:ℝ) * ρ ^ 1 + (-32331/32:ℝ) * ρ ^ 2 + (619:ℝ) * ρ ^ 3 + (12285/64:ℝ) * ρ ^ 4 + (5229/32:ℝ) * ρ ^ 6 + (2295/128:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have b := bern7' (sub_nonneg.2 h0) (sub_nonneg.2 h1) a0 a1 a2 a3 a4 a5 a6 a7
  have e : (0:ℝ) < (1/128:ℝ) := by norm_num
  refine nonneg_of_mul_nonneg_right ?_ e
  exact b.trans_eq (by ring)

theorem p2b {c ρ : ℝ} (h0 : (1/2:ℝ) ≤ c) (h1 : c ≤ (1:ℝ)) (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) :
    0 ≤ (-9:ℝ) * (c ^ 7 * ρ ^ 8) + (-252:ℝ) * (c ^ 7 * ρ ^ 6) + (-630:ℝ) * (c ^ 7 * ρ ^ 4) + (-252:ℝ) * (c ^ 7 * ρ ^ 2) + (-9:ℝ) * (c ^ 7 * ρ ^ 0) + (72:ℝ) * (c ^ 6 * ρ ^ 8) + (1512:ℝ) * (c ^ 6 * ρ ^ 6) + (2520:ℝ) * (c ^ 6 * ρ ^ 4) + (504:ℝ) * (c ^ 6 * ρ ^ 2) + (-252:ℝ) * (c ^ 5 * ρ ^ 8) + (-3864:ℝ) * (c ^ 5 * ρ ^ 6) + (-5040:ℝ) * (c ^ 5 * ρ ^ 4) + (-1512:ℝ) * (c ^ 5 * ρ ^ 2) + (-84:ℝ) * (c ^ 5 * ρ ^ 0) + (504:ℝ) * (c ^ 4 * ρ ^ 8) + (5544:ℝ) * (c ^ 4 * ρ ^ 6) + (7560:ℝ) * (c ^ 4 * ρ ^ 4) + (2520:ℝ) * (c ^ 4 * ρ ^ 2) + (-630:ℝ) * (c ^ 3 * ρ ^ 8) + (-5040:ℝ) * (c ^ 3 * ρ ^ 6) + (-8316:ℝ) * (c ^ 3 * ρ ^ 4) + (-2016:ℝ) * (c ^ 3 * ρ ^ 2) + (-126:ℝ) * (c ^ 3 * ρ ^ 0) + (504:ℝ) * (c ^ 2 * ρ ^ 8) + (3192:ℝ) * (c ^ 2 * ρ ^ 6) + (5544:ℝ) * (c ^ 2 * ρ ^ 4) + (1512:ℝ) * (c ^ 2 * ρ ^ 2) + (-252:ℝ) * (c ^ 1 * ρ ^ 8) + (-1512:ℝ) * (c ^ 1 * ρ ^ 6) + (-2016:ℝ) * (c ^ 1 * ρ ^ 4) + (-173:ℝ) * (c ^ 1 * ρ ^ 2) + (629:ℝ) * (c ^ 1 * ρ ^ 0) + (72:ℝ) * (c ^ 0 * ρ ^ 8) + (504:ℝ) * (c ^ 0 * ρ ^ 6) + (504:ℝ) * (c ^ 0 * ρ ^ 4) + (619:ℝ) * (c ^ 0 * ρ ^ 3) + (-1166:ℝ) * (c ^ 0 * ρ ^ 2) + (44:ℝ) * (c ^ 0 * ρ ^ 1) := by
  obtain ⟨⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩, ⟨l5, u5⟩, ⟨l6, u6⟩, ⟨l7, u7⟩, ⟨l8, u8⟩⟩ := powb hl hr
  have a0 : 0 ≤ ((37895/128:ℝ) * ρ ^ 0 + (44:ℝ) * ρ ^ 1 + (-32331/32:ℝ) * ρ ^ 2 + (619:ℝ) * ρ ^ 3 + (12285/64:ℝ) * ρ ^ 4 + (5229/32:ℝ) * ρ ^ 6 + (2295/128:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a1 : 0 ≤ ((148865/64:ℝ) * ρ ^ 0 + (308:ℝ) * ρ ^ 1 + (-107707/16:ℝ) * ρ ^ 2 + (4333:ℝ) * ρ ^ 3 + (41391/32:ℝ) * ρ ^ 4 + (16065/16:ℝ) * ρ ^ 6 + (6921/64:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a2 : 0 ≤ ((245247/32:ℝ) * ρ ^ 0 + (924:ℝ) * ρ ^ 1 + (-152013/8:ℝ) * ρ ^ 2 + (12999:ℝ) * ρ ^ 3 + (59913/16:ℝ) * ρ ^ 4 + (21483/8:ℝ) * ρ ^ 6 + (9207/32:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a3 : 0 ≤ ((219953/16:ℝ) * ρ ^ 0 + (1540:ℝ) * ρ ^ 1 + (-117603/4:ℝ) * ρ ^ 2 + (21665:ℝ) * ρ ^ 3 + (47439/8:ℝ) * ρ ^ 4 + (16149/4:ℝ) * ρ ^ 6 + (6921/16:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a4 : 0 ≤ ((115931/8:ℝ) * ρ ^ 0 + (1540:ℝ) * ρ ^ 1 + (-26888:ℝ) * ρ ^ 2 + (21665:ℝ) * ρ ^ 3 + (22113/4:ℝ) * ρ ^ 4 + (7371/2:ℝ) * ρ ^ 6 + (3159/8:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a5 : 0 ≤ ((35817/4:ℝ) * ρ ^ 0 + (924:ℝ) * ρ ^ 1 + (-14559:ℝ) * ρ ^ 2 + (12999:ℝ) * ρ ^ 3 + (6111/2:ℝ) * ρ ^ 4 + (2037:ℝ) * ρ ^ 6 + (873/4:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a6 : 0 ≤ ((2986:ℝ) * ρ ^ 0 + (308:ℝ) * ρ ^ 1 + (-8745/2:ℝ) * ρ ^ 2 + (4333:ℝ) * ρ ^ 3 + (945:ℝ) * ρ ^ 4 + (630:ℝ) * ρ ^ 6 + (135/2:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have a7 : 0 ≤ ((410:ℝ) * ρ ^ 0 + (44:ℝ) * ρ ^ 1 + (-583:ℝ) * ρ ^ 2 + (619:ℝ) * ρ ^ 3 + (126:ℝ) * ρ ^ 4 + (84:ℝ) * ρ ^ 6 + (9:ℝ) * ρ ^ 8) := by linarith only [u2, l3, l4, l6, l8, hl, hr]
  have b := bern7' (sub_nonneg.2 h0) (sub_nonneg.2 h1) a0 a1 a2 a3 a4 a5 a6 a7
  have e : (0:ℝ) < (1/128:ℝ) := by norm_num
  refine nonneg_of_mul_nonneg_right ?_ e
  exact b.trans_eq (by ring)

theorem ptC2 {ρ : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : ρ * a + y ≤ ρ) :
    0 ≤ (F9 ρ - (619:ℝ) * ρ ^ 2 + ((619:ℝ) * ρ ^ 2 - (-44:ℝ)) * ρ) - (F9 (a + y) + F9 (a - y)) / 2
      - 0 * ((D (a + y) + D (a - y)) / 2) + (665:ℝ) * a ^ 2 + (619:ℝ) * y ^ 2 + 0 * a
      + (-((619:ℝ) * ρ ^ 2 - (-44:ℝ))) * y := by
  have hρ : 0 < ρ := by linarith
  obtain ⟨c, hc⟩ : ∃ c, y = ρ * (1 - c) := ⟨1 - y / ρ, by field_simp; ring⟩
  have hc1 : c ≤ 1 := by
    have : 0 ≤ ρ * (1 - c) := hc ▸ hy
    have := nonneg_of_mul_nonneg_right this hρ
    linarith
  have hac : a ≤ c := by
    have : ρ * a ≤ ρ * c := by rw [hc] at h; linarith
    exact le_of_mul_le_mul_left this hρ
  have hc0 : 0 ≤ c := ha.trans hac
  have q1 := mul_nonneg hc0 (p1a hc0 hc1 hl hr)
  have q2 := mul_nonneg hc0 (show 0 ≤ (-9:ℝ) * (c ^ 7 * ρ ^ 8) + (-252:ℝ) * (c ^ 7 * ρ ^ 6) + (-630:ℝ) * (c ^ 7 * ρ ^ 4) + (-252:ℝ) * (c ^ 7 * ρ ^ 2) + (-9:ℝ) * (c ^ 7 * ρ ^ 0) + (72:ℝ) * (c ^ 6 * ρ ^ 8) + (1512:ℝ) * (c ^ 6 * ρ ^ 6) + (2520:ℝ) * (c ^ 6 * ρ ^ 4) + (504:ℝ) * (c ^ 6 * ρ ^ 2) + (-252:ℝ) * (c ^ 5 * ρ ^ 8) + (-3864:ℝ) * (c ^ 5 * ρ ^ 6) + (-5040:ℝ) * (c ^ 5 * ρ ^ 4) + (-1512:ℝ) * (c ^ 5 * ρ ^ 2) + (-84:ℝ) * (c ^ 5 * ρ ^ 0) + (504:ℝ) * (c ^ 4 * ρ ^ 8) + (5544:ℝ) * (c ^ 4 * ρ ^ 6) + (7560:ℝ) * (c ^ 4 * ρ ^ 4) + (2520:ℝ) * (c ^ 4 * ρ ^ 2) + (-630:ℝ) * (c ^ 3 * ρ ^ 8) + (-5040:ℝ) * (c ^ 3 * ρ ^ 6) + (-8316:ℝ) * (c ^ 3 * ρ ^ 4) + (-2016:ℝ) * (c ^ 3 * ρ ^ 2) + (-126:ℝ) * (c ^ 3 * ρ ^ 0) + (504:ℝ) * (c ^ 2 * ρ ^ 8) + (3192:ℝ) * (c ^ 2 * ρ ^ 6) + (5544:ℝ) * (c ^ 2 * ρ ^ 4) + (1512:ℝ) * (c ^ 2 * ρ ^ 2) + (-252:ℝ) * (c ^ 1 * ρ ^ 8) + (-1512:ℝ) * (c ^ 1 * ρ ^ 6) + (-2016:ℝ) * (c ^ 1 * ρ ^ 4) + (-173:ℝ) * (c ^ 1 * ρ ^ 2) + (629:ℝ) * (c ^ 1 * ρ ^ 0) + (72:ℝ) * (c ^ 0 * ρ ^ 8) + (504:ℝ) * (c ^ 0 * ρ ^ 6) + (504:ℝ) * (c ^ 0 * ρ ^ 4) + (619:ℝ) * (c ^ 0 * ρ ^ 3) + (-1166:ℝ) * (c ^ 0 * ρ ^ 2) + (44:ℝ) * (c ^ 0 * ρ ^ 1) from by
    rcases le_total c (1/2) with h2 | h2
    · exact p2a hc0 h2 hl hr
    · exact p2b h2 hc1 hl hr)
  have R : ∀ u : ℝ, (F9 (u + y) + F9 (u - y)) / 2 = F9 y + u ^ 2 * (36 + 126 * (u ^ 2 + 6 * y ^ 2)
      + 84 * (u ^ 4 + 15 * u ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (u ^ 6 + 28 * u ^ 4 * y ^ 2 + 70 * u ^ 2 * y ^ 4 + 28 * y ^ 6)) := by
    intro u; unfold F9; ring
  have hm : 36 + 126 * (a ^ 2 + 6 * y ^ 2) + 84 * (a ^ 4 + 15 * a ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (a ^ 6 + 28 * a ^ 4 * y ^ 2 + 70 * a ^ 2 * y ^ 4 + 28 * y ^ 6) ≤
      36 + 126 * (c ^ 2 + 6 * y ^ 2) + 84 * (c ^ 4 + 15 * c ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (c ^ 6 + 28 * c ^ 4 * y ^ 2 + 70 * c ^ 2 * y ^ 4 + 28 * y ^ 6) := by gcongr
  have q1' : 0 ≤ F9 ρ - (619:ℝ) * ρ ^ 2 + ((619:ℝ) * ρ ^ 2 - (-44:ℝ)) * ρ - F9 y
      + (619:ℝ) * y ^ 2 - ((619:ℝ) * ρ ^ 2 - (-44:ℝ)) * y := by
    refine q1.trans (le_of_eq ?_)
    rw [hc]; unfold F9; ring
  have q2' : 0 ≤ F9 ρ - (619:ℝ) * ρ ^ 2 + ((619:ℝ) * ρ ^ 2 - (-44:ℝ)) * ρ - F9 y
      + (619:ℝ) * y ^ 2 - ((619:ℝ) * ρ ^ 2 - (-44:ℝ)) * y
      + c ^ 2 * ((665:ℝ) - (36 + 126 * (c ^ 2 + 6 * y ^ 2) + 84 * (c ^ 4 + 15 * c ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (c ^ 6 + 28 * c ^ 4 * y ^ 2 + 70 * c ^ 2 * y ^ 4 + 28 * y ^ 6))) := by
    refine q2.trans (le_of_eq ?_)
    rw [hc]; unfold F9; ring
  rw [R a]
  clear R q1 q2
  generalize 36 + 126 * (a ^ 2 + 6 * y ^ 2) + 84 * (a ^ 4 + 15 * a ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (a ^ 6 + 28 * a ^ 4 * y ^ 2 + 70 * a ^ 2 * y ^ 4 + 28 * y ^ 6) = Ra at *
  generalize 36 + 126 * (c ^ 2 + 6 * y ^ 2) + 84 * (c ^ 4 + 15 * c ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (c ^ 6 + 28 * c ^ 4 * y ^ 2 + 70 * c ^ 2 * y ^ 4 + 28 * y ^ 6) = Rc at *
  have w1 : a ^ 2 * Ra ≤ a ^ 2 * Rc := mul_le_mul_of_nonneg_left hm (sq_nonneg a)
  have w2 : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ha hac 2
  rcases le_total Rc (665:ℝ) with h5 | h5
  · have := mul_nonneg (sq_nonneg a) (sub_nonneg.2 h5)
    linarith
  · have := mul_le_mul_of_nonneg_right w2 (sub_nonneg.2 h5)
    linarith

theorem fB0 {ρ : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) :
    0 < ((9388321/19600:ℝ) * ρ ^ 0 + (-1049123/2500:ℝ) * ρ ^ 1 + (-22155773/44100:ℝ) * ρ ^ 2 + (24053/100:ℝ) * ρ ^ 3 + (126:ℝ) * ρ ^ 4 + (84:ℝ) * ρ ^ 6 + (9:ℝ) * ρ ^ 8) := by
  have hx : 0 ≤ ρ - 9 / 10 := by linarith
  have hy : 0 ≤ 15 / 16 - ρ := by linarith
  have := bern8 (c0 := (89913889/100000000:ℝ)) (c1 := (5578579/980000:ℝ)) (c2 := (53593789229/3136000000:ℝ)) (c3 := (2099038969/62720000:ℝ)) (c4 := (759216418643/16056320000:ℝ)) (c5 := (7608148243733/160563200000:ℝ)) (c6 := (79974207720263/2569011200000:ℝ)) (c7 := (121234527004831/10276044800000:ℝ)) (c8 := (1040046547429/536870912000:ℝ)) hx hy (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem fB1 {ρ : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) :
    0 < ((582266/1225:ℝ) * ρ ^ 0 + (-524999/1250:ℝ) * ρ ^ 1 + (-1842311/3675:ℝ) * ρ ^ 2 + (6113/25:ℝ) * ρ ^ 3 + (126:ℝ) * ρ ^ 4 + (84:ℝ) * ρ ^ 6 + (9:ℝ) * ρ ^ 8) := by
  have hx : 0 ≤ ρ - 9 / 10 := by linarith
  have hy : 0 ≤ 15 / 16 - ρ := by linarith
  have := bern8 (c0 := (69844889/100000000:ℝ)) (c1 := (35365483/7840000:ℝ)) (c2 := (45331472579/3136000000:ℝ)) (c3 := (15671165593/501760000:ℝ)) (c4 := (775960431859/16056320000:ℝ)) (c5 := (329611097309/6422528000:ℝ)) (c6 := (89060593824583/2569011200000:ℝ)) (c7 := (136274464028831/10276044800000:ℝ)) (c8 := (1169001734629/536870912000:ℝ)) hx hy (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem fC {ρ : ℝ} (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) :
    0 < ((14262/49:ℝ) * ρ ^ 0 + (-3199037/4410:ℝ) * ρ ^ 2 + (2317/10:ℝ) * ρ ^ 3 + (126:ℝ) * ρ ^ 4 + (84:ℝ) * ρ ^ 6 + (9:ℝ) * ρ ^ 8) := by
  obtain ⟨⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩, ⟨l5, u5⟩, ⟨l6, u6⟩, ⟨l7, u7⟩, ⟨l8, u8⟩⟩ := powb hl hr
  linarith only [u2, l3, l4, l6, l8, hl, hr]

theorem zero_coord {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16)
    (hc : (7/20:ℝ) ≤ fc f {0}) (hc1 : fc f {0} < 1) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have h0 : 0 ≤ ρ := by linarith
  have h1 : ρ ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := sect_mom hb hB hm h0 h1
  have hd := half_low hb (bool_bdd hB) h0 h1
  rcases le_total (fc f {0}) (7/10:ℝ) with hcase | hcase
  · have hav := sect_avg hB hm h0 h1 (C := ((2583/4:ℝ) + (167/8:ℝ) * ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400)))) (C1 := ((1289/2:ℝ) + (159/8:ℝ) * ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400)))) (lD := (422:ℝ)) (lW := (312:ℝ))
      (ka := (312:ℝ) * ρ ^ 2) (lb := (308:ℝ)) (m := (1:ℝ)) (n := (308:ℝ) * ρ ^ 2 - (1:ℝ))
      (by positivity) (ptB1 hl hr) (ptB2 hl hr)
    have hD : (837/400:ℝ) + (-621/625:ℝ) * ρ ≤ D ρ := by
      have hx : 0 ≤ ρ - (9/10:ℝ) := by linarith
      have hy : 0 ≤ (15/16:ℝ) - ρ := by linarith
      have hxy := mul_nonneg hx hy
      have q1 : (254547/100000:ℝ) + (-293/125:ℝ) * ρ ≤ Real.sqrt (1 - ρ ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      unfold D
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have f0 := fB0 hl hr
    have f1 := fB1 hl hr
    generalize expect (fun x => F9 (noiseOp ρ f x)) = X at *
    generalize expect (fun x => D (noiseOp ρ f x)) = Y at *
    generalize expect (fun x => noiseOp ρ (g0 f) x ^ 2) = A at *
    generalize expect (fun x => noiseOp ρ (g1 f) x ^ 2) = B at *
    generalize expect (fun x => g0 f x * noiseOp ρ (g0 f) x) = p at *
    generalize expect (fun x => g1 f x * noiseOp ρ (g1 f) x) = q at *
    generalize D ρ = d at *
    generalize fc f {0} = b at *
    have k2 : 0 ≤ (308:ℝ) * ρ ^ 2 * (ρ * q + b ^ 2 * (1 - ρ) - B) :=
      mul_nonneg (by positivity) (sub_nonneg.2 m2)
    have k3 : 0 ≤ (308:ℝ) * ρ ^ 2 * (1 - ρ) * ((b - (7/20:ℝ)) * ((7/10:ℝ) - b)) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h1))
        (mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hcase))
    have k4 := mul_nonneg (sub_nonneg.2 hc) f1.le
    have k5 := mul_nonneg (sub_nonneg.2 hcase) f0.le
    have k6 : 0 < (b - (7/20:ℝ)) * ((582266/1225:ℝ) * ρ ^ 0 + (-524999/1250:ℝ) * ρ ^ 1 + (-1842311/3675:ℝ) * ρ ^ 2 + (6113/25:ℝ) * ρ ^ 3 + (126:ℝ) * ρ ^ 4 + (84:ℝ) * ρ ^ 6 + (9:ℝ) * ρ ^ 8) + ((7/10:ℝ) - b) * ((9388321/19600:ℝ) * ρ ^ 0 + (-1049123/2500:ℝ) * ρ ^ 1 + (-22155773/44100:ℝ) * ρ ^ 2 + (24053/100:ℝ) * ρ ^ 3 + (126:ℝ) * ρ ^ 4 + (84:ℝ) * ρ ^ 6 + (9:ℝ) * ρ ^ 8) := by
      rcases hc.eq_or_lt with h | h
      · rw [← h]; linarith
      · have := mul_pos (sub_pos.2 h) f1
        linarith
    unfold F9
    linarith
  · have hav := sect_avg hB hm h0 h1 (C := ((138:ℝ) + (73/2:ℝ) * ((ρ ^ 2 - (9 / 10) ^ 2) / (441/6400))))
      (C1 := F9 ρ - (619:ℝ) * ρ ^ 2 + ((619:ℝ) * ρ ^ 2 - (-44:ℝ)) * ρ) (lD := 0) (lW := (665:ℝ))
      (ka := (665:ℝ) * ρ ^ 2) (lb := (619:ℝ)) (m := (-44:ℝ)) (n := (619:ℝ) * ρ ^ 2 - (-44:ℝ))
      (by positivity) (ptC1 hl hr) (ptC2 hl hr)
    have f0 := fC hl hr
    generalize expect (fun x => F9 (noiseOp ρ f x)) = X at *
    generalize expect (fun x => D (noiseOp ρ f x)) = Y at *
    generalize expect (fun x => noiseOp ρ (g0 f) x ^ 2) = A at *
    generalize expect (fun x => noiseOp ρ (g1 f) x ^ 2) = B at *
    generalize expect (fun x => g0 f x * noiseOp ρ (g0 f) x) = p at *
    generalize expect (fun x => g1 f x * noiseOp ρ (g1 f) x) = q at *
    generalize fc f {0} = b at *
    have k2 : 0 ≤ (619:ℝ) * ρ ^ 2 * (ρ * q + b ^ 2 * (1 - ρ) - B) :=
      mul_nonneg (by positivity) (sub_nonneg.2 m2)
    have k3 : 0 ≤ (1 - b) * ((619:ℝ) * ρ ^ 2 * (1 - ρ) * (b - (7/10:ℝ))) :=
      mul_nonneg (sub_nonneg.2 hc1.le) (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h1))
        (sub_nonneg.2 hcase))
    have k4 := mul_pos (sub_pos.2 hc1) f0
    unfold F9 at *
    linarith

def permEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun x := x ∘ σ
  invFun y := y ∘ σ.symm
  left_inv x := funext fun i => by simp
  right_inv y := funext fun i => by simp

theorem any_coord {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f) (hB : IsBoolean f)
    (hm : IsMonotone f) (hd : ¬ IsDictator f) (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) (i0 : Fin N)
    (hc : 7 / 20 ≤ |fc f {i0}|) : expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have hN : 0 < N := Fin.pos i0
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  set σ : Equiv.Perm (Fin (M + 1)) := Equiv.swap 0 i0 with hσ
  set f1 : (Fin (M + 1) → Bool) → ℝ := fun x => f (permEquiv σ x) with hf1
  have hE : ∀ G : (Fin (M + 1) → Bool) → ℝ, expect (fun x => G (permEquiv σ x)) = expect G := by
    intro G
    unfold expect
    rw [Equiv.sum_comp (permEquiv σ) G]
  have hb1 : IsBalanced f1 := by
    unfold IsBalanced at hb ⊢
    rw [show (∑ x, f1 x) = ∑ y, f y from Equiv.sum_comp (permEquiv σ) f]
    exact hb
  have hB1 : IsBoolean f1 := fun x => hB _
  have hm1 : IsMonotone f1 := fun x y h => hm _ _ fun i => h (σ i)
  have hfc1 : fc f1 {0} = fc f {i0} := by
    unfold fc
    rw [← hE (fun y => f y * chi {i0} y)]
    refine expect_congr fun x => ?_
    have hσi : σ i0 = 0 := Equiv.swap_apply_right 0 i0
    simp [hf1, chi, permEquiv, hσi]
  have hF1 : expect (fun x => F9 (noiseOp ρ f1 x)) = expect (fun x => F9 (noiseOp ρ f x)) := by
    rw [← hE (fun y => F9 (noiseOp ρ f y))]
    refine expect_congr fun x => ?_
    congr 1
    unfold noiseOp
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
      (Equiv.sum_comp (permEquiv σ) (fun y => noiseKernel ρ (permEquiv σ x) y * f y))
    change noiseKernel ρ x y * f (permEquiv σ y) = _
    congr 1
    unfold noiseKernel
    exact (Equiv.prod_comp σ (fun i => if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2)).symm
  have hnn : 0 ≤ fc f1 {0} := by
    rw [← expect_g1]
    refine expect_nonneg fun y => ?_
    rcases g_cases hB1 hm1 y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; norm_num
  have hle : fc f1 {0} ≤ 1 := by
    rw [← expect_g1, ← expect_const (N := M) 1]
    refine expect_mono fun y => ?_
    rcases g_cases hB1 hm1 y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; norm_num
  have hne : fc f1 {0} ≠ 1 := by
    intro h
    exact hd (dictator_of_abs_fc_eq_one (bool_bdd hB) (i0 := i0) (by rw [← hfc1, h, abs_one]))
  rw [← hF1]
  refine zero_coord hb1 hB1 hm1 hl hr ?_ (lt_of_le_of_ne hle hne)
  rw [← hfc1, abs_of_nonneg hnn] at hc
  exact hc

theorem node0 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    F9 v + (401:ℝ) * D v - (330:ℝ) * v ^ 2 + (2673/10:ℝ) * v ≤ (1239/2:ℝ) := by
  have hu0 : 0 ≤ v ^ 2 := sq_nonneg v
  have hu1 : v ^ 2 ≤ 1 := by nlinarith
  have hF : F9 v = 36 * v ^ 2 + 126 * (v ^ 2) ^ 2 + 84 * (v ^ 2) ^ 3 + 9 * (v ^ 2) ^ 4 := by unfold F9; ring
  rw [hF]
  rcases le_total (v ^ 2) (1/16:ℝ) with hle0 | hge0
  · have hD := D_le (v := v) (s := (197/200:ℝ)) (w := (141/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (7/40:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (0:ℝ) := by linarith
    have hy : 0 ≤ (1/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (25770697/888864:ℝ)) (by norm_num : (0:ℝ) ≤ (47248997/518504:ℝ)) (by norm_num : (0:ℝ) ≤ (820709605/8296064:ℝ)) (by norm_num : (0:ℝ) ≤ (8049677789/199105536:ℝ)) (by norm_num : (0:ℝ) ≤ (15436771115/4247584768:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/8:ℝ) with hle1 | hge1
  · have hD := D_le (v := v) (s := (19/20:ℝ)) (w := (279/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (61/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/16:ℝ) := by linarith
    have hy : 0 ≤ (1/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (17477108477371/2648973312000:ℝ)) (by norm_num : (0:ℝ) ≤ (6973390573123/331121664000:ℝ)) (by norm_num : (0:ℝ) ≤ (847635759833/36791296000:ℝ)) (by norm_num : (0:ℝ) ≤ (40379654273/4356864000:ℝ)) (by norm_num : (0:ℝ) ≤ (114419213531/165560832000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/16:ℝ) with hle2 | hge2
  · have hD := D_le (v := v) (s := (23/25:ℝ)) (w := (277/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (79/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/8:ℝ) := by linarith
    have hy : 0 ≤ (3/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (292952185151/257694208000:ℝ)) (by norm_num : (0:ℝ) ≤ (576358200677/128847104000:ℝ)) (by norm_num : (0:ℝ) ≤ (3082088848437/515388416000:ℝ)) (by norm_num : (0:ℝ) ≤ (1580361058333/515388416000:ℝ)) (by norm_num : (0:ℝ) ≤ (1741838915791/4123107328000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/4:ℝ) with hle3 | hge3
  · have hD := D_le (v := v) (s := (177/200:ℝ)) (w := (11/8:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (47/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/16:ℝ) := by linarith
    have hy : 0 ≤ (1/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (36161300021/68149248000:ℝ)) (by norm_num : (0:ℝ) ≤ (67969860363/15617536000:ℝ)) (by norm_num : (0:ℝ) ≤ (71751343991/7808768000:ℝ)) (by norm_num : (0:ℝ) ≤ (21730806529/2928288000:ℝ)) (by norm_num : (0:ℝ) ≤ (2004731117/976096000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/8:ℝ) with hle4 | hge4
  · have hD := D_le (v := v) (s := (83/100:ℝ)) (w := (271/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (14/25:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/4:ℝ) := by linarith
    have hy : 0 ≤ (3/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (6843722337/5038432000:ℝ)) (by norm_num : (0:ℝ) ≤ (34208231549/2519216000:ℝ)) (by norm_num : (0:ℝ) ≤ (298084474419/10076864000:ℝ)) (by norm_num : (0:ℝ) ≤ (238589581071/10076864000:ℝ)) (by norm_num : (0:ℝ) ≤ (509027573017/80614912000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/2:ℝ) with hle5 | hge5
  · have hD := D_le (v := v) (s := (3/4:ℝ)) (w := (53/40:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (33/50:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/8:ℝ) := by linarith
    have hy : 0 ≤ (1/2:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (529008053/81408000:ℝ)) (by norm_num : (0:ℝ) ≤ (170758357/5088000:ℝ)) (by norm_num : (0:ℝ) ≤ (49293933/848000:ℝ)) (by norm_num : (0:ℝ) ≤ (3289613/79500:ℝ)) (by norm_num : (0:ℝ) ≤ (409811/39750:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/4:ℝ) with hle6 | hge6
  · have hD := D_le (v := v) (s := (61/100:ℝ)) (w := (127/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (79/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/2:ℝ) := by linarith
    have hy : 0 ≤ (3/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (5142339097/612013000:ℝ)) (by norm_num : (0:ℝ) ≤ (29860894263/612013000:ℝ)) (by norm_num : (0:ℝ) ≤ (194292229953/2448052000:ℝ)) (by norm_num : (0:ℝ) ≤ (108629571427/2448052000:ℝ)) (by norm_num : (0:ℝ) ≤ (105003982479/19584416000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (7/8:ℝ) with hle7 | hge7
  · have hD := D_le (v := v) (s := (87/200:ℝ)) (w := (6/5:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (9/10:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/4:ℝ) := by linarith
    have hy : 0 ≤ (7/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (11932391/1670400:ℝ)) (by norm_num : (0:ℝ) ≤ (22989107/835200:ℝ)) (by norm_num : (0:ℝ) ≤ (12739113/371200:ℝ)) (by norm_num : (0:ℝ) ≤ (48169603/3340800:ℝ)) (by norm_num : (0:ℝ) ≤ (12815131/26726400:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (15/16:ℝ) with hle8 | hge8
  · have hD := D_le (v := v) (s := (61/200:ℝ)) (w := (57/50:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (19/20:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (7/8:ℝ) := by linarith
    have hy : 0 ≤ (15/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (96639119/71208960:ℝ)) (by norm_num : (0:ℝ) ≤ (67455701/11868160:ℝ)) (by norm_num : (0:ℝ) ≤ (350990191/47472640:ℝ)) (by norm_num : (0:ℝ) ≤ (446632927/142417920:ℝ)) (by norm_num : (0:ℝ) ≤ (26221253/379781120:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (31/32:ℝ) with hle9 | hge9
  · have hD := D_le (v := v) (s := (43/200:ℝ)) (w := (11/10:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (39/40:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (15/16:ℝ) := by linarith
    have hy : 0 ≤ (31/32:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (447052081/915865600:ℝ)) (by norm_num : (0:ℝ) ≤ (24540118907/5037260800:ℝ)) (by norm_num : (0:ℝ) ≤ (227408752017/20149043200:ℝ)) (by norm_num : (0:ℝ) ≤ (199604255803/20149043200:ℝ)) (by norm_num : (0:ℝ) ≤ (484165285531/161192345600:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  have hD := D_le (v := v) (s := (1/8:ℝ)) (w := (53/50:ℝ)) (by norm_num) (by norm_num) hu1
  have hL := lin_le (v := v) (c := (99/100:ℝ)) (by norm_num)
  have hx : 0 ≤ v ^ 2 - (31/32:ℝ) := by linarith
  have hy : 0 ≤ (1:ℝ) - v ^ 2 := by linarith
  have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (10613229079/6946816000:ℝ)) (by norm_num : (0:ℝ) ≤ (506942511/27136000:ℝ)) (by norm_num : (0:ℝ) ≤ (19702011/424000:ℝ)) (by norm_num : (0:ℝ) ≤ (9115337/212000:ℝ)) (by norm_num : (0:ℝ) ≤ (90654/6625:ℝ))
  generalize v ^ 2 = u at *
  generalize D v = d at *
  linarith

theorem node1 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    F9 v + (334:ℝ) * D v - (434:ℝ) * v ^ 2 + (48825/128:ℝ) * v ≤ (1115/2:ℝ) := by
  have hu0 : 0 ≤ v ^ 2 := sq_nonneg v
  have hu1 : v ^ 2 ≤ 1 := by nlinarith
  have hF : F9 v = 36 * v ^ 2 + 126 * (v ^ 2) ^ 2 + 84 * (v ^ 2) ^ 3 + 9 * (v ^ 2) ^ 4 := by unfold F9; ring
  rw [hF]
  rcases le_total (v ^ 2) (1/16:ℝ) with hle0 | hge0
  · have hD := D_le (v := v) (s := (197/200:ℝ)) (w := (141/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (7/40:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (0:ℝ) := by linarith
    have hy : 0 ≤ (1/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (73612978997/1422182400:ℝ)) (by norm_num : (0:ℝ) ≤ (9929183987/59257600:ℝ)) (by norm_num : (0:ℝ) ≤ (45420565447/237030400:ℝ)) (by norm_num : (0:ℝ) ≤ (62284144219/711091200:ℝ)) (by norm_num : (0:ℝ) ≤ (178476129493/15169945600:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/8:ℝ) with hle1 | hge1
  · have hD := D_le (v := v) (s := (19/20:ℝ)) (w := (279/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (61/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/16:ℝ) := by linarith
    have hy : 0 ≤ (1/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (8475729798559/529794662400:ℝ)) (by norm_num : (0:ℝ) ≤ (3488468823367/66224332800:ℝ)) (by norm_num : (0:ℝ) ≤ (452431712957/7358259200:ℝ)) (by norm_num : (0:ℝ) ≤ (25195194317/871372800:ℝ)) (by norm_num : (0:ℝ) ≤ (135971427749/33112166400:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/16:ℝ) with hle2 | hge2
  · have hD := D_le (v := v) (s := (23/25:ℝ)) (w := (277/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (79/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/8:ℝ) := by linarith
    have hy : 0 ≤ (3/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (244605878253/51538841600:ℝ)) (by norm_num : (0:ℝ) ≤ (400921426281/25769420800:ℝ)) (by norm_num : (0:ℝ) ≤ (1812029908761/103077683200:ℝ)) (by norm_num : (0:ℝ) ≤ (767622585849/103077683200:ℝ)) (by norm_num : (0:ℝ) ≤ (560419761123/824621465600:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/4:ℝ) with hle3 | hge3
  · have hD := D_le (v := v) (s := (177/200:ℝ)) (w := (11/8:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (47/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/16:ℝ) := by linarith
    have hy : 0 ≤ (1/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (11299716977/13629849600:ℝ)) (by norm_num : (0:ℝ) ≤ (11232425931/3123507200:ℝ)) (by norm_num : (0:ℝ) ≤ (8011572917/1561753600:ℝ)) (by norm_num : (0:ℝ) ≤ (6478413067/2342630400:ℝ)) (by norm_num : (0:ℝ) ≤ (314304191/780876800:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (5/16:ℝ) with hle4 | hge4
  · have hD := D_le (v := v) (s := (17/20:ℝ)) (w := (34/25:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (53/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/4:ℝ) := by linarith
    have hy : 0 ≤ (5/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (178540151/392115200:ℝ)) (by norm_num : (0:ℝ) ≤ (1475483279/392115200:ℝ)) (by norm_num : (0:ℝ) ≤ (6121096287/784230400:ℝ)) (by norm_num : (0:ℝ) ≤ (9599616191/1568460800:ℝ)) (by norm_num : (0:ℝ) ≤ (40719691739/25095372800:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/8:ℝ) with hle5 | hge5
  · have hD := D_le (v := v) (s := (81/100:ℝ)) (w := (269/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (117/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (5/16:ℝ) := by linarith
    have hy : 0 ≤ (3/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (793035819863/464088268800:ℝ)) (by norm_num : (0:ℝ) ≤ (556644808169/58011033600:ℝ)) (by norm_num : (0:ℝ) ≤ (114173896949/6445670400:ℝ)) (by norm_num : (0:ℝ) ≤ (195091154761/14502758400:ℝ)) (by norm_num : (0:ℝ) ≤ (105153455293/29005516800:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/2:ℝ) with hle6 | hge6
  · have hD := D_le (v := v) (s := (3/4:ℝ)) (w := (53/40:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (33/50:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/8:ℝ) := by linarith
    have hy : 0 ≤ (1/2:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (110642027/35819520:ℝ)) (by norm_num : (0:ℝ) ≤ (179164207/8954880:ℝ)) (by norm_num : (0:ℝ) ≤ (113204901/2984960:ℝ)) (by norm_num : (0:ℝ) ≤ (250673537/8954880:ℝ)) (by norm_num : (0:ℝ) ≤ (31271429/4477440:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/4:ℝ) with hle7 | hge7
  · have hD := D_le (v := v) (s := (61/100:ℝ)) (w := (127/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (79/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/2:ℝ) := by linarith
    have hy : 0 ≤ (3/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (77896910173/15667532800:ℝ)) (by norm_num : (0:ℝ) ≤ (73643508449/1958441600:ℝ)) (by norm_num : (0:ℝ) ≤ (520039809669/7833766400:ℝ)) (by norm_num : (0:ℝ) ≤ (37458284137/979220800:ℝ)) (by norm_num : (0:ℝ) ≤ (69953272573/15667532800:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (7/8:ℝ) with hle8 | hge8
  · have hD := D_le (v := v) (s := (87/200:ℝ)) (w := (6/5:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (9/10:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/4:ℝ) := by linarith
    have hy : 0 ≤ (7/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (2147489/334080:ℝ)) (by norm_num : (0:ℝ) ≤ (34378219/1336320:ℝ)) (by norm_num : (0:ℝ) ≤ (4931499/148480:ℝ)) (by norm_num : (0:ℝ) ≤ (19702439/1336320:ℝ)) (by norm_num : (0:ℝ) ≤ (4417099/5345280:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (15/16:ℝ) with hle9 | hge9
  · have hD := D_le (v := v) (s := (61/200:ℝ)) (w := (57/50:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (19/20:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (7/8:ℝ) := by linarith
    have hy : 0 ≤ (15/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (587550551/356044800:ℝ)) (by norm_num : (0:ℝ) ≤ (391085359/59340800:ℝ)) (by norm_num : (0:ℝ) ≤ (1983213379/237363200:ℝ)) (by norm_num : (0:ℝ) ≤ (2500532083/712089600:ℝ)) (by norm_num : (0:ℝ) ≤ (183246297/1898905600:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (31/32:ℝ) with hle10 | hge10
  · have hD := D_le (v := v) (s := (43/200:ℝ)) (w := (11/10:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (39/40:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (15/16:ℝ) := by linarith
    have hy : 0 ≤ (31/32:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (86030493/183173120:ℝ)) (by norm_num : (0:ℝ) ≤ (4035241311/1007452160:ℝ)) (by norm_num : (0:ℝ) ≤ (35454510621/4029808640:ℝ)) (by norm_num : (0:ℝ) ≤ (30042327999/4029808640:ℝ)) (by norm_num : (0:ℝ) ≤ (70688617503/32238469120:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  have hD := D_le (v := v) (s := (1/8:ℝ)) (w := (53/50:ℝ)) (by norm_num) (by norm_num) hu1
  have hL := lin_le (v := v) (c := (99/100:ℝ)) (by norm_num)
  have hx : 0 ≤ v ^ 2 - (31/32:ℝ) := by linarith
  have hy : 0 ≤ (1:ℝ) - v ^ 2 := by linarith
  have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (14789703321/15282995200:ℝ)) (by norm_num : (0:ℝ) ≤ (832165039/59699200:ℝ)) (by norm_num : (0:ℝ) ≤ (1062664323/29849600:ℝ)) (by norm_num : (0:ℝ) ≤ (992517357/29849600:ℝ)) (by norm_num : (0:ℝ) ≤ (158524579/14924800:ℝ))
  generalize v ^ 2 = u at *
  generalize D v = d at *
  linarith

theorem lowW {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced g) (hB : IsBoolean g)
    (hW : W1 g ≤ (151/200:ℝ)) (hl : (9/10:ℝ) ≤ ρ) (hr : ρ ≤ (15/16:ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have h0 : 0 ≤ ρ := le_trans (by norm_num) hl
  have h1 : ρ ≤ 1 := le_trans hr (by norm_num)
  have n0 := node_avg node0 (by norm_num) hB h0 h1
  have n1 := node_avg node1 (by norm_num) hB h0 h1
  have hp := corr_nonneg g h0
  have hs := sq_le hb h0 h1
  have hd := half_low hb (bool_bdd hB) h0 h1
  have hx : 0 ≤ ρ - (9/10:ℝ) := by linarith
  have hy : 0 ≤ (15/16:ℝ) - ρ := by linarith
  have hxy := mul_nonneg hx hy
  have hD : (837/400:ℝ) + (-621/625:ℝ) * ρ ≤ D ρ := by
    have q1 : (254547/100000:ℝ) + (-293/125:ℝ) * ρ ≤ Real.sqrt (1 - ρ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    unfold D
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hW2 : W1 g * (ρ ^ 2 - ρ ^ 3) ≤ (151/200:ℝ) * (ρ ^ 2 - ρ ^ 3) :=
    mul_le_mul_of_nonneg_right hW (by nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 h1)])
  generalize expect (fun x => F9 (noiseOp ρ g x)) = X at *
  generalize expect (fun x => D (noiseOp ρ g x)) = Y at *
  generalize expect (fun x => noiseOp ρ g x ^ 2) = A at *
  generalize expect (fun x => g x * noiseOp ρ g x) = p at *
  generalize D ρ = d at *
  have k1 := mul_le_mul_of_nonneg_left n0 hy
  have k2 := mul_le_mul_of_nonneg_left n1 hx
  have k3 : 0 ≤ (((15/16:ℝ) - ρ) * (401:ℝ) + (ρ - (9/10:ℝ)) * (334:ℝ)) * (Y - ((837/400:ℝ) + (-621/625:ℝ) * ρ)) :=
    mul_nonneg (add_nonneg (mul_nonneg hy (by norm_num)) (mul_nonneg hx (by norm_num))) (by linarith)
  have k4 : 0 ≤ (((15/16:ℝ) - ρ) * (330:ℝ) + (ρ - (9/10:ℝ)) * (434:ℝ)) *
      (ρ ^ 2 * p + (151/200:ℝ) * (ρ ^ 2 - ρ ^ 3) - A) :=
    mul_nonneg (add_nonneg (mul_nonneg hy (by norm_num)) (mul_nonneg hx (by norm_num))) (by linarith)
  have k5 : 0 ≤ (((15/16:ℝ) - ρ) * (2673/10:ℝ) + (ρ - (9/10:ℝ)) * (48825/128:ℝ) - (((15/16:ℝ) - ρ) * (330:ℝ) + (ρ - (9/10:ℝ)) * (434:ℝ)) * ρ ^ 2) * p := by
    refine mul_nonneg ?_ hp
    have t : 0 ≤ (0:ℝ) * ((ρ - (9/10:ℝ)) ^ 0 * ((15/16:ℝ) - ρ) ^ 3) + (73251/256000:ℝ) * ((ρ - (9/10:ℝ)) ^ 1 * ((15/16:ℝ) - ρ) ^ 2) + (14931/51200:ℝ) * ((ρ - (9/10:ℝ)) ^ 2 * ((15/16:ℝ) - ρ) ^ 1) + (0:ℝ) * ((ρ - (9/10:ℝ)) ^ 3 * ((15/16:ℝ) - ρ) ^ 0) := by
      exact bern3 hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have k6 : 0 < (349487667/8000000000:ℝ) * ((ρ - (9/10:ℝ)) ^ 0 * ((15/16:ℝ) - ρ) ^ 8) + (5136963/32000000:ℝ) * ((ρ - (9/10:ℝ)) ^ 1 * ((15/16:ℝ) - ρ) ^ 7) + (874840443/5120000000:ℝ) * ((ρ - (9/10:ℝ)) ^ 2 * ((15/16:ℝ) - ρ) ^ 6) + (229221819/2048000000:ℝ) * ((ρ - (9/10:ℝ)) ^ 3 * ((15/16:ℝ) - ρ) ^ 5) + (73062367149/131072000000:ℝ) * ((ρ - (9/10:ℝ)) ^ 4 * ((15/16:ℝ) - ρ) ^ 4) + (355374854511/262144000000:ℝ) * ((ρ - (9/10:ℝ)) ^ 5 * ((15/16:ℝ) - ρ) ^ 3) + (1196698624353/838860800000:ℝ) * ((ρ - (9/10:ℝ)) ^ 6 * ((15/16:ℝ) - ρ) ^ 2) + (11865735845229/16777216000000:ℝ) * ((ρ - (9/10:ℝ)) ^ 7 * ((15/16:ℝ) - ρ) ^ 1) + (5875707717039/42949672960000:ℝ) * ((ρ - (9/10:ℝ)) ^ 8 * ((15/16:ℝ) - ρ) ^ 0) := by
    exact bern8 hx hy (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold F9
  have K : (0:ℝ) < (3/80:ℝ) := by norm_num
  have fin : 0 < (3/80:ℝ) * (36 * ρ ^ 2 + 126 * ρ ^ 4 + 84 * ρ ^ 6 + 9 * ρ ^ 8 - X) := by
    linarith
  have := (mul_pos_iff_of_pos_left K).1 fin
  linarith

theorem slab36 {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f) (hB : IsBoolean f)
    (hm : IsMonotone f) (hd : ¬ IsDictator f) (hl : 9 / 10 ≤ ρ) (hr : ρ ≤ 15 / 16) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  rcases le_or_gt (W1 f) (151 / 200) with hW | hW
  · exact lowW hb hB hW hl hr
  · by_cases hc : ∀ i : Fin N, |fc f {i}| < 7 / 20
    · exact (W1_le_of_low_influence (bool_bdd hB) hW hc).elim
    · push Not at hc
      obtain ⟨i, hi⟩ := hc
      exact any_coord hb hB hm hd hl hr i hi

end OneNode

theorem solution :
    MonotoneSlabStrict (9 / 10) (15 / 16) := by
  intro N g ρ hb hB hm hd hl hr
  exact OneNode.slab36 hb hB hm hd hl hr
