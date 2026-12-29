import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure
import Theorems.Thm_SymQStab_Half_fullBounded

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

set_option autoImplicit false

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

/-- The pointwise inequality at the node `17/20`. -/
theorem node0 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    F9 v + (146:ℝ) * D v - (478:ℝ) * v ^ 2 + (69071/200:ℝ) * v ≤ (547/2:ℝ) := by
  have hu0 : 0 ≤ v ^ 2 := sq_nonneg v
  have hu1 : v ^ 2 ≤ 1 := by nlinarith
  have hF : F9 v = 36 * v ^ 2 + 126 * (v ^ 2) ^ 2 + 84 * (v ^ 2) ^ 3 + 9 * (v ^ 2) ^ 4 := by unfold F9; ring
  rw [hF]
  rcases le_total (v ^ 2) (1/16:ℝ) with hle0 | hge0
  · have hD := D_le (v := v) (s := (197/200:ℝ)) (w := (141/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (7/40:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (0:ℝ) := by linarith
    have hy : 0 ≤ (1/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (16354842071/444432000:ℝ)) (by norm_num : (0:ℝ) ≤ (14880379137/129626000:ℝ)) (by norm_num : (0:ℝ) ≤ (127650907919/1037008000:ℝ)) (by norm_num : (0:ℝ) ≤ (1219119418729/24888192000:ℝ)) (by norm_num : (0:ℝ) ≤ (2061991448063/530948096000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/8:ℝ) with hle1 | hge1
  · have hD := D_le (v := v) (s := (19/20:ℝ)) (w := (279/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (61/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/16:ℝ) := by linarith
    have hy : 0 ≤ (1/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (102234693705383/13244866560000:ℝ)) (by norm_num : (0:ℝ) ≤ (39387679724879/1655608320000:ℝ)) (by norm_num : (0:ℝ) ≤ (4507658475709/183956480000:ℝ)) (by norm_num : (0:ℝ) ≤ (184964445829/21784320000:ℝ)) (by norm_num : (0:ℝ) ≤ (48243625063/827804160000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (5/32:ℝ) with hle2 | hge2
  · have hD := D_le (v := v) (s := (37/40:ℝ)) (w := (277/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (3/8:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/8:ℝ) := by linarith
    have hy : 0 ≤ (5/32:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (744720641/629698560:ℝ)) (by norm_num : (0:ℝ) ≤ (334767197/85094400:ℝ)) (by norm_num : (0:ℝ) ≤ (38215146957/8395980800:ℝ)) (by norm_num : (0:ℝ) ≤ (102209771257/50375884800:ℝ)) (by norm_num : (0:ℝ) ≤ (184367783669/806014156800:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/16:ℝ) with hle3 | hge3
  · have hD := D_le (v := v) (s := (91/100:ℝ)) (w := (69/50:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (83/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (5/32:ℝ) := by linarith
    have hy : 0 ≤ (3/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (28934178982161/113848483840000:ℝ)) (by norm_num : (0:ℝ) ≤ (55822453985429/42693181440000:ℝ)) (by norm_num : (0:ℝ) ≤ (31805195453027/14231060480000:ℝ)) (by norm_num : (0:ℝ) ≤ (793432232081/508252160000:ℝ)) (by norm_num : (0:ℝ) ≤ (623249675551/1642045440000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/4:ℝ) with hle4 | hge4
  · have hD := D_le (v := v) (s := (177/200:ℝ)) (w := (11/8:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (47/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/16:ℝ) := by linarith
    have hy : 0 ≤ (1/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (1802239753/340746240000:ℝ)) (by norm_num : (0:ℝ) ≤ (237131543159/78087680000:ℝ)) (by norm_num : (0:ℝ) ≤ (327745510963/39043840000:ℝ)) (by norm_num : (0:ℝ) ≤ (112408007897/14641440000:ℝ)) (by norm_num : (0:ℝ) ≤ (11295384981/4880480000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/8:ℝ) with hle5 | hge5
  · have hD := D_le (v := v) (s := (83/100:ℝ)) (w := (271/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (14/25:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/4:ℝ) := by linarith
    have hy : 0 ≤ (3/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (37823401271/25192160000:ℝ)) (by norm_num : (0:ℝ) ≤ (424595044459/25192160000:ℝ)) (by norm_num : (0:ℝ) ≤ (1942241270877/50384320000:ℝ)) (by norm_num : (0:ℝ) ≤ (1630347645793/50384320000:ℝ)) (by norm_num : (0:ℝ) ≤ (3692311628461/403074560000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/2:ℝ) with hle6 | hge6
  · have hD := D_le (v := v) (s := (3/4:ℝ)) (w := (53/40:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (33/50:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/8:ℝ) := by linarith
    have hy : 0 ≤ (1/2:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (42126111779/4477440000:ℝ)) (by norm_num : (0:ℝ) ≤ (4504653117/93280000:ℝ)) (by norm_num : (0:ℝ) ≤ (3957874369/46640000:ℝ)) (by norm_num : (0:ℝ) ≤ (4357713119/69960000:ℝ)) (by norm_num : (0:ℝ) ≤ (190169531/11660000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/4:ℝ) with hle7 | hge7
  · have hD := D_le (v := v) (s := (61/100:ℝ)) (w := (127/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (79/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/2:ℝ) := by linarith
    have hy : 0 ≤ (3/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (366067029383/24480520000:ℝ)) (by norm_num : (0:ℝ) ≤ (120983614377/1530032500:ℝ)) (by norm_num : (0:ℝ) ≤ (400573460631/3060065000:ℝ)) (by norm_num : (0:ℝ) ≤ (1013607084391/12240260000:ℝ)) (by norm_num : (0:ℝ) ≤ (1565746564407/97922080000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (7/8:ℝ) with hle8 | hge8
  · have hD := D_le (v := v) (s := (87/200:ℝ)) (w := (6/5:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (9/10:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/4:ℝ) := by linarith
    have hy : 0 ≤ (7/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (145214143/8352000:ℝ)) (by norm_num : (0:ℝ) ≤ (276919961/4176000:ℝ)) (by norm_num : (0:ℝ) ≤ (496775647/5568000:ℝ)) (by norm_num : (0:ℝ) ≤ (815706119/16704000:ℝ)) (by norm_num : (0:ℝ) ≤ (1140752263/133632000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (15/16:ℝ) with hle9 | hge9
  · have hD := D_le (v := v) (s := (61/200:ℝ)) (w := (57/50:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (19/20:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (7/8:ℝ) := by linarith
    have hy : 0 ≤ (15/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (16023981623/1780224000:ℝ)) (by norm_num : (0:ℝ) ≤ (9341090157/296704000:ℝ)) (by norm_num : (0:ℝ) ≤ (46199111767/1186816000:ℝ)) (by norm_num : (0:ℝ) ≤ (69006879559/3560448000:ℝ)) (by norm_num : (0:ℝ) ≤ (27877797181/9494528000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (31/32:ℝ) with hle10 | hge10
  · have hD := D_le (v := v) (s := (43/200:ℝ)) (w := (11/10:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (39/40:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (15/16:ℝ) := by linarith
    have hy : 0 ≤ (31/32:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (14316969973/4579328000:ℝ)) (by norm_num : (0:ℝ) ≤ (783959344693/75558912000:ℝ)) (by norm_num : (0:ℝ) ≤ (1205688341461/100745216000:ℝ)) (by norm_num : (0:ℝ) ≤ (535070639399/100745216000:ℝ)) (by norm_num : (0:ℝ) ≤ (1432493282069/2417885184000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  have hD := D_le (v := v) (s := (1/8:ℝ)) (w := (53/50:ℝ)) (by norm_num) (by norm_num) hu1
  have hL := lin_le (v := v) (c := (99/100:ℝ)) (by norm_num)
  have hx : 0 ≤ v ^ 2 - (31/32:ℝ) := by linarith
  have hy : 0 ≤ (1:ℝ) - v ^ 2 := by linarith
  have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (212697933433/3438673920000:ℝ)) (by norm_num : (0:ℝ) ≤ (15790074497/13432320000:ℝ)) (by norm_num : (0:ℝ) ≤ (128004291/46640000:ℝ)) (by norm_num : (0:ℝ) ≤ (926091371/419760000:ℝ)) (by norm_num : (0:ℝ) ≤ (120762437/209880000:ℝ))
  generalize v ^ 2 = u at *
  generalize D v = d at *
  linarith

/-- The pointwise inequality at the node `7/8`. -/
theorem node1 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    F9 v + (170:ℝ) * D v - (489:ℝ) * v ^ 2 + (23961/64:ℝ) * v ≤ (635/2:ℝ) := by
  have hu0 : 0 ≤ v ^ 2 := sq_nonneg v
  have hu1 : v ^ 2 ≤ 1 := by nlinarith
  have hF : F9 v = 36 * v ^ 2 + 126 * (v ^ 2) ^ 2 + 84 * (v ^ 2) ^ 3 + 9 * (v ^ 2) ^ 4 := by unfold F9; ring
  rw [hF]
  rcases le_total (v ^ 2) (1/16:ℝ) with hle0 | hge0
  · have hD := D_le (v := v) (s := (197/200:ℝ)) (w := (141/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (7/40:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (0:ℝ) := by linarith
    have hy : 0 ≤ (1/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (6302623057/142218240:ℝ)) (by norm_num : (0:ℝ) ≤ (833374127/5925760:ℝ)) (by norm_num : (0:ℝ) ≤ (3686200127/23703040:ℝ)) (by norm_num : (0:ℝ) ≤ (9439040023/142218240:ℝ)) (by norm_num : (0:ℝ) ≤ (21763748721/3033989120:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/8:ℝ) with hle1 | hge1
  · have hD := D_le (v := v) (s := (19/20:ℝ)) (w := (279/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (61/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/16:ℝ) := by linarith
    have hy : 0 ≤ (1/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (6002980317311/529794662400:ℝ)) (by norm_num : (0:ℝ) ≤ (2399557056743/66224332800:ℝ)) (by norm_num : (0:ℝ) ≤ (295523580853/7358259200:ℝ)) (by norm_num : (0:ℝ) ≤ (14748012493/871372800:ℝ)) (by norm_num : (0:ℝ) ≤ (55156072171/33112166400:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/4:ℝ) with hle2 | hge2
  · have hD := D_le (v := v) (s := (9/10:ℝ)) (w := (69/50:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (87/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/8:ℝ) := by linarith
    have hy : 0 ≤ (1/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (396582443/1844121600:ℝ)) (by norm_num : (0:ℝ) ≤ (90473401/25612800:ℝ)) (by norm_num : (0:ℝ) ≤ (131251873/19209600:ℝ)) (by norm_num : (0:ℝ) ≤ (432854717/115257600:ℝ)) (by norm_num : (0:ℝ) ≤ (36578839/153676800:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/8:ℝ) with hle3 | hge3
  · have hD := D_le (v := v) (s := (83/100:ℝ)) (w := (271/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (14/25:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/4:ℝ) := by linarith
    have hy : 0 ≤ (3/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (488091209/575820800:ℝ)) (by norm_num : (0:ℝ) ≤ (15018026597/1151641600:ℝ)) (by norm_num : (0:ℝ) ≤ (35735312583/1151641600:ℝ)) (by norm_num : (0:ℝ) ≤ (30112090147/1151641600:ℝ)) (by norm_num : (0:ℝ) ≤ (16832182561/2303283200:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/2:ℝ) with hle4 | hge4
  · have hD := D_le (v := v) (s := (3/4:ℝ)) (w := (53/40:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (33/50:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/8:ℝ) := by linarith
    have hy : 0 ≤ (1/2:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (1356950483/179097600:ℝ)) (by norm_num : (0:ℝ) ≤ (903192629/22387200:ℝ)) (by norm_num : (0:ℝ) ≤ (537359277/7462400:ℝ)) (by norm_num : (0:ℝ) ≤ (1188789829/22387200:ℝ)) (by norm_num : (0:ℝ) ≤ (155118313/11193600:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/4:ℝ) with hle5 | hge5
  · have hD := D_le (v := v) (s := (61/100:ℝ)) (w := (127/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (79/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/2:ℝ) := by linarith
    have hy : 0 ≤ (3/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (96767889373/7833766400:ℝ)) (by norm_num : (0:ℝ) ≤ (67332810649/979220800:ℝ)) (by norm_num : (0:ℝ) ≤ (452694279069/3916883200:ℝ)) (by norm_num : (0:ℝ) ≤ (17793004781/244805200:ℝ)) (by norm_num : (0:ℝ) ≤ (105606784823/7833766400:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (7/8:ℝ) with hle6 | hge6
  · have hD := D_le (v := v) (s := (87/200:ℝ)) (w := (6/5:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (9/10:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/4:ℝ) := by linarith
    have hy : 0 ≤ (7/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (5019211/334080:ℝ)) (by norm_num : (0:ℝ) ≤ (38523823/668160:ℝ)) (by norm_num : (0:ℝ) ≤ (2874179/37120:ℝ)) (by norm_num : (0:ℝ) ≤ (872119/20880:ℝ)) (by norm_num : (0:ℝ) ≤ (37252151/5345280:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (15/16:ℝ) with hle7 | hge7
  · have hD := D_le (v := v) (s := (61/200:ℝ)) (w := (57/50:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (19/20:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (7/8:ℝ) := by linarith
    have hy : 0 ≤ (15/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (533632967/71208960:ℝ)) (by norm_num : (0:ℝ) ≤ (311716593/11868160:ℝ)) (by norm_num : (0:ℝ) ≤ (1534145503/47472640:ℝ)) (by norm_num : (0:ℝ) ≤ (2248123471/142417920:ℝ)) (by norm_num : (0:ℝ) ≤ (850668229/379781120:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (31/32:ℝ) with hle8 | hge8
  · have hD := D_le (v := v) (s := (43/200:ℝ)) (w := (11/10:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (39/40:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (15/16:ℝ) := by linarith
    have hy : 0 ≤ (31/32:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (450091261/183173120:ℝ)) (by norm_num : (0:ℝ) ≤ (8432115007/1007452160:ℝ)) (by norm_num : (0:ℝ) ≤ (40160973597/4029808640:ℝ)) (by norm_num : (0:ℝ) ≤ (18730117183/4029808640:ℝ)) (by norm_num : (0:ℝ) ≤ (19164490271/32238469120:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (63/64:ℝ) with hle9 | hge9
  · have hD := D_le (v := v) (s := (31/200:ℝ)) (w := (43/40:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (99/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (31/32:ℝ) := by linarith
    have hy : 0 ≤ (63/64:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (872378302667/1153145241600:ℝ)) (by norm_num : (0:ℝ) ≤ (598483700953/192190873600:ℝ)) (by norm_num : (0:ℝ) ≤ (3613312250443/768763494400:ℝ)) (by norm_num : (0:ℝ) ≤ (7112440851211/2306290483200:ℝ)) (by norm_num : (0:ℝ) ≤ (4558801783449/6150107955200:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  have hD := D_le (v := v) (s := (9/100:ℝ)) (w := (209/200:ℝ)) (by norm_num) (by norm_num) hu1
  have hL := lin_le (v := v) (c := (199/200:ℝ)) (by norm_num)
  have hx : 0 ≤ v ^ 2 - (63/64:ℝ) := by linarith
  have hy : 0 ≤ (1:ℝ) - v ^ 2 := by linarith
  have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (64828912669361/157000767897600:ℝ)) (by norm_num : (0:ℝ) ≤ (472534431379/102214041600:ℝ)) (by norm_num : (0:ℝ) ≤ (36053906483/3194188800:ℝ)) (by norm_num : (0:ℝ) ≤ (99246135341/9582566400:ℝ)) (by norm_num : (0:ℝ) ≤ (16707959/5094400:ℝ))
  generalize v ^ 2 = u at *
  generalize D v = d at *
  linarith

/-- The pointwise inequality at the node `9/10`. -/
theorem node2 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    F9 v + (191:ℝ) * D v - (506:ℝ) * v ^ 2 + (20493/50:ℝ) * v ≤ (717/2:ℝ) := by
  have hu0 : 0 ≤ v ^ 2 := sq_nonneg v
  have hu1 : v ^ 2 ≤ 1 := by nlinarith
  have hF : F9 v = 36 * v ^ 2 + 126 * (v ^ 2) ^ 2 + 84 * (v ^ 2) ^ 3 + 9 * (v ^ 2) ^ 4 := by unfold F9; ring
  rw [hF]
  rcases le_total (v ^ 2) (1/16:ℝ) with hle0 | hge0
  · have hD := D_le (v := v) (s := (197/200:ℝ)) (w := (141/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (7/40:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (0:ℝ) := by linarith
    have hy : 0 ≤ (1/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (5834672333/111108000:ℝ)) (by norm_num : (0:ℝ) ≤ (10913770977/64813000:ℝ)) (by norm_num : (0:ℝ) ≤ (196608953873/1037008000:ℝ)) (by norm_num : (0:ℝ) ≤ (2091921628393/24888192000:ℝ)) (by norm_num : (0:ℝ) ≤ (5487461763071/530948096000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/8:ℝ) with hle1 | hge1
  · have hD := D_le (v := v) (s := (19/20:ℝ)) (w := (279/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (61/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/16:ℝ) := by linarith
    have hy : 0 ≤ (1/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (197169155441831/13244866560000:ℝ)) (by norm_num : (0:ℝ) ≤ (79688512993103/1655608320000:ℝ)) (by norm_num : (0:ℝ) ≤ (10030064420413/183956480000:ℝ)) (by norm_num : (0:ℝ) ≤ (526649157253/21784320000:ℝ)) (by norm_num : (0:ℝ) ≤ (2398448683591/827804160000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/16:ℝ) with hle2 | hge2
  · have hD := D_le (v := v) (s := (23/25:ℝ)) (w := (277/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (79/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/8:ℝ) := by linarith
    have hy : 0 ≤ (3/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (4622019023931/1288471040000:ℝ)) (by norm_num : (0:ℝ) ≤ (7357899839737/644235520000:ℝ)) (by norm_num : (0:ℝ) ≤ (31236653100297/2576942080000:ℝ)) (by norm_num : (0:ℝ) ≤ (11098981757073/2576942080000:ℝ)) (by norm_num : (0:ℝ) ≤ (396288629771/20615536640000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/4:ℝ) with hle3 | hge3
  · have hD := D_le (v := v) (s := (177/200:ℝ)) (w := (11/8:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (47/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/16:ℝ) := by linarith
    have hy : 0 ≤ (1/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (60081594121/340746240000:ℝ)) (by norm_num : (0:ℝ) ≤ (137417764663/78087680000:ℝ)) (by norm_num : (0:ℝ) ≤ (138107787091/39043840000:ℝ)) (by norm_num : (0:ℝ) ≤ (36285479429/14641440000:ℝ)) (by norm_num : (0:ℝ) ≤ (2559082817/4880480000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (5/16:ℝ) with hle4 | hge4
  · have hD := D_le (v := v) (s := (17/20:ℝ)) (w := (34/25:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (53/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/4:ℝ) := by linarith
    have hy : 0 ≤ (5/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (1409996987/2450720000:ℝ)) (by norm_num : (0:ℝ) ≤ (12583697323/2450720000:ℝ)) (by norm_num : (0:ℝ) ≤ (219595841001/19605760000:ℝ)) (by norm_num : (0:ℝ) ≤ (363715399043/39211520000:ℝ)) (by norm_num : (0:ℝ) ≤ (1652760600547/627384320000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/8:ℝ) with hle5 | hge5
  · have hD := D_le (v := v) (s := (81/100:ℝ)) (w := (269/200:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (117/200:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (5/16:ℝ) := by linarith
    have hy : 0 ≤ (3/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (31619817491359/11602206720000:ℝ)) (by norm_num : (0:ℝ) ≤ (21163579811617/1450275840000:ℝ)) (by norm_num : (0:ℝ) ≤ (4287340459957/161141760000:ℝ)) (by norm_num : (0:ℝ) ≤ (7364393075873/362568960000:ℝ)) (by norm_num : (0:ℝ) ≤ (4041205811999/725137920000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (1/2:ℝ) with hle6 | hge6
  · have hD := D_le (v := v) (s := (3/4:ℝ)) (w := (53/40:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (33/50:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/8:ℝ) := by linarith
    have hy : 0 ≤ (1/2:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (2059444873/407040000:ℝ)) (by norm_num : (0:ℝ) ≤ (755632937/25440000:ℝ)) (by norm_num : (0:ℝ) ≤ (233989953/4240000:ℝ)) (by norm_num : (0:ℝ) ≤ (16421833/397500:ℝ)) (by norm_num : (0:ℝ) ≤ (8559979/795000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (3/4:ℝ) with hle7 | hge7
  · have hD := D_le (v := v) (s := (61/100:ℝ)) (w := (127/100:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (79/100:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (1/2:ℝ) := by linarith
    have hy : 0 ≤ (3/4:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (27861883507/3060065000:ℝ)) (by norm_num : (0:ℝ) ≤ (171678563403/3060065000:ℝ)) (by norm_num : (0:ℝ) ≤ (1188345742293/12240260000:ℝ)) (by norm_num : (0:ℝ) ≤ (742830945487/12240260000:ℝ)) (by norm_num : (0:ℝ) ≤ (1034572809099/97922080000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (7/8:ℝ) with hle8 | hge8
  · have hD := D_le (v := v) (s := (87/200:ℝ)) (w := (6/5:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (9/10:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (3/4:ℝ) := by linarith
    have hy : 0 ≤ (7/8:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (102448651/8352000:ℝ)) (by norm_num : (0:ℝ) ≤ (198548527/4176000:ℝ)) (by norm_num : (0:ℝ) ≤ (118117293/1856000:ℝ)) (by norm_num : (0:ℝ) ≤ (559496783/16704000:ℝ)) (by norm_num : (0:ℝ) ≤ (685609991/133632000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  rcases le_total (v ^ 2) (15/16:ℝ) with hle9 | hge9
  · have hD := D_le (v := v) (s := (61/200:ℝ)) (w := (57/50:ℝ)) (by norm_num) (by norm_num) hu1
    have hL := lin_le (v := v) (c := (19/20:ℝ)) (by norm_num)
    have hx : 0 ≤ v ^ 2 - (7/8:ℝ) := by linarith
    have hy : 0 ≤ (15/16:ℝ) - v ^ 2 := by linarith
    have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (10171903991/1780224000:ℝ)) (by norm_num : (0:ℝ) ≤ (5929368269/296704000:ℝ)) (by norm_num : (0:ℝ) ≤ (28666759639/1186816000:ℝ)) (by norm_num : (0:ℝ) ≤ (39818133703/3560448000:ℝ)) (by norm_num : (0:ℝ) ≤ (12335938877/9494528000:ℝ))
    generalize v ^ 2 = u at *
    generalize D v = d at *
    linarith
  have hD := D_le (v := v) (s := (7/40:ℝ)) (w := (217/200:ℝ)) (by norm_num) (by norm_num) hu1
  have hL := lin_le (v := v) (c := (197/200:ℝ)) (by norm_num)
  have hx : 0 ≤ v ^ 2 - (15/16:ℝ) := by linarith
  have hy : 0 ≤ (1:ℝ) - v ^ 2 := by linarith
  have hb := bern4 hx hy (by norm_num : (0:ℝ) ≤ (3161045190381/12256993280000:ℝ)) (by norm_num : (0:ℝ) ≤ (254586614133/95757760000:ℝ)) (by norm_num : (0:ℝ) ≤ (1805984127/374053750:ℝ)) (by norm_num : (0:ℝ) ≤ (4014592047/1496215000:ℝ)) (by norm_num : (0:ℝ) ≤ (218569221/854980000:ℝ))
  generalize v ^ 2 = u at *
  generalize D v = d at *
  linarith

theorem piece0 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced g) (hB : IsBoolean g)
    (hW : W1 g ≤ (1/2:ℝ)) (hl : (17/20:ℝ) ≤ ρ) (hr : ρ ≤ (7/8:ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have h0 : 0 ≤ ρ := le_trans (by norm_num) hl
  have h1 : ρ ≤ 1 := le_trans hr (by norm_num)
  have n0 := node_avg node0 (by norm_num) hB h0 h1
  have n1 := node_avg node1 (by norm_num) hB h0 h1
  have hp := corr_nonneg g h0
  have hs := sq_le hb h0 h1
  have hd := half_low hb (bool_bdd hB) h0 h1
  have hx : 0 ≤ ρ - (17/20:ℝ) := by linarith
  have hy : 0 ≤ (7/8:ℝ) - ρ := by linarith
  have hxy := mul_nonneg hx hy
  have hD : (45663/25000:ℝ) + (-869/1250:ℝ) * ρ ≤ D ρ := by
    have q1 : (4943/2500:ℝ) + (-2133/1250:ℝ) * ρ ≤ Real.sqrt (1 - ρ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    unfold D
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hW2 : W1 g * (ρ ^ 2 - ρ ^ 3) ≤ (1/2:ℝ) * (ρ ^ 2 - ρ ^ 3) :=
    mul_le_mul_of_nonneg_right hW (by nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 h1)])
  generalize expect (fun x => F9 (noiseOp ρ g x)) = X at *
  generalize expect (fun x => D (noiseOp ρ g x)) = Y at *
  generalize expect (fun x => noiseOp ρ g x ^ 2) = A at *
  generalize expect (fun x => g x * noiseOp ρ g x) = p at *
  generalize D ρ = d at *
  have k1 := mul_le_mul_of_nonneg_left n0 hy
  have k2 := mul_le_mul_of_nonneg_left n1 hx
  have k3 : 0 ≤ (((7/8:ℝ) - ρ) * (146:ℝ) + (ρ - (17/20:ℝ)) * (170:ℝ)) * (Y - ((45663/25000:ℝ) + (-869/1250:ℝ) * ρ)) :=
    mul_nonneg (add_nonneg (mul_nonneg hy (by norm_num)) (mul_nonneg hx (by norm_num))) (by linarith)
  have k4 : 0 ≤ (((7/8:ℝ) - ρ) * (478:ℝ) + (ρ - (17/20:ℝ)) * (489:ℝ)) *
      (ρ ^ 2 * p + (1/2:ℝ) * (ρ ^ 2 - ρ ^ 3) - A) :=
    mul_nonneg (add_nonneg (mul_nonneg hy (by norm_num)) (mul_nonneg hx (by norm_num))) (by linarith)
  have k5 : 0 ≤ (((7/8:ℝ) - ρ) * (69071/200:ℝ) + (ρ - (17/20:ℝ)) * (23961/64:ℝ) - (((7/8:ℝ) - ρ) * (478:ℝ) + (ρ - (17/20:ℝ)) * (489:ℝ)) * ρ ^ 2) * p := by
    refine mul_nonneg ?_ hp
    have t : 0 ≤ (0:ℝ) * ((ρ - (17/20:ℝ)) ^ 0 * ((7/8:ℝ) - ρ) ^ 3) + (1237/64000:ℝ) * ((ρ - (17/20:ℝ)) ^ 1 * ((7/8:ℝ) - ρ) ^ 2) + (39/2000:ℝ) * ((ρ - (17/20:ℝ)) ^ 2 * ((7/8:ℝ) - ρ) ^ 1) + (0:ℝ) * ((ρ - (17/20:ℝ)) ^ 3 * ((7/8:ℝ) - ρ) ^ 0) := by
      exact bern3 hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have k6 : 0 < (176940455369/1024000000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 0 * ((7/8:ℝ) - ρ) ^ 8) + (71736016639/51200000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 1 * ((7/8:ℝ) - ρ) ^ 7) + (204278551199/40960000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 2 * ((7/8:ℝ) - ρ) ^ 6) + (83377813561/8192000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 3 * ((7/8:ℝ) - ρ) ^ 5) + (34140345343/2621440000:ℝ) * ((ρ - (17/20:ℝ)) ^ 4 * ((7/8:ℝ) - ρ) ^ 4) + (70110414621/6553600000:ℝ) * ((ρ - (17/20:ℝ)) ^ 5 * ((7/8:ℝ) - ρ) ^ 3) + (721974649251/131072000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 6 * ((7/8:ℝ) - ρ) ^ 2) + (212994196111/131072000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 7 * ((7/8:ℝ) - ρ) ^ 1) + (88192158649/419430400000:ℝ) * ((ρ - (17/20:ℝ)) ^ 8 * ((7/8:ℝ) - ρ) ^ 0) := by
    exact bern8 hx hy (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold F9
  have K : (0:ℝ) < (1/40:ℝ) := by norm_num
  have fin : 0 < (1/40:ℝ) * (36 * ρ ^ 2 + 126 * ρ ^ 4 + 84 * ρ ^ 6 + 9 * ρ ^ 8 - X) := by
    linarith
  have := (mul_pos_iff_of_pos_left K).1 fin
  linarith

theorem piece1 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced g) (hB : IsBoolean g)
    (hW : W1 g ≤ (1/2:ℝ)) (hl : (7/8:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have h0 : 0 ≤ ρ := le_trans (by norm_num) hl
  have h1 : ρ ≤ 1 := le_trans hr (by norm_num)
  have n0 := node_avg node1 (by norm_num) hB h0 h1
  have n1 := node_avg node2 (by norm_num) hB h0 h1
  have hp := corr_nonneg g h0
  have hs := sq_le hb h0 h1
  have hd := half_low hb (bool_bdd hB) h0 h1
  have hx : 0 ≤ ρ - (7/8:ℝ) := by linarith
  have hy : 0 ≤ (9/10:ℝ) - ρ := by linarith
  have hxy := mul_nonneg hx hy
  have hD : (95841/50000:ℝ) + (-499/625:ℝ) * ρ ≤ D ρ := by
    have q1 : (43443/20000:ℝ) + (-4823/2500:ℝ) * ρ ≤ Real.sqrt (1 - ρ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    unfold D
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hW2 : W1 g * (ρ ^ 2 - ρ ^ 3) ≤ (1/2:ℝ) * (ρ ^ 2 - ρ ^ 3) :=
    mul_le_mul_of_nonneg_right hW (by nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 h1)])
  generalize expect (fun x => F9 (noiseOp ρ g x)) = X at *
  generalize expect (fun x => D (noiseOp ρ g x)) = Y at *
  generalize expect (fun x => noiseOp ρ g x ^ 2) = A at *
  generalize expect (fun x => g x * noiseOp ρ g x) = p at *
  generalize D ρ = d at *
  have k1 := mul_le_mul_of_nonneg_left n0 hy
  have k2 := mul_le_mul_of_nonneg_left n1 hx
  have k3 : 0 ≤ (((9/10:ℝ) - ρ) * (170:ℝ) + (ρ - (7/8:ℝ)) * (191:ℝ)) * (Y - ((95841/50000:ℝ) + (-499/625:ℝ) * ρ)) :=
    mul_nonneg (add_nonneg (mul_nonneg hy (by norm_num)) (mul_nonneg hx (by norm_num))) (by linarith)
  have k4 : 0 ≤ (((9/10:ℝ) - ρ) * (489:ℝ) + (ρ - (7/8:ℝ)) * (506:ℝ)) *
      (ρ ^ 2 * p + (1/2:ℝ) * (ρ ^ 2 - ρ ^ 3) - A) :=
    mul_nonneg (add_nonneg (mul_nonneg hy (by norm_num)) (mul_nonneg hx (by norm_num))) (by linarith)
  have k5 : 0 ≤ (((9/10:ℝ) - ρ) * (23961/64:ℝ) + (ρ - (7/8:ℝ)) * (20493/50:ℝ) - (((9/10:ℝ) - ρ) * (489:ℝ) + (ρ - (7/8:ℝ)) * (506:ℝ)) * ρ ^ 2) * p := by
    refine mul_nonneg ?_ hp
    have t : 0 ≤ (0:ℝ) * ((ρ - (7/8:ℝ)) ^ 0 * ((9/10:ℝ) - ρ) ^ 3) + (53/2000:ℝ) * ((ρ - (7/8:ℝ)) ^ 1 * ((9/10:ℝ) - ρ) ^ 2) + (1713/64000:ℝ) * ((ρ - (7/8:ℝ)) ^ 2 * ((9/10:ℝ) - ρ) ^ 1) + (0:ℝ) * ((ρ - (7/8:ℝ)) ^ 3 * ((9/10:ℝ) - ρ) ^ 0) := by
      exact bern3 hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have k6 : 0 < (88192158649/419430400000:ℝ) * ((ρ - (7/8:ℝ)) ^ 0 * ((9/10:ℝ) - ρ) ^ 8) + (111721701383/65536000000:ℝ) * ((ρ - (7/8:ℝ)) ^ 1 * ((9/10:ℝ) - ρ) ^ 7) + (198811702791/32768000000:ℝ) * ((ρ - (7/8:ℝ)) ^ 2 * ((9/10:ℝ) - ρ) ^ 6) + (50708325949/4096000000:ℝ) * ((ρ - (7/8:ℝ)) ^ 3 * ((9/10:ℝ) - ρ) ^ 5) + (12974674467/819200000:ℝ) * ((ρ - (7/8:ℝ)) ^ 4 * ((9/10:ℝ) - ρ) ^ 4) + (3329897037/256000000:ℝ) * ((ρ - (7/8:ℝ)) ^ 5 * ((9/10:ℝ) - ρ) ^ 3) + (4285285971/640000000:ℝ) * ((ρ - (7/8:ℝ)) ^ 6 * ((9/10:ℝ) - ρ) ^ 2) + (789942127/400000000:ℝ) * ((ρ - (7/8:ℝ)) ^ 7 * ((9/10:ℝ) - ρ) ^ 1) + (1021850889/4000000000:ℝ) * ((ρ - (7/8:ℝ)) ^ 8 * ((9/10:ℝ) - ρ) ^ 0) := by
    exact bern8 hx hy (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold F9
  have K : (0:ℝ) < (1/40:ℝ) := by norm_num
  have fin : 0 < (1/40:ℝ) * (36 * ρ ^ 2 + 126 * ρ ^ 4 + 84 * ρ ^ 6 + 9 * ρ ^ 8 - X) := by
    linarith
  have := (mul_pos_iff_of_pos_left K).1 fin
  linarith

end OneNode

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 17 / 20 ≤ ρ → ρ ≤ 9 / 10 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hb hB _ _ hW hl hr
  rcases le_total ρ (7/8:ℝ) with h | hl
  · exact OneNode.piece0 hb hB hW hl h
  exact OneNode.piece1 hb hB hW hl hr
