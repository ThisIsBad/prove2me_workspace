import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure
import Theorems.Thm_SymQStab_Nine_intervalInterpolation
import Theorems.Thm_SymQStab_Nine_intervalInterpolationMid
import Theorems.Thm_SymQStab_Nine_f9IffSq9
import Theorems.Thm_SymQStab_Nine_f9StrictIffSq9

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)


set_option autoImplicit false

namespace Lift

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


theorem fc_empty' {N : ℕ} {g : (Fin N → Bool) → ℝ} (hb : IsBalanced g) : fc g ∅ = 0 := by
  unfold fc expect chi
  have : ∑ x, g x = 0 := hb
  simp [this]

theorem Sq_neg (q t : ℝ) : Sq q (-t) = Sq q t := by
  unfold Sq
  rw [show (1 + -t) / 2 = (1 - t) / 2 by ring, show (1 - -t) / 2 = (1 + t) / 2 by ring, add_comm]

theorem continuous_Sq {q : ℝ} (hq : 0 ≤ q) : Continuous (Sq q) := by
  unfold Sq
  exact ((continuous_const.add continuous_id).div_const 2).rpow_const (fun _ => Or.inr hq) |>.add
    (((continuous_const.sub continuous_id).div_const 2).rpow_const (fun _ => Or.inr hq))

theorem expect_abs_rho {N : ℕ} (Φ : ℝ → ℝ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ) :
    expect (fun x => Φ (noiseOp ρ f x)) = expect (fun x => Φ (noiseOp |ρ| f x)) := by
  rcases abs_cases ρ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h]
    have e : (fun x => Φ (noiseOp (-ρ) f x)) = fun x => Φ (noiseOp ρ f (fun i => !x i)) :=
      funext fun x => by rw [noiseOp_neg_rho]
    rw [e, expect_comp_not (fun x => Φ (noiseOp ρ f x))]

theorem noiseOp_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsDictator f) (ρ : ℝ)
    (x : Fin N → Bool) : noiseOp ρ f x = ρ ∨ noiseOp ρ f x = -ρ := by
  obtain ⟨i, h | h⟩ := hf
  · have e : f = chi {i} := funext fun y => by rw [h y]; simp [chi]
    rw [e, noiseOp_chi]
    cases hx : x i <;> simp [chi, hx]
  · have e : f = fun y => (-1) * chi {i} y := funext fun y => by
      rw [h y]; cases hy : y i <;> simp [chi, hy]
    rw [e, noiseOp_smul, noiseOp_chi]
    cases hx : x i <;> simp [chi, hx]

/-- The noise operator as a polynomial in the correlation. -/
noncomputable def tp {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : Polynomial ℝ :=
  ∑ S : Finset (Fin N), Polynomial.C (fc f S * chi S x) * Polynomial.X ^ S.card

theorem tp_eval {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) (r : ℝ) :
    (tp f x).eval r = noiseOp r f x := by
  rw [noiseOp_walsh, tp, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp; ring

theorem continuous_noise {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    Continuous (fun r => noiseOp r f x) := by
  have : (fun r => noiseOp r f x) = fun r => (tp f x).eval r := funext fun r => (tp_eval f x r).symm
  rw [this]; exact (tp f x).continuous

noncomputable def fp (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C 36 * p ^ 2 + Polynomial.C 126 * p ^ 4 + Polynomial.C 84 * p ^ 6
    + Polynomial.C 9 * p ^ 8

theorem fp_eval (p : Polynomial ℝ) (r : ℝ) : (fp p).eval r = F9 (p.eval r) := by
  simp [fp, F9]

/-- The gap at `q = 9` as a polynomial in the correlation. -/
noncomputable def gap {N : ℕ} (f : (Fin N → Bool) → ℝ) : Polynomial ℝ :=
  fp Polynomial.X - Polynomial.C (1 / 2 ^ N) * ∑ x, fp (tp f x)

theorem gap_eval {N : ℕ} (f : (Fin N → Bool) → ℝ) (r : ℝ) :
    (gap f).eval r = F9 r - expect (fun x => F9 (noiseOp r f x)) := by
  unfold gap expect
  rw [Polynomial.eval_sub, fp_eval, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finset_sum]
  simp_rw [fp_eval, tp_eval]
  ring

theorem F9_le {t : ℝ} (ht : |t| ≤ 1) : F9 t ≤ 36 * t ^ 2 + 219 * t ^ 4 := by
  have h2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
  have h0 := sq_nonneg t
  have h4 : t ^ 6 ≤ t ^ 4 := by
    have := mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 h2)
    nlinarith
  have h8 : t ^ 8 ≤ t ^ 4 := by
    have := mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h2)
    nlinarith
  unfold F9; linarith

theorem abs_noise_le {N : ℕ} {f : (Fin N → Bool) → ℝ} (hb : IsBalanced f) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) (x : Fin N → Bool) :
    |noiseOp r f x| ≤ r * ∑ S : Finset (Fin N), |fc f S| := by
  rw [noiseOp_walsh, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  have hc : |chi S x| = 1 := by
    unfold chi
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs <;> simp
  rw [abs_mul, abs_mul, hc, mul_one, abs_of_nonneg (pow_nonneg h0 _)]
  by_cases hS : S = ∅
  · subst hS; rw [fc_empty' hb]; simp
  · have hcard : S.card ≠ 0 := by simpa [Finset.card_eq_zero] using hS
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one h0 h1 hcard) (abs_nonneg _)

theorem second_moment {N : ℕ} {f : (Fin N → Bool) → ℝ} (hb : IsBalanced f) (hB : IsBoolean f)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    (4 * (1 / 4 - expect (fun x => noiseOp (1 / 2) f x ^ 2))) * r ^ 2 ≤
      r ^ 2 - expect (fun x => noiseOp r f x ^ 2) := by
  have hE : ∑ S : Finset (Fin N), fc f S ^ 2 = 1 := by
    have e := plancherel f f
    have e2 : expect (fun x => f x * f x) = 1 := by
      rw [← expect_const (N := N) 1]
      refine expect_congr fun x => ?_
      rcases hB x with h | h <;> rw [h] <;> norm_num
    rw [e2] at e
    rw [e]; exact Finset.sum_congr rfl fun S _ => by ring
  rw [expect_sq_noiseOp, expect_sq_noiseOp]
  have key : ∑ S : Finset (Fin N), r ^ (2 * S.card) * fc f S ^ 2 ≤
      ∑ S : Finset (Fin N), 4 * r ^ 2 * ((1 / 2 : ℝ) ^ (2 * S.card) * fc f S ^ 2) := by
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; rw [fc_empty' hb]; simp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa [Finset.card_eq_zero] using hS :
        S.card ≠ 0)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hk, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_add]
      have := pow_le_pow_left₀ h0 h1 (2 * k)
      have := mul_le_mul_of_nonneg_right this (sq_nonneg r)
      linarith
  rw [← Finset.mul_sum] at key
  nlinarith

theorem gap_ne_zero {N : ℕ} {f : (Fin N → Bool) → ℝ} (hb : IsBalanced f) (hB : IsBoolean f)
    (hd : ¬ IsDictator f) : gap f ≠ 0 := by
  intro hz
  have hs := SymQStab.Nine.intervalInterpolationMid N f (1 / 2) hb hB hd (by norm_num) (by norm_num)
    2 le_rfl (by norm_num)
  have hq : ∀ t : ℝ, Sq 2 t = 1 / 2 + 1 / 2 * t ^ 2 := by
    intro t; unfold Sq
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; push_cast; ring
  simp only [hq] at hs
  rw [expect_add, expect_const, expect_smul] at hs
  set c := 4 * (1 / 4 - expect (fun x => noiseOp (1 / 2) f x ^ 2)) with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set L := ∑ S : Finset (Fin N), |fc f S|
  have hL : 0 ≤ L := Finset.sum_nonneg fun S _ => abs_nonneg _
  have hbad : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → 36 * c ≤ 219 * L ^ 4 * r ^ 2 := by
    intro r h0 h1
    have hr1 : r ≤ 1 := by linarith
    have hg := gap_eval f r
    rw [hz, Polynomial.eval_zero] at hg
    have h2 := second_moment hb hB h0.le h1
    rw [← hc] at h2
    have h3 : expect (fun x => F9 (noiseOp r f x)) ≤
        36 * expect (fun x => noiseOp r f x ^ 2) + 219 * (r * L) ^ 4 := by
      rw [← expect_smul, ← expect_const (N := N) (219 * (r * L) ^ 4), ← expect_add]
      refine expect_mono fun x => ?_
      have ha := abs_noiseOp_le_one (by rw [abs_of_nonneg h0.le]; exact hr1)
        (fun y => by rcases hB y with h | h <;> rw [h] <;> norm_num) x (g := f)
      have h5 := F9_le ha
      have h6 := pow_le_pow_left₀ (abs_nonneg _) (abs_noise_le hb h0.le hr1 x) 4
      rw [(by decide : Even 4).pow_abs] at h6
      linarith
    have h4 : 36 * r ^ 2 ≤ F9 r := by
      unfold F9
      have : 0 ≤ 126 * r ^ 4 + 84 * r ^ 6 + 9 * r ^ 8 := by positivity
      linarith
    have h7 : (36 * c) * r ^ 2 ≤ (219 * L ^ 4 * r ^ 2) * r ^ 2 := by
      have : (r * L) ^ 4 = L ^ 4 * r ^ 2 * r ^ 2 := by ring
      rw [this] at h3
      linarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  have hM : 0 < 219 * L ^ 4 + 144 * c := by positivity
  set r := Real.sqrt (36 * c / (219 * L ^ 4 + 144 * c))
  have hr2 : r ^ 2 = 36 * c / (219 * L ^ 4 + 144 * c) := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr1 : r ≤ 1 / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [hr2, div_le_iff₀ hM]
    have : 0 ≤ L ^ 4 := by positivity
    linarith
  have h := hbad r hr0 hr1
  have e : r ^ 2 * (219 * L ^ 4 + 144 * c) = 36 * c := by rw [hr2]; exact div_mul_cancel₀ _ hM.ne'
  have : 0 < r ^ 2 * (144 * c) := by positivity
  linarith

theorem lift_nonneg
    (h9 : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ), IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => Sq 9 (noiseOp ρ f x)) ≤ Sq 9 |ρ|)
    {N : ℕ} {f : (Fin N → Bool) → ℝ} (hb : IsBalanced f) (hB : IsBoolean f) (hd : ¬ IsDictator f)
    {q : ℝ} (h1 : 1 < q) (hq : q ≤ 9) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    expect (fun x => Sq q (noiseOp r f x)) ≤ Sq q r := by
  have hq0 : 0 ≤ q := by linarith
  have hclosed : IsClosed {r : ℝ | expect (fun x => Sq q (noiseOp r f x)) ≤ Sq q r} := by
    refine isClosed_le ?_ (continuous_Sq hq0)
    unfold expect
    exact (continuous_finset_sum _ fun x _ => (continuous_Sq hq0).comp (continuous_noise f x)).div_const _
  have hne := gap_ne_zero hb hB hd
  have hdense : Dense {r : ℝ | (gap f).eval r ≠ 0} := by
    have hfin : ({r : ℝ | (gap f).eval r = 0}).Finite :=
      Polynomial.finite_setOf_isRoot hne
    have := hfin.countable.dense_compl ℝ
    exact this
  have hsub : Set.Ioo (0 : ℝ) 1 ∩ {r : ℝ | (gap f).eval r ≠ 0} ⊆
      {r : ℝ | expect (fun x => Sq q (noiseOp r f x)) ≤ Sq q r} := by
    rintro r ⟨⟨h0, h2⟩, h3⟩
    have habs : |r| = r := abs_of_pos h0
    have a := (SymQStab.Nine.f9IffSq9 N f r).2 (h9 N f r hb hB (by rw [habs]; exact h2.le))
    rw [habs] at a
    have b : expect (fun x => F9 (noiseOp r f x)) < F9 r := by
      refine lt_of_le_of_ne a fun h => h3 ?_
      rw [gap_eval, h, sub_self]
    exact (SymQStab.Nine.intervalInterpolation N f r hb hB hd h0 h2
      ((SymQStab.Nine.f9StrictIffSq9 N f r).1 b) q h1 hq).le
  have h4 : Set.Ioo (0 : ℝ) 1 ⊆ {r : ℝ | expect (fun x => Sq q (noiseOp r f x)) ≤ Sq q r} :=
    (hdense.open_subset_closure_inter isOpen_Ioo).trans (hclosed.closure_subset_iff.2 hsub)
  have h5 := hclosed.closure_subset_iff.2 h4
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at h5
  exact h5 hr

end Lift

theorem solution :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => Sq 9 (noiseOp ρ f x)) ≤ Sq 9 |ρ|) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|) := by
  intro h9 N f ρ q hb hB hρ h1 hq
  rw [Lift.expect_abs_rho (Sq q) f ρ]
  rcases h1.eq_or_lt with h | h
  · subst h
    have e : ∀ t : ℝ, Sq 1 t = 1 := by intro t; unfold Sq; rw [Real.rpow_one, Real.rpow_one]; ring
    simp only [e]
    exact (Lift.expect_const 1).le
  · by_cases hd : IsDictator f
    · have e : (fun x => Sq q (noiseOp |ρ| f x)) = fun _ => Sq q |ρ| := by
        funext x
        rcases Lift.noiseOp_dictator hd |ρ| x with h | h <;> rw [h]
        exact Lift.Sq_neg _ _
      rw [e]; exact (Lift.expect_const _).le
    · exact Lift.lift_nonneg h9 hb hB hd h hq ⟨abs_nonneg _, hρ⟩
