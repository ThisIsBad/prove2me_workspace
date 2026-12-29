import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure
import Definitions.Def_YuHalf_Cert_Theorem91
import Theorems.Thm_SymQStab_Half_fullBounded

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1 fc)

set_option autoImplicit false
set_option linter.all false

namespace LevelOneCapAux

open Finset MeasureTheory

universe u v

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `±1` value of a Boolean coordinate. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform expectation over the cube `ι → Bool`. -/
noncomputable def E (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ Fintype.card ι

/-- The Rademacher sum `Σ_i b_i x_i`. -/
def radSum (b : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ i, b i * sgn (x i)

/-- Power sums `Σ_i b_i^p`. -/
def pow_sum (b : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ i, b i ^ p

theorem E_add (f g : (ι → Bool) → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp only [E, Finset.sum_add_distrib, add_div]

theorem E_smul (c : ℝ) (f : (ι → Bool) → ℝ) : E (fun x => c * f x) = c * E f := by
  simp only [E, ← Finset.mul_sum, mul_div_assoc]

theorem card_cube : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]

theorem E_const (c : ℝ) : E (fun _ : ι → Bool => c) = c := by
  rw [E, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ c (pow_ne_zero _ two_ne_zero)

theorem E_mono {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem E_sum {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) :
    E (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, E (F a) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

theorem E_sub (f g : (ι → Bool) → ℝ) : E (fun x => f x - g x) = E f - E g := by
  simp only [E, Finset.sum_sub_distrib, sub_div]

theorem E_neg (f : (ι → Bool) → ℝ) : E (fun x => -f x) = -E f := by
  simp only [E, Finset.sum_neg_distrib, neg_div]

end Cube

namespace HC

section Split

variable {α : Type u}

def ocons (c : Bool) (x : α → Bool) : Option α → Bool := fun o => Option.elim o c x

@[simp] lemma ocons_none (c : Bool) (x : α → Bool) : ocons c x none = c := rfl

@[simp] lemma ocons_some (c : Bool) (x : α → Bool) (i : α) : ocons c x (some i) = x i := rfl

def optCube : (Option α → Bool) ≃ Bool × (α → Bool) where
  toFun y := (y none, fun i => y (some i))
  invFun p := ocons p.1 p.2
  left_inv y := by funext o; cases o <;> rfl
  right_inv _ := rfl

variable [Fintype α] [DecidableEq α]

lemma sum_cube_option (F : (Option α → Bool) → ℝ) :
    ∑ y, F y = ∑ x, F (ocons true x) + ∑ x, F (ocons false x) := by
  rw [← Equiv.sum_comp (optCube (α := α)).symm F, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma E_option (F : (Option α → Bool) → ℝ) :
    E F = (E (fun x => F (ocons true x)) + E (fun x => F (ocons false x))) / 2 := by
  unfold E
  rw [sum_cube_option, Fintype.card_option, pow_succ]
  field_simp

variable {β : Type v} [Fintype β] [DecidableEq β]

lemma E_comp_equiv (e : α ≃ β) (g : (β → Bool) → ℝ) :
    E (fun x : α → Bool => g (x ∘ e.symm)) = E g := by
  unfold E
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun x => rfl)

lemma E_of_isEmpty [IsEmpty α] (g : (α → Bool) → ℝ) (x : α → Bool) : E g = g x := by
  unfold E
  rw [Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

end Split

theorem cube_induction {P : ∀ (α : Type u) [Fintype α] [DecidableEq α], Prop}
    (of_equiv : ∀ (α β : Type u) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      α ≃ β → P α → P β)
    (h_empty : ∀ (α : Type u) [Fintype α] [DecidableEq α] [IsEmpty α], P α)
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α], P α → P (Option α))
    (α : Type u) [Fintype α] [DecidableEq α] : P α := by
  have key : ∀ (γ : Type u) [Finite γ], ∀ [Fintype γ] [DecidableEq γ], P γ := by
    intro γ _
    refine Finite.induction_empty_option
      (P := fun γ => ∀ [Fintype γ] [DecidableEq γ], P γ) ?_ ?_ ?_ γ
    · intro α β e hα _ _
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      let _ : DecidableEq α := Classical.decEq α
      exact of_equiv α β e hα
    · intro _ _
      exact h_empty PEmpty
    · intro α _ hα _ _
      let _ : DecidableEq α := Classical.decEq α
      convert h_option α hα
  exact key α

section Ineq

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma E_nonneg_of {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ E f := by
  have := E_mono (f := fun _ => (0 : ℝ)) (g := f) hf
  rwa [E_const] at this

lemma E_half_add (f g : (α → Bool) → ℝ) : (E f + E g) / 2 = E (fun x => (f x + g x) / 2) := by
  have h1 := E_smul (1 / 2) (fun x => f x + g x)
  rw [E_add] at h1
  rw [show (fun x => (f x + g x) / 2) = (fun x => 1 / 2 * (f x + g x)) from
    funext fun x => by ring, h1]
  ring

end Ineq

section Rad

variable {α : Type u} [Fintype α]

lemma radSum_ocons (b : Option α → ℝ) (c : Bool) (x : α → Bool) :
    radSum b (ocons c x) = radSum (fun i => b (some i)) x + b none * sgn c := by
  simp only [radSum, Fintype.sum_option, ocons_none, ocons_some]
  ring

variable {β : Type*} [Fintype β]

lemma radSum_comp_equiv (e : α ≃ β) (b : β → ℝ) (x : α → Bool) :
    radSum (b ∘ e) x = radSum b (x ∘ e.symm) := by
  unfold radSum
  rw [← Equiv.sum_comp e (fun j => b j * sgn ((x ∘ e.symm) j))]
  simp

end Rad

end HC


/-! ## Part 1: Rational Constant `a₀ = √(2/π) < 399/500 = κ` -/

/-- `a₀ = √(2 / π)`. -/
noncomputable def a0 : ℝ := Real.sqrt (2 / Real.pi)

/-- `κ = 399 / 500`. -/
noncomputable def kappa : ℝ := 399 / 500

lemma a0_pos : 0 < a0 := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)

/-- `a₀ = √(2/π) < 399/500 = κ` (since `π > 3.1415` implies `κ² π > 2`). -/
theorem a0_lt_kappa : a0 < kappa := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  unfold a0 kappa
  rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
  nlinarith

lemma a0_le_kappa : a0 ≤ kappa := a0_lt_kappa.le

lemma a0_mul_sqrt_pi_div_two : a0 * Real.sqrt (Real.pi / 2) = 1 := by
  unfold a0
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
    show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]

/-! ## Part 2: Stein Integral Family `steinI k x` and Stein's `C²` Equation -/

/-- `steinI k x = ∫_0^∞ t^k exp(-x t - t² / 2) dt`. -/
noncomputable def steinI (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-x * t - t ^ 2 / 2)

/-- Dominating bound: for `t ≥ 0` and `x ≥ -1/4`,
`t^k exp(-x t - t²/2) ≤ (4^k k! exp 1) exp(-t/2)`. -/
lemma steinI_dom_bound (k : ℕ) {x t : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) (ht : 0 ≤ t) :
    t ^ k * Real.exp (-x * t - t ^ 2 / 2) ≤
      (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * t) := by
  have hpow : (t / 4) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (t / 4) :=
    Real.pow_div_factorial_le_exp (t / 4) (by linarith) k
  have htk : t ^ k ≤ 4 ^ k * (Nat.factorial k : ℝ) * Real.exp (t / 4) := by
    have h1 : (t / 4) ^ k ≤ Real.exp (t / 4) * (Nat.factorial k : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k))).mp hpow
    rw [div_pow] at h1
    have h2 : t ^ k ≤ Real.exp (t / 4) * (Nat.factorial k : ℝ) * 4 ^ k :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)).mp h1
    linarith
  have hexp_le : Real.exp (t / 4) * Real.exp (-x * t - t ^ 2 / 2) ≤
      Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (t - 1) ^ 2 / 2 := by positivity
    nlinarith
  calc t ^ k * Real.exp (-x * t - t ^ 2 / 2)
      ≤ (4 ^ k * (Nat.factorial k : ℝ) * Real.exp (t / 4)) * Real.exp (-x * t - t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right htk (Real.exp_nonneg _)
    _ = 4 ^ k * (Nat.factorial k : ℝ) * (Real.exp (t / 4) * Real.exp (-x * t - t ^ 2 / 2)) := by ring
    _ ≤ 4 ^ k * (Nat.factorial k : ℝ) * (Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * t) := by ring

lemma integrableOn_steinI (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-x * t - t ^ 2 / 2)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) *
      Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 k) (Real.exp_nonneg _))]
    exact steinI_dom_bound k hx ht0

lemma steinI_nonneg (k : ℕ) (x : ℝ) : 0 ≤ steinI k x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (pow_nonneg (le_of_lt ht) k) (Real.exp_nonneg _)

/-- `steinI 0 0 = √(π / 2)`. -/
lemma steinI_zero_zero : steinI 0 0 = Real.sqrt (Real.pi / 2) := by
  unfold steinI
  have hrew : (fun t : ℝ => t ^ 0 * Real.exp (-(0 : ℝ) * t - t ^ 2 / 2)) =
      fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    funext t; simp [div_eq_mul_inv]; ring_nf
  rw [hrew, integral_gaussian_Ioi (1 / 2 : ℝ)]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    show Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
      congr 1; ring]

/-- Tendsto zero at `+∞` for `t^k exp(-x t - t²/2)` when `x ≥ -1/4`. -/
lemma tendsto_steinI_integrand (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    Filter.Tendsto (fun t : ℝ => t ^ k * Real.exp (-x * t - t ^ 2 / 2)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun t ht =>
      mul_nonneg (pow_nonneg ht k) (Real.exp_nonneg _)⟩)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht => steinI_dom_bound k hx ht⟩) ?_
  have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id)
  simpa using h0.const_mul (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1)

/-- IBP recurrence: `steinI 1 x = 1 - x * steinI 0 x` for `x ≥ -1/4`. -/
lemma steinI_one_eq {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    steinI 1 x = 1 - x * steinI 0 x := by
  let F : ℝ → ℝ := fun t => Real.exp (-x * t - t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t => (-x * (t ^ 0 * Real.exp (-x * t - t ^ 2 / 2))) -
      (t ^ 1 * Real.exp (-x * t - t ^ 2 / 2))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -x * u - u ^ 2 / 2) (-x - t) t := by
      have ha : HasDerivAt (fun u : ℝ => -x * u) (-x) t := by
        simpa using (hasDerivAt_id' t).const_mul (-x)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        refine (((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_; ring
      exact ha.sub hb
    refine (h1.exp).congr_deriv ?_
    dsimp [F']; ring
  have hint : IntegrableOn F' (Set.Ioi 0) :=
    ((integrableOn_steinI 0 hx).const_mul (-x)).sub (integrableOn_steinI 1 hx)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa [F] using tendsto_steinI_integrand 0 hx
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := F') (a := 0) (m := 0)
    (hderiv 0 (Set.mem_Ici.mpr (le_refl 0))).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (Set.mem_Ici.mpr (le_of_lt ht))) hint htend
  have hF0 : F 0 = 1 := by simp [F]
  rw [hF0, zero_sub] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t = -x * steinI 0 x - steinI 1 x := by
    dsimp [F', steinI]
    rw [integral_sub ((integrableOn_steinI 0 hx).const_mul (-x)) (integrableOn_steinI 1 hx),
      integral_const_mul]
  linarith

/-- IBP recurrence: `steinI (k + 2) x = (k + 1) * steinI k x - x * steinI (k + 1) x` for `x ≥ -1/4`. -/
lemma steinI_add_two_eq (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    steinI (k + 2) x = ((k + 1 : ℕ) : ℝ) * steinI k x - x * steinI (k + 1) x := by
  let F : ℝ → ℝ := fun t => t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t =>
    (((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2)) -
      x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) -
    t ^ (k + 2) * Real.exp (-x * t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have hpow : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-x * u - u ^ 2 / 2))
        (Real.exp (-x * t - t ^ 2 / 2) * (-x - t)) t := by
      have ha : HasDerivAt (fun u : ℝ => -x * u) (-x) t := by
        simpa using (hasDerivAt_id' t).const_mul (-x)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        refine (((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_; ring
      exact (ha.sub hb).exp
    refine (hpow.mul hexp).congr_deriv ?_
    dsimp [F']; rw [pow_succ _ (k + 1)]; ring
  have hint : IntegrableOn F' (Set.Ioi 0) :=
    (((integrableOn_steinI k hx).const_mul ((k + 1 : ℕ) : ℝ)).sub
      ((integrableOn_steinI (k + 1) hx).const_mul x)).sub (integrableOn_steinI (k + 2) hx)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := tendsto_steinI_integrand (k + 1) hx
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := F') (a := 0) (m := 0)
    (hderiv 0 (Set.mem_Ici.mpr (le_refl 0))).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (Set.mem_Ici.mpr (le_of_lt ht))) hint htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
      ((k + 1 : ℕ) : ℝ) * steinI k x - x * steinI (k + 1) x - steinI (k + 2) x := by
    have h1 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) :=
      (integrableOn_steinI k hx).const_mul _
    have h2 : IntegrableOn (fun t : ℝ => x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) :=
      (integrableOn_steinI (k + 1) hx).const_mul _
    have h12 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2)) -
        x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) := h1.sub h2
    dsimp [F', steinI]
    rw [integral_sub h12 (integrableOn_steinI (k + 2) hx), integral_sub h1 h2,
      integral_const_mul, integral_const_mul]
  linarith

lemma steinI_one_zero : steinI 1 0 = 1 := by
  have := steinI_one_eq (x := 0) (by norm_num); linarith

lemma steinI_two_zero : steinI 2 0 = Real.sqrt (Real.pi / 2) := by
  have h := steinI_add_two_eq 0 (x := 0) (by norm_num)
  rw [steinI_zero_zero] at h
  simp only [zero_add, Nat.cast_one, one_mul, zero_mul, sub_zero] at h
  exact h

/-- Differentiation under the integral sign: `(steinI k)'(x) = -steinI (k + 1) x` for `x > -1/8`. -/
lemma hasDerivAt_steinI (k : ℕ) {x : ℝ} (hx : -(1 / 8 : ℝ) < x) :
    HasDerivAt (steinI k) (-steinI (k + 1) x) x := by
  let F : ℝ → ℝ → ℝ := fun y t => t ^ k * Real.exp (-y * t - t ^ 2 / 2)
  let F' : ℝ → ℝ → ℝ := fun y t => -(t ^ (k + 1) * Real.exp (-y * t - t ^ 2 / 2))
  let bound : ℝ → ℝ := fun t => (4 ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) * Real.exp 1) *
      Real.exp (-(1 / 2 : ℝ) * t)
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hball_ge : ∀ y ∈ Metric.ball x (1 / 8), -(1 / 4 : ℝ) ≤ y := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := F) (F' := F') (x₀ := x) (s := Metric.ball x (1 / 8)) (bound := bound)
    (Metric.ball_mem_nhds x hε)
    (Filter.Eventually.of_forall fun y =>
      ((continuous_pow k).mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).aestronglyMeasurable)
    (integrableOn_steinI k (by linarith))
    (((continuous_pow (k + 1)).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      have ht0 : 0 ≤ t := le_of_lt ht
      dsimp [F', bound]
      rw [abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg ht0 (k + 1)) (Real.exp_nonneg _))]
      exact steinI_dom_bound (k + 1) (hball_ge y hy) ht0)
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _)
    (Filter.Eventually.of_forall fun t y _ => by
      dsimp [F, F']
      have hlin : HasDerivAt (fun u : ℝ => -u * t - t ^ 2 / 2) (-t) y := by
        refine (((hasDerivAt_id' y).neg.mul_const t).sub_const (t ^ 2 / 2)).congr_deriv ?_; ring
      refine ((hlin.exp).const_mul (t ^ k)).congr_deriv ?_
      rw [pow_succ]; ring)
  have heq : ∫ t in Set.Ioi (0 : ℝ), F' x t = -steinI (k + 1) x := by
    dsimp [F', steinI]; exact integral_neg _
  rw [heq] at h
  exact h.2

/-- Stein solution `s(x)` (odd on `ℝ`), `s'(x)`, `g(x) = s'(x) - |x|` (even, `C²`), `g'(x)`, `g''(x)`. -/
noncomputable def steinS (x : ℝ) : ℝ :=
  if 0 ≤ x then a0 * steinI 0 x - 1 else -(a0 * steinI 0 (-x) - 1)

noncomputable def steinS' (x : ℝ) : ℝ := -a0 * steinI 1 |x|

noncomputable def steinG (x : ℝ) : ℝ := -a0 * steinI 1 |x| - |x|

noncomputable def steinG' (x : ℝ) : ℝ :=
  if 0 ≤ x then a0 * steinI 2 x - 1 else -(a0 * steinI 2 (-x) - 1)

noncomputable def steinG'' (x : ℝ) : ℝ := -a0 * steinI 3 |x|

lemma steinS_zero : steinS 0 = 0 := by
  simp only [steinS, le_refl, ↓reduceIte, steinI_zero_zero, a0_mul_sqrt_pi_div_two, sub_self]

lemma steinG'_zero : steinG' 0 = 0 := by
  simp only [steinG', le_refl, ↓reduceIte, steinI_two_zero, a0_mul_sqrt_pi_div_two, sub_self]

lemma steinS_neg (x : ℝ) : steinS (-x) = -steinS x := by
  unfold steinS
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [if_pos (by linarith), if_neg (by linarith), neg_neg]
  · simp only [neg_zero, le_refl, ↓reduceIte, steinI_zero_zero, a0_mul_sqrt_pi_div_two, sub_self, neg_zero]
  · rw [if_neg (by linarith), if_pos hx.le, neg_neg]

lemma steinG_neg (x : ℝ) : steinG (-x) = steinG x := by simp [steinG]

lemma steinS'_eq (x : ℝ) : steinS' x = |x| + steinG x := by unfold steinS' steinG; ring

/-- Stein's equation everywhere on `ℝ`: `s'(x) - x s(x) = |x| - a₀`. -/
theorem stein_eq (x : ℝ) : steinS' x - x * steinS x = |x| - a0 := by
  unfold steinS' steinS
  split_ifs with hx
  · rw [abs_of_nonneg hx, steinI_one_eq (by linarith)]; ring
  · push Not at hx
    rw [abs_of_neg hx, steinI_one_eq (by linarith)]; ring

/-- Helper: glue left and right derivatives at `0`. -/
lemma hasDerivAt_zero_of_Iic_Ici {f : ℝ → ℝ} {d : ℝ}
    (hL : HasDerivWithinAt f d (Set.Iic 0) 0) (hR : HasDerivWithinAt f d (Set.Ici 0) 0) :
    HasDerivAt f d 0 := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL.union hR

theorem hasDerivAt_steinS (x : ℝ) : HasDerivAt steinS (steinS' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinS =ᶠ[nhds x] fun y => -(a0 * steinI 0 (-y) - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [steinS, not_le.mpr (Set.mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y => -(a0 * steinI 0 (-y) - 1)) (-a0 * steinI 1 (-x)) x := by
      have h1 : HasDerivAt (fun y => steinI 0 (-y)) (-steinI 1 (-x) * (-1)) x :=
        (hasDerivAt_steinI 0 (by linarith)).comp x (hasDerivAt_neg x)
      refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
    rw [steinS', abs_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinS (fun y => -(a0 * steinI 0 (-y) - 1)) (Set.Iic 0) := by
        intro y hy
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
        · dsimp only; rw [steinS_zero, neg_zero, steinI_zero_zero, a0_mul_sqrt_pi_div_two]; ring
        · simp [steinS, not_le.mpr hlt]
      have hd : HasDerivAt (fun y => -(a0 * steinI 0 (-y) - 1)) (-a0 * steinI 1 0) 0 := by
        have h1 : HasDerivAt (fun y => steinI 0 (-y)) (-steinI 1 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 0 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
      rw [steinS', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinS (fun y => a0 * steinI 0 y - 1) (Set.Ici 0) :=
        fun y hy => by simp [steinS, Set.mem_Ici.mp hy]
      have hd : HasDerivAt (fun y => a0 * steinI 0 y - 1) (-a0 * steinI 1 0) 0 := by
        refine (((hasDerivAt_steinI 0 (by norm_num)).const_mul a0).sub_const 1).congr_deriv ?_; ring
      rw [steinS', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinS =ᶠ[nhds x] fun y => a0 * steinI 0 y - 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [steinS, le_of_lt (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => a0 * steinI 0 y - 1) (-a0 * steinI 1 x) x := by
      refine (((hasDerivAt_steinI 0 (by linarith)).const_mul a0).sub_const 1).congr_deriv ?_; ring
    rw [steinS', abs_of_pos hx]
    exact hd.congr_of_eventuallyEq hev

theorem hasDerivAt_steinG (x : ℝ) : HasDerivAt steinG (steinG' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinG =ᶠ[nhds x] fun y => -a0 * steinI 1 (-y) + y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [steinG, abs_of_neg (Set.mem_Iio.mp hy)]; ring
    have hd : HasDerivAt (fun y => -a0 * steinI 1 (-y) + y) (-(a0 * steinI 2 (-x) - 1)) x := by
      have h1 : HasDerivAt (fun y => steinI 1 (-y)) (-steinI 2 (-x) * (-1)) x :=
        (hasDerivAt_steinI 1 (by linarith)).comp x (hasDerivAt_neg x)
      refine ((h1.const_mul (-a0)).add (hasDerivAt_id' x)).congr_deriv ?_; ring
    rw [steinG', if_neg (not_le.mpr hx)]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinG (fun y => -a0 * steinI 1 (-y) + y) (Set.Iic 0) :=
        fun y hy => by simp only [steinG, abs_of_nonpos (Set.mem_Iic.mp hy)]; ring
      have hd : HasDerivAt (fun y => -a0 * steinI 1 (-y) + y) 0 0 := by
        have h1 : HasDerivAt (fun y => steinI 1 (-y)) (-steinI 2 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 1 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine ((h1.const_mul (-a0)).add (hasDerivAt_id' 0)).congr_deriv ?_
        rw [steinI_two_zero]; linarith [a0_mul_sqrt_pi_div_two]
      rw [steinG'_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinG (fun y => -a0 * steinI 1 y - y) (Set.Ici 0) :=
        fun y hy => by simp only [steinG, abs_of_nonneg (Set.mem_Ici.mp hy)]
      have hd : HasDerivAt (fun y => -a0 * steinI 1 y - y) 0 0 := by
        refine (((hasDerivAt_steinI 1 (by norm_num)).const_mul (-a0)).sub (hasDerivAt_id' 0)).congr_deriv ?_
        rw [steinI_two_zero]; linarith [a0_mul_sqrt_pi_div_two]
      rw [steinG'_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinG =ᶠ[nhds x] fun y => -a0 * steinI 1 y - y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp only [steinG, abs_of_pos (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => -a0 * steinI 1 y - y) (a0 * steinI 2 x - 1) x := by
      refine (((hasDerivAt_steinI 1 (by linarith)).const_mul (-a0)).sub (hasDerivAt_id' x)).congr_deriv ?_; ring
    rw [steinG', if_pos hx.le]
    exact hd.congr_of_eventuallyEq hev

theorem hasDerivAt_steinG' (x : ℝ) : HasDerivAt steinG' (steinG'' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinG' =ᶠ[nhds x] fun y => -(a0 * steinI 2 (-y) - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [steinG', not_le.mpr (Set.mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y => -(a0 * steinI 2 (-y) - 1)) (-a0 * steinI 3 (-x)) x := by
      have h1 : HasDerivAt (fun y => steinI 2 (-y)) (-steinI 3 (-x) * (-1)) x :=
        (hasDerivAt_steinI 2 (by linarith)).comp x (hasDerivAt_neg x)
      refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
    rw [steinG'', abs_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinG' (fun y => -(a0 * steinI 2 (-y) - 1)) (Set.Iic 0) := by
        intro y hy
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
        · dsimp only; rw [steinG'_zero, neg_zero, steinI_two_zero, a0_mul_sqrt_pi_div_two]; ring
        · simp [steinG', not_le.mpr hlt]
      have hd : HasDerivAt (fun y => -(a0 * steinI 2 (-y) - 1)) (-a0 * steinI 3 0) 0 := by
        have h1 : HasDerivAt (fun y => steinI 2 (-y)) (-steinI 3 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 2 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
      rw [steinG'', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinG' (fun y => a0 * steinI 2 y - 1) (Set.Ici 0) :=
        fun y hy => by simp [steinG', Set.mem_Ici.mp hy]
      have hd : HasDerivAt (fun y => a0 * steinI 2 y - 1) (-a0 * steinI 3 0) 0 := by
        refine (((hasDerivAt_steinI 2 (by norm_num)).const_mul a0).sub_const 1).congr_deriv ?_; ring
      rw [steinG'', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinG' =ᶠ[nhds x] fun y => a0 * steinI 2 y - 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [steinG', le_of_lt (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => a0 * steinI 2 y - 1) (-a0 * steinI 3 x) x := by
      refine (((hasDerivAt_steinI 2 (by linarith)).const_mul a0).sub_const 1).congr_deriv ?_; ring
    rw [steinG'', abs_of_pos hx]
    exact hd.congr_of_eventuallyEq hev
/-! ## Part 1: Elementary Trigonometric & Exponential Bounds -/

/-- `sin t ≥ t - t³ / 6` for all `t ≥ 0`. -/
lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  -- Step 1: `t - sin t ≥ 0` on `[0, ∞)` (derivative `1 - cos u ≥ 0`).
  have h1 : ∀ u ≥ 0, Real.sin u ≤ u := fun u hu => Real.sin_le hu
  -- Step 2: `cos u ≥ 1 - u² / 2` on `[0, ∞)` (derivative `-sin u + u ≥ 0`).
  have h2 : ∀ u ≥ 0, 1 - u ^ 2 / 2 ≤ Real.cos u := by
    intro u hu
    let f : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (x - Real.sin x) x := fun x => by
      have ha : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
        refine (((hasDerivAt_pow 2 x).div_const 2).const_sub 1).congr_deriv ?_; ring
      refine ((Real.hasDerivAt_cos x).sub ha).congr_deriv ?_; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun x => (hf_deriv x).continuousAt).continuousOn
        (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hf_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          linarith [h1 x hx0])
    have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
    dsimp [f] at hle; norm_num at hle; linarith
  -- Step 3: `sin u - (u - u³ / 6) ≥ 0` on `[0, ∞)` (derivative `cos u - (1 - u² / 2) ≥ 0`).
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.cos x - (1 - x ^ 2 / 2)) x := fun x => by
    have ha : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
      refine ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv ?_; ring
    exact (Real.hasDerivAt_sin x).sub ha
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        linarith [h2 x hx0])
  have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  dsimp [g] at hle; norm_num at hle; linarith

/-- `cos θ ≤ exp(-θ² / 2)` for all `θ ∈ [0, π / 2]`. -/
lemma cos_le_exp_neg_half_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Real.cos θ ≤ Real.exp (-(θ ^ 2 / 2)) := by
  -- First show `x * cos x ≤ sin x` on `[0, π / 2]` (derivative `-x * sin x ≤ 0`).
  have haux : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x * Real.cos x - Real.sin x ≤ 0 := by
    intro x hx
    let ψ : ℝ → ℝ := fun u => u * Real.cos u - Real.sin u
    have hψ : ∀ u : ℝ, HasDerivAt ψ (-u * Real.sin u) u := fun u => by
      refine (((hasDerivAt_id' u).mul (Real.hasDerivAt_cos u)).sub (Real.hasDerivAt_sin u)).congr_deriv ?_
      ring
    have hanti : AntitoneOn ψ (Set.Icc 0 (Real.pi / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
        (continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt).continuousOn
        (fun u _ => (hψ u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hψ u).deriv]
          rw [interior_Icc] at hu
          have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2, Real.pi_pos])
          nlinarith [hu.1])
    have hle := hanti ⟨le_refl 0, by linarith [Real.pi_pos]⟩ hx hx.1
    dsimp [ψ] at hle; norm_num at hle; linarith
  -- Now `φ(u) = exp(u² / 2) * cos u` has derivative `exp(u² / 2) * (u * cos u - sin u) ≤ 0`.
  let φ : ℝ → ℝ := fun u => Real.exp (u ^ 2 / 2) * Real.cos u
  have hφ : ∀ u : ℝ, HasDerivAt φ (Real.exp (u ^ 2 / 2) * (u * Real.cos u - Real.sin u)) u := fun u => by
    have he : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (Real.exp (u ^ 2 / 2) * u) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        refine ((hasDerivAt_pow 2 u).div_const 2).congr_deriv ?_; ring
      exact hsq.exp
    refine (he.mul (Real.hasDerivAt_cos u)).congr_deriv ?_; ring
  have hanti : AntitoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (continuous_iff_continuousAt.mpr fun u => (hφ u).continuousAt).continuousOn
      (fun u _ => (hφ u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hφ u).deriv]
        rw [interior_Icc] at hu
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (haux u ⟨hu.1.le, hu.2.le⟩))
  have hle := hanti ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨h0, h1⟩ h0
  dsimp [φ] at hle
  norm_num at hle
  have hpos : 0 < Real.exp (θ ^ 2 / 2) := Real.exp_pos _
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hpos]
  linarith

/-- Reflection comparison for `cos`: for `v ∈ [0, 1]` and `t ∈ [0, π / 2]`,
`|cos (v * (π - t))| ≤ cos (v * t)`. -/
lemma abs_cos_pi_sub_le {v t : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    |Real.cos (v * (Real.pi - t))| ≤ Real.cos (v * t) := by
  have hvt0 : 0 ≤ v * t := mul_nonneg hv0 ht0
  have hvt1 : v * t ≤ Real.pi / 2 := by nlinarith
  have h1 : v * t ≤ v * (Real.pi - t) := by nlinarith
  have h2 : v * (Real.pi - t) ≤ Real.pi - v * t := by nlinarith [Real.pi_pos]
  have hpi : Real.pi - v * t ≤ Real.pi := by linarith
  have hupper : Real.cos (v * (Real.pi - t)) ≤ Real.cos (v * t) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hvt0, by linarith⟩ ⟨le_trans hvt0 h1, le_trans h2 hpi⟩ h1
  have hlower : -Real.cos (v * t) ≤ Real.cos (v * (Real.pi - t)) := by
    rw [← Real.cos_pi_sub]
    exact Real.strictAntiOn_cos.antitoneOn ⟨le_trans hvt0 h1, le_trans h2 hpi⟩ ⟨by linarith, hpi⟩ h2
  exact abs_le.mpr ⟨hlower, hupper⟩

/-! ## Part 2: Peano Identities for `|·|` and `steinG` -/

/-- Exact Peano identity for `|·|`: for `a > 0` and any `w ∈ ℝ`,
`(|w + a| + |w - a|) / 2 - (1 / (2 a)) * ∫_{-a}^a |w + z| dz = (a / 2) * max 0 (1 - w² / a²)`. -/
lemma abs_peano_identity {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (|w + a| + |w - a|) / 2 - (1 / (2 * a)) * ∫ z in (-a)..a, |w + z| =
      (a / 2) * max 0 (1 - w ^ 2 / a ^ 2) := by
  have hlin : ∀ u v : ℝ, ∫ z in u..v, (w + z) = w * (v - u) + (v ^ 2 - u ^ 2) / 2 := fun u v => by
    have hid : IntervalIntegrable (fun z : ℝ => z) volume u v := continuous_id.intervalIntegrable u v
    rw [intervalIntegral.integral_add intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have hneg : ∀ u v : ℝ, ∫ z in u..v, -(w + z) = -(w * (v - u) + (v ^ 2 - u ^ 2) / 2) := fun u v => by
    rw [intervalIntegral.integral_neg, hlin]
  rcases le_or_gt a w with haw | hwa
  · -- Case `w ≥ a`: `w + z ≥ 0` on `[-a, a]`.
    have hint : ∫ z in (-a)..a, |w + z| = 2 * a * w := by
      have hcongr : ∫ z in (-a)..a, |w + z| = ∫ z in (-a)..a, (w + z) := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [Set.uIcc_of_le (by linarith)] at hz
        exact abs_of_nonneg (by linarith [hz.1])
      rw [hcongr, hlin]; ring
    have hmax : max (0 : ℝ) (1 - w ^ 2 / a ^ 2) = 0 := by
      apply max_eq_left
      rw [sub_nonpos, one_le_div (sq_pos_of_pos ha)]
      nlinarith
    rw [hint, hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    field_simp [ha.ne']; ring
  · rcases le_or_gt w (-a) with hwna | hawn
    · -- Case `w ≤ -a`: `w + z ≤ 0` on `[-a, a]`.
      have hint : ∫ z in (-a)..a, |w + z| = -2 * a * w := by
        have hcongr : ∫ z in (-a)..a, |w + z| = ∫ z in (-a)..a, -(w + z) := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          exact abs_of_nonpos (by linarith [hz.2])
        rw [hcongr, hneg]; ring
      have hmax : max (0 : ℝ) (1 - w ^ 2 / a ^ 2) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, one_le_div (sq_pos_of_pos ha)]
        nlinarith
      rw [hint, hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      field_simp [ha.ne']; ring
    · -- Case `-a < w < a`: split at `z = -w ∈ (-a, a)`.
      have hcont : Continuous (fun z : ℝ => |w + z|) :=
        continuous_abs.comp (continuous_const.add continuous_id)
      have hsplit : ∫ z in (-a)..a, |w + z| =
          (∫ z in (-a)..(-w), |w + z|) + ∫ z in (-w)..a, |w + z| :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-a) (-w)) (hcont.intervalIntegrable (-w) a)).symm
      have hL : ∫ z in (-a)..(-w), |w + z| = (a - w) ^ 2 / 2 := by
        have hcongr : ∫ z in (-a)..(-w), |w + z| = ∫ z in (-a)..(-w), -(w + z) := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          exact abs_of_nonpos (by linarith [hz.2])
        rw [hcongr, hneg]; ring
      have hR : ∫ z in (-w)..a, |w + z| = (a + w) ^ 2 / 2 := by
        have hcongr : ∫ z in (-w)..a, |w + z| = ∫ z in (-w)..a, (w + z) := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          exact abs_of_nonneg (by linarith [hz.1])
        rw [hcongr, hlin]; ring
      have hmax : max (0 : ℝ) (1 - w ^ 2 / a ^ 2) = 1 - w ^ 2 / a ^ 2 := by
        apply max_eq_right
        rw [sub_nonneg, div_le_one (sq_pos_of_pos ha)]
        nlinarith
      rw [hsplit, hL, hR, hmax, abs_of_pos (by linarith), abs_of_neg (by linarith)]
      field_simp [ha.ne']; ring

/-- Second-order Peano integral identity for `steinG`: for `a > 0` and any `w ∈ ℝ`,
`(steinG (w + a) + steinG (w - a)) / 2 - (1 / (2 a)) * ∫_{-a}^a steinG (w + z) dz
  = ∫_{-a}^a ((a² - z²) / (4 a)) * steinG'' (w + z) dz`. -/
lemma steinG_peano_identity {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (steinG (w + a) + steinG (w - a)) / 2 - (1 / (2 * a)) * ∫ z in (-a)..a, steinG (w + z) =
      ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (w + z) := by
  have hcont_g : Continuous (fun z : ℝ => steinG (w + z)) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_steinG x).continuousAt).comp
      (continuous_const.add continuous_id)
  have hcont_g' : Continuous (fun z : ℝ => steinG' (w + z)) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_steinG' x).continuousAt).comp
      (continuous_const.add continuous_id)
  have hcont_g'' : Continuous (fun z : ℝ => steinG'' (w + z)) := by
    have hI3 : ContinuousOn (steinI 3) (Set.Ici 0) :=
      fun y hy => (hasDerivAt_steinI 3 (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
    have hcomp : Continuous (fun z : ℝ => steinI 3 |w + z|) :=
      hI3.comp_continuous (continuous_abs.comp (continuous_const.add continuous_id))
        (fun z => Set.mem_Ici.mpr (abs_nonneg _))
    exact continuous_const.mul hcomp
  -- IBP 1: `∫_{-a}^a (z / (2a)) * steinG'(w + z) dz`
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z : ℝ => z / (2 * a)) (v := fun z : ℝ => steinG (w + z))
    (u' := fun _ : ℝ => 1 / (2 * a)) (v' := fun z : ℝ => steinG' (w + z))
    (a := -a) (b := a)
    (fun z _ => ((hasDerivAt_id' z).div_const (2 * a)).congr_deriv (by ring))
    (fun z _ => ((hasDerivAt_steinG (w + z)).comp z ((hasDerivAt_id' z).const_add w)).congr_deriv (by ring))
    intervalIntegrable_const (hcont_g'.intervalIntegrable (-a) a)
  -- IBP 2: `∫_{-a}^a ((a² - z²) / (4a)) * steinG''(w + z) dz`
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z : ℝ => (a ^ 2 - z ^ 2) / (4 * a)) (v := fun z : ℝ => steinG' (w + z))
    (u' := fun z : ℝ => -z / (2 * a)) (v' := fun z : ℝ => steinG'' (w + z))
    (a := -a) (b := a)
    (fun z _ => by
      refine ((((hasDerivAt_pow 2 z).const_sub (a ^ 2)).div_const (4 * a))).congr_deriv ?_
      field_simp [ha.ne']; ring)
    (fun z _ => ((hasDerivAt_steinG' (w + z)).comp z ((hasDerivAt_id' z).const_add w)).congr_deriv (by ring))
    ((continuous_id.neg.div_const (2 * a)).intervalIntegrable (-a) a)
    (hcont_g''.intervalIntegrable (-a) a)
  have hbd2 : ((a ^ 2 - a ^ 2) / (4 * a)) * steinG' (w + a) -
      ((a ^ 2 - (-a) ^ 2) / (4 * a)) * steinG' (w + -a) = 0 := by ring
  rw [hbd2, zero_sub] at hibp2
  have hneg_int : ∫ x in (-a)..a, (-x / (2 * a)) * steinG' (w + x) =
      -(∫ x in (-a)..a, (x / (2 * a)) * steinG' (w + x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ => by ring
  rw [hneg_int, neg_neg] at hibp2
  have hbd1 : (a / (2 * a)) * steinG (w + a) - (-a / (2 * a)) * steinG (w + -a) =
      (steinG (w + a) + steinG (w - a)) / 2 := by
    rw [← sub_eq_add_neg]; field_simp [ha.ne']; ring
  rw [hbd1, intervalIntegral.integral_const_mul] at hibp1
  linarith

/-! ## Part 3: Fejér Kernel Majorization & Reflection Folding -/

/-- Fejér kernel `K_a(y) = (sin(a y) / (a y))²` (with `K_a(0) = 1`). -/
noncomputable def fejerK (a y : ℝ) : ℝ :=
  if a * y = 0 then 1 else (Real.sin (a * y) / (a * y)) ^ 2

lemma fejerK_nonneg (a y : ℝ) : 0 ≤ fejerK a y := by
  unfold fejerK; split_ifs <;> positivity

/-- Majorization: for `0 < |u| ≤ δ` and `a = π / (2 δ)`,
`max 0 (1 - y² / u²) ≤ fejerK a y`. -/
lemma max_zero_one_sub_le_fejerK {u δ : ℝ} (hu : 0 < |u|) (huδ : |u| ≤ δ) (y : ℝ) :
    max 0 (1 - y ^ 2 / u ^ 2) ≤ fejerK (Real.pi / (2 * δ)) y := by
  have hδ : 0 < δ := lt_of_lt_of_le hu huδ
  set a : ℝ := Real.pi / (2 * δ)
  have ha : 0 < a := div_pos Real.pi_pos (by positivity)
  rcases le_or_gt (1 - y ^ 2 / u ^ 2) 0 with hle | hpos
  · rw [max_eq_left hle]; exact fejerK_nonneg a y
  · rw [max_eq_right hpos.le]
    by_cases hy : y = 0
    · subst hy; unfold fejerK; simp
    · have hay_ne : a * y ≠ 0 := mul_ne_zero ha.ne' hy
      unfold fejerK; rw [if_neg hay_ne]
      set t : ℝ := a * |y|
      have ht_pos : 0 < t := mul_pos ha (abs_pos.mpr hy)
      have hsq_eq : (Real.sin (a * y) / (a * y)) ^ 2 = (Real.sin t / t) ^ 2 := by
        rcases lt_or_gt_of_ne hy with hyn | hyp
        · have h1 : t = -(a * y) := by dsimp [t]; rw [abs_of_neg hyn]; ring
          rw [h1, Real.sin_neg]; ring
        · have h1 : t = a * y := by dsimp [t]; rw [abs_of_pos hyp]
          rw [h1]
      rw [hsq_eq]
      -- Since `y² < u² ≤ δ²`, `t = (π/2) * (|y|/δ) < π/2 < √6`, so `1 - t²/6 > 0`.
      have hy_lt_δ : |y| < δ := by
        have h1 : y ^ 2 < u ^ 2 := by
          have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mp hu.ne')
          exact (div_lt_one hu2).mp (by linarith)
        have h2 : |y| ^ 2 < δ ^ 2 := by
          rw [sq_abs]; nlinarith [sq_abs u, huδ, hu]
        nlinarith [abs_nonneg y]
      have ht_lt : t < Real.pi / 2 := by
        dsimp [t, a]
        calc Real.pi / (2 * δ) * |y| < Real.pi / (2 * δ) * δ := by gcongr
          _ = Real.pi / 2 := by field_simp [hδ.ne']
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h1sub : 0 ≤ 1 - t ^ 2 / 6 := by nlinarith [Real.pi_pos]
      have hsin_div : 1 - t ^ 2 / 6 ≤ Real.sin t / t := by
        rw [le_div_iff₀ ht_pos]
        have := sin_ge_sub_cube ht_pos.le
        linarith
      have hsq_le : 1 - t ^ 2 / 3 ≤ (Real.sin t / t) ^ 2 := by
        have h1 : (1 - t ^ 2 / 6) ^ 2 ≤ (Real.sin t / t) ^ 2 :=
          sq_le_sq' (by linarith) hsin_div
        have h2 : 1 - t ^ 2 / 3 ≤ (1 - t ^ 2 / 6) ^ 2 := by nlinarith
        linarith
      have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos]
      have ht2_le : t ^ 2 / 3 ≤ y ^ 2 / u ^ 2 := by
        have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mp hu.ne')
        have hu2_le : u ^ 2 ≤ δ ^ 2 := by rw [← sq_abs u]; nlinarith [hu, huδ]
        have h1 : t ^ 2 / 3 = (Real.pi ^ 2 / 12) * (y ^ 2 / δ ^ 2) := by
          dsimp [t, a]; rw [mul_pow, sq_abs]; field_simp [hδ.ne']; ring
        rw [h1]
        have h2 : (Real.pi ^ 2 / 12) * (y ^ 2 / δ ^ 2) ≤ 1 * (y ^ 2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h3 : y ^ 2 / δ ^ 2 ≤ y ^ 2 / u ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg y) hu2 hu2_le
        linarith
      linarith

/-- Fourier representation of the Fejér kernel: for `a > 0` and `T = 2 a`,
`fejerK a y = (2 / T) * ∫ ξ in 0..T, (1 - ξ / T) * cos (ξ * y)`. -/
lemma fejerK_eq_integral {a : ℝ} (ha : 0 < a) (y : ℝ) :
    fejerK a y = (2 / (2 * a)) * ∫ ξ in (0 : ℝ)..(2 * a), (1 - ξ / (2 * a)) * Real.cos (ξ * y) := by
  set T : ℝ := 2 * a
  have hT : 0 < T := by positivity
  by_cases hy : y = 0
  · subst hy
    unfold fejerK
    simp only [mul_zero, ↓reduceIte, Real.cos_zero, mul_one]
    have hid : IntervalIntegrable (fun ξ : ℝ => ξ / T) volume 0 T := (continuous_id.div_const T).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, integral_id]
    field_simp [hT.ne']; ring
  · have hay : a * y ≠ 0 := mul_ne_zero ha.ne' hy
    unfold fejerK; rw [if_neg hay]
    -- IBP: `u(ξ) = 1 - ξ/T`, `v(ξ) = sin(ξ y) / y`
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun ξ : ℝ => 1 - ξ / T) (v := fun ξ : ℝ => Real.sin (ξ * y) / y)
      (u' := fun _ : ℝ => -(1 / T)) (v' := fun ξ : ℝ => Real.cos (ξ * y))
      (a := 0) (b := T)
      (fun ξ _ => by
        refine (((hasDerivAt_id' ξ).div_const T).const_sub 1).congr_deriv ?_; ring)
      (fun ξ _ => by
        have h1 := ((Real.hasDerivAt_sin (ξ * y)).comp ξ ((hasDerivAt_id' ξ).mul_const y)).congr_deriv
          (show Real.cos (ξ * y) * (1 * y) = Real.cos (ξ * y) * y by ring)
        refine (h1.div_const y).congr_deriv ?_; field_simp [hy])
      intervalIntegrable_const
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T)
    have hbd : (1 - T / T) * (Real.sin (T * y) / y) - (1 - 0 / T) * (Real.sin (0 * y) / y) = 0 := by
      rw [div_self hT.ne']; simp
    rw [hbd, zero_sub] at hibp
    have hint_sin : ∫ ξ in (0 : ℝ)..T, Real.sin (ξ * y) = (1 - Real.cos (T * y)) / y := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ξ : ℝ => -Real.cos (ξ * y) / y) (f' := fun ξ : ℝ => Real.sin (ξ * y))
        (a := 0) (b := T)
        (fun ξ _ => by
          have h1 := ((Real.hasDerivAt_cos (ξ * y)).comp ξ ((hasDerivAt_id' ξ).mul_const y)).congr_deriv
            (show -Real.sin (ξ * y) * (1 * y) = -Real.sin (ξ * y) * y by ring)
          refine ((h1.neg).div_const y).congr_deriv ?_; field_simp [hy])
        ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T)
      rw [zero_mul, Real.cos_zero] at hftc
      rw [hftc]; ring
    have hpull : ∫ ξ in (0 : ℝ)..T, -(1 / T) * (Real.sin (ξ * y) / y) =
        -(1 / (T * y)) * ∫ ξ in (0 : ℝ)..T, Real.sin (ξ * y) := by
      have hrew : (fun ξ : ℝ => -(1 / T) * (Real.sin (ξ * y) / y)) =
          fun ξ => -(1 / (T * y)) * Real.sin (ξ * y) := funext fun ξ => by ring
      rw [hrew, intervalIntegral.integral_const_mul]
    rw [hpull, hint_sin] at hibp
    -- `1 - cos(2 a y) = 2 sin²(a y)`
    have hcos2 : 1 - Real.cos (T * y) = 2 * Real.sin (a * y) ^ 2 := by
      have h2 : T * y = 2 * (a * y) := by dsimp [T]; ring
      rw [h2, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (a * y)]
    rw [hibp, hcos2]
    dsimp [T]
    field_simp [ha.ne', hy]

/-- Characteristic function of a Rademacher sum: `E[cos (ξ * radSum w x)] = ∏ i, cos (ξ * w i)`. -/
lemma E_cos_radSum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (ξ : ℝ) :
    E (fun x => Real.cos (ξ * radSum w x)) = ∏ i : ι, Real.cos (ξ * w i) := by
  revert w
  refine HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ w : α → ℝ, E (fun x => Real.cos (ξ * radSum w x)) = ∏ i : α, Real.cos (ξ * w i)) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w
    have h1 := hα (w ∘ e)
    have hE : E (fun x : α → Bool => Real.cos (ξ * radSum (w ∘ e) x)) =
        E (fun y : β → Bool => Real.cos (ξ * radSum w y)) := by
      have hrew : (fun x : α → Bool => Real.cos (ξ * radSum (w ∘ e) x)) =
          fun x => (fun y : β → Bool => Real.cos (ξ * radSum w y)) (x ∘ e.symm) :=
        funext fun x => by rw [HC.radSum_comp_equiv]
      rw [hrew, HC.E_comp_equiv e (fun y : β → Bool => Real.cos (ξ * radSum w y))]
    have hP : ∏ i : α, Real.cos (ξ * (w ∘ e) i) = ∏ j : β, Real.cos (ξ * w j) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    rw [← hE, ← hP]; exact h1
  · intro α _ _ hEmp w
    rw [HC.E_of_isEmpty (x := fun a => hEmp.elim a)]; simp [radSum]
  · intro α _ _ ih w
    rw [HC.E_option, HC.E_half_add, Fintype.prod_option]
    have hrew : (fun x : α → Bool =>
        (Real.cos (ξ * radSum w (HC.ocons true x)) +
         Real.cos (ξ * radSum w (HC.ocons false x))) / 2) =
        fun x => Real.cos (ξ * w none) * Real.cos (ξ * radSum (fun i => w (some i)) x) := by
      funext x
      rw [HC.radSum_ocons, HC.radSum_ocons]
      simp only [sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, mul_add, mul_neg]
      rw [Real.cos_add, ← sub_eq_add_neg, Real.cos_sub]; ring
    rw [hrew, E_smul, ih (fun i => w (some i))]

/-- **Reflection-folding Fejér bound**: for any Rademacher vector `v : ι → ℝ` with
`∀ j, |v j| ≤ δ` (`δ > 0`) and `s = ∑ j, v j ^ 2 > 0`,
`E[fejerK (π / (2 δ)) (radSum v)] ≤ a0 * δ / √s`. -/
theorem E_fejerK_radSum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} {δ : ℝ} (hδ : 0 < δ) (hv : ∀ j, |v j| ≤ δ) (hs : 0 < pow_sum v 2) :
    E (fun x => fejerK (Real.pi / (2 * δ)) (radSum v x)) ≤ a0 * δ / Real.sqrt (pow_sum v 2) := by
  set a : ℝ := Real.pi / (2 * δ)
  set T : ℝ := 2 * a
  have ha : 0 < a := div_pos Real.pi_pos (by positivity)
  have hT : 0 < T := by positivity
  have hT_eq : T = Real.pi / δ := by dsimp [T, a]; field_simp [hδ.ne']
  have hT2_eq : T / 2 = Real.pi / (2 * δ) := by dsimp [T, a]; ring
  -- Step 1: express `E[fejerK a (radSum v)]` as `(2 / T) * ∫_0^T (1 - ξ/T) ∏_j cos(ξ v_j) dξ`.
  have hE_int : E (fun x => fejerK a (radSum v x)) =
      (2 / T) * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * ∏ j : ι, Real.cos (ξ * v j) := by
    have hstep1 : E (fun x => fejerK a (radSum v x)) =
        (2 / T) * E (fun x => ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * Real.cos (ξ * radSum v x)) := by
      rw [← E_smul]; congr 1; funext x; exact fejerK_eq_integral ha (radSum v x)
    rw [hstep1]; congr 1
    -- Swap finite expectation `E` with `∫_0^T`.
    unfold E
    rw [← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_div]
    · refine intervalIntegral.integral_congr fun ξ _ => ?_
      have hcs := E_cos_radSum v ξ
      unfold E at hcs
      rw [← hcs, ← Finset.mul_sum]; ring
    · intro x _
      exact ((continuous_const.sub (continuous_id.div_const T)).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 T
  rw [hE_int]
  -- Step 2: split `[0, T]` into `[0, T/2]` and `[T/2, T]` and fold `ξ ↦ T - ξ`.
  set F : ℝ → ℝ := fun ξ => ∏ j : ι, Real.cos (ξ * v j)
  have hF_cont : Continuous F :=
    continuous_finsetProd _ fun j _ => Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hG_cont : Continuous (fun ξ : ℝ => (1 - ξ / T) * F ξ) :=
    (continuous_const.sub (continuous_id.div_const T)).mul hF_cont
  have hsplit : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ =
      (∫ ξ in (0 : ℝ)..(T / 2), (1 - ξ / T) * F ξ) + ∫ ξ in (T / 2)..T, (1 - ξ / T) * F ξ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable 0 (T / 2)) (hG_cont.intervalIntegrable (T / 2) T)).symm
  have hfold : ∫ ξ in (T / 2)..T, (1 - ξ / T) * F ξ =
      ∫ ξ in (0 : ℝ)..(T / 2), (ξ / T) * F (T - ξ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u => (1 - u / T) * F u) T (a := 0) (b := T / 2)
    have h1 : T - T / 2 = T / 2 := by ring
    rw [sub_zero, h1] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    have h2 : 1 - (T - ξ) / T = ξ / T := by field_simp [hT.ne']; ring
    rw [h2]
  have hsum_fold : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ =
      ∫ ξ in (0 : ℝ)..(T / 2), ((1 - ξ / T) * F ξ + (ξ / T) * F (T - ξ)) := by
    rw [hsplit, hfold, ← intervalIntegral.integral_add]
    · exact hG_cont.intervalIntegrable 0 (T / 2)
    · exact ((continuous_id.div_const T).mul (hF_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 (T / 2)
  -- Step 3: pointwise bound on `[0, T / 2]`: `(1 - ξ/T) F(ξ) + (ξ/T) F(T - ξ) ≤ exp(-s ξ² / 2)`.
  have hpt : ∀ ξ ∈ Set.Icc (0 : ℝ) (T / 2),
      (1 - ξ / T) * F ξ + (ξ / T) * F (T - ξ) ≤ Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hξ.1
    have hξ1 : ξ ≤ T / 2 := hξ.2
    have hF_le : F ξ ≤ Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := by
      have hterm : ∀ j : ι, 0 ≤ Real.cos (ξ * v j) ∧ Real.cos (ξ * v j) ≤ Real.exp (-(v j ^ 2 * ξ ^ 2 / 2)) := by
        intro j
        have habs : ξ * |v j| ≤ Real.pi / 2 := by
          have : ξ * |v j| ≤ (Real.pi / (2 * δ)) * δ := by
            rw [← hT2_eq]; exact mul_le_mul hξ1 (hv j) (abs_nonneg _) (by positivity)
          linarith [show Real.pi / (2 * δ) * δ = Real.pi / 2 by field_simp [hδ.ne']]
        have hcos_eq : Real.cos (ξ * v j) = Real.cos (ξ * |v j|) := by
          rcases le_or_gt 0 (v j) with hvn | hvn
          · rw [abs_of_nonneg hvn]
          · rw [abs_of_neg hvn, mul_neg, Real.cos_neg]
        rw [hcos_eq]
        refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg hξ0 (abs_nonneg (v j)), Real.pi_pos], habs⟩, ?_⟩
        have hcle := cos_le_exp_neg_half_sq (mul_nonneg hξ0 (abs_nonneg (v j))) habs
        have hsq : (ξ * |v j|) ^ 2 = v j ^ 2 * ξ ^ 2 := by rw [mul_pow, sq_abs]; ring
        rwa [hsq] at hcle
      calc F ξ = ∏ j : ι, Real.cos (ξ * v j) := rfl
        _ ≤ ∏ j : ι, Real.exp (-(v j ^ 2 * ξ ^ 2 / 2)) :=
            Finset.prod_le_prod (fun j _ => (hterm j).1) (fun j _ => (hterm j).2)
        _ = Real.exp (∑ j : ι, -(v j ^ 2 * ξ ^ 2 / 2)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := by
            congr 1; unfold pow_sum
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    have hF_refl : F (T - ξ) ≤ F ξ := by
      have hterm : ∀ j : ι, |Real.cos ((T - ξ) * v j)| ≤ Real.cos (ξ * v j) := by
        intro j
        have hcos_eq1 : |Real.cos ((T - ξ) * v j)| = |Real.cos ((|v j| / δ) * (Real.pi - δ * ξ))| := by
          have harg : (|v j| / δ) * (Real.pi - δ * ξ) = (T - ξ) * |v j| := by
            rw [hT_eq]; field_simp [hδ.ne']
          rw [harg]
          rcases le_or_gt 0 (v j) with hvn | hvn
          · rw [abs_of_nonneg hvn]
          · rw [abs_of_neg hvn, mul_neg, Real.cos_neg]
        have hcos_eq2 : Real.cos (ξ * v j) = Real.cos ((|v j| / δ) * (δ * ξ)) := by
          have harg : (|v j| / δ) * (δ * ξ) = ξ * |v j| := by field_simp [hδ.ne']
          rw [harg]
          rcases le_or_gt 0 (v j) with hvn | hvn
          · rw [abs_of_nonneg hvn]
          · rw [abs_of_neg hvn, mul_neg, Real.cos_neg]
        rw [hcos_eq1, hcos_eq2]
        exact abs_cos_pi_sub_le (div_nonneg (abs_nonneg _) hδ.le) ((div_le_one hδ).mpr (hv j))
          (mul_nonneg hδ.le hξ0) (by
            have : δ * ξ ≤ δ * (Real.pi / (2 * δ)) := mul_le_mul_of_nonneg_left (hT2_eq ▸ hξ1) hδ.le
            linarith [show δ * (Real.pi / (2 * δ)) = Real.pi / 2 by field_simp [hδ.ne']])
      calc F (T - ξ) ≤ |F (T - ξ)| := le_abs_self _
        _ = ∏ j : ι, |Real.cos ((T - ξ) * v j)| := by
            dsimp [F]; rw [Finset.abs_prod]
        _ ≤ ∏ j : ι, Real.cos (ξ * v j) :=
            Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hterm j)
        _ = F ξ := rfl
    have hw1 : 0 ≤ 1 - ξ / T := by
      have : ξ / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hT (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith
    have hw2 : 0 ≤ ξ / T := div_nonneg hξ0 hT.le
    calc (1 - ξ / T) * F ξ + (ξ / T) * F (T - ξ)
        ≤ (1 - ξ / T) * F ξ + (ξ / T) * F ξ := by nlinarith
      _ = F ξ := by ring
      _ ≤ Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := hF_le
  -- Step 4: integrate `exp(-s ξ² / 2)` on `[0, T/2] ⊆ (0, ∞)` and evaluate the Gaussian integral.
  have hgauss_int : ∫ ξ in (0 : ℝ)..(T / 2), Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) ≤
      Real.sqrt (Real.pi / (2 * pow_sum v 2)) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ T / 2)]
    have hrew : (fun ξ : ℝ => Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2))) =
        fun ξ => Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2) := funext fun ξ => by ring_nf
    rw [hrew]
    have hdom : IntegrableOn (fun ξ : ℝ => Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < pow_sum v 2 / 2)).integrableOn
    calc ∫ ξ in Set.Ioc (0 : ℝ) (T / 2), Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2)
        ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2) :=
          setIntegral_mono_set hdom (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
            (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      _ = Real.sqrt (Real.pi / (pow_sum v 2 / 2)) / 2 := integral_gaussian_Ioi (pow_sum v 2 / 2)
      _ = Real.sqrt (Real.pi / (2 * pow_sum v 2)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
          congr 1; field_simp [hs.ne']; ring
  have hint_le : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ ≤ Real.sqrt (Real.pi / (2 * pow_sum v 2)) := by
    rw [hsum_fold]
    refine le_trans (intervalIntegral.integral_mono_on (by positivity) ?_ ?_ hpt) hgauss_int
    · exact (hG_cont.add ((continuous_id.div_const T).mul
        (hF_cont.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 (T / 2)
    · exact (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_pow 2)).div_const 2).neg)).intervalIntegrable 0 (T / 2)
  calc (2 / T) * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ
      ≤ (2 / T) * Real.sqrt (Real.pi / (2 * pow_sum v 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = a0 * δ / Real.sqrt (pow_sum v 2) := by
        rw [hT_eq, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        unfold a0
        have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hsqrt_s : 0 < Real.sqrt (pow_sum v 2) := Real.sqrt_pos.mpr hs
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
        have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hδ.ne', Real.pi_ne_zero, hsqrt_pi.ne', hsqrt_2.ne', hsqrt_s.ne']
        nlinarith [hpi_sq, h2_sq]

/-! ## Part 4: Coordinate-Flip Decomposition & Master Peano–Stein–Fejér Theorem -/

/-- Flip coordinate `i` on `ι → Bool`. -/
def flipCoord {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) : ι → Bool :=
  Function.update x i (!x i)

lemma flipCoord_involutive {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Involutive (flipCoord i) := by
  intro x; funext j; unfold flipCoord
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma E_flipCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) :
    E (fun x => f (flipCoord i x)) = E f := by
  unfold E
  congr 1
  exact Fintype.sum_equiv (Equiv.ofBijective (flipCoord i) (flipCoord_involutive i).bijective)
    _ _ (fun _ => rfl)

/-- Leave-one-out Rademacher sum `W_{-i}` with weight `u i` zeroed out. -/
def radWithout {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) (x : ι → Bool) : ℝ :=
  radSum (Function.update u i 0) x

lemma radSum_eq_radWithout_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (x : ι → Bool) :
    radSum u x = radWithout u i x + u i * sgn (x i) := by
  unfold radWithout radSum
  have h1 := Finset.add_sum_erase Finset.univ (fun j => u j * sgn (x j)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => Function.update u i 0 j * sgn (x j)) (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, Function.update u i 0 j * sgn (x j) =
      ∑ j ∈ Finset.univ.erase i, u j * sgn (x j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, zero_mul, zero_add, herase] at h2
  linarith

lemma radWithout_flipCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (x : ι → Bool) :
    radWithout u i (flipCoord i x) = radWithout u i x := by
  unfold radWithout radSum flipCoord
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma pow_sum_update_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    pow_sum (Function.update u i 0) 2 = pow_sum u 2 - u i ^ 2 := by
  unfold pow_sum
  have h1 := Finset.add_sum_erase Finset.univ (fun j => u j ^ 2) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => Function.update u i 0 j ^ 2) (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, Function.update u i 0 j ^ 2 =
      ∑ j ∈ Finset.univ.erase i, u j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, zero_pow (by norm_num), zero_add, herase] at h2
  linarith

/-- Averaging over coordinate `i`: `E[f(W)] = E[(f(W_{-i} + |u_i|) + f(W_{-i} - |u_i|)) / 2]`. -/
lemma E_comp_radSum_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (f : ℝ → ℝ) :
    E (fun x => f (radSum u x)) =
      E (fun x => (f (radWithout u i x + |u i|) + f (radWithout u i x - |u i|)) / 2) := by
  have havg : E (fun x => f (radSum u x)) =
      E (fun x => (f (radSum u x) + f (radSum u (flipCoord i x))) / 2) := by
    rw [← HC.E_half_add, E_flipCoord i (fun x => f (radSum u x))]; ring
  rw [havg]
  congr 1; funext x
  rw [radSum_eq_radWithout_add u i x, radSum_eq_radWithout_add u i (flipCoord i x),
    radWithout_flipCoord]
  have hf : flipCoord i x i = !x i := by simp [flipCoord]
  rw [hf]
  cases x i <;> rcases le_or_gt 0 (u i) with hu | hu <;>
    simp [sgn, abs_of_nonneg, abs_of_neg, hu] <;> ring_nf

/-- Odd averaging over coordinate `i`: for `u i ≠ 0`,
`E[(X_i / u_i) * steinS (W)] = E[(1 / (2 |u_i|)) * ∫_{-|u_i|}^{|u_i|} steinS' (W_{-i} + z) dz]`. -/
lemma E_coord_steinS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {i : ι} (hui : u i ≠ 0) :
    E (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
      E (fun x => (1 / (2 * |u i|)) * ∫ z in (-|u i|)..|u i|, steinS' (radWithout u i x + z)) := by
  have havg : E (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
      E (fun x => ((sgn (x i) / u i) * steinS (radSum u x) +
        (sgn (flipCoord i x i) / u i) * steinS (radSum u (flipCoord i x))) / 2) := by
    rw [← HC.E_half_add, E_flipCoord i (fun x => (sgn (x i) / u i) * steinS (radSum u x))]; ring
  rw [havg]
  congr 1; funext x
  rw [radSum_eq_radWithout_add u i x, radSum_eq_radWithout_add u i (flipCoord i x),
    radWithout_flipCoord]
  have hf : flipCoord i x i = !x i := by simp [flipCoord]
  rw [hf]
  set w := radWithout u i x
  set a := |u i|
  have ha : 0 < a := abs_pos.mpr hui
  have hftc : ∫ z in (-a)..a, steinS' (w + z) = steinS (w + a) - steinS (w - a) := by
    have hcont : Continuous (fun z : ℝ => steinS' (w + z)) := by
      have hS' : Continuous steinS' := by
        have heq : steinS' = fun y => |y| + steinG y := funext steinS'_eq
        rw [heq]
        exact continuous_abs.add (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_steinG y).continuousAt)
      exact hS'.comp (continuous_const.add continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z : ℝ => steinS (w + z)) (f' := fun z : ℝ => steinS' (w + z))
      (a := -a) (b := a)
      (fun z _ => ((hasDerivAt_steinS (w + z)).comp z ((hasDerivAt_id' z).const_add w)).congr_deriv (by ring))
      (hcont.intervalIntegrable (-a) a)
    rwa [← sub_eq_add_neg] at h
  rw [hftc]
  cases x i <;> rcases lt_or_gt_of_ne hui with hlt | hgt
  · have ha_eq : a = -u i := abs_of_neg hlt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_false, ← sub_eq_add_neg, sub_neg_eq_add]; field_simp [hui]; ring
  · have ha_eq : a = u i := abs_of_pos hgt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_false, ← sub_eq_add_neg]; field_simp [hui]; ring
  · have ha_eq : a = -u i := abs_of_neg hlt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_true, ← sub_eq_add_neg, sub_neg_eq_add]; field_simp [hui]; ring
  · have ha_eq : a = u i := abs_of_pos hgt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_true, ← sub_eq_add_neg]; field_simp [hui]; ring

/-- **Master Peano–Stein–Fejér Khintchine Bound**:
for any normalized Rademacher sum `W = ∑ u_i X_i` (`∑ u_i² = 1`, `∀ i, |u_i| ≤ δ`, `0 < δ < 1`)
and any lower bound `I ∈ [0, 3 / 4]` satisfying `I ≤ E[steinI 3 |W_{-i} + z|]` for every `u_i ≠ 0`
and every deterministic `|z| ≤ |u_i|`,
`E|W| ≤ a₀ * (1 + (1 / (2 * √(1 - δ²)) - I / 3) * δ²)`. -/
theorem khintchine_stein_master {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} {δ I : ℝ}
    (hnorm : pow_sum u 2 = 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu : ∀ i, |u i| ≤ δ)
    (hI0 : 0 ≤ I) (hI34 : I ≤ 3 / 4)
    (hI_lb : ∀ (i : ι), u i ≠ 0 → ∀ z : ℝ, |z| ≤ |u i| →
      I ≤ E (fun x => steinI 3 |radWithout u i x + z|)) :
    E (fun x => |radSum u x|) ≤
      a0 * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2) := by
  -- Step 1: Stein identity `E|W| - a₀ = ∑_i u_i² * E[s'(W) - (X_i / u_i) s(W)]`.
  have hstein_decomp : E (fun x => |radSum u x|) - a0 =
      ∑ i : ι, if u i = 0 then 0 else
        u i ^ 2 * (E (fun x => steinS' (radSum u x)) -
          E (fun x => (sgn (x i) / u i) * steinS (radSum u x))) := by
    have h1 : E (fun x => |radSum u x|) - a0 =
        E (fun x => steinS' (radSum u x)) - E (fun x => radSum u x * steinS (radSum u x)) := by
      rw [← E_const (ι := ι) a0, ← E_sub, ← E_sub]
      congr 1; funext x; linarith [stein_eq (radSum u x)]
    have h2 : E (fun x => radSum u x * steinS (radSum u x)) =
        ∑ i : ι, u i * E (fun x => sgn (x i) * steinS (radSum u x)) := by
      have hrew : (fun x => radSum u x * steinS (radSum u x)) =
          fun x => ∑ i : ι, u i * (sgn (x i) * steinS (radSum u x)) := by
        funext x; unfold radSum; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, E_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [E_smul]
    have h3 : E (fun x => steinS' (radSum u x)) =
        ∑ i : ι, u i ^ 2 * E (fun x => steinS' (radSum u x)) := by
      rw [← Finset.sum_mul]; unfold pow_sum at hnorm; rw [hnorm, one_mul]
    rw [h1, h2]
    conv_lhs => rw [h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hui : u i = 0
    · rw [if_pos hui, hui]; ring
    · rw [if_neg hui]
      have hrew : (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
          fun x => (1 / u i) * (sgn (x i) * steinS (radSum u x)) := funext fun x => by ring
      rw [hrew, E_smul]; field_simp [hui]
  -- Step 2: bound each nonzero coordinate term `T_i` by
  -- `a₀ * (δ / (2 √(1 - δ²)) * |u_i|³ - (I / 3) * u_i⁴)`.
  have hcoord : ∀ i : ι,
      (if u i = 0 then 0 else
        u i ^ 2 * (E (fun x => steinS' (radSum u x)) -
          E (fun x => (sgn (x i) / u i) * steinS (radSum u x)))) ≤
      a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * |u i| ^ 3 - (I / 3) * u i ^ 4) := by
    intro i
    by_cases hui : u i = 0
    · rw [if_pos hui, hui, abs_zero]; norm_num
    · rw [if_neg hui]
      set a := |u i|
      have ha : 0 < a := abs_pos.mpr hui
      have ha_le : a ≤ δ := hu i
      have h1sub : 0 < 1 - δ ^ 2 := by nlinarith
      have h1sub_i : 0 < 1 - u i ^ 2 := by
        have : u i ^ 2 ≤ δ ^ 2 := by rw [← sq_abs (u i)]; nlinarith
        linarith
      -- Rewrite the coordinate difference using `E_comp_radSum_coord` and `E_coord_steinS`.
      have hdiff_eq : E (fun x => steinS' (radSum u x)) -
          E (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
          (a / 2) * E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) +
          E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)) := by
        rw [E_comp_radSum_coord u i steinS', E_coord_steinS u hui, ← E_sub, ← E_smul, ← E_add]
        congr 1; funext x
        have hs1 := steinS'_eq (radWithout u i x + a)
        have hs2 := steinS'_eq (radWithout u i x - a)
        have hcont_abs : Continuous (fun z : ℝ => |radWithout u i x + z|) :=
          continuous_abs.comp (continuous_const.add continuous_id)
        have hcont_g : Continuous (fun z : ℝ => steinG (radWithout u i x + z)) :=
          (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_steinG y).continuousAt).comp
            (continuous_const.add continuous_id)
        have hint_split : ∫ z in (-a)..a, steinS' (radWithout u i x + z) =
            (∫ z in (-a)..a, |radWithout u i x + z|) + ∫ z in (-a)..a, steinG (radWithout u i x + z) := by
          have hrew : (fun z : ℝ => steinS' (radWithout u i x + z)) =
              fun z => |radWithout u i x + z| + steinG (radWithout u i x + z) :=
            funext fun z => steinS'_eq _
          rw [hrew, intervalIntegral.integral_add (hcont_abs.intervalIntegrable (-a) a)
            (hcont_g.intervalIntegrable (-a) a)]
        rw [hs1, hs2, hint_split]
        have hp1 := abs_peano_identity ha (radWithout u i x)
        have hp2 := steinG_peano_identity ha (radWithout u i x)
        have ha2 : a ^ 2 = u i ^ 2 := sq_abs (u i)
        rw [ha2] at hp1
        linarith
      -- Bound Term I via Fejér majorization + reflection folding.
      have hterm1 : E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) ≤
          a0 * δ / Real.sqrt (1 - δ ^ 2) := by
        have hmaj : E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) ≤
            E (fun x => fejerK (Real.pi / (2 * δ)) (radWithout u i x)) :=
          E_mono fun x => max_zero_one_sub_le_fejerK ha ha_le (radWithout u i x)
        have hpow_i : pow_sum (Function.update u i 0) 2 = 1 - u i ^ 2 := by
          rw [pow_sum_update_zero, hnorm]
        have hv_le : ∀ j, |Function.update u i 0 j| ≤ δ := fun j => by
          by_cases h : j = i
          · subst h; simp [hδ0.le]
          · rw [Function.update_of_ne h]; exact hu j
        have hfej := E_fejerK_radSum_le hδ0 hv_le (by rw [hpow_i]; exact h1sub_i)
        rw [hpow_i] at hfej
        have hsqrt_mono : Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt (1 - u i ^ 2) := by
          apply Real.sqrt_le_sqrt
          have : u i ^ 2 ≤ δ ^ 2 := by rw [← sq_abs (u i)]; nlinarith
          linarith
        have hdiv_le : a0 * δ / Real.sqrt (1 - u i ^ 2) ≤ a0 * δ / Real.sqrt (1 - δ ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg a0_pos.le hδ0.le) (Real.sqrt_pos.mpr h1sub) hsqrt_mono
        exact le_trans hmaj (le_trans hfej hdiv_le)
      -- Bound Term II using `hI_lb` and `∫_{-a}^a (a² - z²) / (4 a) dz = a² / 3`.
      have hterm2 : E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)) ≤
          -a0 * (a ^ 2 / 3) * I := by
        -- Swap finite `E` and `∫_{-a}^a`.
        have hswap : E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)) =
            ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) *
              E (fun x => steinI 3 |radWithout u i x + z|) := by
          unfold E
          rw [← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_div]
          · refine intervalIntegral.integral_congr fun z _ => ?_
            unfold steinG''
            rw [← Finset.mul_sum]
            simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
            ring
          · intro x _
            have hcont_g'' : Continuous (fun z : ℝ => steinG'' (radWithout u i x + z)) := by
              have hI3 : ContinuousOn (steinI 3) (Set.Ici 0) :=
                fun y hy => (hasDerivAt_steinI 3 (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
              have hcomp : Continuous (fun z : ℝ => steinI 3 |radWithout u i x + z|) :=
                hI3.comp_continuous (continuous_abs.comp (continuous_const.add continuous_id))
                  (fun z => Set.mem_Ici.mpr (abs_nonneg _))
              exact continuous_const.mul hcomp
            exact (((continuous_const.sub (continuous_pow 2)).div_const (4 * a)).mul
              hcont_g'').intervalIntegrable (-a) a
        rw [hswap]
        have hker_int : ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) = a ^ 2 / 3 := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
            ((continuous_pow 2).intervalIntegrable (-a) a),
            intervalIntegral.integral_const, smul_eq_mul, integral_pow]
          field_simp [ha.ne']; ring
        have hle_int : ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) *
            E (fun x => steinI 3 |radWithout u i x + z|) ≤
            ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) * I := by
          apply intervalIntegral.integral_mono_on (by linarith)
          · have hI3 : ContinuousOn (steinI 3) (Set.Ici 0) :=
              fun y hy => (hasDerivAt_steinI 3 (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
            have hE_cont : Continuous (fun z : ℝ => E (fun x => steinI 3 |radWithout u i x + z|)) := by
              unfold E
              exact (continuous_finsetSum _ fun x _ =>
                hI3.comp_continuous (continuous_abs.comp (continuous_const.add continuous_id))
                  (fun z => Set.mem_Ici.mpr (abs_nonneg _))).div_const _
            exact ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).div_const (4 * a))).mul
              hE_cont).intervalIntegrable (-a) a
          · exact ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).div_const (4 * a))).mul
              continuous_const).intervalIntegrable (-a) a
          · intro z hz
            have hza : |z| ≤ a := abs_le.mpr hz
            have hker_nn : 0 ≤ (a ^ 2 - z ^ 2) / (4 * a) :=
              div_nonneg (by rw [← sq_abs z]; nlinarith [abs_nonneg z]) (by positivity)
            have hneg_le : -a0 * ((a ^ 2 - z ^ 2) / (4 * a)) ≤ 0 := by
              nlinarith [a0_pos]
            exact mul_le_mul_of_nonpos_left (hI_lb i hui z hza) hneg_le
        have hrhs : ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) * I = -a0 * (a ^ 2 / 3) * I := by
          have hrew : (fun z : ℝ => (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) * I) =
              fun z => (-a0 * I) * ((a ^ 2 - z ^ 2) / (4 * a)) := funext fun z => by ring
          rw [hrew, intervalIntegral.integral_const_mul, hker_int]; ring
        linarith
      rw [hdiff_eq]
      have ha2 : a ^ 2 = u i ^ 2 := sq_abs (u i)
      have ha3 : u i ^ 2 * a = |u i| ^ 3 := by rw [← ha2]; dsimp [a]; ring
      have ha4 : u i ^ 2 * a ^ 2 = u i ^ 4 := by rw [ha2]; ring
      calc u i ^ 2 * ((a / 2) * E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) +
              E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)))
          ≤ u i ^ 2 * ((a / 2) * (a0 * δ / Real.sqrt (1 - δ ^ 2)) + (-a0 * (a ^ 2 / 3) * I)) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity)) hterm2
        _ = a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * (u i ^ 2 * a) - (I / 3) * (u i ^ 2 * a ^ 2)) := by ring
        _ = a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * |u i| ^ 3 - (I / 3) * u i ^ 4) := by rw [ha3, ha4]
  -- Step 3: sum over `i`, apply Cauchy–Schwarz `S₄ ≥ S₃²`, and maximize over `S₃ ∈ [0, δ]`.
  set S3 : ℝ := ∑ i : ι, |u i| ^ 3
  set S4 : ℝ := ∑ i : ι, u i ^ 4
  have hsum_le : E (fun x => |radSum u x|) - a0 ≤
      a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4) := by
    rw [hstein_decomp]
    calc ∑ i : ι, (if u i = 0 then 0 else u i ^ 2 * (E (fun x => steinS' (radSum u x)) -
            E (fun x => (sgn (x i) / u i) * steinS (radSum u x))))
        ≤ ∑ i : ι, a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * |u i| ^ 3 - (I / 3) * u i ^ 4) :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS3_le : S3 ≤ δ := by
    calc S3 = ∑ i : ι, |u i| * u i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [← sq_abs (u i)]; ring
      _ ≤ ∑ i : ι, δ * u i ^ 2 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)
      _ = δ * pow_sum u 2 := by rw [← Finset.mul_sum]; rfl
      _ = δ := by rw [hnorm, mul_one]
  have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg fun i _ => by positivity
  have hS4_ge : S3 ^ 2 ≤ S4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => |u i|) (fun i => u i ^ 2)
    have hL : ∑ i : ι, |u i| * u i ^ 2 = S3 :=
      Finset.sum_congr rfl fun i _ => by rw [← sq_abs (u i)]; ring
    have hR1 : ∑ i : ι, |u i| ^ 2 = 1 := by
      simpa [pow_sum, sq_abs] using hnorm
    have hR2 : ∑ i : ι, (u i ^ 2) ^ 2 = S4 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR1, hR2, one_mul] at hcs
    exact hcs
  -- On `S3 ∈ [0, δ]`, `c S3 - (I/3) S3² ≤ c δ - (I/3) δ²` since `c ≥ 1/2 ≥ (2I/3)` (as `I ≤ 3/4`).
  have hsqrt_le : Real.sqrt (1 - δ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - δ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hinv_ge : 1 ≤ 1 / Real.sqrt (1 - δ ^ 2) := (one_le_div hsqrt_pos).mpr hsqrt_le
  have hquad : δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4 ≤
      (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2 := by
    have h1 : δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4 ≤
        δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S3 ^ 2 := by nlinarith
    have hdiff : (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2 -
        (δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S3 ^ 2) =
        (δ - S3) * (δ / (2 * Real.sqrt (1 - δ ^ 2)) - (I / 3) * (δ + S3)) := by ring
    have hfac2 : 0 ≤ δ / (2 * Real.sqrt (1 - δ ^ 2)) - (I / 3) * (δ + S3) := by
      have ha_ge : δ / 2 ≤ δ / (2 * Real.sqrt (1 - δ ^ 2)) := by
        have : δ / (2 * Real.sqrt (1 - δ ^ 2)) = (δ / 2) * (1 / Real.sqrt (1 - δ ^ 2)) := by ring
        rw [this]; nlinarith
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hS3_le) hfac2]
  have hfinal := mul_le_mul_of_nonneg_left hquad a0_pos.le
  linarith

/-- **Lemma 3.2 (1) — Basic Khintchine Cap (Rows 76–82)**:
`E|W| ≤ a₀ (1 + δ² / (2 √(1 - δ²))) ≤ a₀ (1 + δ² / √(1 - δ²))`. -/
theorem khintchine_stein_part1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} {δ : ℝ} (hnorm : pow_sum u 2 = 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hu : ∀ i, |u i| ≤ δ) :
    E (fun x => |radSum u x|) ≤ a0 * (1 + δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2))) := by
  have h := khintchine_stein_master hnorm hδ0 hδ1 hu (le_refl 0) (by norm_num)
    (fun i _ z _ => HC.E_nonneg_of fun x => steinI_nonneg 3 _)
  convert h using 2; ring

/-! ## The level-one cap -/

theorem fc_single_eq {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) :
    fc g {i} = E (fun x => g x * sgn (x i)) := by
  simp [fc, SymQStab.Spec.expect, E, SymQStab.Structure.chi, sgn, Fintype.card_fin]

/-- The level-one cap: if all level-one coefficients are at most `θ`, then `W₁ ≤ w`. -/
theorem cap {N : ℕ} (g : (Fin N → Bool) → ℝ) (hB : IsBoolean g) {θ w t δ c : ℝ}
    (hfc : ∀ i : Fin N, |fc g {i}| ≤ θ) (ht : 0 < t) (htw : t ^ 2 ≤ w) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθ : θ ≤ δ * t) (hc : 0 < c) (hc2 : c ^ 2 ≤ 1 - δ ^ 2)
    (hfin : 399 / 500 * (1 + δ ^ 2 / (2 * c)) ≤ t) : W1 g ≤ w := by
  by_contra hW
  push Not at hW
  set W := W1 g with hWdef
  have hWpos : 0 < W := lt_of_le_of_lt ((sq_nonneg t).trans htw) hW
  set s := Real.sqrt W with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hWpos
  have hss : s * s = W := Real.mul_self_sqrt hWpos.le
  have hst : t < s := Real.lt_sqrt_of_sq_lt (lt_of_le_of_lt htw hW)
  set u : Fin N → ℝ := fun i => fc g {i} / s with hudef
  have hnorm : pow_sum u 2 = 1 := by
    unfold pow_sum
    have h1 : ∑ i, u i ^ 2 = (∑ i, fc g {i} ^ 2) / (s * s) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp only [hudef]; rw [div_pow, sq s]
    rw [h1, hss]
    exact div_self hWpos.ne'
  have hu : ∀ i, |u i| ≤ δ := by
    intro i
    simp only [hudef]
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    exact (hfc i).trans (hθ.trans (mul_le_mul_of_nonneg_left hst.le hδ0.le))
  have hEgL : E (fun x => g x * radSum u x) = s := by
    have h1 : (fun x => g x * radSum u x) = fun x => ∑ i, u i * (g x * sgn (x i)) := by
      funext x
      unfold radSum
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, E_sum]
    simp_rw [E_smul, ← fc_single_eq]
    have h2 : ∑ i, u i * fc g {i} = W / s := by
      rw [hWdef, W1, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp only [hudef]; ring
    rw [h2, div_eq_iff hs0.ne', hss]
  have hle : E (fun x => g x * radSum u x) ≤ E (fun x => |radSum u x|) := by
    apply E_mono
    intro x
    rcases hB x with h | h <;> rw [h]
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have hK := khintchine_stein_part1 hnorm hδ0 hδ1 hu
  have hsq : c ≤ Real.sqrt (1 - δ ^ 2) := Real.le_sqrt_of_sq_le hc2
  have hfrac : δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2)) ≤ δ ^ 2 / (2 * c) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) (by linarith) (by linarith)
  have ha0 := a0_lt_kappa
  unfold kappa at ha0
  have hb : a0 * (1 + δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2))) ≤ 399 / 500 * (1 + δ ^ 2 / (2 * c)) :=
    mul_le_mul ha0.le (by linarith) (by positivity) (by norm_num)
  linarith

end LevelOneCapAux

namespace DualAux

open QStab QStab.Sec9

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The dual function `f*(x) = -f(-x)` ((M) l. 2543). -/
def dualFun' (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  -f (fun i => !x i)

omit [Fintype ι] [DecidableEq ι] in
theorem isBoolean_dualFun' {f : (ι → Bool) → ℝ} (hB : IsBoolean f) : IsBoolean (dualFun' f) := by
  intro x
  unfold dualFun'
  rcases hB (fun i => !x i) with h | h <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
theorem monotone_dualFun' {f : (ι → Bool) → ℝ} (hmono : Monotone f) : Monotone (dualFun' f) := by
  intro x y hxy
  unfold dualFun'
  have hnyx : (fun i => !y i) ≤ (fun i => !x i) := by
    intro i
    have hi : x i ≤ y i := hxy i
    revert hi
    change x i ≤ y i → (!y i) ≤ (!x i)
    cases x i <;> cases y i <;> simp
  linarith [hmono hnyx]

theorem E_dualFun' (f : (ι → Bool) → ℝ) : E (dualFun' f) = -E f := by
  have h1 : E (dualFun' f) = E (fun x => (-1 : ℝ) * f (fun i => !x i)) := by
    congr 1; funext x; unfold dualFun'; ring
  rw [h1, E_smul, E_comp_not]
  ring

theorem T_dualFun' (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (dualFun' f) x = -T ρ f (fun i => !x i) := by
  have h1 : dualFun' f = fun y => (-1 : ℝ) * f (reflectMask (fun _ => true) y) := by
    funext y
    unfold dualFun' reflectMask
    simp
  rw [h1, T_smul, T_comp_reflectMask]
  unfold reflectMask
  simp

theorem E_G_dualFun' (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    E (fun x => G ((1 + T ρ (dualFun' f) x) / 2)) =
      E (fun x => G (1 - (1 + T ρ f x) / 2)) := by
  have h : ∀ x, (1 + T ρ (dualFun' f) x) / 2 = 1 - (1 + T ρ f (fun i => !x i)) / 2 := by
    intro x
    rw [T_dualFun']
    ring
  simp_rw [h]
  exact E_comp_not (fun y => G (1 - (1 + T ρ f y) / 2))

end DualAux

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

/-- A tangent `D v ≤ d0 + d1 v²` (in units of `10⁻⁸`), meant for `v` below `q/1000`. -/
structure Tg where
  (q d0 d1 S W : ℤ)

def Tg.ok (x : Tg) : Bool :=
  decide (0 < x.S) && (decide (0 < x.W) &&
  (decide (-100000000000000 ≤ 4 * (x.S * x.W) * x.d1) &&
    decide (100000000 * (1000 * ((x.S + 1000) * (x.S + 1000)) + 2 * (x.S * (x.W * x.W))) ≤
      4000 * (x.S * x.W) * x.d0)))

theorem Tg.fact {x : Tg} (h : x.ok = true) :
    ∀ v : ℝ, v ^ 2 ≤ 1 → D v * 100000000 ≤ x.d0 + x.d1 * v ^ 2 := by
  simp only [Tg.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h3, h4, h7, h8⟩ := h
  have r3 : (0 : ℝ) < x.S := by exact_mod_cast h3
  have r4 : (0 : ℝ) < x.W := by exact_mod_cast h4
  have r7 := (Int.cast_le (R := ℝ)).2 h7
  have r8 := (Int.cast_le (R := ℝ)).2 h8
  push_cast at r7 r8
  intro v hv
  have h := D_le (s := (x.S : ℝ) / 1000) (w := (x.W : ℝ) / 1000) (by positivity) (by positivity) hv
  generalize (x.S : ℝ) = S at *
  generalize (x.W : ℝ) = W at *
  have hSW : 0 < S * W := mul_pos r3 r4
  have e : ((1 + ((1 - v ^ 2) / (S / 1000) + S / 1000) / 2) / (W / 1000) + W / 1000) / 2 =
      (1000 * ((S + 1000) * (S + 1000)) + 2 * (S * (W * W))) / (4000 * (S * W))
        + -1000000 / (4 * (S * W)) * v ^ 2 := by
    field_simp; ring
  rw [e] at h
  have q7 : -1000000 / (4 * (S * W)) * 100000000 ≤ (x.d1 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have q8 : (1000 * ((S + 1000) * (S + 1000)) + 2 * (S * (W * W))) / (4000 * (S * W)) * 100000000
      ≤ (x.d0 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hb := mul_le_mul_of_nonneg_right q7 (sq_nonneg v)
  linarith

/-- A segment `[p/100,q/100]` with a chord bound `F9 v ≤ al + be v²` and a tangent bound
`D v ≤ d0 + d1 v²`, the four coefficients being given in units of `10⁻⁸`. -/
structure Sg where
  (p q al be d0 d1 s w : ℤ)

/-- Integer form of the chord condition for `F9`. -/
def Sg.okF (x : Sg) : Bool :=
  let P := x.p * x.p
  let R := x.q * x.q
  decide (0 ≤ x.p) && (decide (x.p < x.q) &&
  (decide ((36000000000000 + 12600000000 * (R + P) + 840000 * (R * R + R * P + P * P)
      + 9 * (R * R * R + R * R * P + R * P * P + P * P * P)) ≤ x.be * 10000) &&
    decide (-(P * R * (12600000000 + 840000 * (R + P) + 9 * (R * R + R * P + P * P))) ≤
      x.al * 100000000)))

theorem Sg.factsF {x : Sg} (h : x.okF = true) :
    (0 : ℝ) ≤ (x.p : ℝ) / 100 ∧ (x.p : ℝ) / 100 < (x.q : ℝ) / 100 ∧
    (∀ v : ℝ, ((x.p : ℝ) / 100) ^ 2 ≤ v ^ 2 → v ^ 2 ≤ ((x.q : ℝ) / 100) ^ 2 →
      F9 v * 100000000 ≤ x.al + x.be * v ^ 2) := by
  simp only [Sg.okF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h5, h6⟩ := h
  have r1 : (0 : ℝ) ≤ x.p := by exact_mod_cast h1
  have r2 : (x.p : ℝ) < x.q := by exact_mod_cast h2
  have r5 := (Int.cast_le (R := ℝ)).2 h5
  have r6 := (Int.cast_le (R := ℝ)).2 h6
  push_cast at r5 r6
  refine ⟨by positivity, by linarith, ?_⟩
  intro v hlo hhi
  obtain ⟨p, hp⟩ : ∃ p : ℝ, (x.p : ℝ) = 100 * p := ⟨x.p / 100, by ring⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, (x.q : ℝ) = 100 * q := ⟨x.q / 100, by ring⟩
  rw [hp] at hlo r5 r6
  rw [hq] at hhi r5 r6
  rw [mul_div_cancel_left₀ _ (by norm_num : (100 : ℝ) ≠ 0)] at hlo hhi
  have hK : 0 ≤ (v ^ 2 - p ^ 2) * (q ^ 2 - v ^ 2) *
      (126 + 84 * (v ^ 2 + p ^ 2 + q ^ 2)
        + 9 * (v ^ 4 + v ^ 2 * p ^ 2 + v ^ 2 * q ^ 2 + p ^ 4 + p ^ 2 * q ^ 2 + q ^ 4)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hhi)) (by positivity)
  have hb := mul_le_mul_of_nonneg_right r5 (sq_nonneg v)
  unfold F9
  linarith only [hK, hb, r6]

def Sg.ok (x : Sg) : Bool := x.okF && Tg.ok ⟨0, x.d0, x.d1, x.s, x.w⟩

theorem Sg.facts {x : Sg} (h : x.ok = true) :
    (0 : ℝ) ≤ (x.p : ℝ) / 100 ∧ (x.p : ℝ) / 100 < (x.q : ℝ) / 100 ∧
    (∀ v : ℝ, ((x.p : ℝ) / 100) ^ 2 ≤ v ^ 2 → v ^ 2 ≤ ((x.q : ℝ) / 100) ^ 2 →
      F9 v * 100000000 ≤ x.al + x.be * v ^ 2) ∧
    (∀ v : ℝ, v ^ 2 ≤ 1 → D v * 100000000 ≤ x.d0 + x.d1 * v ^ 2) := by
  simp only [Sg.ok, Bool.and_eq_true] at h
  obtain ⟨f1, f2, f3⟩ := Sg.factsF h.1
  exact ⟨f1, f2, f3, Tg.fact h.2⟩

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
    (2 * (la + ly) + 3800000000 * k) (2 * (la - ly) - 200000000 * k)
    (4 * C - 2 * (s1.al + s2.al) - 2 * (lD * (s1.d0 + s2.d0)) - 3600000000 * k) s1.p s1.q p2 q2

theorem cell_sound {C lD lW lb la ly : ℤ} {s1 s2 : Sg} {p2 q2 l : ℤ} (hD : (0 : ℝ) ≤ lD)
    (h1 : s1.ok = true) (h2 : s2.ok = true)
    (h : cell C lD lW lb la ly s1 s2 p2 q2 l = true) (hpq : (p2 : ℝ) / 100 < q2 / 100)
    {a y : ℝ} (hl1 : (s1.p : ℝ) / 100 ≤ a + y) (hu1 : a + y ≤ s1.q / 100)
    (hl2 : (p2 : ℝ) / 100 ≤ a - y) (hu2 : a - y ≤ q2 / 100)
    (hs2 : ((s2.p : ℝ) / 100) ^ 2 ≤ (a - y) ^ 2) (hs2' : (a - y) ^ 2 ≤ ((s2.q : ℝ) / 100) ^ 2)
    (hv1 : (a + y) ^ 2 ≤ 1) (hv2 : (a - y) ^ 2 ≤ 1) (hreg : a + 10 / 9 * y ≤ 1) :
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
    (hay : a + y ≤ 1) (hreg : a + 10 / 9 * y ≤ 1) :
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
  [⟨0, 25, 0, 4420532227, 141429223, (-18092343), 980, 1410⟩,
   ⟨25, 40, (-145045556), 6741261127, 141511328, (-19133629), 940, 1390⟩,
   ⟨40, 50, (-646371600), 9874548900, 141740794, (-20503567), 890, 1370⟩,
   ⟨50, 60, (-1618010100), 13761102900, 142218876, (-22311468), 830, 1350⟩,
   ⟨60, 70, (-3568834836), 19180060500, 143112585, (-24732884), 760, 1330⟩,
   ⟨70, 80, (-7199932992), 26590464900, 145413790, (-29363401), 660, 1290⟩,
   ⟨80, 85, (-11698537641), 33619534665, 149414286, (-35714285), 560, 1250⟩,
   ⟨85, 90, (-15836187402), 39346385546, 154510929, (-42691256), 480, 1220⟩,
   ⟨90, 94, (-20586531852), 45211008323, 163959801, (-54324206), 390, 1180⟩,
   ⟨94, 97, (-25085603963), 50302760373, 180538012, (-73099415), 300, 1140⟩,
   ⟨97, 99, (-28797399940), 54247702425, 218636364, (-113636363), 200, 1100⟩,
   ⟨99, 100, (-31245065027), 56745065028, 402480770, (-300480769), 80, 1040⟩]

theorem SS_ok : ∀ s ∈ SS, s.ok = true :=
  List.all_eq_true.1 (show SS.all Sg.ok = true by decide +kernel)

theorem SS_cov : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∃ s ∈ SS, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100 := by
  intro v h0 h1
  rcases h1.lt_or_eq with h | h
  · exact chain_cover SS 0 (by decide +kernel) v (by simpa using h0) h
  · subst h
    exact ⟨SS.getLast (by simp [SS]), List.getLast_mem _, by simp only [SS]; norm_num [List.getLast],
      by simp only [SS]; norm_num [List.getLast]⟩

def LL : List ℤ := [0, 2, 5, 10, 17, 34, 67, 134, 334]

theorem cC0I : chk SS LL 9850000000 0 590 530 (-42627500000) (-3200000000) = true := by decide +kernel

theorem cC1I : chk SS LL 14300000000 0 590 530 (-47790000000) (-3200000000) = true := by decide +kernel

theorem interp {C0 C1 X A la0 la1 a M τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (n0 : 0 ≤ C0 - X + A + la0 * a + M) (n1 : 0 ≤ C1 - X + A + la1 * a + M) :
    0 ≤ (C0 + (C1 - C0) * τ) - X + A + (la0 + (la1 - la0) * τ) * a + M := by
  have k0 := mul_nonneg (sub_nonneg.2 h1) n0
  have k1 := mul_nonneg h0 n1
  linarith

theorem region {ρ a y : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : ρ * a + y ≤ ρ) : a ≤ 1 ∧ a + y ≤ 1 ∧ a + 10 / 9 * y ≤ 1 := by
  have hρ : 0 < ρ := by linarith
  have h1 : a ≤ 1 := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hρ
    linarith
  have h2 : ρ * (1 - a) ≤ 9 / 10 * (1 - a) := mul_le_mul_of_nonneg_right hr (sub_nonneg.2 h1)
  refine ⟨h1, ?_, ?_⟩ <;> linarith

theorem tau_mem {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) :
    0 ≤ (ρ ^ 2 - (17 / 20) ^ 2) / (7/80) ∧ (ρ ^ 2 - (17 / 20) ^ 2) / (7/80) ≤ 1 := by
  have h1 : (17 / 20 : ℝ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
  have h2 : ρ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hr 2
  constructor
  · exact div_nonneg (by linarith) (by norm_num)
  · rw [div_le_one (by norm_num)]; norm_num at h2 ⊢; linarith

theorem ptC1 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : ρ * a + y ≤ ρ) :
    0 ≤ ((197/2:ℝ) + (89/2:ℝ) * ((ρ ^ 2 - (17 / 20) ^ 2) / (7/80))) - (F9 (a + y) + F9 (a - y)) / 2
      - (0:ℝ) * ((D (a + y) + D (a - y)) / 2) + (590:ℝ) * a ^ 2 + (530:ℝ) * y ^ 2 + (-((590:ℝ) * ρ ^ 2)) * a + ((-32:ℝ)) * y := by
  obtain ⟨g1, g2, g3⟩ := region hl hr ha hy h
  obtain ⟨t0, t1⟩ := tau_mem hl hr
  have n0 := chk_sound SS_ok SS_cov (by norm_num) cC0I ha hy g2 g3
  have n1 := chk_sound SS_ok SS_cov (by norm_num) cC1I ha hy g2 g3
  push_cast at n0 n1
  have k0 := mul_nonneg (sub_nonneg.2 t1) n0
  have k1 := mul_nonneg t0 n1
  have e : ρ ^ 2 = (17 / 20) ^ 2 + (7/80:ℝ) * ((ρ ^ 2 - (17 / 20) ^ 2) / (7/80)) := by ring
  generalize ((ρ ^ 2 - (17 / 20) ^ 2) / (7/80)) = τ at *
  rw [e]
  linarith

/-! ### Positivity of polynomials with integer coefficients -/

theorem pos_of_mul_pos_of_pos_left' {a b : ℝ} (h : 0 < a * b) (ha : 0 < a) : 0 < b :=
  (mul_pos_iff_of_pos_left ha).1 h


noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => (a : ℝ) + x * ev l x

def mx (p : ℤ) : List ℤ → ℤ → List ℤ
  | [], k => [k]
  | b :: l, k => (p * b + k) :: mx p l b

def sh (p : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l => mx p (sh p l) a

def lbn : List ℤ → ℤ
  | [] => 0
  | a :: l => (if a ≤ 0 then a else 0) + lbn l

def lb : List ℤ → ℤ
  | [] => 0
  | a :: l => a + lbn l

def rowOk (n : ℕ) (l : List ℤ) : Bool :=
  (List.range n).all fun p => decide (0 ≤ lb (sh (p : ℤ) l))

theorem ev_mx (p : ℤ) (x : ℝ) : ∀ (l : List ℤ) (k : ℤ), ev (mx p l k) x = k + (x + p) * ev l x
  | [], k => by simp [mx, ev]
  | b :: l, k => by
    simp only [mx, ev, ev_mx p x l b]; push_cast; ring

theorem ev_sh (p : ℤ) (x : ℝ) : ∀ l : List ℤ, ev (sh p l) x = ev l (x + p)
  | [] => rfl
  | a :: l => by simp only [sh, ev_mx, ev, ev_sh p x l]

theorem lbn_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∀ (l : List ℤ) (u : ℝ), 0 ≤ u → u ≤ 1 → (lbn l : ℝ) ≤ u * ev l s
  | [], u, _, _ => by simp [lbn, ev]
  | a :: l, u, hu, hu1 => by
    have ih := lbn_le h0 h1 l (u * s) (mul_nonneg hu h0) (mul_le_one₀ hu1 h0 h1)
    have ha : (((if a ≤ 0 then a else 0 : ℤ)) : ℝ) ≤ u * a := by
      split_ifs with h
      · have : (a : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith
      · have : (0 : ℝ) ≤ a := by exact_mod_cast (not_le.1 h).le
        simpa using mul_nonneg hu this
    simp only [lbn, ev]
    push_cast at ha ⊢
    linarith only [ih, ha]

theorem lb_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ l : List ℤ, (lb l : ℝ) ≤ ev l s
  | [] => by simp [lb, ev]
  | a :: l => by
    have := lbn_le h0 h1 l s h0 h1
    simp only [lb, ev]
    push_cast
    linarith only [this]

theorem rowOk_sound {n : ℕ} {l : List ℤ} (h : rowOk n l = true) (hn : 0 < n) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ n) : 0 ≤ ev l x := by
  simp only [rowOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨p, hp, a0, a1⟩ : ∃ p : ℕ, p < n ∧ 0 ≤ x - p ∧ x - p ≤ 1 := by
    rcases h1.lt_or_eq with h2 | h2
    · refine ⟨⌊x⌋₊, (Nat.floor_lt h0).2 h2, sub_nonneg.2 (Nat.floor_le h0), ?_⟩
      linarith [(Nat.lt_floor_add_one x).le]
    · refine ⟨n - 1, by omega, ?_, ?_⟩ <;> rw [h2, Nat.cast_sub hn] <;> push_cast <;> linarith
  have e := ev_sh (p : ℤ) (x - p) l
  rw [show x - (p : ℝ) + ((p : ℤ) : ℝ) = x by push_cast; ring] at e
  rw [← e]
  have h3 : (0 : ℝ) ≤ lb (sh (p : ℤ) l) := by exact_mod_cast h p hp
  exact h3.trans (lb_le a0 a1 _)

noncomputable def ev2 : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: L, t, x => ev r x + t * ev2 L t x

theorem ev2_nonneg {n : ℕ} (hn : 0 < n) {t x : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ x) (h1 : x ≤ n) :
    ∀ L : List (List ℤ), L.all (rowOk n) = true → 0 ≤ ev2 L t x
  | [], _ => le_refl _
  | r :: L, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact add_nonneg (rowOk_sound h.1 hn h0 h1) (mul_nonneg ht (ev2_nonneg hn ht h0 h1 L h.2))

def PL1 : List (List ℤ) :=
  [[3658549614274560000000, (-952889715912448000000), 84708356986444800000, (-2919015251812800000), 67055325285312000, (-1027565277412800), 10045090715040, (-62781816969)],
   [3712070890045440000000, (-411075344177152000000), 28685075947315200000, (-1081270207987200000), 26975556453888000, (-445394374387200), 4727101512960, (-29544384456)],
   [594332931973120000000, (-62711173559296000000), 4231522603929600000, (-174746066745600000), 4745575021824000, (-84963708345600), 973226782080, (-6082667388)],
   [41873407262720000000, (-4978261886976000000), 357082508697600000, (-16157835993600000), 479066079744000, (-9335423193600), 114497268480, (-715607928)],
   [1760667955200000000, (-241863068160000000), 19009218816000000, (-942124176000000), 30564455040000, (-647586576000), 8418916800, (-52618230)],
   [51676692480000000, (-7727376384000000), 663067238400000, (-35958182400000), 1273821696000, (-29103782400), 396184320, (-2476152)],
   [1003806720000000, (-162763776000000), 15201177600000, (-896313600000), 34239744000, (-829113600), 11652480, (-72828)],
   [12533760000000, (-2193408000000), 219340800000, (-13708800000), 548352000, (-13708800), 195840, (-1224)],
   [92160000000, (-16128000000), 1612800000, (-100800000), 4032000, (-100800), 1440, (-9)]]

theorem PL1_ok : PL1.all (rowOk 20) = true := by decide +kernel

def PL2 : List (List ℤ) :=
  [[3658549614274560000000, (-2173464215445248000000), 436438559006284800000, (-32751888648292800000), 1637441410917312000, (-54613041568612800), 1161966149339040, (-15806157572169)],
   [3712070890045440000000, (-824875581847552000000), 106412633968435200000, (-7964428528627200000), 398408912229888000, (-13252765375987200), 288182451144960, (-3417547498056)],
   [594332931973120000000, (-96262671287296000000), 11440380562329600000, (-862028287545600000), 43020786541824000, (-1440692460345600), 30755373022080, (-323281619388)],
   [41873407262720000000, (-6489519998976000000), 722723622297600000, (-54186047193600000), 2721825759744000, (-90697151193600), 1851402228480, (-17474615928)],
   [1760667955200000000, (-282731420160000000), 29979484416000000, (-2200511376000000), 110156135040000, (-3591954576000), 68919076800, (-590386230)],
   [51676692480000000, (-8385398784000000), 860473958400000, (-60634022400000), 2918877696000, (-90793382400), 1629976320, (-12757752)],
   [1003806720000000, (-169214976000000), 17136537600000, (-1138233600000), 50367744000, (-1433913600), 23748480, (-173628)],
   [12533760000000, (-2193408000000), 219340800000, (-13708800000), 548352000, (-13708800), 195840, (-1224)],
   [92160000000, (-16128000000), 1612800000, (-100800000), 4032000, (-100800), 1440, (-9)]]

theorem PL2_ok : PL2.all (rowOk 20) = true := by decide +kernel

theorem ptC2 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : ρ * a + y ≤ ρ) :
    0 ≤ (F9 ρ - (530:ℝ) * ρ ^ 2 + ((530:ℝ) * ρ ^ 2 - (-32:ℝ)) * ρ) - (F9 (a + y) + F9 (a - y)) / 2
      - 0 * ((D (a + y) + D (a - y)) / 2) + (590:ℝ) * a ^ 2 + (530:ℝ) * y ^ 2 + 0 * a
      + (-((530:ℝ) * ρ ^ 2 - (-32:ℝ))) * y := by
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
  have hT : 0 ≤ 20 * ρ - 17 := by linarith only [hl]
  have hU : 0 ≤ 20 * c := by linarith only [hc0]
  have hU1 : 20 * c ≤ ((20 : ℕ) : ℝ) := by push_cast; linarith only [hc1]
  have q1 := mul_nonneg (ev2_nonneg (by norm_num) hT hU hU1 _ PL1_ok) hc0
  have q2 := mul_nonneg (ev2_nonneg (by norm_num) hT hU hU1 _ PL2_ok) hc0
  have R : ∀ u : ℝ, (F9 (u + y) + F9 (u - y)) / 2 = F9 y + u ^ 2 * (36 + 126 * (u ^ 2 + 6 * y ^ 2)
      + 84 * (u ^ 4 + 15 * u ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (u ^ 6 + 28 * u ^ 4 * y ^ 2 + 70 * u ^ 2 * y ^ 4 + 28 * y ^ 6)) := by
    intro u; unfold F9; ring
  have hm : 36 + 126 * (a ^ 2 + 6 * y ^ 2) + 84 * (a ^ 4 + 15 * a ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (a ^ 6 + 28 * a ^ 4 * y ^ 2 + 70 * a ^ 2 * y ^ 4 + 28 * y ^ 6) ≤
      36 + 126 * (c ^ 2 + 6 * y ^ 2) + 84 * (c ^ 4 + 15 * c ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (c ^ 6 + 28 * c ^ 4 * y ^ 2 + 70 * c ^ 2 * y ^ 4 + 28 * y ^ 6) := by gcongr
  have q1' : 0 ≤ F9 ρ - (530:ℝ) * ρ ^ 2 + ((530:ℝ) * ρ ^ 2 - (-32:ℝ)) * ρ - F9 y
      + (530:ℝ) * y ^ 2 - ((530:ℝ) * ρ ^ 2 - (-32:ℝ)) * y := by
    refine nonneg_of_mul_nonneg_right (a := (32768000000000000000:ℝ)) (q1.trans_eq ?_) (by norm_num)
    rw [hc]; simp only [PL1, ev2, ev, F9]; push_cast; ring
  have q2' : 0 ≤ F9 ρ - (530:ℝ) * ρ ^ 2 + ((530:ℝ) * ρ ^ 2 - (-32:ℝ)) * ρ - F9 y
      + (530:ℝ) * y ^ 2 - ((530:ℝ) * ρ ^ 2 - (-32:ℝ)) * y
      + c ^ 2 * ((590:ℝ) - (36 + 126 * (c ^ 2 + 6 * y ^ 2) + 84 * (c ^ 4 + 15 * c ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (c ^ 6 + 28 * c ^ 4 * y ^ 2 + 70 * c ^ 2 * y ^ 4 + 28 * y ^ 6))) := by
    refine nonneg_of_mul_nonneg_right (a := (32768000000000000000:ℝ)) (q2.trans_eq ?_) (by norm_num)
    rw [hc]; simp only [PL2, ev2, ev, F9]; push_cast; ring
  rw [R a]
  clear R q1 q2 hT hU hU1
  generalize 36 + 126 * (a ^ 2 + 6 * y ^ 2) + 84 * (a ^ 4 + 15 * a ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (a ^ 6 + 28 * a ^ 4 * y ^ 2 + 70 * a ^ 2 * y ^ 4 + 28 * y ^ 6) = Ra at *
  generalize 36 + 126 * (c ^ 2 + 6 * y ^ 2) + 84 * (c ^ 4 + 15 * c ^ 2 * y ^ 2 + 15 * y ^ 4)
      + 9 * (c ^ 6 + 28 * c ^ 4 * y ^ 2 + 70 * c ^ 2 * y ^ 4 + 28 * y ^ 6) = Rc at *
  have w1 : a ^ 2 * Ra ≤ a ^ 2 * Rc := mul_le_mul_of_nonneg_left hm (sq_nonneg a)
  have w2 : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ha hac 2
  rcases le_total Rc (590:ℝ) with h5 | h5
  · have := mul_nonneg (sq_nonneg a) (sub_nonneg.2 h5)
    linarith
  · have := mul_le_mul_of_nonneg_right w2 (sub_nonneg.2 h5)
    linarith

theorem fC_ok : rowOk 2 [296058999701248, (-180231791412224), 32249781741824, 1344901359872, 24464633760, 330587712, 2979984, 17136, 63] = true := by decide +kernel

theorem fC {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) :
    0 < ((9413/35:ℝ) * ρ ^ 0 + (-9311/14:ℝ) * ρ ^ 2 + (385/2:ℝ) * ρ ^ 3 + (126:ℝ) * ρ ^ 4 + (84:ℝ) * ρ ^ 6 + (9:ℝ) * ρ ^ 8) := by
  have h := rowOk_sound fC_ok (by norm_num) (x := 2 * (20 * ρ - 17)) (by linarith only [hl])
    (by push_cast; linarith only [hr])
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) (sub_nonneg.1
    (nonneg_of_mul_nonneg_right (a := (45875200000000:ℝ)) (h.trans_eq ?_) (by norm_num)))
  simp only [ev]; push_cast; ring

theorem regC {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (hcase : (3/4:ℝ) ≤ fc f {0}) (hc1 : fc f {0} < 1) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have h0 : 0 ≤ ρ := by linarith
  have h1 : ρ ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := sect_mom hb hB hm h0 h1
  have hav := sect_avg hB hm h0 h1 (C := ((197/2:ℝ) + (89/2:ℝ) * ((ρ ^ 2 - (17 / 20) ^ 2) / (7/80))))
    (C1 := F9 ρ - (530:ℝ) * ρ ^ 2 + ((530:ℝ) * ρ ^ 2 - (-32:ℝ)) * ρ) (lD := 0) (lW := (590:ℝ))
    (ka := (590:ℝ) * ρ ^ 2) (lb := (530:ℝ)) (m := (-32:ℝ)) (n := (530:ℝ) * ρ ^ 2 - (-32:ℝ))
    (by positivity) (ptC1 hl hr) (ptC2 hl hr)
  have f0 := fC hl hr
  generalize expect (fun x => F9 (noiseOp ρ f x)) = X at *
  generalize expect (fun x => D (noiseOp ρ f x)) = Y at *
  generalize expect (fun x => noiseOp ρ (g0 f) x ^ 2) = A at *
  generalize expect (fun x => noiseOp ρ (g1 f) x ^ 2) = B at *
  generalize expect (fun x => g0 f x * noiseOp ρ (g0 f) x) = p at *
  generalize expect (fun x => g1 f x * noiseOp ρ (g1 f) x) = q at *
  generalize fc f {0} = b at *
  have k2 : 0 ≤ (530:ℝ) * ρ ^ 2 * (ρ * q + b ^ 2 * (1 - ρ) - B) :=
    mul_nonneg (by positivity) (sub_nonneg.2 m2)
  have k3 : 0 ≤ (1 - b) * ((530:ℝ) * ρ ^ 2 * (1 - ρ) * (b - (3/4:ℝ))) :=
    mul_nonneg (sub_nonneg.2 hc1.le) (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h1))
      (sub_nonneg.2 hcase))
  have k4 := mul_pos (sub_pos.2 hc1) f0
  unfold F9 at *
  linarith

/-! ### Certificates using the half-order profile of the two sections -/

def cellA (C lD lW lb la lm sn sd : ℤ) (s1 s2 : Sg) (t1 t2 : Tg) (p2 q2 l : ℤ) : Bool :=
  decide (0 ≤ l) && rect9
    (200000000 * (lW * (sd * sd) + lb * (sn * sn)) - 4 * (sd * sd) * s1.be
      - lD * (t1.d1 * ((sd + sn) * (sd + sn)) + t2.d1 * ((sd - sn) * (sd - sn))))
    (200000000 * (lW * (sd * sd) + lb * (sn * sn)) - 4 * (sd * sd) * s2.be
      - lD * (t1.d1 * ((sd - sn) * (sd - sn)) + t2.d1 * ((sd + sn) * (sd + sn))))
    (400000000 * (lW * (sd * sd) - lb * (sn * sn))
      - 2 * lD * ((t1.d1 + t2.d1) * (sd * sd - sn * sn)))
    (4 * (sd * sd) * la + 4 * (sd * sn) * lm + 400000000 * l * (sd * sd + sd * sn))
    (4 * (sd * sd) * la - 4 * (sd * sn) * lm + 400000000 * l * (sd * sd - sd * sn))
    (8 * (sd * sd) * C - 4 * (sd * sd) * (s1.al + s2.al) - 4 * (sd * sd) * (lD * (t1.d0 + t2.d0))
      - 800000000 * (sd * sd) * l)
    s1.p s1.q p2 q2

theorem cellA_sound {C lD lW lb la lm sn sd : ℤ} {s1 s2 : Sg} {t1 t2 : Tg} {p2 q2 l : ℤ}
    (hD : (0 : ℝ) ≤ lD) (hsd : (0 : ℝ) < sd)
    (h1 : s1.okF = true) (h2 : s2.okF = true) (k1 : t1.ok = true) (k2 : t2.ok = true)
    (h : cellA C lD lW lb la lm sn sd s1 s2 t1 t2 p2 q2 l = true) (hpq : (p2 : ℝ) / 100 < q2 / 100)
    {a t : ℝ} (hl1 : (s1.p : ℝ) / 100 ≤ a + sd * t) (hu1 : a + sd * t ≤ s1.q / 100)
    (hl2 : (p2 : ℝ) / 100 ≤ a - sd * t) (hu2 : a - sd * t ≤ q2 / 100)
    (hs2 : ((s2.p : ℝ) / 100) ^ 2 ≤ (a - sd * t) ^ 2)
    (hs2' : (a - sd * t) ^ 2 ≤ ((s2.q : ℝ) / 100) ^ 2)
    (hz1 : (a + sn * t) ^ 2 ≤ 1) (hz2 : (a - sn * t) ^ 2 ≤ 1) (hreg : a + sn * t ≤ 1) :
    0 ≤ (C : ℝ) / 100000000 - (F9 (a + sd * t) + F9 (a - sd * t)) / 2
      - lD * ((D (a + sn * t) + D (a - sn * t)) / 2)
      + lW * a ^ 2 + lb * (sn * t) ^ 2 + la / 100000000 * a + lm / 100000000 * (sn * t) := by
  simp only [cellA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hr⟩ := h
  obtain ⟨f1, f2, f3⟩ := Sg.factsF h1
  obtain ⟨g1, g2, g3⟩ := Sg.factsF h2
  have hl' : (0 : ℝ) ≤ l := by exact_mod_cast hl
  have hq := rect9_sound hr f2 hpq hl1 hu1 hl2 hu2
  push_cast at hq
  have hs : (0 : ℝ) ≤ 4 * (sd * sd) := by positivity
  have a1 := mul_le_mul_of_nonneg_left
    (f3 (a + sd * t) (pow_le_pow_left₀ f1 hl1 2) (pow_le_pow_left₀ (f1.trans hl1) hu1 2)) hs
  have a2 := mul_le_mul_of_nonneg_left (g3 (a - sd * t) hs2 hs2') hs
  have b1 := mul_le_mul_of_nonneg_left (Tg.fact k1 _ hz1) (mul_nonneg hs hD)
  have b2 := mul_le_mul_of_nonneg_left (Tg.fact k2 _ hz2) (mul_nonneg hs hD)
  have c1 := mul_nonneg (mul_nonneg hs hl') (sub_nonneg.2 hreg)
  have hpos : (0 : ℝ) < 800000000 * (sd * sd) := by positivity
  refine nonneg_of_mul_nonneg_right ?_ hpos
  generalize F9 (a + sd * t) = X1 at *
  generalize F9 (a - sd * t) = X2 at *
  generalize D (a + sn * t) = Y1 at *
  generalize D (a - sn * t) = Y2 at *
  clear h1 h2 k1 k2 hr hl1 hu1 hl2 hu2 hs2 hs2' hz1 hz2 hreg f3 g3 f1 f2 g1 g2 hpos hs hl hl' hpq hD hsd
  linarith

def mn (x y : ℤ) : ℤ := if x ≤ y then x else y

def pick (T : List Tg) (x k : ℤ) : Option Tg := T.find? fun t => decide (10 * x ≤ k * t.q)

def tryA (T : List Tg) (ls : List ℤ) (C lD lW lb la lm sn sd : ℤ) (s1 s2 : Sg) (p2 q2 : ℤ) : Bool :=
  let c1 := s1.p * (sd + sn) - q2 * (sn - sd) + mn (s1.q * (sd + sn) - p2 * (sn - sd)) (200 * sd)
  let c2 := mn (q2 * (sd + sn) - s1.p * (sn - sd)) (200 * sd)
    - mn (s1.q * (sn - sd) - p2 * (sd + sn)) (200 * sd)
  match pick T (mn c1 (400 * sd)) (4 * sd),
      pick T (mn (if 0 ≤ c2 then c2 else -c2) (400 * sd)) (4 * sd) with
  | some t1, some t2 => ls.any fun l => cellA C lD lW lb la lm sn sd s1 s2 t1 t2 p2 q2 l
  | _, _ => false

theorem tryA_sound {T : List Tg} {ls : List ℤ} {C lD lW lb la lm sn sd : ℤ} {s1 s2 : Sg} {p2 q2 : ℤ}
    (hT : ∀ t ∈ T, t.ok = true)
    (h : tryA T ls C lD lW lb la lm sn sd s1 s2 p2 q2 = true) :
    ∃ t1 t2 l, t1.ok = true ∧ t2.ok = true ∧
      cellA C lD lW lb la lm sn sd s1 s2 t1 t2 p2 q2 l = true := by
  unfold tryA at h
  simp only at h
  split at h
  · next t1 t2 e1 e2 =>
    simp only [List.any_eq_true] at h
    obtain ⟨l, _, hl⟩ := h
    exact ⟨t1, t2, l, hT _ (List.mem_of_find?_eq_some e1), hT _ (List.mem_of_find?_eq_some e2), hl⟩
  · exact absurd h (by simp)

def chkA (S : List Sg) (T : List Tg) (ls : List ℤ) (C lD lW lb la lm sn sd : ℤ) : Bool :=
  S.all fun s1 => S.all fun s2 => decide (s1.q ≤ s2.p) ||
    (tryA T ls C lD lW lb la lm sn sd s1 s2 s2.p s2.q &&
      tryA T ls C lD lW lb la lm sn sd s1 s2 (-s2.q) (-s2.p))

theorem chkA_sound {S : List Sg} {T : List Tg} {ls : List ℤ} {C lD lW lb la lm sn sd : ℤ}
    (hS : ∀ s ∈ S, s.okF = true) (hT : ∀ t ∈ T, t.ok = true)
    (hcov : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∃ s ∈ S, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100)
    (hD : (0 : ℝ) ≤ lD) (hsd : (0 : ℝ) < sd) (hsn : (sd : ℝ) ≤ sn)
    (h : chkA S T ls C lD lW lb la lm sn sd = true) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hreg : a + b ≤ 1) :
    0 ≤ (C : ℝ) / 100000000 - (F9 (a + sd / sn * b) + F9 (a - sd / sn * b)) / 2
      - lD * ((D (a + b) + D (a - b)) / 2)
      + lW * a ^ 2 + lb * b ^ 2 + la / 100000000 * a + lm / 100000000 * b := by
  have hsn0 : (0 : ℝ) < sn := lt_of_lt_of_le hsd hsn
  obtain ⟨t, rfl⟩ : ∃ t, b = sn * t := ⟨b / sn, by field_simp⟩
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_right hb hsn0
  rw [show (sd : ℝ) / sn * (sn * t) = sd * t by field_simp]
  have hle : (sd : ℝ) * t ≤ sn * t := mul_le_mul_of_nonneg_right hsn ht
  have hy : 0 ≤ (sd : ℝ) * t := mul_nonneg hsd.le ht
  have hay : a + sd * t ≤ 1 := by linarith
  simp only [chkA, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨s1, m1, l1, u1⟩ := hcov (a + sd * t) (by linarith) hay
  have hab : |a - sd * t| ≤ a + sd * t := abs_le.2 ⟨by linarith, by linarith⟩
  have habs1 : |a - sd * t| ≤ 1 := hab.trans hay
  have hz1 : (a + sn * t) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hreg
  have hz2 : (a - sn * t) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  have key : ∃ s2 ∈ S, ¬ s1.q ≤ s2.p ∧ (s2.p : ℝ) / 100 ≤ |a - sd * t| ∧
      |a - sd * t| ≤ s2.q / 100 := by
    obtain ⟨s2, m2, l2, u2⟩ := hcov |a - sd * t| (abs_nonneg _) habs1
    by_cases hq : s1.q ≤ s2.p
    · have hq' : (s1.q : ℝ) ≤ s2.p := by exact_mod_cast hq
      have hpq := (Sg.factsF (hS s1 m1)).2.1
      have hpq' : (s1.p : ℝ) < s1.q := by linarith
      refine ⟨s1, m1, not_le.2 (by exact_mod_cast hpq'), ?_, ?_⟩ <;> linarith
    · exact ⟨s2, m2, hq, l2, u2⟩
  obtain ⟨s2, m2, hq, l2, u2⟩ := key
  have hf2 := Sg.factsF (hS s2 m2)
  have hs2 : ((s2.p : ℝ) / 100) ^ 2 ≤ (a - sd * t) ^ 2 := by
    rw [← sq_abs (a - sd * t)]; exact pow_le_pow_left₀ hf2.1 l2 2
  have hs2' : (a - sd * t) ^ 2 ≤ ((s2.q : ℝ) / 100) ^ 2 := by
    rw [← sq_abs (a - sd * t)]; exact pow_le_pow_left₀ (abs_nonneg _) u2 2
  rcases h s1 m1 s2 m2 with h | ⟨hp, hn⟩
  · exact absurd h hq
  · rcases le_total 0 (a - sd * t) with h0 | h0
    · rw [abs_of_nonneg h0] at l2 u2
      obtain ⟨t1, t2, l, o1, o2, hc⟩ := tryA_sound hT hp
      exact cellA_sound hD hsd (hS s1 m1) (hS s2 m2) o1 o2 hc hf2.2.1 l1 u1 l2 u2 hs2 hs2' hz1 hz2
        hreg
    · rw [abs_of_nonpos h0] at l2 u2
      obtain ⟨t1, t2, l, o1, o2, hc⟩ := tryA_sound hT hn
      refine cellA_sound hD hsd (hS s1 m1) (hS s2 m2) o1 o2 hc ?_ l1 u1 ?_ ?_ hs2 hs2' hz1 hz2 hreg
      · push_cast; linarith [hf2.2.1]
      · push_cast; linarith
      · push_cast; linarith

/-! ### One-variable certificates -/

def cell1 (C lD lW ka : ℤ) (s : Sg) (t : Tg) : Bool :=
  let A := 100000000 * lW - s.be - lD * t.d1
  let E := (C - s.al - lD * t.d0) * 10000
  decide (0 ≤ E + A * (s.p * s.p) - ka * (100 * s.p)) &&
  (decide (0 ≤ E + A * (s.p * s.q) - ka * (50 * (s.p + s.q))) &&
    decide (0 ≤ E + A * (s.q * s.q) - ka * (100 * s.q)))

def chk1 (S : List Sg) (T : List Tg) (C lD lW ka : ℤ) : Bool :=
  S.all fun s => match pick T (s.p + s.q) 2 with
    | some t => cell1 C lD lW ka s t
    | none => false

theorem chk1_sound {S : List Sg} {T : List Tg} {C lD lW ka : ℤ}
    (hS : ∀ s ∈ S, s.okF = true) (hT : ∀ t ∈ T, t.ok = true)
    (hcov : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∃ s ∈ S, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100)
    (hD : (0 : ℝ) ≤ lD) (h : chk1 S T C lD lW ka = true) (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    F9 v + lD * D v - lW * v ^ 2 + ka / 100000000 * v ≤ (C : ℝ) / 100000000 := by
  simp only [chk1, List.all_eq_true] at h
  obtain ⟨s, ms, l1, u1⟩ := hcov v h0 h1
  have hs := h s ms
  split at hs
  · next t e =>
    have ht := Tg.fact (hT _ (List.mem_of_find?_eq_some e)) v (pow_le_one₀ h0 h1)
    obtain ⟨f1, f2, f3⟩ := Sg.factsF (hS s ms)
    have hf := f3 v (pow_le_pow_left₀ f1 l1 2) (pow_le_pow_left₀ h0 u1 2)
    simp only [cell1, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨c0, c1, c2⟩ := hs
    have c0 := (Int.cast_le (R := ℝ)).2 c0
    have c1 := (Int.cast_le (R := ℝ)).2 c1
    have c2 := (Int.cast_le (R := ℝ)).2 c2
    push_cast at c0 c1 c2
    have hd := mul_le_mul_of_nonneg_left ht hD
    obtain ⟨p, hp⟩ : ∃ p : ℝ, (s.p : ℝ) = 100 * p := ⟨s.p / 100, by ring⟩
    obtain ⟨q, hq⟩ : ∃ q : ℝ, (s.q : ℝ) = 100 * q := ⟨s.q / 100, by ring⟩
    rw [hp] at l1 f1 f2 c0 c1
    rw [hq] at u1 f2 c1 c2
    rw [mul_div_cancel_left₀ _ (by norm_num : (100 : ℝ) ≠ 0)] at l1 u1 f1
    rw [mul_div_cancel_left₀ _ (by norm_num : (100 : ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by norm_num : (100 : ℝ) ≠ 0)] at f2
    have x0 := sub_nonneg.2 l1
    have y0 := sub_nonneg.2 u1
    have k0 := mul_nonneg (mul_nonneg y0 y0) c0
    have k1 := mul_nonneg (mul_nonneg y0 x0) c1
    have k2 := mul_nonneg (mul_nonneg x0 x0) c2
    have hpos : 0 < (q - p) ^ 2 := by have := sub_pos.2 f2; positivity
    generalize (s.al : ℝ) = al at *
    generalize (s.be : ℝ) = be at *
    generalize (t.d0 : ℝ) = d0 at *
    generalize (t.d1 : ℝ) = d1 at *
    have key : 0 ≤ (q - p) ^ 2 * (((C : ℝ) - al - lD * d0)
        + (100000000 * lW - be - lD * d1) * v ^ 2 - ka * v) := by
      linarith only [k0, k1, k2]
    have key2 := nonneg_of_mul_nonneg_right key hpos
    linarith only [key2, hd, hf]
  · exact absurd hs (by simp)

def SIx : List Sg :=
  [⟨0, 30, 0, 4802696100, 0, 0, 1, 1⟩,
   ⟨30, 37, (-179162203), 6793387250, 0, 0, 1, 1⟩,
   ⟨37, 44, (-409501655), 8475925248, 0, 0, 1, 1⟩,
   ⟨44, 57, (-1078163984), 11929759593, 0, 0, 1, 1⟩,
   ⟨57, 77, (-4024930544), 20999524321, 0, 0, 1, 1⟩,
   ⟨77, 86, (-10961117228), 32698270625, 0, 0, 1, 1⟩,
   ⟨86, 94, (-18310072536), 42634662334, 0, 0, 1, 1⟩,
   ⟨94, 96, (-24400179511), 49527042342, 0, 0, 1, 1⟩,
   ⟨96, 98, (-27261167525), 52631413017, 0, 0, 1, 1⟩,
   ⟨98, 99, (-29596003958), 55062521339, 0, 0, 1, 1⟩,
   ⟨99, 100, (-31245065027), 56745065028, 0, 0, 1, 1⟩]

def TIx : List Tg :=
  [⟨480, 141503900, (-19072133), 941, 1393⟩,
   ⟨710, 142613091, (-23467567), 795, 1340⟩,
   ⟨850, 146700727, (-31548607), 622, 1274⟩,
   ⟨932, 157021564, (-45900194), 452, 1205⟩,
   ⟨965, 176804163, (-68974650), 316, 1147⟩,
   ⟨982, 204138283, (-98440311), 229, 1109⟩,
   ⟨988, 237745264, (-133433675), 173, 1083⟩,
   ⟨993, 274600893, (-171183632), 137, 1066⟩,
   ⟨997, 340819877, (-238322211), 100, 1049⟩,
   ⟨1000, 632409298, (-531259297), 46, 1023⟩]

theorem SIx_ok : ∀ s ∈ SIx, s.okF = true :=
  List.all_eq_true.1 (show SIx.all Sg.okF = true by decide +kernel)

theorem TIx_ok : ∀ t ∈ TIx, t.ok = true :=
  List.all_eq_true.1 (show TIx.all Tg.ok = true by decide +kernel)

theorem SIx_cov : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∃ s ∈ SIx, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100 := by
  intro v h0 h1
  rcases h1.lt_or_eq with h | h
  · exact chain_cover SIx 0 (by decide +kernel) v (by simpa using h0) h
  · subst h
    exact ⟨SIx.getLast (by simp [SIx]), List.getLast_mem _, by simp only [SIx]; norm_num [List.getLast],
      by simp only [SIx]; norm_num [List.getLast]⟩

theorem ceI00 : chkA SIx TIx [0] 51919000000 337 331 150 (-23914750000) (-200000000) 20 17 = true := by decide +kernel

theorem ceI01 : chkA SIx TIx [0] 50084000000 337 331 150 0 (-12950000000) 20 17 = true := by decide +kernel

theorem ceI10 : chkA SIx TIx [0] 54707000000 337 331 150 (-26811000000) (-200000000) 10 9 = true := by decide +kernel

theorem ceI11 : chkA SIx TIx [0] 51410000000 337 331 150 0 (-13700000000) 10 9 = true := by decide +kernel

def SIIx : List Sg :=
  [⟨0, 20, 0, 4117497600, 0, 0, 1, 1⟩,
   ⟨20, 37, (-77261956), 6049046512, 0, 0, 1, 1⟩,
   ⟨37, 44, (-409501655), 8475925248, 0, 0, 1, 1⟩,
   ⟨44, 51, (-833432545), 10665650918, 0, 0, 1, 1⟩,
   ⟨51, 63, (-1900983754), 14770038496, 0, 0, 1, 1⟩,
   ⟨63, 73, (-4441253236), 21170314341, 0, 0, 1, 1⟩,
   ⟨73, 80, (-7975094765), 27801655172, 0, 0, 1, 1⟩,
   ⟨80, 83, (-11002705743), 32532297325, 0, 0, 1, 1⟩,
   ⟨83, 88, (-14051282689), 36957579581, 0, 0, 1, 1⟩,
   ⟨88, 90, (-17314815697), 41171852576, 0, 0, 1, 1⟩,
   ⟨90, 94, (-20586531852), 45211008323, 0, 0, 1, 1⟩,
   ⟨94, 96, (-24400179511), 49527042342, 0, 0, 1, 1⟩,
   ⟨96, 98, (-27261167525), 52631413017, 0, 0, 1, 1⟩,
   ⟨98, 99, (-29596003958), 55062521339, 0, 0, 1, 1⟩,
   ⟨99, 100, (-31245065027), 56745065028, 0, 0, 1, 1⟩]

def TIIx : List Tg :=
  [⟨400, 141459873, (-18620586), 959, 1400⟩,
   ⟨610, 141955231, (-21402442), 857, 1363⟩,
   ⟨790, 144164640, (-27016629), 708, 1307⟩,
   ⟨870, 149650745, (-36057761), 556, 1247⟩,
   ⟨932, 158899057, (-48234520), 433, 1197⟩,
   ⟨965, 176804163, (-68974650), 316, 1147⟩,
   ⟨975, 198311129, (-92269648), 243, 1115⟩,
   ⟨982, 215655213, (-110527525), 206, 1098⟩,
   ⟨988, 237745264, (-133433675), 173, 1083⟩,
   ⟨993, 274600893, (-171183632), 137, 1066⟩,
   ⟨997, 340819877, (-238322211), 100, 1049⟩,
   ⟨1000, 632409298, (-531259297), 46, 1023⟩]

theorem SIIx_ok : ∀ s ∈ SIIx, s.okF = true :=
  List.all_eq_true.1 (show SIIx.all Sg.okF = true by decide +kernel)

theorem TIIx_ok : ∀ t ∈ TIIx, t.ok = true :=
  List.all_eq_true.1 (show TIIx.all Tg.ok = true by decide +kernel)

theorem SIIx_cov : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∃ s ∈ SIIx, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100 := by
  intro v h0 h1
  rcases h1.lt_or_eq with h | h
  · exact chain_cover SIIx 0 (by decide +kernel) v (by simpa using h0) h
  · subst h
    exact ⟨SIIx.getLast (by simp [SIIx]), List.getLast_mem _, by simp only [SIIx]; norm_num [List.getLast],
      by simp only [SIIx]; norm_num [List.getLast]⟩

theorem ceII00 : chkA SIIx TIIx [0] 55469000000 357 277 92 (-20013250000) (-2100000000) 20 17 = true := by decide +kernel

theorem ceII01 : chkA SIIx TIIx [0] 52622000000 357 277 92 0 (-9920000000) 20 17 = true := by decide +kernel

theorem ceII10 : chkA SIIx TIIx [0] 57833000000 357 277 92 (-22437000000) (-2100000000) 10 9 = true := by decide +kernel

theorem ceII11 : chkA SIIx TIIx [0] 55529000000 357 277 92 0 (-10380000000) 10 9 = true := by decide +kernel

def SIIIx : List Sg :=
  [⟨0, 30, 0, 4802696100, 0, 0, 1, 1⟩,
   ⟨30, 44, (-262038568), 7714235749, 0, 0, 1, 1⟩,
   ⟨44, 57, (-1078163984), 11929759593, 0, 0, 1, 1⟩,
   ⟨57, 68, (-2949985120), 17690981925, 0, 0, 1, 1⟩,
   ⟨68, 77, (-6091787121), 24485536425, 0, 0, 1, 1⟩,
   ⟨77, 86, (-10961117228), 32698270625, 0, 0, 1, 1⟩,
   ⟨86, 92, (-17291838834), 41257926663, 0, 0, 1, 1⟩,
   ⟨92, 96, (-23059923511), 48072771509, 0, 0, 1, 1⟩,
   ⟨96, 98, (-27261167525), 52631413017, 0, 0, 1, 1⟩,
   ⟨98, 99, (-29596003958), 55062521339, 0, 0, 1, 1⟩,
   ⟨99, 100, (-31245065027), 56745065028, 0, 0, 1, 1⟩]

def TIIIx : List Tg :=
  [⟨400, 141459873, (-18620586), 959, 1400⟩,
   ⟨610, 141955231, (-21402442), 857, 1363⟩,
   ⟨790, 144164640, (-27016629), 708, 1307⟩,
   ⟨870, 149650745, (-36057761), 556, 1247⟩,
   ⟨932, 158899057, (-48234520), 433, 1197⟩,
   ⟨965, 176804163, (-68974650), 316, 1147⟩,
   ⟨975, 198311129, (-92269648), 243, 1115⟩,
   ⟨982, 215655213, (-110527525), 206, 1098⟩,
   ⟨988, 237745264, (-133433675), 173, 1083⟩,
   ⟨993, 274600893, (-171183632), 137, 1066⟩,
   ⟨997, 340819877, (-238322211), 100, 1049⟩,
   ⟨1000, 632409298, (-531259297), 46, 1023⟩]

theorem SIIIx_ok : ∀ s ∈ SIIIx, s.okF = true :=
  List.all_eq_true.1 (show SIIIx.all Sg.okF = true by decide +kernel)

theorem TIIIx_ok : ∀ t ∈ TIIIx, t.ok = true :=
  List.all_eq_true.1 (show TIIIx.all Tg.ok = true by decide +kernel)

theorem SIIIx_cov : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∃ s ∈ SIIIx, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100 := by
  intro v h0 h1
  rcases h1.lt_or_eq with h | h
  · exact chain_cover SIIIx 0 (by decide +kernel) v (by simpa using h0) h
  · subst h
    exact ⟨SIIIx.getLast (by simp [SIIIx]), List.getLast_mem _, by simp only [SIIIx]; norm_num [List.getLast],
      by simp only [SIIIx]; norm_num [List.getLast]⟩

theorem ceIII00 : chkA SIIIx TIIIx [0] 34909000000 200 412 180 (-29767000000) (-300000000) 20 17 = true := by decide +kernel

theorem ceIII01 : chkA SIIIx TIIIx [0] 31904000000 200 412 180 0 (-15600000000) 20 17 = true := by decide +kernel

theorem ceIII10 : chkA SIIIx TIIIx [0] 38478000000 200 412 180 (-33372000000) (-300000000) 10 9 = true := by decide +kernel

theorem ceIII11 : chkA SIIIx TIIIx [0] 35720000000 200 412 180 0 (-16500000000) 10 9 = true := by decide +kernel

/-- Convexity in `ρ` of the averaged ninth-order potential. -/
theorem Favg_interp {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (a b : ℝ) :
    (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2 ≤
      (20 * (9 / 10 - ρ)) * ((F9 (a + 17 / 20 * b) + F9 (a - 17 / 20 * b)) / 2)
      + (20 * (ρ - 17 / 20)) * ((F9 (a + 9 / 10 * b) + F9 (a - 9 / 10 * b)) / 2) := by
  have h0 : 0 ≤ ρ := by linarith
  have hx : 0 ≤ (ρ - 17 / 20) * (9 / 10 - ρ) := mul_nonneg (by linarith) (by linarith)
  have p2 : ρ ^ 2 ≤ (-153/200:ℝ) + (7/4:ℝ) * ρ := by
    have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 0 by positivity)
    linarith only [this]
  have p4 : ρ ^ 4 ≤ (-140607/80000:ℝ) + (4291/1600:ℝ) * ρ := by
    have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 2 + (7/4:ℝ) * ρ ^ 1 + (919/400:ℝ) * ρ ^ 0 by positivity)
    linarith only [this]
  have p6 : ρ ^ 6 ≤ (-71865783/32000000:ℝ) + (1974931/640000:ℝ) * ρ := by
    have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 4 + (7/4:ℝ) * ρ ^ 3 + (919/400:ℝ) * ρ ^ 2 + (4291/1600:ℝ) * ρ ^ 1 + (469711/160000:ℝ) * ρ ^ 0 by positivity)
    linarith only [this]
  have p8 : ρ ^ 8 ≤ (-30887847927/12800000000:ℝ) + (808840627/256000000:ℝ) * ρ := by
    have := mul_nonneg hx (show 0 ≤ (1:ℝ) * ρ ^ 6 + (7/4:ℝ) * ρ ^ 5 + (919/400:ℝ) * ρ ^ 4 + (4291/1600:ℝ) * ρ ^ 3 + (469711/160000:ℝ) * ρ ^ 2 + (1974931/640000:ℝ) * ρ ^ 1 + (201881359/64000000:ℝ) * ρ ^ 0 by positivity)
    linarith only [this]
  have q2 := mul_le_mul_of_nonneg_right p2
    (show 0 ≤ b ^ 2 * (36 + 126 * 6 * a ^ 2 + 84 * 15 * a ^ 4 + 9 * 28 * a ^ 6) by positivity)
  have q4 := mul_le_mul_of_nonneg_right p4
    (show 0 ≤ b ^ 4 * (126 + 84 * 15 * a ^ 2 + 9 * 70 * a ^ 4) by positivity)
  have q6 := mul_le_mul_of_nonneg_right p6 (show 0 ≤ b ^ 6 * (84 + 9 * 28 * a ^ 2) by positivity)
  have q8 := mul_le_mul_of_nonneg_right p8 (show 0 ≤ b ^ 8 * 9 by positivity)
  unfold F9
  linarith only [q2, q4, q6, q8]

theorem ptI0 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b ≤ 1) :
    0 ≤ ((20 * (9 / 10 - ρ)) * (51919/100:ℝ) + (20 * (ρ - 17 / 20)) * (54707/100:ℝ)) - (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2
      - (337:ℝ) * ((D (a + b) + D (a - b)) / 2) + (331:ℝ) * a ^ 2 + (150:ℝ) * b ^ 2 + (-((331:ℝ) * ((20 * (9 / 10 - ρ)) * (17 / 20) ^ 2 + (20 * (ρ - 17 / 20)) * (9 / 10) ^ 2))) * a + ((-2:ℝ)) * b := by
  have n0 := chkA_sound SIx_ok TIx_ok SIx_cov (by norm_num) (by norm_num) (by norm_num) ceI00 ha hb h
  have n1 := chkA_sound SIx_ok TIx_ok SIx_cov (by norm_num) (by norm_num) (by norm_num) ceI10 ha hb h
  push_cast at n0 n1
  have hF := Favg_interp hl hr a b
  have k0 := mul_nonneg (show 0 ≤ (20 * (9 / 10 - ρ)) by linarith) n0
  have k1 := mul_nonneg (show 0 ≤ (20 * (ρ - 17 / 20)) by linarith) n1
  generalize (F9 (a + 17 / 20 * b) + F9 (a - 17 / 20 * b)) / 2 = X0 at *
  generalize (F9 (a + 9 / 10 * b) + F9 (a - 9 / 10 * b)) / 2 = X1 at *
  generalize (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2 = X at *
  generalize (D (a + b) + D (a - b)) / 2 = Y at *
  linarith only [hF, k0, k1]

theorem ptI1 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b ≤ 1) :
    0 ≤ ((20 * (9 / 10 - ρ)) * (12521/25:ℝ) + (20 * (ρ - 17 / 20)) * (5141/10:ℝ)) - (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2
      - (337:ℝ) * ((D (a + b) + D (a - b)) / 2) + (331:ℝ) * a ^ 2 + (150:ℝ) * b ^ 2 + 0 * a + (-((150:ℝ) * ρ - (-2:ℝ))) * b := by
  have n0 := chkA_sound SIx_ok TIx_ok SIx_cov (by norm_num) (by norm_num) (by norm_num) ceI01 ha hb h
  have n1 := chkA_sound SIx_ok TIx_ok SIx_cov (by norm_num) (by norm_num) (by norm_num) ceI11 ha hb h
  push_cast at n0 n1
  have hF := Favg_interp hl hr a b
  have k0 := mul_nonneg (show 0 ≤ (20 * (9 / 10 - ρ)) by linarith) n0
  have k1 := mul_nonneg (show 0 ≤ (20 * (ρ - 17 / 20)) by linarith) n1
  generalize (F9 (a + 17 / 20 * b) + F9 (a - 17 / 20 * b)) / 2 = X0 at *
  generalize (F9 (a + 9 / 10 * b) + F9 (a - 9 / 10 * b)) / 2 = X1 at *
  generalize (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2 = X at *
  generalize (D (a + b) + D (a - b)) / 2 = Y at *
  linarith only [hF, k0, k1]

theorem ptII0 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b ≤ 1) :
    0 ≤ ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) - (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2
      - (357:ℝ) * ((D (a + b) + D (a - b)) / 2) + (277:ℝ) * a ^ 2 + (92:ℝ) * b ^ 2 + (-((277:ℝ) * ((20 * (9 / 10 - ρ)) * (17 / 20) ^ 2 + (20 * (ρ - 17 / 20)) * (9 / 10) ^ 2))) * a + ((-21:ℝ)) * b := by
  have n0 := chkA_sound SIIx_ok TIIx_ok SIIx_cov (by norm_num) (by norm_num) (by norm_num) ceII00 ha hb h
  have n1 := chkA_sound SIIx_ok TIIx_ok SIIx_cov (by norm_num) (by norm_num) (by norm_num) ceII10 ha hb h
  push_cast at n0 n1
  have hF := Favg_interp hl hr a b
  have k0 := mul_nonneg (show 0 ≤ (20 * (9 / 10 - ρ)) by linarith) n0
  have k1 := mul_nonneg (show 0 ≤ (20 * (ρ - 17 / 20)) by linarith) n1
  generalize (F9 (a + 17 / 20 * b) + F9 (a - 17 / 20 * b)) / 2 = X0 at *
  generalize (F9 (a + 9 / 10 * b) + F9 (a - 9 / 10 * b)) / 2 = X1 at *
  generalize (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2 = X at *
  generalize (D (a + b) + D (a - b)) / 2 = Y at *
  linarith only [hF, k0, k1]

theorem ptII1 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b ≤ 1) :
    0 ≤ ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) - (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2
      - (357:ℝ) * ((D (a + b) + D (a - b)) / 2) + (277:ℝ) * a ^ 2 + (92:ℝ) * b ^ 2 + 0 * a + (-((92:ℝ) * ρ - (-21:ℝ))) * b := by
  have n0 := chkA_sound SIIx_ok TIIx_ok SIIx_cov (by norm_num) (by norm_num) (by norm_num) ceII01 ha hb h
  have n1 := chkA_sound SIIx_ok TIIx_ok SIIx_cov (by norm_num) (by norm_num) (by norm_num) ceII11 ha hb h
  push_cast at n0 n1
  have hF := Favg_interp hl hr a b
  have k0 := mul_nonneg (show 0 ≤ (20 * (9 / 10 - ρ)) by linarith) n0
  have k1 := mul_nonneg (show 0 ≤ (20 * (ρ - 17 / 20)) by linarith) n1
  generalize (F9 (a + 17 / 20 * b) + F9 (a - 17 / 20 * b)) / 2 = X0 at *
  generalize (F9 (a + 9 / 10 * b) + F9 (a - 9 / 10 * b)) / 2 = X1 at *
  generalize (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2 = X at *
  generalize (D (a + b) + D (a - b)) / 2 = Y at *
  linarith only [hF, k0, k1]

theorem ptIII0 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b ≤ 1) :
    0 ≤ ((20 * (9 / 10 - ρ)) * (34909/100:ℝ) + (20 * (ρ - 17 / 20)) * (19239/50:ℝ)) - (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2
      - (200:ℝ) * ((D (a + b) + D (a - b)) / 2) + (412:ℝ) * a ^ 2 + (180:ℝ) * b ^ 2 + (-((412:ℝ) * ((20 * (9 / 10 - ρ)) * (17 / 20) ^ 2 + (20 * (ρ - 17 / 20)) * (9 / 10) ^ 2))) * a + ((-3:ℝ)) * b := by
  have n0 := chkA_sound SIIIx_ok TIIIx_ok SIIIx_cov (by norm_num) (by norm_num) (by norm_num) ceIII00 ha hb h
  have n1 := chkA_sound SIIIx_ok TIIIx_ok SIIIx_cov (by norm_num) (by norm_num) (by norm_num) ceIII10 ha hb h
  push_cast at n0 n1
  have hF := Favg_interp hl hr a b
  have k0 := mul_nonneg (show 0 ≤ (20 * (9 / 10 - ρ)) by linarith) n0
  have k1 := mul_nonneg (show 0 ≤ (20 * (ρ - 17 / 20)) by linarith) n1
  generalize (F9 (a + 17 / 20 * b) + F9 (a - 17 / 20 * b)) / 2 = X0 at *
  generalize (F9 (a + 9 / 10 * b) + F9 (a - 9 / 10 * b)) / 2 = X1 at *
  generalize (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2 = X at *
  generalize (D (a + b) + D (a - b)) / 2 = Y at *
  linarith only [hF, k0, k1]

theorem ptIII1 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b ≤ 1) :
    0 ≤ ((20 * (9 / 10 - ρ)) * (7976/25:ℝ) + (20 * (ρ - 17 / 20)) * (1786/5:ℝ)) - (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2
      - (200:ℝ) * ((D (a + b) + D (a - b)) / 2) + (412:ℝ) * a ^ 2 + (180:ℝ) * b ^ 2 + 0 * a + (-((180:ℝ) * ρ - (-3:ℝ))) * b := by
  have n0 := chkA_sound SIIIx_ok TIIIx_ok SIIIx_cov (by norm_num) (by norm_num) (by norm_num) ceIII01 ha hb h
  have n1 := chkA_sound SIIIx_ok TIIIx_ok SIIIx_cov (by norm_num) (by norm_num) (by norm_num) ceIII11 ha hb h
  push_cast at n0 n1
  have hF := Favg_interp hl hr a b
  have k0 := mul_nonneg (show 0 ≤ (20 * (9 / 10 - ρ)) by linarith) n0
  have k1 := mul_nonneg (show 0 ≤ (20 * (ρ - 17 / 20)) by linarith) n1
  generalize (F9 (a + 17 / 20 * b) + F9 (a - 17 / 20 * b)) / 2 = X0 at *
  generalize (F9 (a + 9 / 10 * b) + F9 (a - 9 / 10 * b)) / 2 = X1 at *
  generalize (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2 = X at *
  generalize (D (a + b) + D (a - b)) / 2 = Y at *
  linarith only [hF, k0, k1]

/-- The average of the half-order potential over the two sections of the first coordinate. -/
noncomputable def Dav {N : ℕ} (ρ : ℝ) (f : (Fin (N + 1) → Bool) → ℝ) : ℝ :=
  expect (fun x => (D (noiseOp ρ (g0 f) x + noiseOp ρ (g1 f) x)
    + D (noiseOp ρ (g0 f) x - noiseOp ρ (g1 f) x)) / 2)

/-- The averaged two-state inequality with the profile of the two sections. -/
theorem sect_avg2 {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} (hB : IsBoolean f) (hm : IsMonotone f)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {C C1 lD lW ka lb m n : ℝ} (hka : 0 ≤ ka)
    (hI : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      0 ≤ C - (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2 - lD * ((D (a + b) + D (a - b)) / 2)
        + lW * a ^ 2 + lb * b ^ 2 + (-ka) * a + m * b)
    (hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      0 ≤ C1 - (F9 (a + ρ * b) + F9 (a - ρ * b)) / 2 - lD * ((D (a + b) + D (a - b)) / 2)
        + lW * a ^ 2 + lb * b ^ 2 + 0 * a + (-n) * b) :
    expect (fun x => F9 (noiseOp ρ f x)) + lD * Dav ρ f ≤
      C * (1 - fc f {0}) + C1 * fc f {0}
        + lW * expect (fun x => noiseOp ρ (g0 f) x ^ 2)
        - ka * expect (fun x => g0 f x * noiseOp ρ (g0 f) x)
        + lb * expect (fun x => noiseOp ρ (g1 f) x ^ 2)
        + m * fc f {0} - (m + n) * expect (fun x => g1 f x * noiseOp ρ (g1 f) x) := by
  have habs : |ρ| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hEB : expect (noiseOp ρ (g1 f)) = fc f {0} := by
    have e1 := plancherel (noiseOp ρ (g1 f)) (fun _ => 1)
    have e2 := fc_noiseOp ρ (g1 f) ∅
    have e3 : ∀ h : (Fin N → Bool) → ℝ, fc h ∅ = expect h := by
      intro h; unfold fc chi; simp
    rw [e3, e3, Finset.card_empty, pow_zero, one_mul] at e2
    rw [e2, expect_g1]
  unfold Dav
  rw [expect_succ, ← expect_smul, ← expect_add]
  have hpt : ∀ x : Fin N → Bool,
      (F9 (noiseOp ρ f (Fin.cons true x)) + F9 (noiseOp ρ f (Fin.cons false x))) / 2
        + lD * ((D (noiseOp ρ (g0 f) x + noiseOp ρ (g1 f) x)
          + D (noiseOp ρ (g0 f) x - noiseOp ρ (g1 f) x)) / 2) ≤
      C + (C1 - C) * g1 f x + lW * noiseOp ρ (g0 f) x ^ 2
        + (-ka) * (g0 f x * noiseOp ρ (g0 f) x) + lb * noiseOp ρ (g1 f) x ^ 2
        + m * noiseOp ρ (g1 f) x + (-(m + n)) * (g1 f x * noiseOp ρ (g1 f) x) := by
    intro x
    obtain ⟨b0, b1⟩ := sect_bound hB hm habs x
    have i1 := hI _ _ (abs_nonneg (noiseOp ρ (g0 f) x)) b0 b1
    have i2 := hII _ _ (abs_nonneg (noiseOp ρ (g0 f) x)) b0 b1
    rw [noiseOp_cons, noiseOp_cons]
    simp only [if_true, Bool.false_eq_true, if_false]
    set A := noiseOp ρ (g0 f) x
    set B := noiseOp ρ (g1 f) x
    have hF : F9 (|A| + ρ * B) + F9 (|A| - ρ * B) = F9 (A + ρ * B) + F9 (A + -ρ * B) := by
      rcases abs_cases A with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [show A + -ρ * B = A - ρ * B by ring]
      · rw [show -A + ρ * B = -(A + -ρ * B) by ring, show -A - ρ * B = -(A + ρ * B) by ring,
          F9_neg, F9_neg, add_comm]
    have hD : D (|A| + B) + D (|A| - B) = D (A + B) + D (A - B) := by
      rcases abs_cases A with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      rw [show -A + B = -(A - B) by ring, show -A - B = -(A + B) by ring, D_neg, D_neg, add_comm]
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

/-- The second-moment bound with the level-one weight that remains off the first coordinate. -/
theorem sect_mom_W {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} (hb : IsBalanced f) {ρ W : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hW : W1 f ≤ W) :
    expect (fun x => noiseOp ρ (g0 f) x ^ 2) ≤
      ρ ^ 2 * expect (fun x => g0 f x * noiseOp ρ (g0 f) x)
        + (W - fc f {0} ^ 2) * (ρ ^ 2 - ρ ^ 3) := by
  refine (sq_le (expect_g0 hb) h0 h1).trans ?_
  have hW' : W1 (g0 f) ≤ W - fc f {0} ^ 2 := by
    have e : ∀ i : Fin N, fc (g0 f) {i} = fc f {i.succ} := by
      intro i
      unfold fc
      rw [expect_succ]
      refine expect_congr fun x' => ?_
      unfold g0 chi
      simp only [Finset.prod_singleton, Fin.cons_succ]
      ring
    unfold W1 at hW ⊢
    rw [Fin.sum_univ_succ] at hW
    simp_rw [e]
    linarith
  have : 0 ≤ ρ ^ 2 - ρ ^ 3 := by nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 h1)]
  have := mul_le_mul_of_nonneg_right hW' this
  linarith

/-! ### The q = 1/2 profile at an arbitrary mean -/

open DualAux in
theorem prof_even {N : ℕ} {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f) (hm : IsMonotone f) {ρ : ℝ}
    {c : QStab.Sec9.Cell} (hc : QStab.Sec9.CellConds.{0} c) (hρ : QStab.Sec9.InCell c ρ) :
    1 + (D ρ - 1) * ((QStab.Sec9.Bhat c (expect f) + QStab.Sec9.Bhat c (-expect f)) / 2) ≤
      expect (fun x => D (noiseOp ρ f x)) := by
  have hE : ∀ g : (Fin N → Bool) → ℝ, QStab.E g = expect g := by
    intro g; unfold QStab.E expect; rw [Fintype.card_fin]
  have hT : ∀ x, QStab.T ρ f x = noiseOp ρ f x := by
    intro x; rfl
  have hB' : QStab.IsBoolean f := hB
  have hM : Monotone f := fun x y h => hm x y h
  have hp1 := (QStab.Sec9.prop96 hc hρ hB' hM).1
  have hp2 := (QStab.Sec9.prop96 hc hρ (isBoolean_dualFun' hB')
    (monotone_dualFun' hM)).1
  rw [E_dualFun', E_G_dualFun'] at hp2
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_pos hρ.1]; exact hρ.2.1.le
  have hg_bd : QStab.IsBounded f := QStab.isBounded_of_isBoolean_A hB'
  have hsum : QStab.E (fun x => QStab.Sec9.G ((1 + QStab.T ρ f x) / 2)) +
      QStab.E (fun x => QStab.Sec9.G (1 - (1 + QStab.T ρ f x) / 2)) =
      2 * (expect (fun x => D (noiseOp ρ f x)) - 1) := by
    rw [hE, hE, ← expect_add]
    have hpt : ∀ x, QStab.Sec9.G ((1 + QStab.T ρ f x) / 2) +
        QStab.Sec9.G (1 - (1 + QStab.T ρ f x) / 2) = 2 * (D (noiseOp ρ f x) + (-1)) := by
      intro x
      have hTx := abs_le.mp (QStab.abs_T_le_one hρabs hg_bd x)
      have hG := QStab.Sec9.G_add_symm (p := (1 + QStab.T ρ f x) / 2) (by linarith) (by linarith)
      have e : 2 * ((1 + QStab.T ρ f x) / 2) - 1 = QStab.T ρ f x := by ring
      rw [e] at hG
      rw [hG]
      unfold QStab.Sec9.psi
      rw [show QStab.Spec.D (QStab.T ρ f x) = D (noiseOp ρ f x) from rfl]
      ring
    rw [expect_congr hpt, expect_smul, expect_add]
    have : expect (fun _ : Fin N → Bool => (-1 : ℝ)) = -1 := by
      unfold expect; simp
    rw [this]; ring
  have hpsi : QStab.Sec9.psi ρ = D ρ - 1 := rfl
  rw [hE, hpsi] at hp1 hp2
  linarith

/-- The two sections have means `±fc f {0}`, so the profile applies to both. -/
theorem prof_sections {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) {ρ : ℝ}
    {c : QStab.Sec9.Cell} (hc : QStab.Sec9.CellConds.{0} c) (hρ : QStab.Sec9.InCell c ρ) :
    1 + (D ρ - 1) *
        ((QStab.Sec9.Bhat c (fc f {0}) + QStab.Sec9.Bhat c (-fc f {0})) / 2) ≤ Dav ρ f := by
  have e0 : expect (g0 f) = 0 := by
    have : IsBalanced (g0 f) := expect_g0 hb
    unfold expect; rw [show ∑ x, g0 f x = 0 from this, zero_div]
  have hp : (fun y => f (Fin.cons true y)) = fun y => g0 f y + g1 f y := by
    funext y; unfold g0 g1; ring
  have hq : (fun y => f (Fin.cons false y)) = fun y => g0 f y + (-1) * g1 f y := by
    funext y; unfold g0 g1; ring
  have mono : ∀ b : Bool, IsMonotone (fun y : Fin N → Bool => f (Fin.cons b y)) := by
    intro b x y h
    refine hm _ _ fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using h j
  have a1 := prof_even (f := fun y => f (Fin.cons true y)) (fun y => hB _) (mono true) hc hρ
  have a2 := prof_even (f := fun y => f (Fin.cons false y)) (fun y => hB _) (mono false) hc hρ
  have m1 : expect (fun y => f (Fin.cons true y)) = fc f {0} := by
    rw [hp, expect_add, e0, expect_g1, zero_add]
  have m2 : expect (fun y => f (Fin.cons false y)) = -fc f {0} := by
    rw [hq, expect_add, expect_smul, e0, expect_g1]; ring
  rw [m1] at a1
  rw [m2, neg_neg] at a2
  have t1 : ∀ x, noiseOp ρ (fun y => f (Fin.cons true y)) x
      = noiseOp ρ (g0 f) x + noiseOp ρ (g1 f) x := by
    intro x; rw [hp, noiseOp_add]
  have t2 : ∀ x, noiseOp ρ (fun y => f (Fin.cons false y)) x
      = noiseOp ρ (g0 f) x - noiseOp ρ (g1 f) x := by
    intro x; rw [hq, noiseOp_add, noiseOp_smul]; ring
  simp_rw [t1] at a1
  simp_rw [t2] at a2
  have hD : Dav ρ f = (expect (fun x => D (noiseOp ρ (g0 f) x + noiseOp ρ (g1 f) x))
      + expect (fun x => D (noiseOp ρ (g0 f) x - noiseOp ρ (g1 f) x))) / 2 := by
    unfold Dav
    rw [← expect_add, div_eq_inv_mul, ← expect_smul]
    refine expect_congr fun x => by ring
  rw [hD]
  linarith

theorem even2 (b : ℝ) : (QStab.Sec9.Bhat (QStab.Sec9.cell 2) b + QStab.Sec9.Bhat (QStab.Sec9.cell 2) (-b)) / 2
    = (1 - b ^ 2) * (1 + (204663299 / 10 ^ 9 : ℝ) * b ^ 2 + (710739422 / 10 ^ 9 : ℝ) * b ^ 4 + (-2495675384 / 10 ^ 9 : ℝ) * b ^ 6 + (6137658204 / 10 ^ 9 : ℝ) * b ^ 8 + (-6926286156 / 10 ^ 9 : ℝ) * b ^ 10 + (3251353580 / 10 ^ 9 : ℝ) * b ^ 12) := by
  simp only [QStab.Sec9.Bhat, QStab.Sec9.Phat, QStab.Sec9.cell, QStab.Sec9.cell2, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp [Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_succ]
  ring

theorem even3 (b : ℝ) : (QStab.Sec9.Bhat (QStab.Sec9.cell 3) b + QStab.Sec9.Bhat (QStab.Sec9.cell 3) (-b)) / 2
    = (1 - b ^ 2) * (1 + (258943480 / 10 ^ 9 : ℝ) * b ^ 2 + (552585619 / 10 ^ 9 : ℝ) * b ^ 4 + (-1676807553 / 10 ^ 9 : ℝ) * b ^ 6 + (4652531082 / 10 ^ 9 : ℝ) * b ^ 8 + (-5626654164 / 10 ^ 9 : ℝ) * b ^ 10 + (2912417237 / 10 ^ 9 : ℝ) * b ^ 12) := by
  simp only [QStab.Sec9.Bhat, QStab.Sec9.Phat, QStab.Sec9.cell, QStab.Sec9.cell3, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp [Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_succ]
  ring

theorem low3a_ok : rowOk 10 [41612335477769732234375, 94092144605863390425000, (-18410360132215579950000), 1280156842414712160000, (-51096615964559712000), 1040656029249300480, (-8696431271006208)] = true := by decide +kernel

theorem low3a {b : ℝ} (h0 : (1/10:ℝ) ≤ b) (h1 : b ≤ (1/2:ℝ)) :
    1 - (741/1000:ℝ) * b ^ 2 ≤ (1 - b ^ 2) * (1 + (258943480 / 10 ^ 9 : ℝ) * b ^ 2 + (552585619 / 10 ^ 9 : ℝ) * b ^ 4 + (-1676807553 / 10 ^ 9 : ℝ) * b ^ 6 + (4652531082 / 10 ^ 9 : ℝ) * b ^ 8 + (-5626654164 / 10 ^ 9 : ℝ) * b ^ 10 + (2912417237 / 10 ^ 9 : ℝ) * b ^ 12) := by
  have x0 : (1/100:ℝ) ≤ b ^ 2 := (by norm_num : (1/100:ℝ) ≤ (1/10:ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num) h0 2)
  have x1 : b ^ 2 ≤ (1/4:ℝ) := (pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num)
  have h := mul_nonneg (rowOk_sound low3a_ok (by norm_num) (x := (125/3:ℝ) * (b ^ 2 - (1/100:ℝ)))
    (by linarith only [x0]) (by push_cast; linarith only [x1])) (sq_nonneg b)
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := (15625000000000000000000000:ℝ)) (h.trans_eq ?_) (by norm_num))
  simp only [ev]; push_cast; ring

theorem low3b_ok : rowOk 10 [63767044280811520, (-4262712670748672), (-181931295715328), 15628456036352, (-2391794846144), 133454257456, (-2912417237)] = true := by decide +kernel

theorem low3b {b : ℝ} (h0 : (1/2:ℝ) ≤ b) (h1 : b ≤ (3/4:ℝ)) :
    1 - (4/5:ℝ) * b ^ 2 ≤ (1 - b ^ 2) * (1 + (258943480 / 10 ^ 9 : ℝ) * b ^ 2 + (552585619 / 10 ^ 9 : ℝ) * b ^ 4 + (-1676807553 / 10 ^ 9 : ℝ) * b ^ 6 + (4652531082 / 10 ^ 9 : ℝ) * b ^ 8 + (-5626654164 / 10 ^ 9 : ℝ) * b ^ 10 + (2912417237 / 10 ^ 9 : ℝ) * b ^ 12) := by
  have x0 : (1/4:ℝ) ≤ b ^ 2 := (by norm_num : (1/4:ℝ) ≤ (1/2:ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num) h0 2)
  have x1 : b ^ 2 ≤ (9/16:ℝ) := (pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num)
  have h := mul_nonneg (rowOk_sound low3b_ok (by norm_num) (x := (32:ℝ) * (b ^ 2 - (1/4:ℝ)))
    (by linarith only [x0]) (by push_cast; linarith only [x1])) (sq_nonneg b)
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := (1073741824000000000:ℝ)) (h.trans_eq ?_) (by norm_num))
  simp only [ev]; push_cast; ring

theorem low2a_ok : rowOk 10 [7353064420357046890625, 8334113964565024725000, (-1329818344326754650000), 87705595003655520000, (-3255536293405344000), 62099500048680960, (-485424488411136)] = true := by decide +kernel

theorem low2a {b : ℝ} (h0 : (1/10:ℝ) ≤ b) (h1 : b ≤ (1/2:ℝ)) :
    1 - (4/5:ℝ) * b ^ 2 ≤ (1 - b ^ 2) * (1 + (204663299 / 10 ^ 9 : ℝ) * b ^ 2 + (710739422 / 10 ^ 9 : ℝ) * b ^ 4 + (-2495675384 / 10 ^ 9 : ℝ) * b ^ 6 + (6137658204 / 10 ^ 9 : ℝ) * b ^ 8 + (-6926286156 / 10 ^ 9 : ℝ) * b ^ 10 + (3251353580 / 10 ^ 9 : ℝ) * b ^ 12) := by
  have x0 : (1/100:ℝ) ≤ b ^ 2 := (by norm_num : (1/100:ℝ) ≤ (1/10:ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num) h0 2)
  have x1 : b ^ 2 ≤ (1/4:ℝ) := (pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num)
  have h := mul_nonneg (rowOk_sound low2a_ok (by norm_num) (x := (125/3:ℝ) * (b ^ 2 - (1/100:ℝ)))
    (by linarith only [x0]) (by push_cast; linarith only [x1])) (sq_nonneg b)
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := (781250000000000000000000:ℝ)) (h.trans_eq ?_) (by norm_num))
  simp only [ev]; push_cast; ring

theorem low2b_ok : rowOk 10 [14439551962710016, (-965919929335808), (-60462606602240), 7490486839296, (-867849899840), 42404874928, (-812838395)] = true := by decide +kernel

theorem low2b {b : ℝ} (h0 : (1/2:ℝ) ≤ b) (h1 : b ≤ (3/4:ℝ)) :
    1 - (83/100:ℝ) * b ^ 2 ≤ (1 - b ^ 2) * (1 + (204663299 / 10 ^ 9 : ℝ) * b ^ 2 + (710739422 / 10 ^ 9 : ℝ) * b ^ 4 + (-2495675384 / 10 ^ 9 : ℝ) * b ^ 6 + (6137658204 / 10 ^ 9 : ℝ) * b ^ 8 + (-6926286156 / 10 ^ 9 : ℝ) * b ^ 10 + (3251353580 / 10 ^ 9 : ℝ) * b ^ 12) := by
  have x0 : (1/4:ℝ) ≤ b ^ 2 := (by norm_num : (1/4:ℝ) ≤ (1/2:ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num) h0 2)
  have x1 : b ^ 2 ≤ (9/16:ℝ) := (pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num)
  have h := mul_nonneg (rowOk_sound low2b_ok (by norm_num) (x := (32:ℝ) * (b ^ 2 - (1/4:ℝ)))
    (by linarith only [x0]) (by push_cast; linarith only [x1])) (sq_nonneg b)
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := (268435456000000000:ℝ)) (h.trans_eq ?_) (by norm_num))
  simp only [ev]; push_cast; ring

theorem half_facts {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) :
    1155 / 1000 ≤ D ρ ∧ D ρ ≤ 126 / 100 ∧ (D ρ ≤ 12 / 10 → 89 / 100 ≤ ρ) := by
  have s0 := Real.sqrt_nonneg (1 - ρ ^ 2)
  have s1 : Real.sqrt (1 - ρ ^ 2) ≤ 53 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have s2 : 43 / 100 ≤ Real.sqrt (1 - ρ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold D; exact Real.le_sqrt_of_sq_le (by linarith)
  · unfold D; exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  · intro h
    by_contra hc
    have hc := not_le.1 hc
    have s3 : 455 / 1000 ≤ Real.sqrt (1 - ρ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have : (1205 / 1000 : ℝ) ≤ D ρ := by
      unfold D; exact Real.le_sqrt_of_sq_le (by linarith)
    linarith

/-- The lower bound for the averaged half-order potential of the two sections. -/
theorem profA {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} (hb : IsBalanced f) (hB : IsBoolean f)
    (hm : IsMonotone f) {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) {κ κ' : ℝ}
    (h3 : 1 - κ * fc f {0} ^ 2 ≤ (QStab.Sec9.Bhat (QStab.Sec9.cell 3) (fc f {0})
      + QStab.Sec9.Bhat (QStab.Sec9.cell 3) (-fc f {0})) / 2)
    (h2 : 1 - κ' * fc f {0} ^ 2 ≤ (QStab.Sec9.Bhat (QStab.Sec9.cell 2) (fc f {0})
      + QStab.Sec9.Bhat (QStab.Sec9.cell 2) (-fc f {0})) / 2) :
    1 + (D ρ - 1) * (1 - κ * fc f {0} ^ 2) ≤ Dav ρ f ∨
      (89 / 100 ≤ ρ ∧ 1 + (D ρ - 1) * (1 - κ' * fc f {0} ^ 2) ≤ Dav ρ f) := by
  obtain ⟨d1, d2, d3⟩ := half_facts hl hr
  have hd : 0 ≤ D ρ - 1 := by linarith
  rcases le_total (12 / 10) (D ρ) with h | h
  · left
    have hc : QStab.Sec9.InCell (QStab.Sec9.cell 3) ρ := by
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · show (((12000 / 10000 : ℚ)) : ℝ) ≤ D ρ
        push_cast; linarith
      · show D ρ ≤ (((12600 / 10000 : ℚ)) : ℝ)
        push_cast; linarith
    refine le_trans ?_ (prof_sections hb hB hm (QStab.Sec9.cellConds_cell.{0} 3) hc)
    have := mul_le_mul_of_nonneg_left h3 hd
    linarith
  · right
    refine ⟨d3 h, ?_⟩
    have hc : QStab.Sec9.InCell (QStab.Sec9.cell 2) ρ := by
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · show (((11550 / 10000 : ℚ)) : ℝ) ≤ D ρ
        push_cast; linarith
      · show D ρ ≤ (((12000 / 10000 : ℚ)) : ℝ)
        push_cast; linarith
    refine le_trans ?_ (prof_sections hb hB hm (QStab.Sec9.cellConds_cell.{0} 2) hc)
    have := mul_le_mul_of_nonneg_left h2 hd
    linarith

theorem regI {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ V : ℝ}
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (m1 : expect (fun x => noiseOp ρ (g0 f) x ^ 2) ≤
      ρ ^ 2 * expect (fun x => g0 f x * noiseOp ρ (g0 f) x) + V * (ρ ^ 2 - ρ ^ 3))
    (m2 : expect (fun x => noiseOp ρ (g1 f) x ^ 2) ≤
      ρ * expect (fun x => g1 f x * noiseOp ρ (g1 f) x) + fc f {0} ^ 2 * (1 - ρ)) :
    expect (fun x => F9 (noiseOp ρ f x)) + (337:ℝ) * Dav ρ f ≤
      ((20 * (9 / 10 - ρ)) * (51919/100:ℝ) + (20 * (ρ - 17 / 20)) * (54707/100:ℝ)) * (1 - fc f {0}) + ((20 * (9 / 10 - ρ)) * (12521/25:ℝ) + (20 * (ρ - 17 / 20)) * (5141/10:ℝ)) * fc f {0} + (-2:ℝ) * fc f {0}
        + (331:ℝ) * (V * (ρ ^ 2 - ρ ^ 3)) + (150:ℝ) * (fc f {0} ^ 2 * (1 - ρ)) := by
  have h0 : 0 ≤ ρ := by linarith
  have h1 : ρ ≤ 1 := by linarith
  have hav := sect_avg2 hB hm h0 h1 (C := ((20 * (9 / 10 - ρ)) * (51919/100:ℝ) + (20 * (ρ - 17 / 20)) * (54707/100:ℝ))) (C1 := ((20 * (9 / 10 - ρ)) * (12521/25:ℝ) + (20 * (ρ - 17 / 20)) * (5141/10:ℝ))) (lD := (337:ℝ)) (lW := (331:ℝ))
    (ka := (331:ℝ) * ((20 * (9 / 10 - ρ)) * (17 / 20) ^ 2 + (20 * (ρ - 17 / 20)) * (9 / 10) ^ 2)) (lb := (150:ℝ)) (m := (-2:ℝ))
    (n := (150:ℝ) * ρ - (-2:ℝ))
    (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by linarith) (by norm_num))
      (mul_nonneg (by linarith) (by norm_num)))) (ptI0 hl hr) (ptI1 hl hr)
  have hp := corr_nonneg (g0 f) h0
  have hx : 0 ≤ (ρ - 17 / 20) * (9 / 10 - ρ) := mul_nonneg (by linarith) (by linarith)
  have k1 := mul_nonneg hx hp
  have k2 := mul_le_mul_of_nonneg_left m1 (show (0:ℝ) ≤ (331:ℝ) by norm_num)
  have k3 := mul_le_mul_of_nonneg_left m2 (show (0:ℝ) ≤ (150:ℝ) by norm_num)
  generalize expect (fun x => F9 (noiseOp ρ f x)) = X at *
  generalize Dav ρ f = Y at *
  generalize expect (fun x => noiseOp ρ (g0 f) x ^ 2) = A at *
  generalize expect (fun x => noiseOp ρ (g1 f) x ^ 2) = B at *
  generalize expect (fun x => g0 f x * noiseOp ρ (g0 f) x) = p at *
  generalize expect (fun x => g1 f x * noiseOp ρ (g1 f) x) = q at *
  generalize fc f {0} = b at *
  linarith only [hav, k1, k2, k3]

theorem regII {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ V : ℝ}
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (m1 : expect (fun x => noiseOp ρ (g0 f) x ^ 2) ≤
      ρ ^ 2 * expect (fun x => g0 f x * noiseOp ρ (g0 f) x) + V * (ρ ^ 2 - ρ ^ 3))
    (m2 : expect (fun x => noiseOp ρ (g1 f) x ^ 2) ≤
      ρ * expect (fun x => g1 f x * noiseOp ρ (g1 f) x) + fc f {0} ^ 2 * (1 - ρ)) :
    expect (fun x => F9 (noiseOp ρ f x)) + (357:ℝ) * Dav ρ f ≤
      ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - fc f {0}) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * fc f {0} + (-21:ℝ) * fc f {0}
        + (277:ℝ) * (V * (ρ ^ 2 - ρ ^ 3)) + (92:ℝ) * (fc f {0} ^ 2 * (1 - ρ)) := by
  have h0 : 0 ≤ ρ := by linarith
  have h1 : ρ ≤ 1 := by linarith
  have hav := sect_avg2 hB hm h0 h1 (C := ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ))) (C1 := ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ))) (lD := (357:ℝ)) (lW := (277:ℝ))
    (ka := (277:ℝ) * ((20 * (9 / 10 - ρ)) * (17 / 20) ^ 2 + (20 * (ρ - 17 / 20)) * (9 / 10) ^ 2)) (lb := (92:ℝ)) (m := (-21:ℝ))
    (n := (92:ℝ) * ρ - (-21:ℝ))
    (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by linarith) (by norm_num))
      (mul_nonneg (by linarith) (by norm_num)))) (ptII0 hl hr) (ptII1 hl hr)
  have hp := corr_nonneg (g0 f) h0
  have hx : 0 ≤ (ρ - 17 / 20) * (9 / 10 - ρ) := mul_nonneg (by linarith) (by linarith)
  have k1 := mul_nonneg hx hp
  have k2 := mul_le_mul_of_nonneg_left m1 (show (0:ℝ) ≤ (277:ℝ) by norm_num)
  have k3 := mul_le_mul_of_nonneg_left m2 (show (0:ℝ) ≤ (92:ℝ) by norm_num)
  generalize expect (fun x => F9 (noiseOp ρ f x)) = X at *
  generalize Dav ρ f = Y at *
  generalize expect (fun x => noiseOp ρ (g0 f) x ^ 2) = A at *
  generalize expect (fun x => noiseOp ρ (g1 f) x ^ 2) = B at *
  generalize expect (fun x => g0 f x * noiseOp ρ (g0 f) x) = p at *
  generalize expect (fun x => g1 f x * noiseOp ρ (g1 f) x) = q at *
  generalize fc f {0} = b at *
  linarith only [hav, k1, k2, k3]

theorem regIII {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ V : ℝ}
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (m1 : expect (fun x => noiseOp ρ (g0 f) x ^ 2) ≤
      ρ ^ 2 * expect (fun x => g0 f x * noiseOp ρ (g0 f) x) + V * (ρ ^ 2 - ρ ^ 3))
    (m2 : expect (fun x => noiseOp ρ (g1 f) x ^ 2) ≤
      ρ * expect (fun x => g1 f x * noiseOp ρ (g1 f) x) + fc f {0} ^ 2 * (1 - ρ)) :
    expect (fun x => F9 (noiseOp ρ f x)) + (200:ℝ) * Dav ρ f ≤
      ((20 * (9 / 10 - ρ)) * (34909/100:ℝ) + (20 * (ρ - 17 / 20)) * (19239/50:ℝ)) * (1 - fc f {0}) + ((20 * (9 / 10 - ρ)) * (7976/25:ℝ) + (20 * (ρ - 17 / 20)) * (1786/5:ℝ)) * fc f {0} + (-3:ℝ) * fc f {0}
        + (412:ℝ) * (V * (ρ ^ 2 - ρ ^ 3)) + (180:ℝ) * (fc f {0} ^ 2 * (1 - ρ)) := by
  have h0 : 0 ≤ ρ := by linarith
  have h1 : ρ ≤ 1 := by linarith
  have hav := sect_avg2 hB hm h0 h1 (C := ((20 * (9 / 10 - ρ)) * (34909/100:ℝ) + (20 * (ρ - 17 / 20)) * (19239/50:ℝ))) (C1 := ((20 * (9 / 10 - ρ)) * (7976/25:ℝ) + (20 * (ρ - 17 / 20)) * (1786/5:ℝ))) (lD := (200:ℝ)) (lW := (412:ℝ))
    (ka := (412:ℝ) * ((20 * (9 / 10 - ρ)) * (17 / 20) ^ 2 + (20 * (ρ - 17 / 20)) * (9 / 10) ^ 2)) (lb := (180:ℝ)) (m := (-3:ℝ))
    (n := (180:ℝ) * ρ - (-3:ℝ))
    (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by linarith) (by norm_num))
      (mul_nonneg (by linarith) (by norm_num)))) (ptIII0 hl hr) (ptIII1 hl hr)
  have hp := corr_nonneg (g0 f) h0
  have hx : 0 ≤ (ρ - 17 / 20) * (9 / 10 - ρ) := mul_nonneg (by linarith) (by linarith)
  have k1 := mul_nonneg hx hp
  have k2 := mul_le_mul_of_nonneg_left m1 (show (0:ℝ) ≤ (412:ℝ) by norm_num)
  have k3 := mul_le_mul_of_nonneg_left m2 (show (0:ℝ) ≤ (180:ℝ) by norm_num)
  generalize expect (fun x => F9 (noiseOp ρ f x)) = X at *
  generalize Dav ρ f = Y at *
  generalize expect (fun x => noiseOp ρ (g0 f) x ^ 2) = A at *
  generalize expect (fun x => noiseOp ρ (g1 f) x ^ 2) = B at *
  generalize expect (fun x => g0 f x * noiseOp ρ (g0 f) x) = p at *
  generalize expect (fun x => g1 f x * noiseOp ρ (g1 f) x) = q at *
  generalize fc f {0} = b at *
  linarith only [hav, k1, k2, k3]

theorem bern8u {x y c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (h5 : 0 ≤ c5)
    (h6 : 0 ≤ c6) (h7 : 0 ≤ c7) (h8 : 0 ≤ c8) :
    0 ≤ c0 * (x ^ 0 * y ^ 8) + c1 * (x ^ 1 * y ^ 7) + c2 * (x ^ 2 * y ^ 6) + c3 * (x ^ 3 * y ^ 5)
      + c4 * (x ^ 4 * y ^ 4) + c5 * (x ^ 5 * y ^ 3) + c6 * (x ^ 6 * y ^ 2) + c7 * (x ^ 7 * y ^ 1)
      + c8 * (x ^ 8 * y ^ 0) := by
  positivity

theorem rd0 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 87 / 100) :
    (1205681/2000:ℝ) + (-173919/100:ℝ) * ρ + (1386:ℝ) * ρ ^ 2 ≤ F9 ρ ∧
    (635969/1000000:ℝ) + (-22187/10000:ℝ) * ρ + (129/50:ℝ) * ρ ^ 2 ≤ ρ ^ 3 ∧
    (18187/10000:ℝ) + (-343/500:ℝ) * ρ ≤ D ρ := by
  have hx : 0 ≤ ρ - (17/20:ℝ) := by linarith
  have hy : 0 ≤ (87/100:ℝ) - ρ := by linarith
  have hxy := mul_nonneg hx hy
  refine ⟨?_, ?_, ?_⟩
  · have := bern8u hx hy (by norm_num : (0:ℝ) ≤ (45095369/25600000000:ℝ)) (by norm_num : (0:ℝ) ≤ (359245759/16000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (13990204943/160000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (66095522473/400000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (283797119903/1600000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (1186787390233/10000000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (5479038172463/100000000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (4599570978799/250000000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (34047886494089/10000000000000000:ℝ))
    unfold F9
    linarith only [this]
  · have h1 : (1/50:ℝ) ^ 2 - 4 * ((ρ - (17/20:ℝ)) * ((87/100:ℝ) - ρ)) = (2 * ρ - (43/25:ℝ)) ^ 2 := by ring
    have h2 := sq_nonneg (2 * ρ - (43/25:ℝ))
    have h3 := mul_nonneg hxy hy
    linarith only [h1, h2, h3]
  · have q1 : (392057/200000:ℝ) + (-3373/2000:ℝ) * ρ ≤ Real.sqrt (1 - ρ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    unfold D
    exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem rdq0 {ρ : ℝ} (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 87 / 100) :
    ((1205681/2000 : ℚ) : ℝ) + ((-173919/100 : ℚ) : ℝ) * ρ + ((1386 : ℚ) : ℝ) * ρ ^ 2 ≤ F9 ρ ∧
    ((635969/1000000 : ℚ) : ℝ) + ((-22187/10000 : ℚ) : ℝ) * ρ + ((129/50 : ℚ) : ℝ) * ρ ^ 2 ≤ ρ ^ 3 ∧
    ((18187/10000 : ℚ) : ℝ) + ((-343/500 : ℚ) : ℝ) * ρ ≤ D ρ := by
  have h := rd0 hl hr
  push_cast
  exact h

theorem rd1 {ρ : ℝ} (hl : 87 / 100 ≤ ρ) (hr : ρ ≤ 9 / 10) :
    (1412537/2000:ℝ) + (-197639/100:ℝ) * ρ + (1522:ℝ) * ρ ^ 2 ≤ F9 ρ ∧
    (5543613/8000000:ℝ) + (-46989/20000:ℝ) * ρ + (531/200:ℝ) * ρ ^ 2 ≤ ρ ^ 3 ∧
    (95343/50000:ℝ) + (-1181/1500:ℝ) * ρ ≤ D ρ := by
  have hx : 0 ≤ ρ - (87/100:ℝ) := by linarith
  have hy : 0 ≤ (9/10:ℝ) - ρ := by linarith
  have hxy := mul_nonneg hx hy
  refine ⟨?_, ?_, ?_⟩
  · have := bern8u hx hy (by norm_num : (0:ℝ) ≤ (10047886494089/10000000000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (4762293389423/125000000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (4104035493827/25000000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (362078201789/1250000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (25016535623/100000000000:ℝ)) (by norm_num : (0:ℝ) ≤ (1376361761/12500000000:ℝ)) (by norm_num : (0:ℝ) ≤ (88676027/2500000000:ℝ)) (by norm_num : (0:ℝ) ≤ (2410127/125000000:ℝ)) (by norm_num : (0:ℝ) ≤ (634889/100000000:ℝ))
    unfold F9
    linarith only [this]
  · have h1 : (3/100:ℝ) ^ 2 - 4 * ((ρ - (87/100:ℝ)) * ((9/10:ℝ) - ρ)) = (2 * ρ - (177/100:ℝ)) ^ 2 := by ring
    have h2 := sq_nonneg (2 * ρ - (177/100:ℝ))
    have h3 := mul_nonneg hxy hy
    linarith only [h1, h2, h3]
  · have q1 : (215067/100000:ℝ) + (-1429/750:ℝ) * ρ ≤ Real.sqrt (1 - ρ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    unfold D
    exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem rdq1 {ρ : ℝ} (hl : 87 / 100 ≤ ρ) (hr : ρ ≤ 9 / 10) :
    ((1412537/2000 : ℚ) : ℝ) + ((-197639/100 : ℚ) : ℝ) * ρ + ((1522 : ℚ) : ℝ) * ρ ^ 2 ≤ F9 ρ ∧
    ((5543613/8000000 : ℚ) : ℝ) + ((-46989/20000 : ℚ) : ℝ) * ρ + ((531/200 : ℚ) : ℝ) * ρ ^ 2 ≤ ρ ^ 3 ∧
    ((95343/50000 : ℚ) : ℝ) + ((-1181/1500 : ℚ) : ℝ) * ρ ≤ D ρ := by
  have h := rd1 hl hr
  push_cast
  exact h

/-! ### Positivity of biquadratic polynomials on a rectangle -/

theorem quad_pos {p0 p1 p2 r0 r1 x : ℝ} (h0 : 0 < p0 + p1 * r0 + p2 * r0 ^ 2)
    (h01 : 0 < p0 + p1 * ((r0 + r1) / 2) + p2 * (r0 * r1)) (h1 : 0 < p0 + p1 * r1 + p2 * r1 ^ 2)
    (hx : r0 ≤ x) (hy : x ≤ r1) (hr : r0 < r1) : 0 < p0 + p1 * x + p2 * x ^ 2 := by
  have a := sub_nonneg.2 hx
  have b := sub_nonneg.2 hy
  have e : (r1 - r0) ^ 2 * (p0 + p1 * x + p2 * x ^ 2) =
      (r1 - x) ^ 2 * (p0 + p1 * r0 + p2 * r0 ^ 2)
        + 2 * ((x - r0) * (r1 - x)) * (p0 + p1 * ((r0 + r1) / 2) + p2 * (r0 * r1))
        + (x - r0) ^ 2 * (p0 + p1 * r1 + p2 * r1 ^ 2) := by ring
  have hp : 0 < (r1 - r0) ^ 2 * (p0 + p1 * x + p2 * x ^ 2) := by
    rw [e]
    have k1 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg a b)) h01.le
    rcases hy.lt_or_eq with h | h
    · have := mul_pos (pow_pos (sub_pos.2 h) 2) h0
      have := mul_nonneg (sq_nonneg (x - r0)) h1.le
      linarith
    · have := mul_pos (pow_pos (show 0 < x - r0 by linarith) 2) h1
      have := mul_nonneg (sq_nonneg (r1 - x)) h0.le
      linarith
  exact pos_of_mul_pos_of_pos_left' hp (by have := sub_pos.2 hr; positivity)

def biqOk (p00 p01 p02 p10 p11 p12 p20 p21 p22 r0 r1 b0 b1 : ℚ) : Bool :=
  let q (s t x y : ℚ) : Bool := decide (0 < (p00 + p10 * s + p20 * t)
    + (p01 + p11 * s + p21 * t) * x + (p02 + p12 * s + p22 * t) * y)
  let r (s t : ℚ) : Bool :=
    q s t r0 (r0 ^ 2) && (q s t ((r0 + r1) / 2) (r0 * r1) && q s t r1 (r1 ^ 2))
  decide (r0 < r1) && (decide (b0 < b1) &&
    (r b0 (b0 ^ 2) && (r ((b0 + b1) / 2) (b0 * b1) && r b1 (b1 ^ 2))))

theorem biqOk_sound {p00 p01 p02 p10 p11 p12 p20 p21 p22 r0 r1 b0 b1 : ℚ}
    (h : biqOk p00 p01 p02 p10 p11 p12 p20 p21 p22 r0 r1 b0 b1 = true) {x b : ℝ}
    (hx : (r0 : ℝ) ≤ x) (hy : x ≤ r1) (hs : (b0 : ℝ) ≤ b) (ht : b ≤ b1) :
    0 < ((p00 : ℝ) + p01 * x + p02 * x ^ 2) + (p10 + p11 * x + p12 * x ^ 2) * b
      + (p20 + p21 * x + p22 * x ^ 2) * b ^ 2 := by
  simp only [biqOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, hb, ⟨a1, a2, a3⟩, ⟨b1', b2, b3⟩, c1, c2, c3⟩ := h
  have hr := (Rat.cast_lt (K := ℝ)).2 hr
  have hb := (Rat.cast_lt (K := ℝ)).2 hb
  have a1 := (Rat.cast_lt (K := ℝ)).2 a1
  have a2 := (Rat.cast_lt (K := ℝ)).2 a2
  have a3 := (Rat.cast_lt (K := ℝ)).2 a3
  have b1' := (Rat.cast_lt (K := ℝ)).2 b1'
  have b2 := (Rat.cast_lt (K := ℝ)).2 b2
  have b3 := (Rat.cast_lt (K := ℝ)).2 b3
  have c1 := (Rat.cast_lt (K := ℝ)).2 c1
  have c2 := (Rat.cast_lt (K := ℝ)).2 c2
  have c3 := (Rat.cast_lt (K := ℝ)).2 c3
  push_cast at a1 a2 a3 b1' b2 b3 c1 c2 c3
  have k0 := quad_pos a1 a2 a3 hx hy hr
  have k1 := quad_pos b1' b2 b3 hx hy hr
  have k2 := quad_pos c1 c2 c3 hx hy hr
  exact quad_pos (by linarith only [k0]) (by linarith only [k1]) (by linarith only [k2]) hs ht hb

theorem fin_gen {A0 A1 B0 B1 m mu v0 v1 v2 nu lam k e0 e1 e2 g0 g1 g2 h0 h1 r0 r1 b0 b1 : ℚ}
    {ρ b F d V : ℝ} (hl : (r0 : ℝ) ≤ ρ) (hr : ρ ≤ r1) (hs : (b0 : ℝ) ≤ b) (ht : b ≤ b1)
    (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) (hb0 : 0 ≤ b0) (hk0 : 0 ≤ k) (hk1 : k * b1 ^ 2 ≤ 1)
    (f1 : (e0 : ℝ) + e1 * ρ + e2 * ρ ^ 2 ≤ F) (f2 : (g0 : ℝ) + g1 * ρ + g2 * ρ ^ 2 ≤ ρ ^ 3)
    (f3 : (h0 : ℝ) + h1 * ρ ≤ d) (hV : 0 ≤ V) (hVe : V = v0 + v1 * b + v2 * b ^ 2)
    (h : biqOk (e0 - (18 * A0 - 17 * A1) + mu * v0 * g0 + lam * h0)
      (e1 - 20 * (A1 - A0) + mu * v0 * g1 + lam * h1) (e2 - mu * v0 * (1 - g2))
      ((18 * A0 - 17 * A1) - (18 * B0 - 17 * B1) - m + mu * v1 * g0)
      (20 * (A1 - A0) - 20 * (B1 - B0) + mu * v1 * g1) (-(mu * v1 * (1 - g2)))
      (mu * v2 * g0 - nu - lam * k * (h0 - 1)) (mu * v2 * g1 + nu - lam * k * h1)
      (-(mu * v2 * (1 - g2))) r0 r1 b0 b1 = true) :
    ((20 * (9 / 10 - ρ)) * (A0 : ℝ) + (20 * (ρ - 17 / 20)) * A1) * (1 - b)
      + ((20 * (9 / 10 - ρ)) * (B0 : ℝ) + (20 * (ρ - 17 / 20)) * B1) * b + m * b
      + mu * (V * (ρ ^ 2 - ρ ^ 3)) + nu * (b ^ 2 * (1 - ρ))
      - lam * (1 + (d - 1) * (1 - k * b ^ 2)) < F := by
  have B := biqOk_sound h hl hr hs ht
  have hb : (0:ℝ) ≤ b := le_trans (by exact_mod_cast hb0) hs
  have hmu' : (0:ℝ) ≤ mu := by exact_mod_cast hmu
  have hlam' : (0:ℝ) ≤ lam := by exact_mod_cast hlam
  have hk0' : (0:ℝ) ≤ k := by exact_mod_cast hk0
  have hk1' : (k:ℝ) * b1 ^ 2 ≤ 1 := by exact_mod_cast hk1
  have hK : 0 ≤ 1 - (k:ℝ) * b ^ 2 :=
    sub_nonneg.2 ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb ht 2) hk0').trans hk1')
  have k1 := mul_nonneg (mul_nonneg hmu' hV) (sub_nonneg.2 f2)
  have k2 := mul_nonneg (mul_nonneg hlam' hK) (sub_nonneg.2 f3)
  push_cast at B
  subst hVe
  linarith only [f1, k1, k2, B]

theorem comb {X lam Y P R F : ℝ} (h0 : 0 ≤ lam) (h : X + lam * Y ≤ R) (hP : P ≤ Y)
    (hF : R - lam * P < F) : X < F := by
  have := mul_le_mul_of_nonneg_left hP h0
  linarith only [this, h, hF]

theorem finI0a {ρ b : ℝ} (hl : (17/20:ℝ) ≤ ρ) (hr : ρ ≤ (87/100:ℝ)) (h0 : (1/10:ℝ) ≤ b) (h1 : b ≤ (1/5:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (51919/100:ℝ) + (20 * (ρ - 17 / 20)) * (54707/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (12521/25:ℝ) + (20 * (ρ - 17 / 20)) * (5141/10:ℝ)) * b + (-2:ℝ) * b + (331:ℝ) * (((6763/10000:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (150:ℝ) * (b ^ 2 * (1 - ρ)) - (337:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq0 (hl) hr
  have := fin_gen (A0 := (51919/100)) (A1 := (54707/100)) (B0 := (12521/25)) (B1 := (5141/10)) (m := (-2)) (mu := (331)) (v0 := (6763/10000)) (v1 := (0)) (v2 := (-1)) (nu := (150)) (lam := (337)) (k := (741/1000)) (r0 := (17/20)) (r1 := (87/100)) (b0 := (1/10)) (b1 := (1/5))
    (ρ := ρ) (b := b) (V := ((6763/10000:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finI0b {ρ b : ℝ} (hl : (87/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (1/10:ℝ) ≤ b) (h1 : b ≤ (1/5:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (51919/100:ℝ) + (20 * (ρ - 17 / 20)) * (54707/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (12521/25:ℝ) + (20 * (ρ - 17 / 20)) * (5141/10:ℝ)) * b + (-2:ℝ) * b + (331:ℝ) * (((6763/10000:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (150:ℝ) * (b ^ 2 * (1 - ρ)) - (337:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (hl) hr
  have := fin_gen (A0 := (51919/100)) (A1 := (54707/100)) (B0 := (12521/25)) (B1 := (5141/10)) (m := (-2)) (mu := (331)) (v0 := (6763/10000)) (v1 := (0)) (v2 := (-1)) (nu := (150)) (lam := (337)) (k := (741/1000)) (r0 := (87/100)) (r1 := (9/10)) (b0 := (1/10)) (b1 := (1/5))
    (ρ := ρ) (b := b) (V := ((6763/10000:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finI0c {ρ b : ℝ} (hl : (89/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (1/10:ℝ) ≤ b) (h1 : b ≤ (1/5:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (51919/100:ℝ) + (20 * (ρ - 17 / 20)) * (54707/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (12521/25:ℝ) + (20 * (ρ - 17 / 20)) * (5141/10:ℝ)) * b + (-2:ℝ) * b + (331:ℝ) * (((6763/10000:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (150:ℝ) * (b ^ 2 * (1 - ρ)) - (337:ℝ) * (1 + (D ρ - 1) * (1 - (4/5:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (by linarith) hr
  have := fin_gen (A0 := (51919/100)) (A1 := (54707/100)) (B0 := (12521/25)) (B1 := (5141/10)) (m := (-2)) (mu := (331)) (v0 := (6763/10000)) (v1 := (0)) (v2 := (-1)) (nu := (150)) (lam := (337)) (k := (4/5)) (r0 := (89/100)) (r1 := (9/10)) (b0 := (1/10)) (b1 := (1/5))
    (ρ := ρ) (b := b) (V := ((6763/10000:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finI1a {ρ b : ℝ} (hl : (17/20:ℝ) ≤ ρ) (hr : ρ ≤ (87/100:ℝ)) (h0 : (1/5:ℝ) ≤ b) (h1 : b ≤ (1/4:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (51919/100:ℝ) + (20 * (ρ - 17 / 20)) * (54707/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (12521/25:ℝ) + (20 * (ρ - 17 / 20)) * (5141/10:ℝ)) * b + (-2:ℝ) * b + (331:ℝ) * (((349/500:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (150:ℝ) * (b ^ 2 * (1 - ρ)) - (337:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq0 (hl) hr
  have := fin_gen (A0 := (51919/100)) (A1 := (54707/100)) (B0 := (12521/25)) (B1 := (5141/10)) (m := (-2)) (mu := (331)) (v0 := (349/500)) (v1 := (0)) (v2 := (-1)) (nu := (150)) (lam := (337)) (k := (741/1000)) (r0 := (17/20)) (r1 := (87/100)) (b0 := (1/5)) (b1 := (1/4))
    (ρ := ρ) (b := b) (V := ((349/500:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finI1b {ρ b : ℝ} (hl : (87/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (1/5:ℝ) ≤ b) (h1 : b ≤ (1/4:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (51919/100:ℝ) + (20 * (ρ - 17 / 20)) * (54707/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (12521/25:ℝ) + (20 * (ρ - 17 / 20)) * (5141/10:ℝ)) * b + (-2:ℝ) * b + (331:ℝ) * (((349/500:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (150:ℝ) * (b ^ 2 * (1 - ρ)) - (337:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (hl) hr
  have := fin_gen (A0 := (51919/100)) (A1 := (54707/100)) (B0 := (12521/25)) (B1 := (5141/10)) (m := (-2)) (mu := (331)) (v0 := (349/500)) (v1 := (0)) (v2 := (-1)) (nu := (150)) (lam := (337)) (k := (741/1000)) (r0 := (87/100)) (r1 := (9/10)) (b0 := (1/5)) (b1 := (1/4))
    (ρ := ρ) (b := b) (V := ((349/500:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finI1c {ρ b : ℝ} (hl : (89/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (1/5:ℝ) ≤ b) (h1 : b ≤ (1/4:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (51919/100:ℝ) + (20 * (ρ - 17 / 20)) * (54707/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (12521/25:ℝ) + (20 * (ρ - 17 / 20)) * (5141/10:ℝ)) * b + (-2:ℝ) * b + (331:ℝ) * (((349/500:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (150:ℝ) * (b ^ 2 * (1 - ρ)) - (337:ℝ) * (1 + (D ρ - 1) * (1 - (4/5:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (by linarith) hr
  have := fin_gen (A0 := (51919/100)) (A1 := (54707/100)) (B0 := (12521/25)) (B1 := (5141/10)) (m := (-2)) (mu := (331)) (v0 := (349/500)) (v1 := (0)) (v2 := (-1)) (nu := (150)) (lam := (337)) (k := (4/5)) (r0 := (89/100)) (r1 := (9/10)) (b0 := (1/5)) (b1 := (1/4))
    (ρ := ρ) (b := b) (V := ((349/500:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII0a {ρ b : ℝ} (hl : (17/20:ℝ) ≤ ρ) (hr : ρ ≤ (87/100:ℝ)) (h0 : (1/4:ℝ) ≤ b) (h1 : b ≤ (11/40:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * (((3553/5000:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq0 (hl) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (3553/5000)) (v1 := (0)) (v2 := (-1)) (nu := (92)) (lam := (357)) (k := (741/1000)) (r0 := (17/20)) (r1 := (87/100)) (b0 := (1/4)) (b1 := (11/40))
    (ρ := ρ) (b := b) (V := ((3553/5000:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII0b {ρ b : ℝ} (hl : (87/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (1/4:ℝ) ≤ b) (h1 : b ≤ (11/40:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * (((3553/5000:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (hl) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (3553/5000)) (v1 := (0)) (v2 := (-1)) (nu := (92)) (lam := (357)) (k := (741/1000)) (r0 := (87/100)) (r1 := (9/10)) (b0 := (1/4)) (b1 := (11/40))
    (ρ := ρ) (b := b) (V := ((3553/5000:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII0c {ρ b : ℝ} (hl : (89/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (1/4:ℝ) ≤ b) (h1 : b ≤ (11/40:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * (((3553/5000:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (4/5:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (by linarith) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (3553/5000)) (v1 := (0)) (v2 := (-1)) (nu := (92)) (lam := (357)) (k := (4/5)) (r0 := (89/100)) (r1 := (9/10)) (b0 := (1/4)) (b1 := (11/40))
    (ρ := ρ) (b := b) (V := ((3553/5000:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII1a {ρ b : ℝ} (hl : (17/20:ℝ) ≤ ρ) (hr : ρ ≤ (87/100:ℝ)) (h0 : (11/40:ℝ) ≤ b) (h1 : b ≤ (3/10:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * (((3623/5000:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq0 (hl) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (3623/5000)) (v1 := (0)) (v2 := (-1)) (nu := (92)) (lam := (357)) (k := (741/1000)) (r0 := (17/20)) (r1 := (87/100)) (b0 := (11/40)) (b1 := (3/10))
    (ρ := ρ) (b := b) (V := ((3623/5000:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII1b {ρ b : ℝ} (hl : (87/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (11/40:ℝ) ≤ b) (h1 : b ≤ (3/10:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * (((3623/5000:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (hl) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (3623/5000)) (v1 := (0)) (v2 := (-1)) (nu := (92)) (lam := (357)) (k := (741/1000)) (r0 := (87/100)) (r1 := (9/10)) (b0 := (11/40)) (b1 := (3/10))
    (ρ := ρ) (b := b) (V := ((3623/5000:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII1c {ρ b : ℝ} (hl : (89/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (11/40:ℝ) ≤ b) (h1 : b ≤ (3/10:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * (((3623/5000:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (4/5:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (by linarith) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (3623/5000)) (v1 := (0)) (v2 := (-1)) (nu := (92)) (lam := (357)) (k := (4/5)) (r0 := (89/100)) (r1 := (9/10)) (b0 := (11/40)) (b1 := (3/10))
    (ρ := ρ) (b := b) (V := ((3623/5000:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII2a {ρ b : ℝ} (hl : (17/20:ℝ) ≤ ρ) (hr : ρ ≤ (87/100:ℝ)) (h0 : (3/10:ℝ) ≤ b) (h1 : b ≤ (7/20:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * (((151/200:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq0 (hl) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (151/200)) (v1 := (0)) (v2 := (-1)) (nu := (92)) (lam := (357)) (k := (741/1000)) (r0 := (17/20)) (r1 := (87/100)) (b0 := (3/10)) (b1 := (7/20))
    (ρ := ρ) (b := b) (V := ((151/200:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII2b {ρ b : ℝ} (hl : (87/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (3/10:ℝ) ≤ b) (h1 : b ≤ (7/20:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * (((151/200:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (hl) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (151/200)) (v1 := (0)) (v2 := (-1)) (nu := (92)) (lam := (357)) (k := (741/1000)) (r0 := (87/100)) (r1 := (9/10)) (b0 := (3/10)) (b1 := (7/20))
    (ρ := ρ) (b := b) (V := ((151/200:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII2c {ρ b : ℝ} (hl : (89/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (3/10:ℝ) ≤ b) (h1 : b ≤ (7/20:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * (((151/200:ℝ) - b ^ 2) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (4/5:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (by linarith) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (151/200)) (v1 := (0)) (v2 := (-1)) (nu := (92)) (lam := (357)) (k := (4/5)) (r0 := (89/100)) (r1 := (9/10)) (b0 := (3/10)) (b1 := (7/20))
    (ρ := ρ) (b := b) (V := ((151/200:ℝ) - b ^ 2))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 ((pow_le_pow_left₀ (le_trans (by norm_num) h0) h1 2).trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII3a {ρ b : ℝ} (hl : (17/20:ℝ) ≤ ρ) (hr : ρ ≤ (87/100:ℝ)) (h0 : (7/20:ℝ) ≤ b) (h1 : b ≤ (1/2:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * ((1 - b) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq0 (hl) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (1)) (v1 := (-1)) (v2 := (0)) (nu := (92)) (lam := (357)) (k := (741/1000)) (r0 := (17/20)) (r1 := (87/100)) (b0 := (7/20)) (b1 := (1/2))
    (ρ := ρ) (b := b) (V := (1 - b))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 (h1.trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII3b {ρ b : ℝ} (hl : (87/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (7/20:ℝ) ≤ b) (h1 : b ≤ (1/2:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * ((1 - b) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (741/1000:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (hl) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (1)) (v1 := (-1)) (v2 := (0)) (nu := (92)) (lam := (357)) (k := (741/1000)) (r0 := (87/100)) (r1 := (9/10)) (b0 := (7/20)) (b1 := (1/2))
    (ρ := ρ) (b := b) (V := (1 - b))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 (h1.trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finII3c {ρ b : ℝ} (hl : (89/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (7/20:ℝ) ≤ b) (h1 : b ≤ (1/2:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (55469/100:ℝ) + (20 * (ρ - 17 / 20)) * (57833/100:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (26311/50:ℝ) + (20 * (ρ - 17 / 20)) * (55529/100:ℝ)) * b + (-21:ℝ) * b + (277:ℝ) * ((1 - b) * (ρ ^ 2 - ρ ^ 3))
      + (92:ℝ) * (b ^ 2 * (1 - ρ)) - (357:ℝ) * (1 + (D ρ - 1) * (1 - (4/5:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (by linarith) hr
  have := fin_gen (A0 := (55469/100)) (A1 := (57833/100)) (B0 := (26311/50)) (B1 := (55529/100)) (m := (-21)) (mu := (277)) (v0 := (1)) (v1 := (-1)) (v2 := (0)) (nu := (92)) (lam := (357)) (k := (4/5)) (r0 := (89/100)) (r1 := (9/10)) (b0 := (7/20)) (b1 := (1/2))
    (ρ := ρ) (b := b) (V := (1 - b))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 (h1.trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finIII0a {ρ b : ℝ} (hl : (17/20:ℝ) ≤ ρ) (hr : ρ ≤ (87/100:ℝ)) (h0 : (1/2:ℝ) ≤ b) (h1 : b ≤ (3/4:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (34909/100:ℝ) + (20 * (ρ - 17 / 20)) * (19239/50:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (7976/25:ℝ) + (20 * (ρ - 17 / 20)) * (1786/5:ℝ)) * b + (-3:ℝ) * b + (412:ℝ) * ((1 - b) * (ρ ^ 2 - ρ ^ 3))
      + (180:ℝ) * (b ^ 2 * (1 - ρ)) - (200:ℝ) * (1 + (D ρ - 1) * (1 - (4/5:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq0 (hl) hr
  have := fin_gen (A0 := (34909/100)) (A1 := (19239/50)) (B0 := (7976/25)) (B1 := (1786/5)) (m := (-3)) (mu := (412)) (v0 := (1)) (v1 := (-1)) (v2 := (0)) (nu := (180)) (lam := (200)) (k := (4/5)) (r0 := (17/20)) (r1 := (87/100)) (b0 := (1/2)) (b1 := (3/4))
    (ρ := ρ) (b := b) (V := (1 - b))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 (h1.trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finIII0b {ρ b : ℝ} (hl : (87/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (1/2:ℝ) ≤ b) (h1 : b ≤ (3/4:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (34909/100:ℝ) + (20 * (ρ - 17 / 20)) * (19239/50:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (7976/25:ℝ) + (20 * (ρ - 17 / 20)) * (1786/5:ℝ)) * b + (-3:ℝ) * b + (412:ℝ) * ((1 - b) * (ρ ^ 2 - ρ ^ 3))
      + (180:ℝ) * (b ^ 2 * (1 - ρ)) - (200:ℝ) * (1 + (D ρ - 1) * (1 - (4/5:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (hl) hr
  have := fin_gen (A0 := (34909/100)) (A1 := (19239/50)) (B0 := (7976/25)) (B1 := (1786/5)) (m := (-3)) (mu := (412)) (v0 := (1)) (v1 := (-1)) (v2 := (0)) (nu := (180)) (lam := (200)) (k := (4/5)) (r0 := (87/100)) (r1 := (9/10)) (b0 := (1/2)) (b1 := (3/4))
    (ρ := ρ) (b := b) (V := (1 - b))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 (h1.trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem finIII0c {ρ b : ℝ} (hl : (89/100:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) (h0 : (1/2:ℝ) ≤ b) (h1 : b ≤ (3/4:ℝ)) :
    ((20 * (9 / 10 - ρ)) * (34909/100:ℝ) + (20 * (ρ - 17 / 20)) * (19239/50:ℝ)) * (1 - b) + ((20 * (9 / 10 - ρ)) * (7976/25:ℝ) + (20 * (ρ - 17 / 20)) * (1786/5:ℝ)) * b + (-3:ℝ) * b + (412:ℝ) * ((1 - b) * (ρ ^ 2 - ρ ^ 3))
      + (180:ℝ) * (b ^ 2 * (1 - ρ)) - (200:ℝ) * (1 + (D ρ - 1) * (1 - (83/100:ℝ) * b ^ 2)) < F9 ρ := by
  obtain ⟨f1, f2, f3⟩ := rdq1 (by linarith) hr
  have := fin_gen (A0 := (34909/100)) (A1 := (19239/50)) (B0 := (7976/25)) (B1 := (1786/5)) (m := (-3)) (mu := (412)) (v0 := (1)) (v1 := (-1)) (v2 := (0)) (nu := (180)) (lam := (200)) (k := (83/100)) (r0 := (89/100)) (r1 := (9/10)) (b0 := (1/2)) (b1 := (3/4))
    (ρ := ρ) (b := b) (V := (1 - b))
    (by push_cast; exact hl) (by push_cast; exact hr) (by push_cast; exact h0) (by push_cast; exact h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 f2 f3
    (sub_nonneg.2 (h1.trans (by norm_num))) (by push_cast; ring) (by decide +kernel)
  push_cast at this
  exact this

theorem cap0 {N : ℕ} {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f)
    (h : ∀ i : Fin N, |fc f {i}| ≤ (1/10:ℝ)) : W1 f ≤ (647/1000:ℝ) :=
  LevelOneCapAux.cap f hB (θ := (1/10:ℝ)) (w := (647/1000:ℝ)) (t := (20109/25000:ℝ)) (δ := (12433/100000:ℝ)) (c := (12403/12500:ℝ)) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem cap1 {N : ℕ} {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f)
    (h : ∀ i : Fin N, |fc f {i}| ≤ (1/5:ℝ)) : W1 f ≤ (6763/10000:ℝ) :=
  LevelOneCapAux.cap f hB (θ := (1/5:ℝ)) (w := (6763/10000:ℝ)) (t := (82237/100000:ℝ)) (δ := (152/625:ℝ)) (c := (96997/100000:ℝ)) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem cap2 {N : ℕ} {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f)
    (h : ∀ i : Fin N, |fc f {i}| ≤ (1/4:ℝ)) : W1 f ≤ (349/500:ℝ) :=
  LevelOneCapAux.cap f hB (θ := (1/4:ℝ)) (w := (349/500:ℝ)) (t := (41773/50000:ℝ)) (δ := (7481/25000:ℝ)) (c := (95417/100000:ℝ)) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem cap3 {N : ℕ} {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f)
    (h : ∀ i : Fin N, |fc f {i}| ≤ (11/40:ℝ)) : W1 f ≤ (3553/5000:ℝ) :=
  LevelOneCapAux.cap f hB (θ := (11/40:ℝ)) (w := (3553/5000:ℝ)) (t := (84297/100000:ℝ)) (δ := (32623/100000:ℝ)) (c := (94529/100000:ℝ)) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem cap4 {N : ℕ} {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f)
    (h : ∀ i : Fin N, |fc f {i}| ≤ (3/10:ℝ)) : W1 f ≤ (3623/5000:ℝ) :=
  LevelOneCapAux.cap f hB (θ := (3/10:ℝ)) (w := (3623/5000:ℝ)) (t := (85123/100000:ℝ)) (δ := (8811/25000:ℝ)) (c := (93583/100000:ℝ)) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem cap5 {N : ℕ} {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f)
    (h : ∀ i : Fin N, |fc f {i}| ≤ (7/20:ℝ)) : W1 f ≤ (151/200:ℝ) :=
  LevelOneCapAux.cap f hB (θ := (7/20:ℝ)) (w := (151/200:ℝ)) (t := (8689/10000:ℝ)) (δ := (40281/100000:ℝ)) (c := (11441/12500:ℝ)) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem pcI0 {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (h0 : (1/10:ℝ) ≤ fc f {0}) (h1 : fc f {0} ≤ (1/5:ℝ)) (hW : W1 f ≤ (6763/10000:ℝ)) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have r0 : 0 ≤ ρ := by linarith
  have r1 : ρ ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := sect_mom hb hB hm r0 r1
  have m1 := sect_mom_W hb r0 r1 hW
  have R := regI hB hm hl hr m1 m2
  have h3 := (low3a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even3 _).symm
  have h2 := (low2a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even2 _).symm
  rcases profA hb hB hm hl hr h3 h2 with P | ⟨hρ, P⟩
  · rcases le_total ρ (87 / 100) with hh | hh
    · have := finI0a hl hh h0 h1
      exact comb (by norm_num) R P this
    · have := finI0b hh hr h0 h1
      exact comb (by norm_num) R P this
  · have := finI0c hρ hr h0 h1
    exact comb (by norm_num) R P this

theorem pcI1 {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (h0 : (1/5:ℝ) ≤ fc f {0}) (h1 : fc f {0} ≤ (1/4:ℝ)) (hW : W1 f ≤ (349/500:ℝ)) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have r0 : 0 ≤ ρ := by linarith
  have r1 : ρ ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := sect_mom hb hB hm r0 r1
  have m1 := sect_mom_W hb r0 r1 hW
  have R := regI hB hm hl hr m1 m2
  have h3 := (low3a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even3 _).symm
  have h2 := (low2a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even2 _).symm
  rcases profA hb hB hm hl hr h3 h2 with P | ⟨hρ, P⟩
  · rcases le_total ρ (87 / 100) with hh | hh
    · have := finI1a hl hh h0 h1
      exact comb (by norm_num) R P this
    · have := finI1b hh hr h0 h1
      exact comb (by norm_num) R P this
  · have := finI1c hρ hr h0 h1
    exact comb (by norm_num) R P this

theorem pcII0 {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (h0 : (1/4:ℝ) ≤ fc f {0}) (h1 : fc f {0} ≤ (11/40:ℝ)) (hW : W1 f ≤ (3553/5000:ℝ)) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have r0 : 0 ≤ ρ := by linarith
  have r1 : ρ ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := sect_mom hb hB hm r0 r1
  have m1 := sect_mom_W hb r0 r1 hW
  have R := regII hB hm hl hr m1 m2
  have h3 := (low3a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even3 _).symm
  have h2 := (low2a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even2 _).symm
  rcases profA hb hB hm hl hr h3 h2 with P | ⟨hρ, P⟩
  · rcases le_total ρ (87 / 100) with hh | hh
    · have := finII0a hl hh h0 h1
      exact comb (by norm_num) R P this
    · have := finII0b hh hr h0 h1
      exact comb (by norm_num) R P this
  · have := finII0c hρ hr h0 h1
    exact comb (by norm_num) R P this

theorem pcII1 {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (h0 : (11/40:ℝ) ≤ fc f {0}) (h1 : fc f {0} ≤ (3/10:ℝ)) (hW : W1 f ≤ (3623/5000:ℝ)) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have r0 : 0 ≤ ρ := by linarith
  have r1 : ρ ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := sect_mom hb hB hm r0 r1
  have m1 := sect_mom_W hb r0 r1 hW
  have R := regII hB hm hl hr m1 m2
  have h3 := (low3a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even3 _).symm
  have h2 := (low2a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even2 _).symm
  rcases profA hb hB hm hl hr h3 h2 with P | ⟨hρ, P⟩
  · rcases le_total ρ (87 / 100) with hh | hh
    · have := finII1a hl hh h0 h1
      exact comb (by norm_num) R P this
    · have := finII1b hh hr h0 h1
      exact comb (by norm_num) R P this
  · have := finII1c hρ hr h0 h1
    exact comb (by norm_num) R P this

theorem pcII2 {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (h0 : (3/10:ℝ) ≤ fc f {0}) (h1 : fc f {0} ≤ (7/20:ℝ)) (hW : W1 f ≤ (151/200:ℝ)) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have r0 : 0 ≤ ρ := by linarith
  have r1 : ρ ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := sect_mom hb hB hm r0 r1
  have m1 := sect_mom_W hb r0 r1 hW
  have R := regII hB hm hl hr m1 m2
  have h3 := (low3a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even3 _).symm
  have h2 := (low2a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even2 _).symm
  rcases profA hb hB hm hl hr h3 h2 with P | ⟨hρ, P⟩
  · rcases le_total ρ (87 / 100) with hh | hh
    · have := finII2a hl hh h0 h1
      exact comb (by norm_num) R P this
    · have := finII2b hh hr h0 h1
      exact comb (by norm_num) R P this
  · have := finII2c hρ hr h0 h1
    exact comb (by norm_num) R P this

theorem pcII3 {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (h0 : (7/20:ℝ) ≤ fc f {0}) (h1 : fc f {0} ≤ (1/2:ℝ)) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have r0 : 0 ≤ ρ := by linarith
  have r1 : ρ ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := sect_mom hb hB hm r0 r1
  have R := regII hB hm hl hr m1 m2
  have h3 := (low3a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even3 _).symm
  have h2 := (low2a (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even2 _).symm
  rcases profA hb hB hm hl hr h3 h2 with P | ⟨hρ, P⟩
  · rcases le_total ρ (87 / 100) with hh | hh
    · have := finII3a hl hh h0 h1
      exact comb (by norm_num) R P this
    · have := finII3b hh hr h0 h1
      exact comb (by norm_num) R P this
  · have := finII3c hρ hr h0 h1
    exact comb (by norm_num) R P this

theorem pcIII0 {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (h0 : (1/2:ℝ) ≤ fc f {0}) (h1 : fc f {0} ≤ (3/4:ℝ)) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have r0 : 0 ≤ ρ := by linarith
  have r1 : ρ ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := sect_mom hb hB hm r0 r1
  have R := regIII hB hm hl hr m1 m2
  have h3 := (low3b (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even3 _).symm
  have h2 := (low2b (b := fc f {0}) (by linarith) (by linarith)).trans_eq (even2 _).symm
  rcases profA hb hB hm hl hr h3 h2 with P | ⟨hρ, P⟩
  · rcases le_total ρ (87 / 100) with hh | hh
    · have := finIII0a hl hh h0 h1
      exact comb (by norm_num) R P this
    · have := finIII0b hh hr h0 h1
      exact comb (by norm_num) R P this
  · have := finIII0c hρ hr h0 h1
    exact comb (by norm_num) R P this

theorem zero_coord {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f)
    (hB : IsBoolean f) (hm : IsMonotone f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10)
    (hc : 1 / 10 ≤ fc f {0}) (hc1 : fc f {0} < 1) (hmax : ∀ i, |fc f {i}| ≤ fc f {0}) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  rcases le_total (fc f {0}) (1/5:ℝ) with hh0 | hg0
  · exact pcI0 hb hB hm hl hr hc hh0 (cap1 hB fun i => (hmax i).trans hh0)
  rcases le_total (fc f {0}) (1/4:ℝ) with hh1 | hg1
  · exact pcI1 hb hB hm hl hr hg0 hh1 (cap2 hB fun i => (hmax i).trans hh1)
  rcases le_total (fc f {0}) (11/40:ℝ) with hh2 | hg2
  · exact pcII0 hb hB hm hl hr hg1 hh2 (cap3 hB fun i => (hmax i).trans hh2)
  rcases le_total (fc f {0}) (3/10:ℝ) with hh3 | hg3
  · exact pcII1 hb hB hm hl hr hg2 hh3 (cap4 hB fun i => (hmax i).trans hh3)
  rcases le_total (fc f {0}) (7/20:ℝ) with hh4 | hg4
  · exact pcII2 hb hB hm hl hr hg3 hh4 (cap5 hB fun i => (hmax i).trans hh4)
  rcases le_total (fc f {0}) (1/2:ℝ) with hh5 | hg5
  · exact pcII3 hb hB hm hl hr hg4 hh5
  rcases le_total (fc f {0}) (3/4:ℝ) with hh6 | hg6
  · exact pcIII0 hb hB hm hl hr hg5 hh6
  exact regC hb hB hm hl hr hg6 hc1

def permEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun x := x ∘ σ
  invFun y := y ∘ σ.symm
  left_inv x := funext fun i => by simp
  right_inv y := funext fun i => by simp

theorem any_coord {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f) (hB : IsBoolean f)
    (hm : IsMonotone f) (hd : ¬ IsDictator f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) (i0 : Fin N)
    (hc : 1 / 10 ≤ |fc f {i0}|) (hmax : ∀ i, |fc f {i}| ≤ |fc f {i0}|) : expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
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
  have hfcσ : ∀ i, fc f1 {σ i} = fc f {i} := by
    intro i
    unfold fc
    rw [← hE (fun y => f y * chi {i} y)]
    refine expect_congr fun x => ?_
    simp only [hf1, chi, permEquiv, Finset.prod_singleton, Equiv.coe_fn_mk, Function.comp_apply]
    rfl
  have hσi : σ i0 = 0 := Equiv.swap_apply_right 0 i0
  have hfc1 : fc f1 {0} = fc f {i0} := by rw [← hσi]; exact hfcσ i0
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
  rw [← hfc1, abs_of_nonneg hnn] at hc hmax
  refine zero_coord hb1 hB1 hm1 hl hr hc (lt_of_le_of_ne hle hne) fun j => ?_
  have := hmax (σ.symm j)
  rwa [← hfcσ, Equiv.apply_symm_apply] at this

def SWx : List Sg :=
  [⟨0, 3, 0, 3611346805, 0, 0, 1, 1⟩,
   ⟨3, 6, (-40946), 3656842940, 0, 0, 1, 1⟩,
   ⟨6, 9, (-370284), 3748325760, 0, 0, 1, 1⟩,
   ⟨9, 12, (-1491749), 3886778252, 0, 0, 1, 1⟩,
   ⟨12, 15, (-4183129), 4073679623, 0, 0, 1, 1⟩,
   ⟨15, 18, (-9523084), 4311010967, 0, 0, 1, 1⟩,
   ⟨18, 21, (-18927244), 4601262821, 0, 0, 1, 1⟩,
   ⟨21, 24, (-34193862), 4947444616, 0, 0, 1, 1⟩,
   ⟨24, 27, (-57559382), 5353096013, 0, 0, 1, 1⟩,
   ⟨27, 30, (-91764362), 5822300131, 0, 0, 1, 1⟩,
   ⟨30, 33, (-140130230), 6359698663, 0, 0, 1, 1⟩,
   ⟨33, 36, (-206647463), 6970508880, 0, 0, 1, 1⟩,
   ⟨36, 39, (-296075824), 7660542530, 0, 0, 1, 1⟩,
   ⟨39, 42, (-414057374), 8436226622, 0, 0, 1, 1⟩,
   ⟨42, 45, (-567243042), 9304626100, 0, 0, 1, 1⟩,
   ⟨45, 48, (-763433610), 10273468409, 0, 0, 1, 1⟩,
   ⟨48, 50, (-967174602), 11157760912, 0, 0, 1, 1⟩,
   ⟨50, 52, (-1159627607), 11927572929, 0, 0, 1, 1⟩,
   ⟨52, 54, (-1382539609), 12751951635, 0, 0, 1, 1⟩,
   ⟨54, 56, (-1639715673), 13633899731, 0, 0, 1, 1⟩,
   ⟨56, 58, (-1935338628), 14576574968, 0, 0, 1, 1⟩,
   ⟨58, 60, (-2273999122), 15583294631, 0, 0, 1, 1⟩,
   ⟨60, 62, (-2660727521), 16657540181, 0, 0, 1, 1⟩,
   ⟨62, 64, (-3101027693), 17802962067, 0, 0, 1, 1⟩,
   ⟨64, 66, (-3600912804), 19023384701, 0, 0, 1, 1⟩,
   ⟨66, 68, (-4166943162), 20322811602, 0, 0, 1, 1⟩,
   ⟨68, 70, (-4806266235), 21705430703, 0, 0, 1, 1⟩,
   ⟨70, 71, (-5339727735), 22794127642, 0, 0, 1, 1⟩,
   ⟨71, 72, (-5721658503), 23551776459, 0, 0, 1, 1⟩,
   ⟨72, 73, (-6126514758), 24332749173, 0, 0, 1, 1⟩,
   ⟨73, 74, (-6555442422), 25137642517, 0, 0, 1, 1⟩,
   ⟨74, 75, (-7009634768), 25967066087, 0, 0, 1, 1⟩,
   ⟨75, 76, (-7490334015), 26821642525, 0, 0, 1, 1⟩,
   ⟨76, 77, (-7998832950), 27702007718, 0, 0, 1, 1⟩,
   ⟨77, 78, (-8536476608), 28608810987, 0, 0, 1, 1⟩,
   ⟨78, 79, (-9104663984), 29542715287, 0, 0, 1, 1⟩,
   ⟨79, 80, (-9704849794), 30504397405, 0, 0, 1, 1⟩,
   ⟨80, 81, (-10338546280), 31494548164, 0, 0, 1, 1⟩,
   ⟨81, 82, (-11007325060), 32513872626, 0, 0, 1, 1⟩,
   ⟨82, 83, (-11712819024), 33563090301, 0, 0, 1, 1⟩,
   ⟨83, 84, (-12456724280), 34642935353, 0, 0, 1, 1⟩,
   ⟨84, 85, (-13240802146), 35754156818, 0, 0, 1, 1⟩,
   ⟨85, 86, (-14066881190), 36897518816, 0, 0, 1, 1⟩,
   ⟨86, 87, (-14936859324), 38073800771, 0, 0, 1, 1⟩,
   ⟨87, 88, (-15852705943), 39283797626, 0, 0, 1, 1⟩,
   ⟨88, 89, (-16816464126), 40528320073, 0, 0, 1, 1⟩,
   ⟨89, 90, (-17830252876), 41808194772, 0, 0, 1, 1⟩,
   ⟨90, 91, (-18896269425), 43124264586, 0, 0, 1, 1⟩,
   ⟨91, 92, (-20016791590), 44477388805, 0, 0, 1, 1⟩,
   ⟨92, 93, (-21194180184), 45868443382, 0, 0, 1, 1⟩,
   ⟨93, 94, (-22430881484), 47298321171, 0, 0, 1, 1⟩,
   ⟨94, 95, (-23729429756), 48767932162, 0, 0, 1, 1⟩,
   ⟨95, 96, (-25092449841), 50278203724, 0, 0, 1, 1⟩,
   ⟨96, 97, (-26522659798), 51830080848, 0, 0, 1, 1⟩,
   ⟨97, 98, (-28022873613), 53424526395, 0, 0, 1, 1⟩,
   ⟨98, 99, (-29596003958), 55062521339, 0, 0, 1, 1⟩,
   ⟨99, 100, (-31245065027), 56745065028, 0, 0, 1, 1⟩]

def TWx : List Tg :=
  [⟨100, 141421569, (-17746090), 997, 1413⟩,
   ⟨140, 141422404, (-17830193), 993, 1412⟩,
   ⟨180, 141425022, (-17964028), 987, 1410⟩,
   ⟨220, 141430458, (-18130919), 980, 1407⟩,
   ⟨260, 141440494, (-18338071), 971, 1404⟩,
   ⟨300, 141458334, (-18601190), 960, 1400⟩,
   ⟨340, 141487746, (-18924125), 947, 1395⟩,
   ⟨380, 141528982, (-19277182), 933, 1390⟩,
   ⟨420, 141593481, (-19720069), 916, 1384⟩,
   ⟨460, 141679132, (-20202934), 898, 1378⟩,
   ⟨500, 141807498, (-20807497), 877, 1370⟩,
   ⟨540, 141979593, (-21493395), 854, 1362⟩,
   ⟨580, 142225176, (-22332275), 828, 1352⟩,
   ⟨620, 142547094, (-23286140), 800, 1342⟩,
   ⟨660, 143005326, (-24475250), 768, 1330⟩,
   ⟨700, 143635420, (-25916726), 733, 1316⟩,
   ⟨720, 144262540, (-27211772), 704, 1305⟩,
   ⟨740, 144786948, (-28221450), 683, 1297⟩,
   ⟨760, 145401500, (-29341724), 661, 1289⟩,
   ⟨780, 146136683, (-30613244), 638, 1280⟩,
   ⟨800, 147049634, (-32112625), 613, 1270⟩,
   ⟨820, 148185994, (-33885715), 586, 1259⟩,
   ⟨840, 149541721, (-35899733), 558, 1248⟩,
   ⟨860, 151292986, (-38380526), 527, 1236⟩,
   ⟨880, 153599951, (-41497495), 493, 1222⟩,
   ⟨900, 156642098, (-45422171), 456, 1207⟩,
   ⟨910, 159740645, (-49265937), 425, 1194⟩,
   ⟨920, 162333226, (-52394205), 403, 1184⟩,
   ⟨930, 165379340, (-55991041), 380, 1175⟩,
   ⟨940, 169280357, (-60500459), 355, 1164⟩,
   ⟨950, 174464236, (-66365103), 327, 1152⟩,
   ⟨960, 181269653, (-73902619), 297, 1139⟩,
   ⟨970, 191474887, (-84968697), 262, 1123⟩,
   ⟨980, 207433360, (-101911866), 222, 1105⟩,
   ⟨985, 228057532, (-123423877), 186, 1089⟩,
   ⟨990, 250991309, (-147051903), 158, 1076⟩,
   ⟨995, 296545877, (-193501447), 122, 1059⟩,
   ⟨1000, 513261287, (-411786990), 59, 1029⟩]

theorem SWx_ok : ∀ s ∈ SWx, s.okF = true :=
  List.all_eq_true.1 (show SWx.all Sg.okF = true by decide +kernel)

theorem TWx_ok : ∀ t ∈ TWx, t.ok = true :=
  List.all_eq_true.1 (show TWx.all Tg.ok = true by decide +kernel)

theorem SWx_cov : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∃ s ∈ SWx, (s.p : ℝ) / 100 ≤ v ∧ v ≤ s.q / 100 := by
  intro v h0 h1
  rcases h1.lt_or_eq with h | h
  · exact chain_cover SWx 0 (by decide +kernel) v (by simpa using h0) h
  · subst h
    exact ⟨SWx.getLast (by simp [SWx]), List.getLast_mem _, by simp only [SWx]; norm_num [List.getLast],
      by simp only [SWx]; norm_num [List.getLast]⟩

theorem nc0 : chk1 SWx TWx 44800000000 282 372 26877000000 = true := by decide +kernel

theorem node0 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    F9 v + (282:ℝ) * D v - (372:ℝ) * v ^ 2 + (26877/100:ℝ) * v ≤ (448:ℝ) := by
  have := chk1_sound SWx_ok TWx_ok SWx_cov (by norm_num) nc0 v h0 h1
  push_cast at this
  linarith only [this]

theorem nc1 : chk1 SWx TWx 49100000000 298 415 33615000000 = true := by decide +kernel

theorem node1 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    F9 v + (298:ℝ) * D v - (415:ℝ) * v ^ 2 + (6723/20:ℝ) * v ≤ (491:ℝ) := by
  have := chk1_sound SWx_ok TWx_ok SWx_cov (by norm_num) nc1 v h0 h1
  push_cast at this
  linarith only [this]

theorem lowW {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced g) (hB : IsBoolean g)
    (hW : W1 g ≤ (647/1000:ℝ)) (hl : (17/20:ℝ) ≤ ρ) (hr : ρ ≤ (9/10:ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have h0 : 0 ≤ ρ := le_trans (by norm_num) hl
  have h1 : ρ ≤ 1 := le_trans hr (by norm_num)
  have n0 := node_avg node0 (by norm_num) hB h0 h1
  have n1 := node_avg node1 (by norm_num) hB h0 h1
  have hp := corr_nonneg g h0
  have hs := sq_le hb h0 h1
  have hd := half_low hb (bool_bdd hB) h0 h1
  have hx : 0 ≤ ρ - (17/20:ℝ) := by linarith
  have hy : 0 ≤ (9/10:ℝ) - ρ := by linarith
  have hxy := mul_nonneg hx hy
  have hD : (93519/50000:ℝ) + (-1867/2500:ℝ) * ρ ≤ D ρ := by
    have q1 : (207189/100000:ℝ) + (-9089/5000:ℝ) * ρ ≤ Real.sqrt (1 - ρ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    unfold D
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hW2 : W1 g * (ρ ^ 2 - ρ ^ 3) ≤ (647/1000:ℝ) * (ρ ^ 2 - ρ ^ 3) :=
    mul_le_mul_of_nonneg_right hW (by nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 h1)])
  generalize expect (fun x => F9 (noiseOp ρ g x)) = X at *
  generalize expect (fun x => D (noiseOp ρ g x)) = Y at *
  generalize expect (fun x => noiseOp ρ g x ^ 2) = A at *
  generalize expect (fun x => g x * noiseOp ρ g x) = p at *
  generalize D ρ = d at *
  have k1 := mul_le_mul_of_nonneg_left n0 hy
  have k2 := mul_le_mul_of_nonneg_left n1 hx
  have k3 : 0 ≤ (((9/10:ℝ) - ρ) * (282:ℝ) + (ρ - (17/20:ℝ)) * (298:ℝ)) * (Y - ((93519/50000:ℝ) + (-1867/2500:ℝ) * ρ)) :=
    mul_nonneg (add_nonneg (mul_nonneg hy (by norm_num)) (mul_nonneg hx (by norm_num))) (by linarith)
  have k4 : 0 ≤ (((9/10:ℝ) - ρ) * (372:ℝ) + (ρ - (17/20:ℝ)) * (415:ℝ)) *
      (ρ ^ 2 * p + (647/1000:ℝ) * (ρ ^ 2 - ρ ^ 3) - A) :=
    mul_nonneg (add_nonneg (mul_nonneg hy (by norm_num)) (mul_nonneg hx (by norm_num))) (by linarith)
  have k5 : 0 ≤ (((9/10:ℝ) - ρ) * (26877/100:ℝ) + (ρ - (17/20:ℝ)) * (6723/20:ℝ) - (((9/10:ℝ) - ρ) * (372:ℝ) + (ρ - (17/20:ℝ)) * (415:ℝ)) * ρ ^ 2) * p := by
    refine mul_nonneg ?_ hp
    have t : 0 ≤ (0:ℝ) * ((ρ - (17/20:ℝ)) ^ 0 * ((9/10:ℝ) - ρ) ^ 3) + (1877/8000:ℝ) * ((ρ - (17/20:ℝ)) ^ 1 * ((9/10:ℝ) - ρ) ^ 2) + (6/25:ℝ) * ((ρ - (17/20:ℝ)) ^ 2 * ((9/10:ℝ) - ρ) ^ 1) + (0:ℝ) * ((ρ - (17/20:ℝ)) ^ 3 * ((9/10:ℝ) - ρ) ^ 0) := by
      exact bern3 hx hy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have k6 : 0 < (6933325769/512000000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 0 * ((9/10:ℝ) - ρ) ^ 8) + (3021877313/32000000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 1 * ((9/10:ℝ) - ρ) ^ 7) + (15936581507/32000000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 2 * ((9/10:ℝ) - ρ) ^ 6) + (14246021039/8000000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 3 * ((9/10:ℝ) - ρ) ^ 5) + (12132332023/3200000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 4 * ((9/10:ℝ) - ρ) ^ 4) + (19085671587/4000000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 5 * ((9/10:ℝ) - ρ) ^ 3) + (1753662903/500000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 6 * ((9/10:ℝ) - ρ) ^ 2) + (1397456389/1000000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 7 * ((9/10:ℝ) - ρ) ^ 1) + (467642389/2000000000:ℝ) * ((ρ - (17/20:ℝ)) ^ 8 * ((9/10:ℝ) - ρ) ^ 0) := by
    exact bern8 hx hy (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold F9
  have K : (0:ℝ) < (1/20:ℝ) := by norm_num
  have fin : 0 < (1/20:ℝ) * (36 * ρ ^ 2 + 126 * ρ ^ 4 + 84 * ρ ^ 6 + 9 * ρ ^ 8 - X) := by
    linarith only [k1, k2, k3, k4, k5, k6]
  have := (mul_pos_iff_of_pos_left K).1 fin
  linarith only [this]

theorem slab35 {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ} (hb : IsBalanced f) (hB : IsBoolean f)
    (hm : IsMonotone f) (hd : ¬ IsDictator f) (hl : 17 / 20 ≤ ρ) (hr : ρ ≤ 9 / 10) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  by_cases hc : ∀ i : Fin N, |fc f {i}| ≤ 1 / 10
  · exact lowW hb hB (cap0 hB hc) hl hr
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    obtain ⟨i0, _, h0⟩ := Finset.exists_max_image Finset.univ (fun i => |fc f {i}|)
      ⟨i, Finset.mem_univ i⟩
    exact any_coord hb hB hm hd hl hr i0 (hi.le.trans (h0 i (Finset.mem_univ i)))
      fun j => h0 j (Finset.mem_univ j)

end OneNode

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    MonotoneSlabStrict (17 / 20) (9 / 10) := by
  intro N g ρ hb hB hm hd hl hr
  exact OneNode.slab35 hb hB hm hd hl hr
