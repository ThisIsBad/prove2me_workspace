import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.Def_AirrW2MarkovTypeMax

open Finset
open AirrW2MarkovTypeMax

namespace MMT

section core
variable {ι : Type} [Fintype ι]

/-- maximum principle for strictly substochastic kernels -/
lemma mp (K : ι → ι → ℝ) (θ : ℝ) (hθ : θ < 1) (hK : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑ y, K x y ≤ θ) (E : ι → ℝ) (h : ∀ x, ∑ z, K x z * E z ≤ E x) :
    ∀ x, 0 ≤ E x := by
  intro x
  by_contra hx
  push Not at hx
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ E ⟨x, mem_univ x⟩
  have hm0 : E m < 0 := lt_of_le_of_lt (hm x (mem_univ x)) hx
  have h1 : (∑ z, K m z) * E m ≤ ∑ z, K m z * E z := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hm z (mem_univ z)) (hK m z)
  have h2 := h m
  have h3 := hr m
  nlinarith

lemma mp_le (K : ι → ι → ℝ) (θ : ℝ) (hθ : θ < 1) (hK : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑ y, K x y ≤ θ) (E F g : ι → ℝ) (hE : ∀ x, E x ≤ g x + ∑ z, K x z * E z)
    (hF : ∀ x, g x + ∑ z, K x z * F z ≤ F x) : ∀ x, E x ≤ F x := by
  intro x
  have := mp K θ hθ hK hr (fun x => F x - E x) (fun x => by
    have h1 := hE x
    have h2 := hF x
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith) x
  try simp only at this
  linarith

lemma mp_eq (K : ι → ι → ℝ) (θ : ℝ) (hθ : θ < 1) (hK : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑ y, K x y ≤ θ) (E F g : ι → ℝ) (hE : ∀ x, E x = g x + ∑ z, K x z * E z)
    (hF : ∀ x, F x = g x + ∑ z, K x z * F z) : ∀ x, E x = F x := fun x =>
  le_antisymm (mp_le K θ hθ hK hr E F g (fun x => (hE x).le) (fun x => (hF x).ge) x)
    (mp_le K θ hθ hK hr F E g (fun x => (hF x).le) (fun x => (hE x).ge) x)

lemma solve (K : ι → ι → ℝ) (θ : ℝ) (hθ : θ < 1) (hK : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑ y, K x y ≤ θ) (g : ι → ℝ) : ∃ E : ι → ℝ, ∀ x, E x = g x + ∑ z, K x z * E z := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun E x => E x - ∑ z, K x z * E z
      map_add' := by
        intro a b; funext x
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro c a; funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun z _ => by ring }
  have hinj : Function.Injective T := by
    intro E F hEF
    funext x
    refine mp_eq K θ hθ hK hr E F (T E) (fun x => ?_) (fun x => ?_) x
    · show E x = (E x - ∑ z, K x z * E z) + _; ring
    · rw [hEF]; show F x = (F x - ∑ z, K x z * F z) + _; ring
  obtain ⟨E, hE⟩ := (LinearMap.injective_iff_surjective.mp hinj) g
  refine ⟨E, fun x => ?_⟩
  have : E x - ∑ z, K x z * E z = g x := congrFun hE x
  linarith

/-- Kernel data: stochastic matrix, reversible weights, killing parameter. -/
structure Ch (P : ι → ι → ℝ) (w : ι → ℝ) (q : ℝ) : Prop where
  nn : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y = 1
  wn : ∀ x, 0 ≤ w x
  rev : ∀ x y, w x * P x y = w y * P y x
  q0 : 0 < q
  q1 : q < 1

/-- the resolvent `(1-q) ∑ q^n P^n g` -/
def IsRes (P : ι → ι → ℝ) (q : ℝ) (g U : ι → ℝ) : Prop :=
  ∀ x, U x = (1 - q) * g x + ∑ z, (q * P x z) * U z

open Classical in
noncomputable def res (P : ι → ι → ℝ) (q : ℝ) (g : ι → ℝ) : ι → ℝ :=
  if h : ∃ U, IsRes P q g U then h.choose else 0

section
variable {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ}

lemma Ch.qn (h : Ch P w q) : ∀ x y, 0 ≤ q * P x y := fun x y => mul_nonneg h.q0.le (h.nn x y)
lemma Ch.qr (h : Ch P w q) : ∀ x, ∑ y, q * P x y ≤ q := fun x => by
  rw [← Finset.mul_sum, h.row, mul_one]

lemma res_spec (h : Ch P w q) (g : ι → ℝ) : IsRes P q g (res P q g) := by
  have : ∃ U, IsRes P q g U := solve _ q h.q1 h.qn h.qr (fun x => (1 - q) * g x)
  unfold res
  rw [dif_pos this]
  exact this.choose_spec

lemma res_uniq (h : Ch P w q) {g U : ι → ℝ} (hU : IsRes P q g U) (x) : U x = res P q g x :=
  mp_eq _ q h.q1 h.qn h.qr U _ (fun x => (1 - q) * g x) hU (res_spec h g) x

lemma res_mono (h : Ch P w q) {g g' : ι → ℝ} (hg : ∀ x, g x ≤ g' x) (x) :
    res P q g x ≤ res P q g' x := by
  refine mp_le _ q h.q1 h.qn h.qr _ _ (fun x => (1 - q) * g x)
    (fun x => (res_spec h g x).le) (fun x => ?_) x
  rw [res_spec h g' x]
  have := mul_le_mul_of_nonneg_left (hg x) (sub_nonneg.2 h.q1.le)
  try simp only
  linarith

lemma res_const (h : Ch P w q) (c : ℝ) (x) : res P q (fun _ => c) x = c := by
  symm
  refine res_uniq (U := fun _ => c) h (fun x => ?_) x
  rw [← Finset.sum_mul, ← Finset.mul_sum, h.row]; ring

lemma res_nonneg (h : Ch P w q) {g : ι → ℝ} (hg : ∀ x, 0 ≤ g x) (x) : 0 ≤ res P q g x := by
  have := res_mono h hg x
  rwa [res_const h 0 x] at this

lemma res_ge (h : Ch P w q) {g : ι → ℝ} (hg : ∀ x, 0 ≤ g x) (x) :
    (1 - q) * g x ≤ res P q g x := by
  have h1 := res_spec h g x
  have : 0 ≤ ∑ z, (q * P x z) * res P q g z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (h.qn x z) (res_nonneg h hg z)
  linarith

lemma res_add (h : Ch P w q) (g g' : ι → ℝ) (x) :
    res P q (fun y => g y + g' y) x = res P q g x + res P q g' x := by
  symm
  refine res_uniq (U := fun x => res P q g x + res P q g' x) h (fun x => ?_) x
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 := res_spec h g x
  have h2 := res_spec h g' x
  linarith

lemma res_smul (h : Ch P w q) (c : ℝ) (g : ι → ℝ) (x) :
    res P q (fun y => c * g y) x = c * res P q g x := by
  symm
  refine res_uniq (U := fun x => c * res P q g x) h (fun x => ?_) x
  have h1 := res_spec h g x
  have : ∑ z, q * P x z * (c * res P q g z) = c * ∑ z, q * P x z * res P q g z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  try simp only
  rw [this]
  linear_combination c * h1

lemma res_sum (h : Ch P w q) {κ : Type} (s : Finset κ) (g : κ → ι → ℝ) (x) :
    res P q (fun y => ∑ k ∈ s, g k y) x = ∑ k ∈ s, res P q (g k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using res_const h 0 x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [res_add h, ih]

lemma res_sq (h : Ch P w q) (g : ι → ℝ) (x) :
    res P q g x ^ 2 ≤ res P q (fun y => g y ^ 2) x := by
  set c := res P q g x with hc
  have h1 : 0 ≤ res P q (fun y => (g y - c) ^ 2) x := res_nonneg h (fun y => sq_nonneg _) x
  have h2 : (fun y => (g y - c) ^ 2) = fun y => (g y ^ 2 + (-(2 * c)) * g y) + c ^ 2 := by
    funext y; ring
  rw [h2, res_add h (fun y => g y ^ 2 + (-(2 * c)) * g y) (fun _ => c ^ 2),
    res_add h (fun y => g y ^ 2) (fun y => (-(2 * c)) * g y), res_smul h, res_const h, ← hc] at h1
  nlinarith

lemma Ch.adj (h : Ch P w q) (f g : ι → ℝ) :
    ∑ x, w x * f x * ∑ z, (q * P x z) * g z = ∑ x, w x * g x * ∑ z, (q * P x z) * f z := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  have := h.rev x z
  linear_combination (-(q * f z * g x)) * this

lemma res_adj (h : Ch P w q) (f g : ι → ℝ) :
    ∑ x, w x * f x * res P q g x = ∑ x, w x * g x * res P q f x := by
  have e1 : ∀ x, (1 - q) * (w x * f x * res P q g x) =
      w x * res P q f x * res P q g x - w x * res P q g x * ∑ z, (q * P x z) * res P q f z := by
    intro x
    linear_combination (-(w x * res P q g x)) * res_spec h f x
  have e2 : ∀ x, (1 - q) * (w x * g x * res P q f x) =
      w x * res P q f x * res P q g x - w x * res P q f x * ∑ z, (q * P x z) * res P q g z := by
    intro x
    linear_combination (-(w x * res P q f x)) * res_spec h g x
  have hq : (1 - q) ≠ 0 := (sub_pos.2 h.q1).ne'
  apply mul_left_cancel₀ hq
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [e1, e2, Finset.sum_sub_distrib]
  rw [h.adj (res P q g) (res P q f)]

end

section trap
open Classical in
noncomputable def tP (P : ι → ι → ℝ) (a : ι → ℝ) (r : ℝ) : ι ⊕ ι → ι ⊕ ι → ℝ
  | .inl x, .inl z => P x z / (1 + a x)
  | .inl x, .inr z => if x = z then a x / (1 + a x) else 0
  | .inr x, .inl z => if x = z then r else 0
  | .inr x, .inr z => if x = z then 1 - r else 0

noncomputable def tw (w a : ι → ℝ) (r : ℝ) : ι ⊕ ι → ℝ
  | .inl x => w x * (1 + a x)
  | .inr x => w x * a x / r

lemma tCh {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ} (h : Ch P w q) (a : ι → ℝ) (ha : ∀ x, 0 ≤ a x)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : Ch (tP P a r) (tw w a r) q where
  nn := by
    rintro (x | x) (z | z) <;> simp only [tP]
    · exact div_nonneg (h.nn x z) (by linarith [ha x])
    · split_ifs
      · exact div_nonneg (ha x) (by linarith [ha x])
      · exact le_rfl
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  row := by
    classical
    rintro (x | x) <;> simp only [tP, Fintype.sum_sum_type, Finset.sum_ite_eq, mem_univ, if_true]
    · rw [← Finset.sum_div, h.row]
      have : (1 + a x) ≠ 0 := by linarith [ha x]
      field_simp
    · ring
  wn := by
    rintro (x | x) <;> simp only [tw]
    · exact mul_nonneg (h.wn x) (by linarith [ha x])
    · exact div_nonneg (mul_nonneg (h.wn x) (ha x)) hr.le
  rev := by
    have hne : ∀ x, (1 + a x) ≠ 0 := fun x => by linarith [ha x]
    rintro (x | x) (z | z) <;> simp only [tP, tw]
    · have := h.rev x z
      have h1 := hne x
      have h2 := hne z
      field_simp
      linarith
    · by_cases hxz : x = z
      · subst hxz
        have h1 := hne x
        simp only [if_true]
        field_simp
      · simp [hxz, Ne.symm hxz]
    · by_cases hxz : x = z
      · subst hxz
        have h1 := hne x
        simp only [if_true]
        field_simp
      · simp [hxz, Ne.symm hxz]
    · by_cases hxz : x = z
      · subst hxz; rfl
      · simp [hxz, Ne.symm hxz]
  q0 := h.q0
  q1 := h.q1

/-- Markov type 2 inequality at a geometric time, for all reversible chains mapped into `ι`. -/
def MT (D : ι → ι → ℝ) (q Q0 : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (P' : κ → κ → ℝ) (w' : κ → ℝ) (_ : Ch P' w' q) (g : κ → ι),
    ∑ x, w' x * res P' q (fun y => D (g x) (g y) ^ 2) x ≤
      Q0 * ∑ x, w' x * ∑ y, P' x y * D (g x) (g y) ^ 2

lemma trap {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ} (h : Ch P w q) (D : ι → ι → ℝ)
    (hD : ∀ x y, 0 ≤ D x y) (hD0 : ∀ x, D x x = 0) (z : ℝ) (hz : 1 ≤ z)
    (tri : ∀ x y k, D x k ≤ z * D x y + z * D y k)
    (a : ι → ℝ) (ha : ∀ x, 0 ≤ a x) (η : ℝ) (hη : 1 - q < η) (hη1 : η < 1) (Q0 : ℝ)
    (hMT : MT D q Q0) (L : ι → ℝ)
    (hL : ∀ x, (1 + a x) * L x = a x * res P q (D x) x + ∑ y, (q * P x y) * L y) :
    ∃ W : ι → ℝ, (∀ y, 0 ≤ W y) ∧ (∀ y, res P q (D y) y ≤ z / η * W y + z * L y) ∧
      (∑ y, w y * a y * W y ^ 2) * (η / (1 - q)) ≤ Q0 * ∑ x, w x * ∑ y, P x y * D x y ^ 2 := by
  classical
  have hq := h.q0
  have hq1 := h.q1
  have hη0 : 0 < η := by linarith
  have hqp : 0 < 1 - q := by linarith
  set r : ℝ := (1 - q) * (1 - η) / (q * η) with hrdef
  have hr : 0 < r := by
    apply div_pos (mul_pos hqp (by linarith)) (mul_pos hq hη0)
  have hr1 : r ≤ 1 := by
    rw [hrdef, div_le_one (mul_pos hq hη0)]
    nlinarith
  have hqr : 1 - q + q * r = (1 - q) / η := by
    rw [hrdef]; field_simp; ring
  have hC := tCh h a ha r hr hr1
  set g : ι ⊕ ι → ι := Sum.elim id id with hg
  have hne : ∀ x, 0 < (1 + a x) := fun x => by linarith [ha x]
  -- equations of the resolvent on the trap chain
  have eqr : ∀ (F : ι ⊕ ι → ℝ) x, res (tP P a r) q F (.inr x) * ((1 - q) / η) =
      (1 - q) * F (.inr x) + q * r * res (tP P a r) q F (.inl x) := by
    intro F x
    have := res_spec hC F (.inr x)
    simp only [tP, Fintype.sum_sum_type, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      mem_univ, if_true] at this
    rw [← hqr]
    linear_combination this
  have eql : ∀ (F : ι ⊕ ι → ℝ) x, (1 + a x) * res (tP P a r) q F (.inl x) =
      (1 - q) * (1 + a x) * F (.inl x) + ∑ y, (q * P x y) * res (tP P a r) q F (.inl y)
        + q * a x * res (tP P a r) q F (.inr x) := by
    intro F x
    have := res_spec hC F (.inl x)
    simp only [tP, Fintype.sum_sum_type, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      mem_univ, if_true] at this
    have e : ∑ y, (q * P x y) * res (tP P a r) q F (.inl y) =
        (1 + a x) * ∑ y, q * (P x y / (1 + a x)) * res (tP P a r) q F (.inl y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have := (hne x).ne'
      field_simp
    rw [e]
    have h1 := (hne x).ne'
    have e2 : q * a x * res (tP P a r) q F (.inr x) =
        (1 + a x) * (q * (a x / (1 + a x)) * res (tP P a r) q F (.inr x)) := by
      field_simp
    rw [e2]
    linear_combination (1 + a x) * this
  refine ⟨fun y => res (tP P a r) q (fun s => D y (g s)) (.inl y), fun y => ?_, fun y => ?_, ?_⟩
  · exact res_nonneg hC (fun s => hD _ _) _
  · -- comparison
    set F : ι ⊕ ι → ℝ := fun s => D y (g s) with hF
    set V := res (tP P a r) q F with hV
    have hV0 : ∀ s, 0 ≤ V s := res_nonneg hC (fun s => hD _ _)
    have hVr : ∀ x, η * D y x ≤ V (.inr x) := by
      intro x
      have h1 := eqr F x
      have h2 : 0 ≤ q * r * V (.inl x) := mul_nonneg (mul_nonneg hq.le hr.le) (hV0 _)
      have h3 : F (.inr x) = D y x := rfl
      rw [h3, ← hV] at h1
      have h4 : (1 - q) * (η * D y x) ≤ (1 - q) * V (.inr x) := by
        have : V (.inr x) * ((1 - q) / η) * η = V (.inr x) * (1 - q) := by field_simp
        nlinarith
      exact le_of_mul_le_mul_left h4 hqp
    have key := mp_le (fun x k => q * P x k / (1 + a x)) q hq1
      (fun x k => div_nonneg (h.qn x k) (hne x).le)
      (fun x => by
        rw [← Finset.sum_div, div_le_iff₀ (hne x)]
        have := h.qr x
        nlinarith [ha x])
      (res P q (D y)) (fun x => z / η * V (.inl x) + z * L x)
      (fun x => ((1 - q) * D y x + a x * (z * D y x + z * res P q (D x) x)) / (1 + a x))
      (fun x => ?_) (fun x => ?_) y
    · exact key
    · have e : ∑ k, q * P x k / (1 + a x) * res P q (D y) k =
          (∑ k, q * P x k * res P q (D y) k) / (1 + a x) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, ← add_div, le_div_iff₀ (hne x)]
      have h1 := res_spec h (D y) x
      have h2 : res P q (D y) x ≤ z * D y x + z * res P q (D x) x := by
        have := res_mono h (g := D y) (g' := fun k => z * D y x + z * D x k)
          (fun k => tri y x k) x
        rwa [res_add h (fun _ => z * D y x) (fun k => z * D x k), res_const h, res_smul h] at this
      have h3 := mul_le_mul_of_nonneg_left h2 (ha x)
      linarith
    · have e : ∑ k, q * P x k / (1 + a x) * (z / η * V (.inl k) + z * L k) =
          (z / η * ∑ k, q * P x k * V (.inl k) + z * ∑ k, q * P x k * L k) / (1 + a x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, ← add_div, div_le_iff₀ (hne x)]
      have h1 := eql F x
      have h3 : F (.inl x) = D y x := rfl
      rw [h3, ← hV] at h1
      have h2 := hL x
      have h4 := hVr x
      have h5 := hD y x
      have h6 : (z / η * V (.inl x) + z * L x) * (1 + a x) =
          z / η * ((1 - q) * (1 + a x) * D y x + ∑ k, (q * P x k) * V (.inl k)
            + q * a x * V (.inr x)) +
          z * (a x * res P q (D x) x + ∑ k, (q * P x k) * L k) := by
        linear_combination (z / η) * h1 + z * h2
      rw [h6]
      have hzη : z ≤ z / η := by rw [le_div_iff₀ hη0]; nlinarith
      have h7 : z / η * (q * a x * (η * D y x)) ≤ z / η * (q * a x * V (.inr x)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_left h4 (mul_nonneg hq.le (ha x))
      have h8 : z / η * (q * a x * (η * D y x)) = z * (q * a x * D y x) := by field_simp
      have h9 : 1 * ((1 - q) * D y x) ≤ z / η * ((1 - q) * D y x) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hqp.le h5)
      have h10 : z * ((1 - q) * a x * D y x) ≤ z / η * ((1 - q) * a x * D y x) :=
        mul_le_mul_of_nonneg_right hzη (mul_nonneg (mul_nonneg hqp.le (ha x)) h5)
      nlinarith
  · have hm := hMT (ι ⊕ ι) (tP P a r) (tw w a r) hC g
    have er : ∑ x, tw w a r x * ∑ y, tP P a r x y * D (g x) (g y) ^ 2 =
        ∑ x, w x * ∑ y, P x y * D x y ^ 2 := by
      simp only [tP, tw, Fintype.sum_sum_type, ite_mul, zero_mul, Finset.sum_ite_eq,
        mem_univ, if_true, hg, Sum.elim_inl, Sum.elim_inr, id, hD0]
      have : ∀ x, w x * (1 + a x) * (∑ y, P x y / (1 + a x) * D x y ^ 2 + a x / (1 + a x) * 0 ^ 2)
          = w x * ∑ y, P x y * D x y ^ 2 := by
        intro x
        have h1 := (hne x).ne'
        have e : ∑ y, P x y / (1 + a x) * D x y ^ 2 = (∑ y, P x y * D x y ^ 2) / (1 + a x) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [e]; field_simp; ring
      simpa using Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) fun x _ => this x
    rw [er] at hm
    refine le_trans ?_ hm
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    set J := res (tP P a r) q (fun y => D x (g y) ^ 2) with hJ
    have hJ0 : 0 ≤ J (.inl x) := res_nonneg hC (fun s => sq_nonneg _) _
    have hJW : res (tP P a r) q (fun s => D x (g s)) (.inl x) ^ 2 ≤ J (.inl x) := res_sq hC _ _
    have h1 := eqr (fun y => D x (g y) ^ 2) x
    have h2 : g (.inr x) = x := rfl
    have h2' : g (.inl x) = x := rfl
    simp only [h2, h2', tw]
    simp only [h2, hD0] at h1
    rw [← hJ] at h1 ⊢
    have h3 : J (.inr x) = q * r * η / (1 - q) * J (.inl x) := by
      field_simp at h1 ⊢
      linarith
    rw [h3]
    have h4 : w x * a x / r * (q * r * η / (1 - q) * J (.inl x)) =
        w x * a x * (q * η / (1 - q)) * J (.inl x) := by field_simp
    rw [h4]
    have hwa : 0 ≤ w x * a x := mul_nonneg (h.wn x) (ha x)
    have h5 : η / (1 - q) ≤ 1 + q * η / (1 - q) := by
      rw [div_le_iff₀ hqp, add_mul, div_mul_cancel₀ _ hqp.ne']
      nlinarith
    have h6 : w x * a x * res (tP P a r) q (fun s => D x (g s)) (.inl x) ^ 2 * (η / (1 - q)) ≤
        w x * a x * J (.inl x) * (1 + q * η / (1 - q)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJW hwa) h5 (by positivity) (mul_nonneg hwa hJ0)
    have h7 : 0 ≤ w x * J (.inl x) := mul_nonneg (h.wn x) hJ0
    nlinarith
end trap

section hit
variable {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ}

open Classical in
noncomputable def hK (P : ι → ι → ℝ) (q : ℝ) (B : ι → Prop) (x y : ι) : ℝ :=
  if B x then 0 else q * P x y

open Classical in
noncomputable def hg (B : ι → Prop) (φ : ι → ℝ) (x : ι) : ℝ := if B x then φ x else 0

open Classical in
noncomputable def hit (P : ι → ι → ℝ) (q : ℝ) (B : ι → Prop) (φ : ι → ℝ) : ι → ℝ :=
  if h : ∃ E : ι → ℝ, ∀ x, E x = hg B φ x + ∑ z, hK P q B x z * E z then h.choose else 0

lemma hK_nn (h : Ch P w q) (B : ι → Prop) : ∀ x y, 0 ≤ hK P q B x y := by
  intro x y; unfold hK; split_ifs
  · exact le_rfl
  · exact h.qn x y

lemma hK_row (h : Ch P w q) (B : ι → Prop) : ∀ x, ∑ y, hK P q B x y ≤ q := by
  intro x; unfold hK; split_ifs
  · simpa using h.q0.le
  · exact h.qr x

lemma hit_spec (h : Ch P w q) (B : ι → Prop) (φ : ι → ℝ) (x) :
    hit P q B φ x = hg B φ x + ∑ z, hK P q B x z * hit P q B φ z := by
  have : ∃ E : ι → ℝ, ∀ x, E x = hg B φ x + ∑ z, hK P q B x z * E z :=
    solve _ q h.q1 (hK_nn h B) (hK_row h B) _
  unfold hit
  rw [dif_pos this]
  exact this.choose_spec x

lemma hit_uniq (h : Ch P w q) (B : ι → Prop) (φ : ι → ℝ) (E : ι → ℝ)
    (hE : ∀ x, E x = hg B φ x + ∑ z, hK P q B x z * E z) (x) : E x = hit P q B φ x :=
  mp_eq _ q h.q1 (hK_nn h B) (hK_row h B) _ _ _ hE (hit_spec h B φ) x

lemma hit_mono (h : Ch P w q) (B : ι → Prop) (φ ψ : ι → ℝ) (hφ : ∀ x, B x → φ x ≤ ψ x) (x) :
    hit P q B φ x ≤ hit P q B ψ x := by
  refine mp_le _ q h.q1 (hK_nn h B) (hK_row h B) _ _ (hg B φ) (fun x => (hit_spec h B φ x).le)
    (fun x => ?_) x
  rw [hit_spec h B ψ x]
  have : hg B φ x ≤ hg B ψ x := by
    unfold hg; split_ifs with hB
    · exact hφ x hB
    · exact le_rfl
  linarith

lemma hit_zero (h : Ch P w q) (B : ι → Prop) (x) : hit P q B (fun _ => 0) x = 0 := by
  symm
  exact hit_uniq h B _ (fun _ => 0) (fun x => by simp [hg]) x

lemma hit_nonneg (h : Ch P w q) (B : ι → Prop) (φ : ι → ℝ) (hφ : ∀ x, 0 ≤ φ x) (x) :
    0 ≤ hit P q B φ x := by
  have := hit_mono h B (fun _ => 0) φ (fun x _ => hφ x) x
  rwa [hit_zero h] at this


open Classical in
lemma hit_sum (h : Ch P w q) (B : ι → Prop) (φ : ι → ℝ) (x) :
    ∑ y, hit P q B (fun k => if k = y then 1 else 0) x * φ y = hit P q B φ x := by
  refine hit_uniq h B φ (fun x => ∑ y, hit P q B (fun k => if k = y then 1 else 0) x * φ y)
    (fun x => ?_) x
  have e : ∀ y, hit P q B (fun k => if k = y then 1 else 0) x * φ y =
      hg B (fun k => if k = y then 1 else 0) x * φ y +
        ∑ z, hK P q B x z * (hit P q B (fun k => if k = y then 1 else 0) z * φ y) := by
    intro y
    conv_lhs => rw [hit_spec h B _ x]
    rw [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [e, Finset.sum_add_distrib]
  congr 1
  · unfold hg
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]

lemma hit_res_le (h : Ch P w q) (B : ι → Prop) (φ : ι → ℝ) (hφ : ∀ x, 0 ≤ φ x) (x) :
    hit P q B (res P q φ) x ≤ res P q φ x := by
  refine mp_le _ q h.q1 (hK_nn h B) (hK_row h B) _ _ (hg B (res P q φ))
    (fun x => (hit_spec h B _ x).le) (fun x => ?_) x
  unfold hg hK
  split_ifs with hB
  · simp
  · have h1 := res_spec h φ x
    have h2 : 0 ≤ (1 - q) * φ x := mul_nonneg (by linarith [h.q1]) (hφ x)
    linarith

end hit

lemma quad (ℓ : ℕ → ℝ) (hℓ : Monotone ℓ) (h0 : ℓ 0 = 0) (M : ℕ → ℕ → ℝ) (m : ℕ → ℝ)
    (hs : ∀ i j, M i j = M j i) (hm : ∀ i j, M i j ≤ m i) (N : ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range N, (ℓ (i+1) - ℓ i) * (ℓ (j+1) - ℓ j) * M i j ≤
      ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * m i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hd : ∀ i, 0 ≤ ℓ (i+1) - ℓ i := fun i => sub_nonneg.2 (hℓ (Nat.le_succ i))
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => (ℓ (i+1) ^ 2 - ℓ i ^ 2) * m i)]
    simp only [Finset.sum_range_succ _ N, Finset.sum_add_distrib]
    have e1 : ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * (ℓ (N+1) - ℓ N) * M i N =
        ∑ j ∈ range N, (ℓ (N+1) - ℓ N) * (ℓ (j+1) - ℓ j) * M N j :=
      Finset.sum_congr rfl fun i _ => by rw [hs i N]; ring
    have e2 : ∑ j ∈ range N, (ℓ (N+1) - ℓ N) * (ℓ (j+1) - ℓ j) * M N j ≤
        (ℓ (N+1) - ℓ N) * ℓ N * m N := by
      have : (ℓ (N+1) - ℓ N) * ℓ N * m N =
          ∑ j ∈ range N, (ℓ (N+1) - ℓ N) * (ℓ (j+1) - ℓ j) * m N := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_range_sub, h0, sub_zero]
      rw [this]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hm N j) (mul_nonneg (hd N) (hd j))
    have e3 : (ℓ (N+1) - ℓ N) * (ℓ (N+1) - ℓ N) * M N N ≤
        (ℓ (N+1) - ℓ N) * (ℓ (N+1) - ℓ N) * m N :=
      mul_le_mul_of_nonneg_left (hm N N) (mul_nonneg (hd N) (hd N))
    rw [e1]
    nlinarith

lemma cs {κ : Type} (s : Finset κ) (p f g : κ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, p i * f i * g i) ^ 2 ≤ (∑ i ∈ s, p i * f i ^ 2) * ∑ i ∈ s, p i * g i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(p i) * f i) (fun i => √(p i) * g i)
  have e1 : ∀ i, √(p i) * f i * (√(p i) * g i) = p i * f i * g i := fun i => by
    linear_combination (f i * g i) * Real.mul_self_sqrt (hp i)
  simpa only [e1, mul_pow, Real.sq_sqrt (hp _)] using this

section main
variable {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ}

open Classical in
noncomputable def dl (y : ι) : ι → ℝ := fun k => if k = y then 1 else 0

lemma dl_nn (y k : ι) : 0 ≤ dl y k := by unfold dl; split_ifs <;> norm_num

lemma sum_dl (y : ι) (f : ι → ℝ) : ∑ k, f k * dl y k = f y := by
  classical
  simp [dl]

lemma res_dl (h : Ch P w q) (φ : ι → ℝ) (x) : ∑ y, φ y * res P q (dl y) x = res P q φ x := by
  classical
  have := res_sum h Finset.univ (fun y k => φ y * dl y k) x
  simp only [res_smul h] at this
  rw [← this]
  congr 1
  funext k
  simp [dl]

lemma res_dl_sum (h : Ch P w q) (x) : ∑ y, res P q (dl y) x = 1 := by
  have := res_dl h (fun _ => 1) x
  simpa [res_const h] using this

/-- first term -/
lemma first_term (h : Ch P w q) (D : ι → ι → ℝ) (ℓ : ℕ → ℝ) (hℓ : Monotone ℓ) (h0 : ℓ 0 = 0)
    (N : ℕ) (b : ℕ → ι → ι → ℝ) (hb : ∀ i x y, 0 ≤ b i x y)
    (hbr : ∀ i x (φ : ι → ℝ), (∀ k, 0 ≤ φ k) → ∑ y, b i x y * res P q φ y ≤ res P q φ x) :
    (∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * ∑ y, b i x y * res P q (D x) y) ^ 2 ≤
      (∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * ∑ y, b i x y) *
        ∑ x, w x * res P q (fun y => D x y ^ 2) x := by
  classical
  set R : ι → ι → ℝ := fun x k => res P q (dl k) x with hR
  have hR0 : ∀ x k, 0 ≤ R x k := fun x k => res_nonneg h (dl_nn k) x
  set e : ℕ → ι → ι → ℝ := fun i x k => ∑ y, b i x y * R y k with he
  have he0 : ∀ i x k, 0 ≤ e i x k := fun i x k =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hb i x y) (hR0 y k)
  have heR : ∀ i x k, e i x k ≤ R x k := fun i x k => hbr i x (dl k) (dl_nn k)
  set γ : ℕ → ι → ι → ℝ := fun i x k => e i x k / R x k with hγ
  have hγ1 : ∀ i x k, γ i x k ≤ 1 := fun i x k => div_le_one_of_le₀ (heR i x k) (hR0 x k)
  have hγ0 : ∀ i x k, 0 ≤ γ i x k := fun i x k => div_nonneg (he0 i x k) (hR0 x k)
  have hγR : ∀ i x k, R x k * γ i x k = e i x k := by
    intro i x k
    by_cases hz : R x k = 0
    · have := heR i x k
      have := he0 i x k
      rw [hz, zero_mul]; linarith
    · rw [hγ]; field_simp
  have hℓd : ∀ i, 0 ≤ ℓ (i+1) - ℓ i := fun i => sub_nonneg.2 (hℓ (Nat.le_succ i))
  have hc := cs (Finset.univ : Finset (ι × ι)) (fun p => w p.1 * R p.1 p.2)
    (fun p => ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * γ i p.1 p.2) (fun p => D p.1 p.2)
    (fun p => mul_nonneg (h.wn _) (hR0 _ _))
  simp only [Fintype.sum_prod_type] at hc
  have e1 : ∑ x, ∑ k, w x * R x k * (∑ i ∈ range N, (ℓ (i+1) - ℓ i) * γ i x k) * D x k =
      ∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * ∑ y, b i x y * res P q (D x) y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have e2 : ∀ i, ∑ y, b i x y * res P q (D x) y = ∑ k, e i x k * D x k := by
      intro i
      simp only [← res_dl h (D x), he, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by rw [hR]; ring
    simp only [e2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← hγR i x k]; ring
  have e3 : ∑ x, ∑ k, w x * R x k * D x k ^ 2 = ∑ x, w x * res P q (fun y => D x y ^ 2) x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← res_dl h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hR]; ring
  rw [e1, e3] at hc
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · refine Finset.sum_le_sum fun x _ => ?_
    have e4 : ∀ i, ∑ y, b i x y = ∑ k, e i x k := by
      intro i
      rw [he, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, hR, res_dl_sum h, mul_one]
    simp only [e4]
    have e5 : ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * ∑ k, e i x k =
        ∑ k, R x k * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * γ i x k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        rw [← hγR i x k]; ring
    rw [e5, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hR0 x k)) (h.wn x)
    have := quad ℓ hℓ h0 (fun i j => γ i x k * γ j x k) (fun i => γ i x k)
      (fun i j => mul_comm _ _)
      (fun i j => by nlinarith [hγ0 i x k, hγ1 j x k]) N
    refine le_trans (le_of_eq ?_) this
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (h.wn x) (res_nonneg h (fun _ => sq_nonneg _) x)

/-- the density of the hitting charges and its energy -/
lemma charge (h : Ch P w q) (ℓ : ℕ → ℝ) (hℓ : Monotone ℓ) (h0 : ℓ 0 = 0)
    (N : ℕ) (b : ℕ → ι → ι → ℝ) (hb : ∀ i x y, 0 ≤ b i x y)
    (hbr : ∀ i x (φ : ι → ℝ), (∀ k, 0 ≤ φ k) → ∑ y, b i x y * res P q φ y ≤ res P q φ x) :
    ∃ β : ι → ℝ, (∀ y, 0 ≤ β y) ∧
      (∀ u : ι → ℝ, ∑ y, w y * β y * u y =
        ∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * ∑ y, b i x y * u y) ∧
      ∑ y, w y * β y * res P q β y ≤
        ∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * ∑ y, b i x y := by
  classical
  set B : ℕ → ι → ℝ := fun i y => ∑ x, w x * b i x y with hB
  have hB0 : ∀ i y, 0 ≤ B i y := fun i y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (h.wn x) (hb i x y)
  have hBr : ∀ i k, ∑ y, B i y * res P q (dl k) y ≤ w k := by
    intro i k
    have e1 : ∑ y, B i y * res P q (dl k) y = ∑ x, w x * ∑ y, b i x y * res P q (dl k) y := by
      simp only [hB, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have e2 : ∑ x, w x * res P q (dl k) x = w k := by
      have := res_adj h (fun _ => 1) (dl k)
      simp only [mul_one, res_const h] at this
      rw [this, sum_dl]
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbr i x _ (dl_nn k)) (h.wn x)
  have hq : 0 < 1 - q := by linarith [h.q1]
  have hBw : ∀ i k, w k = 0 → B i k = 0 := by
    intro i k hk
    have h1 := hBr i k
    have h2 : B i k * res P q (dl k) k ≤ ∑ y, B i y * res P q (dl k) y :=
      Finset.single_le_sum (f := fun y => B i y * res P q (dl k) y)
        (fun y _ => mul_nonneg (hB0 i y) (res_nonneg h (dl_nn k) y)) (mem_univ k)
    have h3 : (1 - q) * 1 ≤ res P q (dl k) k := by
      have := res_ge h (dl_nn k) k
      simpa [dl] using this
    have h4 := hB0 i k
    nlinarith
  set c : ℕ → ι → ℝ := fun i y => B i y / w y with hc
  have hwc : ∀ i y, w y * c i y = B i y := by
    intro i y
    by_cases hy : w y = 0
    · rw [hBw i y hy, hy, zero_mul]
    · rw [hc]; field_simp
  have hc0 : ∀ i y, 0 ≤ c i y := fun i y => div_nonneg (hB0 i y) (h.wn y)
  have hrc : ∀ i k, w k * res P q (c i) k ≤ w k := by
    intro i k
    refine le_trans (le_of_eq ?_) (hBr i k)
    have := res_adj h (dl k) (c i)
    simp only [hwc] at this
    rw [← this]
    have e := sum_dl k (fun x => w x * res P q (c i) x)
    rw [← e]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hℓd : ∀ i, 0 ≤ ℓ (i+1) - ℓ i := fun i => sub_nonneg.2 (hℓ (Nat.le_succ i))
  refine ⟨fun y => ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * c i y, fun y =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hℓd i) (hc0 i y), fun u => ?_, ?_⟩
  · have e : ∀ y, w y * (∑ i ∈ range N, (ℓ (i+1) - ℓ i) * c i y) * u y =
        ∑ i ∈ range N, ∑ x, w x * ((ℓ (i+1) - ℓ i) * (b i x y * u y)) := by
      intro y
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : w y * ((ℓ (i+1) - ℓ i) * c i y) * u y = (ℓ (i+1) - ℓ i) * u y * B i y := by
        rw [← hwc i y]; ring
      rw [this, hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.sum_congr rfl fun y _ => e y]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ y, ∑ x, w x * ((ℓ (i+1) - ℓ i) * (b i x y * u y)) =
        ∑ x, ∑ y, w x * ((ℓ (i+1) - ℓ i) * (b i x y * u y)) := fun i => Finset.sum_comm
    simp only [this]
    rw [Finset.sum_comm]
  · have hres : ∀ y, res P q (fun y => ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * c i y) y =
        ∑ j ∈ range N, (ℓ (j+1) - ℓ j) * res P q (c j) y := by
      intro y
      rw [res_sum h (range N) (fun i y => (ℓ (i+1) - ℓ i) * c i y)]
      exact Finset.sum_congr rfl fun j _ => res_smul h _ _ _
    have e1 : ∑ y, w y * (∑ i ∈ range N, (ℓ (i+1) - ℓ i) * c i y) *
        res P q (fun y => ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * c i y) y =
        ∑ i ∈ range N, ∑ j ∈ range N, (ℓ (i+1) - ℓ i) * (ℓ (j+1) - ℓ j) *
          ∑ y, w y * c i y * res P q (c j) y := by
      have : ∀ y, w y * (∑ i ∈ range N, (ℓ (i+1) - ℓ i) * c i y) *
          res P q (fun y => ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * c i y) y =
          ∑ i ∈ range N, ∑ j ∈ range N, (ℓ (i+1) - ℓ i) * (ℓ (j+1) - ℓ j) *
            (w y * c i y * res P q (c j) y) := by
        intro y
        rw [hres y, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have e2 : ∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * ∑ y, b i x y =
        ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * ∑ y, B i y := by
      simp only [Finset.mul_sum, hB]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2]
    refine quad ℓ hℓ h0 _ (fun i => ∑ y, B i y) (fun i j => res_adj h _ _) (fun i j => ?_) N
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← hwc i y]
    have h1 := hrc j y
    have h2 := hc0 i y
    nlinarith
end main

section main2
variable {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ}

/-- second term: the "bad point" functional is controlled by Markov type of the trapped chain. -/
lemma second_term (h : Ch P w q) (D : ι → ι → ℝ)
    (hD : ∀ x y, 0 ≤ D x y) (hD0 : ∀ x, D x x = 0) (z : ℝ) (hz : 1 ≤ z)
    (tri : ∀ x y k, D x k ≤ z * D x y + z * D y k) (Q0 : ℝ) (hMT : MT D q Q0)
    (β : ι → ℝ) (hβ : ∀ y, 0 ≤ β y) (V Q : ℝ) (hV : ∑ y, w y * β y * res P q β y ≤ V)
    (hQ : Q0 * ∑ x, w x * ∑ y, P x y * D x y ^ 2 ≤ Q) (hQ' : 0 ≤ Q) :
    (∑ y, w y * β y * res P q (D y) y) ^ 2 ≤ 4 * z ^ 4 * (V * Q) := by
  classical
  have hq := h.q0
  have hq1 := h.q1
  have hqp : 0 < 1 - q := by linarith
  have h2z : 0 < 2 * z - 1 := by linarith
  set H := res P q β with hH
  have hH0 : ∀ x, 0 ≤ H x := res_nonneg h hβ
  have hHβ : ∀ x, (1 - q) * β x ≤ H x := res_ge h hβ
  set a : ι → ℝ := fun x => (1 - q) * β x / H x / (2 * z - 1) with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x =>
    div_nonneg (div_nonneg (mul_nonneg hqp.le (hβ x)) (hH0 x)) h2z.le
  have haH : ∀ x, a x * H x * (2 * z - 1) = (1 - q) * β x := by
    intro x
    by_cases hx : H x = 0
    · have h1 := hHβ x
      have h2 := mul_nonneg hqp.le (hβ x)
      rw [hx] at h1 ⊢; linarith
    · rw [ha]; field_simp
  have hne : ∀ x, 0 < 1 + a x := fun x => by linarith [ha0 x]
  set u : ι → ℝ := fun y => res P q (D y) y with hu
  obtain ⟨L, hL'⟩ := solve (fun x k => q * P x k / (1 + a x)) q hq1
      (fun x k => div_nonneg (h.qn x k) (hne x).le)
      (fun x => by
        rw [← Finset.sum_div, div_le_iff₀ (hne x)]
        have := h.qr x
        nlinarith [ha0 x]) (fun x => a x * u x / (1 + a x))
  have hL : ∀ x, (1 + a x) * L x = a x * u x + ∑ y, (q * P x y) * L y := by
    intro x
    have h1 := hL' x
    have e : ∑ k, q * P x k / (1 + a x) * L k = (∑ k, q * P x k * L k) / (1 + a x) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, ← add_div, eq_div_iff (hne x).ne'] at h1
    linarith
  set X := ∑ y, w y * β y * u y with hX
  -- loss identity
  have hloss : 2 * z * ∑ y, w y * β y * L y = X := by
    have h1 := h.adj L H
    have e1 : ∀ x, w x * L x * ∑ k, q * P x k * H k = w x * L x * H x - (1 - q) * (w x * β x * L x) := by
      intro x
      have := res_spec h β x
      rw [← hH] at this
      linear_combination (-(w x * L x)) * this
    have e2 : ∀ x, (2 * z - 1) * (w x * H x * ∑ k, q * P x k * L k) =
        (2 * z - 1) * (w x * L x * H x) + (1 - q) * (w x * β x * L x) - (1 - q) * (w x * β x * u x) := by
      intro x
      linear_combination (-((2 * z - 1) * w x * H x)) * hL x + (w x * L x - w x * u x) * haH x
    have h2 : (2 * z - 1) * ∑ x, w x * L x * ∑ k, q * P x k * H k =
        (2 * z - 1) * ∑ x, w x * H x * ∑ k, q * P x k * L k := by rw [h1]
    rw [Finset.mul_sum (f := fun x => w x * H x * ∑ k, q * P x k * L k)] at h2
    simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    rw [← hX] at h2
    have h3 : (1 - q) * (2 * z * ∑ y, w y * β y * L y) = (1 - q) * X := by
      linear_combination -h2
    exact mul_left_cancel₀ hqp.ne' h3
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (h.wn y) (hβ y)) (res_nonneg h (hD y) y)
  have hV0 : 0 ≤ V := le_trans (Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (h.wn y) (hβ y)) (hH0 y)) hV
  -- bound for each η
  have key : ∀ η : ℝ, 1 - q < η → η < 1 → X ^ 2 * η ^ 3 ≤ 4 * z ^ 4 * (V * Q) := by
    intro η hη hη1
    have hη0 : 0 < η := by linarith
    obtain ⟨W, hW0, hW1, hW2⟩ := trap h D hD hD0 z hz tri a ha0 η hη hη1 Q0 hMT L hL
    set Y := ∑ y, w y * β y * W y with hY
    have hY0 : 0 ≤ Y := Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (h.wn y) (hβ y)) (hW0 y)
    have s1 : X ≤ z / η * Y + z * ∑ y, w y * β y * L y := by
      rw [hX, hY, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (hW1 y) (mul_nonneg (h.wn y) (hβ y))
      simp only [hu]
      linarith
    have s2 : X * η ≤ 2 * z * Y := by
      have e : z / η * Y * η = z * Y := by field_simp
      nlinarith
    have s3 : (1 - q) * Y = (2 * z - 1) * ∑ y, w y * a y * H y * W y := by
      rw [hY, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by linear_combination (-(w y * W y)) * haH y
    have s4 := cs Finset.univ (fun y => w y * a y) H W (fun y => mul_nonneg (h.wn y) (ha0 y))
    have s5 : (2 * z - 1) * ∑ y, w y * a y * H y ^ 2 ≤ (1 - q) * V := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hV hqp.le)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by linear_combination (w y * H y) * haH y
    set S1 := ∑ y, w y * a y * H y ^ 2 with hS1
    set S2 := ∑ y, w y * a y * W y ^ 2 with hS2
    set S := ∑ y, w y * a y * H y * W y with hS
    have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (h.wn y) (ha0 y)) (sq_nonneg _)
    have s6 : S2 * η ≤ (1 - q) * Q := by
      have := hW2.trans hQ
      have e : S2 * (η / (1 - q)) * (1 - q) = S2 * η := by field_simp
      nlinarith
    have s7 : ((1 - q) * Y) ^ 2 * η ≤ (2 * z - 1) * ((1 - q) * V) * ((1 - q) * Q) := by
      rw [s3]
      calc ((2 * z - 1) * S) ^ 2 * η = (2 * z - 1) ^ 2 * η * S ^ 2 := by ring
        _ ≤ (2 * z - 1) ^ 2 * η * (S1 * S2) := mul_le_mul_of_nonneg_left s4 (by positivity)
        _ = (2 * z - 1) * ((2 * z - 1) * S1) * (S2 * η) := by ring
        _ ≤ (2 * z - 1) * ((1 - q) * V) * (S2 * η) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s5 h2z.le) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left s6 (by positivity)
    have s8 : Y ^ 2 * η ≤ (2 * z - 1) * (V * Q) := by
      have hp : 0 < (1 - q) ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hp
      linarith
    have s9 : (X * η) ^ 2 ≤ (2 * z * Y) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hX0 hη0.le) s2 2
    have hz2 : 2 * z - 1 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 1)]
    calc X ^ 2 * η ^ 3 = (X * η) ^ 2 * η := by ring
      _ ≤ (2 * z * Y) ^ 2 * η := mul_le_mul_of_nonneg_right s9 hη0.le
      _ = 4 * z ^ 2 * (Y ^ 2 * η) := by ring
      _ ≤ 4 * z ^ 2 * ((2 * z - 1) * (V * Q)) := mul_le_mul_of_nonneg_left s8 (by positivity)
      _ ≤ 4 * z ^ 2 * (z ^ 2 * (V * Q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz2 (mul_nonneg hV0 hQ'))
            (by positivity)
      _ = _ := by ring
  have hc : Filter.Tendsto (fun η : ℝ => X ^ 2 * η ^ 3) (nhdsWithin 1 (Set.Iio 1))
      (nhds (X ^ 2 * 1 ^ 3)) :=
    ((continuous_const.mul (continuous_id.pow 3)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto hc (by
    filter_upwards [Ioo_mem_nhdsLT (show (1 - q) < 1 by linarith)] with η hη
    exact key η hη.1 hη.2)
  simpa using this

/-- maximal inequality at a geometric time, level-set form -/
lemma main_geo (h : Ch P w q) (D : ι → ι → ℝ)
    (hD : ∀ x y, 0 ≤ D x y) (hD0 : ∀ x, D x x = 0) (hDs : ∀ x y, D x y = D y x)
    (z α γ : ℝ) (hz : 1 ≤ z) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (tri : ∀ x y k, D x k ≤ z * D x y + z * D y k)
    (tri2 : ∀ x y k, D x k ≤ α * D x y + γ * D y k) (Q0 : ℝ) (hMT : MT D q Q0)
    (Q : ℝ) (hQ : Q0 * ∑ x, w x * ∑ y, P x y * D x y ^ 2 ≤ Q)
    (ℓ : ℕ → ℝ) (hℓ : Monotone ℓ) (h0 : ℓ 0 = 0) (N : ℕ) :
    ∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) *
      hit P q (fun y => ℓ (i+1) ≤ D x y) (fun _ => 1) x ≤ (2 * α + 4 * γ * z ^ 2) ^ 2 * Q := by
  classical
  set b : ℕ → ι → ι → ℝ := fun i x y => hit P q (fun y => ℓ (i+1) ≤ D x y) (dl y) x with hbdef
  have hbs : ∀ i x (φ : ι → ℝ), ∑ y, b i x y * φ y =
      hit P q (fun y => ℓ (i+1) ≤ D x y) φ x := by
    intro i x φ
    have := hit_sum h (fun y => ℓ (i+1) ≤ D x y) φ x
    rw [← this, hbdef]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold dl
    congr!
  have hb : ∀ i x y, 0 ≤ b i x y := fun i x y => hit_nonneg h _ _ (dl_nn y) x
  have hbr : ∀ i x (φ : ι → ℝ), (∀ k, 0 ≤ φ k) → ∑ y, b i x y * res P q φ y ≤ res P q φ x := by
    intro i x φ hφ
    rw [hbs]; exact hit_res_le h _ φ hφ x
  have hb1 : ∀ i x, hit P q (fun y => ℓ (i+1) ≤ D x y) (fun _ => 1) x = ∑ y, b i x y := by
    intro i x; rw [← hbs]; simp
  simp only [hb1]
  set V := ∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * ∑ y, b i x y with hV
  have hℓd : ∀ i, 0 ≤ ℓ (i+1) - ℓ i := fun i => sub_nonneg.2 (hℓ (Nat.le_succ i))
  have hℓ0 : ∀ i, 0 ≤ ℓ i := fun i => h0 ▸ hℓ (Nat.zero_le i)
  have hA : ∑ x, w x * res P q (fun y => D x y ^ 2) x ≤ Q := (hMT ι P w h id).trans hQ
  have hA0 : 0 ≤ ∑ x, w x * res P q (fun y => D x y ^ 2) x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (h.wn x) (res_nonneg h (fun _ => sq_nonneg _) x)
  have hQ' : 0 ≤ Q := hA0.trans hA
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun x _ => mul_nonneg (h.wn x)
    (Finset.sum_nonneg fun i _ => mul_nonneg
      (by nlinarith [hℓd i, hℓ0 i]) (Finset.sum_nonneg fun y _ => hb i x y))
  have hI1 := first_term h D ℓ hℓ h0 N b hb hbr
  obtain ⟨β, hβ, hβu, hβV⟩ := charge h ℓ hℓ h0 N b hb hbr
  have hI2 := second_term h D hD hD0 z hz tri Q0 hMT β hβ V Q hβV hQ hQ'
  rw [hβu] at hI2
  set I1 := ∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * ∑ y, b i x y * res P q (D x) y with hI1d
  set I2 := ∑ x, w x * ∑ i ∈ range N, (ℓ (i+1) - ℓ i) * ∑ y, b i x y * res P q (D y) y with hI2d
  have hmain : V ≤ 2 * α * I1 + 2 * γ * I2 := by
    rw [hV, hI1d, hI2d, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have : w x * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * ∑ y, b i x y ≤
        w x * (2 * α * (∑ i ∈ range N, (ℓ (i+1) - ℓ i) * ∑ y, b i x y * res P q (D x) y) +
          2 * γ * (∑ i ∈ range N, (ℓ (i+1) - ℓ i) * ∑ y, b i x y * res P q (D y) y)) := by
      refine mul_le_mul_of_nonneg_left ?_ (h.wn x)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have k1 : ℓ (i+1) * ∑ y, b i x y ≤ α * (∑ y, b i x y * res P q (D x) y) +
          γ * ∑ y, b i x y * res P q (D y) y := by
        have e1 : ℓ (i+1) * ∑ y, b i x y = ∑ y, b i x y * ℓ (i+1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => mul_comm _ _
        have e2 : α * (∑ y, b i x y * res P q (D x) y) + γ * ∑ y, b i x y * res P q (D y) y =
            ∑ y, b i x y * (α * res P q (D x) y + γ * res P q (D y) y) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [e1, e2, hbs, hbs]
        refine hit_mono h _ _ _ (fun y hy => ?_) x
        refine hy.trans ?_
        have := res_mono h (g := fun _ => D x y) (g' := fun k => α * D x k + γ * D y k)
          (fun k => by have := tri2 x k y; rwa [hDs k y] at this) y
        rwa [res_const h, res_add h (fun k => α * D x k) (fun k => γ * D y k), res_smul h,
          res_smul h] at this
      have k2 : ℓ (i+1) ^ 2 - ℓ i ^ 2 ≤ 2 * (ℓ (i+1) - ℓ i) * ℓ (i+1) := by
        nlinarith [sq_nonneg (ℓ (i+1) - ℓ i)]
      have k3 : 0 ≤ ∑ y, b i x y := Finset.sum_nonneg fun y _ => hb i x y
      have k4 := mul_le_mul_of_nonneg_right k2 k3
      have k5 := mul_le_mul_of_nonneg_left k1 (hℓd i)
      nlinarith
    linarith
  have hsVQ : √(V * Q) ^ 2 = V * Q := Real.sq_sqrt (mul_nonneg hV0 hQ')
  have b1 : I1 ≤ √(V * Q) := by
    apply Real.le_sqrt_of_sq_le
    exact hI1.trans (mul_le_mul_of_nonneg_left hA hV0)
  have b2 : I2 ≤ 2 * z ^ 2 * √(V * Q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hsVQ]
    calc I2 ^ 2 ≤ _ := hI2
      _ = _ := by ring
  have b3 : V ≤ (2 * α + 4 * γ * z ^ 2) * √(V * Q) := by
    have c1 := mul_le_mul_of_nonneg_left b1 hα
    have c2 := mul_le_mul_of_nonneg_left b2 hγ
    nlinarith
  rcases hV0.eq_or_lt with hv | hv
  · rw [← hv]; positivity
  · have c3 : V ^ 2 ≤ ((2 * α + 4 * γ * z ^ 2) * √(V * Q)) ^ 2 := pow_le_pow_left₀ hV0 b3 2
    rw [mul_pow, hsVQ] at c3
    refine le_of_mul_le_mul_left ?_ hv
    nlinarith
end main2

end core

lemma arith (t : ℕ) (ht : 1 ≤ t) (s : ℝ) (hs : 1 ≤ s) :
    (36 : ℝ) ^ s ≤ (88 * Real.exp 1 / 3) ^ s *
      (((t : ℝ) / (t + 1)) ^ t * (1 + ((t : ℝ) - 1) / t / 4 ^ s)) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have he := Real.exp_one_gt_d9
  set c : ℝ := ((t : ℝ) - 1) / t with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) ht0.le
  have hc1 : c ≤ 1 := by rw [hc, div_le_one ht0]; linarith
  have hA : 36 * (1 + 1 / (t : ℝ)) ^ t ≤ (88 * Real.exp 1 / 3) * (1 + c / 4) := by
    by_cases h11 : 11 ≤ t
    · have h11' : (11 : ℝ) ≤ t := by exact_mod_cast h11
      have h1 : (1 + 1 / (t : ℝ)) ^ t ≤ Real.exp 1 := by
        have h2 : 1 + 1 / (t : ℝ) ≤ Real.exp (1 / t) := by
          have := Real.add_one_le_exp (1 / (t : ℝ)); linarith
        calc (1 + 1 / (t : ℝ)) ^ t ≤ (Real.exp (1 / t)) ^ t :=
              pow_le_pow_left₀ (by positivity) h2 t
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      have h3 : (10 : ℝ) / 11 ≤ c := by
        rw [hc, div_le_div_iff₀ (by norm_num) ht0]; linarith
      nlinarith [Real.exp_pos 1]
    · push Not at h11
      interval_cases t <;> norm_num [hc] <;> nlinarith
  have hqinv : ((t : ℝ) / (t + 1)) ^ t * (1 + 1 / (t : ℝ)) ^ t = 1 := by
    rw [← mul_pow]
    have : (t : ℝ) / (t + 1) * (1 + 1 / (t : ℝ)) = 1 := by field_simp
    rw [this, one_pow]
  have hq0 : (0 : ℝ) < ((t : ℝ) / (t + 1)) ^ t := by positivity
  have hA' : 36 ≤ (88 * Real.exp 1 / 3) * (((t : ℝ) / (t + 1)) ^ t * (1 + c / 4)) := by
    have := mul_le_mul_of_nonneg_left hA hq0.le
    nlinarith
  obtain ⟨r, rfl⟩ : ∃ r, s = 1 + r := ⟨s - 1, by ring⟩
  have hr : 0 ≤ r := by linarith
  have hE : (72 : ℝ) ≤ 88 * Real.exp 1 / 3 := by linarith
  have hE0 : (0 : ℝ) < 88 * Real.exp 1 / 3 := by linarith
  rw [Real.rpow_add (by norm_num), Real.rpow_add hE0, Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_one, Real.rpow_one]
  set y : ℝ := 2 ^ r with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow (by norm_num) hr
  have h4 : (4 : ℝ) ^ r = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm r,
      Real.rpow_mul (by norm_num)]
    norm_num
  have h72 : (36 : ℝ) ^ r * y ≤ (88 * Real.exp 1 / 3) ^ r := by
    rw [hy, ← Real.mul_rpow (by norm_num) (by norm_num)]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) hr
  have h36 : (0 : ℝ) < 36 ^ r := by positivity
  rw [h4]
  have hyb : 1 + c / 4 ≤ y * (1 + c / (4 * y ^ 2)) := by
    have e : y * (1 + c / (4 * y ^ 2)) = y + c / (4 * y) := by field_simp
    rw [e]
    have : 1 + c / 4 - (y + c / (4 * y)) = -((y - 1) * (4 * y - c) / (4 * y)) := by
      field_simp; ring
    have h2 : 0 ≤ (y - 1) * (4 * y - c) / (4 * y) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  set Z := ((t : ℝ) / (t + 1)) ^ t
  set K := 88 * Real.exp 1 / 3
  have hB0 : 0 ≤ 1 + c / (4 * y ^ 2) := by positivity
  calc 36 * 36 ^ r ≤ (K * (Z * (1 + c / 4))) * 36 ^ r := mul_le_mul_of_nonneg_right hA' h36.le
    _ ≤ (K * (Z * (y * (1 + c / (4 * y ^ 2))))) * 36 ^ r := by gcongr
    _ = K * Z * (1 + c / (4 * y ^ 2)) * (36 ^ r * y) := by ring
    _ ≤ K * Z * (1 + c / (4 * y ^ 2)) * K ^ r := by gcongr
    _ = _ := by ring

lemma levels (S : Finset ℝ) (hS : ∀ v ∈ S, 0 ≤ v) : ∃ (ℓ : ℕ → ℝ) (N : ℕ), Monotone ℓ ∧ ℓ 0 = 0 ∧
    (∀ v ∈ S, ∃ i ≤ N, ℓ i = v) ∧ (∀ i, ℓ i = 0 ∨ ℓ i ∈ S) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, 0, fun _ _ _ => le_rfl, rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ℓ, N, h1, h2, h3, h4⟩ := ih fun v hv => hS v (Finset.mem_insert_of_mem hv)
    have ha0 := hS a (Finset.mem_insert_self a s)
    have hle : ∀ i, ℓ i ≤ a := fun i => by
      rcases h4 i with h | h
      · rw [h]; exact ha0
      · exact (ha _ h).le
    refine ⟨fun i => if i ≤ N then ℓ i else a, N + 1, ?_, by simpa using h2, ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with hi hj
      · exact h1 hij
      · exact hle i
      · omega
      · exact le_rfl
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ⟨N + 1, le_rfl, by simp⟩
      · obtain ⟨i, hi, hi'⟩ := h3 v hv
        exact ⟨i, by omega, by simp [hi, hi']⟩
    · intro i
      dsimp only
      split_ifs
      · rcases h4 i with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_insert_of_mem h)
      · exact Or.inr (Finset.mem_insert_self a s)

open Classical in
lemma level_sum (ℓ : ℕ → ℝ) (hℓ : Monotone ℓ) (h0 : ℓ 0 = 0) (j N : ℕ) (hj : j ≤ N) :
    ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * (if ℓ (i+1) ≤ ℓ j then 1 else 0) = ℓ j ^ 2 := by
  induction N, hj using Nat.le_induction with
  | base =>
    have : ∀ i ∈ range j, (ℓ (i+1) ^ 2 - ℓ i ^ 2) * (if ℓ (i+1) ≤ ℓ j then (1:ℝ) else 0) =
        ℓ (i+1) ^ 2 - ℓ i ^ 2 := by
      intro i hi
      rw [if_pos (hℓ (by simp at hi; omega)), mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun i => ℓ i ^ 2), h0]; ring
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · have h1 : ℓ N = ℓ (N+1) := le_antisymm (hℓ (Nat.le_succ N)) (h.trans (hℓ hN))
      rw [h1]; ring
    · ring

section paths
variable {ι : Type} [Fintype ι]

def itr (P : ι → ι → ℝ) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, g => g
  | n+1, g => fun x => ∑ z, P x z * itr P n g z

open Classical in
noncomputable def tab (P : ι → ι → ℝ) (B : ι → Prop) : ℕ → ι → ℝ
  | 0 => fun x => if B x then 0 else 1
  | n+1 => fun x => if B x then 0 else ∑ z, P x z * tab P B n z

lemma sum_cons {n : ℕ} (F : (Fin (n+1) → ι) → ℝ) :
    ∑ γ, F γ = ∑ x, ∑ γ' : Fin n → ι, F (Fin.cons x γ') := by
  classical
  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_snoc {n : ℕ} (F : (Fin (n+1) → ι) → ℝ) :
    ∑ γ, F γ = ∑ x, ∑ γ' : Fin n → ι, F (Fin.snoc (α := fun _ => ι) γ' x) := by
  classical
  rw [← (Fin.snocEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma prod_cons {n : ℕ} (P : ι → ι → ℝ) (x y : ι) (γ : Fin n → ι) :
    ∏ k : Fin (n+1), P ((Fin.cons x (Fin.cons y γ : Fin (n+1) → ι) : Fin (n+2) → ι) k.castSucc)
      ((Fin.cons x (Fin.cons y γ : Fin (n+1) → ι) : Fin (n+2) → ι) k.succ) =
    P x y * ∏ k : Fin n, P ((Fin.cons y γ : Fin (n+1) → ι) k.castSucc)
      ((Fin.cons y γ : Fin (n+1) → ι) k.succ) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

lemma path_itr (P : ι → ι → ℝ) (φ : ι → ℝ) (n : ℕ) : ∀ x,
    ∑ γ : Fin n → ι, (∏ k : Fin n, P ((Fin.cons x γ : Fin (n+1) → ι) k.castSucc)
      ((Fin.cons x γ : Fin (n+1) → ι) k.succ)) *
        φ ((Fin.cons x γ : Fin (n+1) → ι) (Fin.last n)) = itr P n φ x := by
  induction n with
  | zero => intro x; simp [itr, Fin.last]
  | succ n ih =>
    intro x
    rw [sum_cons]
    simp only [itr, prod_cons, ← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [← Fin.succ_last, Fin.cons_succ]; ring

open Classical in
lemma path_tab (P : ι → ι → ℝ) (B : ι → Prop) (n : ℕ) : ∀ x,
    ∑ γ : Fin n → ι, (∏ k : Fin n, P ((Fin.cons x γ : Fin (n+1) → ι) k.castSucc)
      ((Fin.cons x γ : Fin (n+1) → ι) k.succ)) *
        (if ∃ k, B ((Fin.cons x γ : Fin (n+1) → ι) k) then 0 else 1) = tab P B n x := by
  induction n with
  | zero => intro x; simp [tab]
  | succ n ih =>
    intro x
    rw [sum_cons]
    simp only [tab, prod_cons, ← ih, Finset.mul_sum]
    by_cases hB : B x
    · have : ∀ (y : ι) (γ : Fin n → ι), ∃ k : Fin (n+2),
          B ((Fin.cons x (Fin.cons y γ : Fin (n+1) → ι) : Fin (n+2) → ι) k) :=
        fun y γ => ⟨0, by simpa using hB⟩
      simp [hB, this]
    · rw [if_neg hB]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun γ _ => ?_
      have : (∃ k : Fin (n+2), B ((Fin.cons x (Fin.cons y γ : Fin (n+1) → ι) : Fin (n+2) → ι) k)) ↔
          ∃ k : Fin (n+1), B ((Fin.cons y γ : Fin (n+1) → ι) k) := by
        rw [Fin.exists_fin_succ]
        simp only [Fin.cons_zero, hB, false_or, Fin.cons_succ]
      simp only [this]; ring

lemma path_one {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ} (h : Ch P w q) (n : ℕ) (x) :
    ∑ γ : Fin n → ι, (∏ k : Fin n, P ((Fin.cons x γ : Fin (n+1) → ι) k.castSucc)
      ((Fin.cons x γ : Fin (n+1) → ι) k.succ)) = 1 := by
  have := path_itr P (fun _ => 1) n x
  simp only [mul_one] at this
  rw [this]
  clear this
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [itr, ih, h.row]

/-- hitting before a geometric time versus taboo probabilities -/
lemma hit_tab {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ} (h : Ch P w q) (B : ι → Prop) (t : ℕ) : ∀ x,
    ∑ n ∈ range t, (1 - q) * q ^ n * (1 - tab P B n x) + q ^ t * (1 - tab P B t x) ≤
      hit P q B (fun _ => 1) x := by
  classical
  have hqp : 0 < 1 - q := by linarith [h.q1]
  have hge : ∑ n ∈ range t, (1 - q) * q ^ n + q ^ t = 1 := by
    rw [← Finset.mul_sum]
    have := mul_neg_geom_sum q t
    rw [this]; ring
  have key : ∀ t : ℕ, ∀ x, 1 - hit P q B (fun _ => 1) x ≤
      ∑ n ∈ range t, (1 - q) * q ^ n * tab P B n x + q ^ t * tab P B t x := by
    intro t
    induction t with
    | zero =>
      intro x
      have h1 := hit_spec h B (fun _ => 1) x
      have h2 := hit_nonneg h B (fun _ => 1) (fun _ => zero_le_one) x
      simp only [tab, Finset.range_zero, Finset.sum_empty, pow_zero, zero_add, one_mul]
      split_ifs with hB
      · simp only [hg, hK, hB, if_true, zero_mul, Finset.sum_const_zero, add_zero] at h1
        linarith
      · linarith
    | succ t ih =>
      intro x
      have h1 := hit_spec h B (fun _ => 1) x
      rw [Finset.sum_range_succ']
      by_cases hB : B x
      · simp only [hg, hK, hB, if_true, zero_mul, Finset.sum_const_zero, add_zero] at h1
        simp [tab, hB, h1]
      · simp only [hg, hK, hB, if_false, zero_add] at h1
        simp only [tab, hB, if_false]
        have e : q * ∑ z, P x z * (∑ n ∈ range t, (1 - q) * q ^ n * tab P B n z + q ^ t * tab P B t z)
            = ∑ n ∈ range t, (1 - q) * q ^ (n+1) * ∑ z, P x z * tab P B n z +
              q ^ (t+1) * ∑ z, P x z * tab P B t z := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun z _ => by ring
          · exact Finset.sum_congr rfl fun z _ => by ring
        have e2 : ∑ z, P x z * (1 - hit P q B (fun _ => 1) z) ≤
            ∑ z, P x z * (∑ n ∈ range t, (1 - q) * q ^ n * tab P B n z + q ^ t * tab P B t z) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (h.nn x z)
        have e3 := mul_le_mul_of_nonneg_left e2 h.q0.le
        rw [e] at e3
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h.row] at e3
        have e4 : ∑ z, q * P x z * hit P q B (fun _ => 1) z =
            q * ∑ z, P x z * hit P q B (fun _ => 1) z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
        rw [e4] at h1
        simp only [pow_zero, mul_one]
        linarith
  intro x
  have := key t x
  have e : ∑ n ∈ range t, (1 - q) * q ^ n * (1 - tab P B n x) =
      ∑ n ∈ range t, (1 - q) * q ^ n - ∑ n ∈ range t, (1 - q) * q ^ n * tab P B n x := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [e]
  linarith

end paths

section link
variable {ι : Type} [Fintype ι]

lemma res_itr {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ} (h : Ch P w q) (g : ι → ℝ) (N : ℕ) : ∀ x,
    res P q g x = ∑ n ∈ range N, (1 - q) * q ^ n * itr P n g x + q ^ N * itr P N (res P q g) x := by
  induction N with
  | zero => intro x; simp [itr]
  | succ N ih =>
    intro x
    rw [Finset.sum_range_succ', res_spec h g x]
    have e : ∑ z, q * P x z * res P q g z = q * ∑ z, P x z *
        (∑ n ∈ range N, (1 - q) * q ^ n * itr P n g z + q ^ N * itr P N (res P q g) z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← ih z]; ring
    rw [e]
    simp only [itr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e1 : ∀ n z, q * (P x z * ((1 - q) * q ^ n * itr P n g z)) =
        (1 - q) * q ^ (n+1) * (P x z * itr P n g z) := fun n z => by ring
    have e2 : ∀ z, q * (P x z * (q ^ N * itr P N (res P q g) z)) =
        q ^ (N+1) * (P x z * itr P N (res P q g) z) := fun z => by ring
    simp only [e1, e2, pow_zero, mul_one]
    ring

lemma itr_le {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ} (h : Ch P w q) (g : ι → ℝ) (c : ℝ)
    (hg : ∀ x, g x ≤ c) (n : ℕ) : ∀ x, itr P n g x ≤ c := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    intro x
    calc ∑ z, P x z * itr P n g z ≤ ∑ z, P x z * c :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (h.nn x z)
      _ = c := by rw [← Finset.sum_mul, h.row, one_mul]

lemma res_of_lin {P : ι → ι → ℝ} {w : ι → ℝ} {q : ℝ} (h : Ch P w q) (F : ι → ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hl : ∀ n : ℕ, ∑ x, w x * itr P n (F x) x ≤ c * n) :
    ∑ x, w x * res P q (F x) x ≤ c * (q / (1 - q)) := by
  have hqp : 0 < 1 - q := by linarith [h.q1]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x y, res P q (F x) y ≤ K := by
    refine ⟨∑ x, ∑ y, |res P q (F x) y|, fun x y => ?_⟩
    calc res P q (F x) y ≤ |res P q (F x) y| := le_abs_self _
      _ ≤ ∑ y, |res P q (F x) y| :=
        Finset.single_le_sum (f := fun y => |res P q (F x) y|) (fun _ _ => abs_nonneg _) (mem_univ y)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, |res P q (F x) y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)
  have hg := hasSum_coe_mul_geometric_of_norm_lt_one (r := q)
    (by rw [Real.norm_eq_abs, abs_of_pos h.q0]; exact h.q1)
  have key : ∀ N : ℕ, ∑ x, w x * res P q (F x) x ≤ c * (q / (1 - q)) + q ^ N * ((∑ x, w x) * K) := by
    intro N
    have e : ∑ x, w x * res P q (F x) x =
        ∑ n ∈ range N, (1 - q) * q ^ n * (∑ x, w x * itr P n (F x) x) +
          q ^ N * ∑ x, w x * itr P N (res P q (F x)) x := by
      rw [Finset.sum_congr rfl fun x _ => by rw [res_itr h (F x) N x]]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      · exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun x _ => by ring
      · exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ n ∈ range N, (1 - q) * q ^ n * (c * n) :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hl n)
              (mul_nonneg hqp.le (pow_nonneg h.q0.le n))
        _ = c * (1 - q) * ∑ n ∈ range N, (n : ℝ) * q ^ n := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
        _ ≤ c * (1 - q) * (q / (1 - q) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc hqp.le)
            exact sum_le_hasSum _ (fun n _ => mul_nonneg (Nat.cast_nonneg n)
              (pow_nonneg h.q0.le n)) hg
        _ = _ := by field_simp
    · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h.q0.le N)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (itr_le h _ K (hK x) N x) (h.wn x)
  have ht : Filter.Tendsto (fun N : ℕ => c * (q / (1 - q)) + q ^ N * ((∑ x, w x) * K))
      Filter.atTop (nhds (c * (q / (1 - q)) + 0 * ((∑ x, w x) * K))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h.q0.le h.q1).mul_const _).const_add _
  have := ge_of_tendsto' ht key
  simpa using this

lemma endpoint_itr {m : ℕ} {X : Type} [MetricSpace X] (C : RevChain m) (f : Fin m → X) (p : ℝ)
    (n : ℕ) : endpointDisp C f p n = ∑ x, C.π x * itr C.P n (fun y => dist (f x) (f y) ^ p) x := by
  unfold endpointDisp pathProb
  rw [sum_cons]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← path_itr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Fin.cons_zero, dist_comm]; ring

lemma itr_equiv {κ : Type} [Fintype κ] (e : κ ≃ ι) (P : ι → ι → ℝ) (g : ι → ℝ) (n : ℕ) : ∀ i,
    itr (fun i j => P (e i) (e j)) n (fun i => g (e i)) i = itr P n g (e i) := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    simp only [itr, ih]
    exact e.sum_comp (fun z => P (e i) z * itr P n g z)

lemma sq_half (a p : ℝ) (ha : 0 ≤ a) : (a ^ (p / 2)) ^ 2 = a ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; push_cast; ring

/-- Markov type gives the geometric-time inequality for all finite chains mapped into the space. -/
lemma MT_of {m : ℕ} {X : Type} [MetricSpace X] (p M : ℝ) (hM : HasMarkovType X p M)
    (f : Fin m → X) (q : ℝ) :
    MT (fun x y => dist (f x) (f y) ^ (p / 2)) q (M ^ p * (q / (1 - q))) := by
  intro κ _ P' w' h g
  simp only [sq_half _ p dist_nonneg]
  have hMp : 0 ≤ M ^ p := Real.rpow_nonneg hM.1 p
  have hD : ∀ x y, 0 ≤ dist (f (g x)) (f (g y)) ^ p := fun x y => Real.rpow_nonneg dist_nonneg _
  set S := ∑ x, w' x * ∑ y, P' x y * dist (f (g x)) (f (g y)) ^ p with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => mul_nonneg (h.wn x)
    (Finset.sum_nonneg fun y _ => mul_nonneg (h.nn x y) (hD x y))
  have hl : ∀ n : ℕ, ∑ x, w' x * itr P' n (fun y => dist (f (g x)) (f (g y)) ^ p) x ≤
      (M ^ p * S) * n := by
    intro n
    set Z := ∑ x, w' x with hZ
    have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun x _ => h.wn x
    rcases hZ0.eq_or_lt with hz | hz
    · have hw : ∀ x, w' x = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => h.wn x).1 hz.symm x (mem_univ x)
      simp only [hw, zero_mul, Finset.sum_const_zero]
      positivity
    · let e := (Fintype.equivFin κ).symm
      let C : RevChain (Fintype.card κ) :=
        { P := fun i j => P' (e i) (e j)
          π := fun i => w' (e i) / Z
          P_nonneg := fun i j => h.nn _ _
          P_row_sum := fun i => by rw [e.sum_comp (fun z => P' (e i) z), h.row]
          π_nonneg := fun i => div_nonneg (h.wn _) hz.le
          π_sum := by
            rw [← Finset.sum_div, e.sum_comp w', div_self hz.ne']
          reversible := fun i j => by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h.rev] }
      have he : ∀ n, ∑ x, w' x * itr P' n (fun y => dist (f (g x)) (f (g y)) ^ p) x =
          Z * endpointDisp C (fun i => f (g (e i))) p n := by
        intro n
        rw [endpoint_itr, Finset.mul_sum, ← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        show _ = Z * (w' (e i) / Z * itr (fun i j => P' (e i) (e j)) n
          (fun j => dist (f (g (e i))) (f (g (e j))) ^ p) i)
        rw [itr_equiv e P' (fun y => dist (f (g (e i))) (f (g y)) ^ p) n i]
        field_simp
      have h1 := he 1
      have h2 := hM.2 _ n C (fun i => f (g (e i)))
      have h3 : ∑ x, w' x * itr P' 1 (fun y => dist (f (g x)) (f (g y)) ^ p) x = S := rfl
      rw [h3] at h1
      rw [he n]
      calc _ ≤ Z * (M ^ p * n * endpointDisp C (fun i => f (g (e i))) p 1) :=
            mul_le_mul_of_nonneg_left h2 hz.le
        _ = _ := by rw [h1]; ring
  have := res_of_lin h (fun x y => dist (f (g x)) (f (g y)) ^ p) (M ^ p * S)
    (mul_nonneg hMp hS0) hl
  linarith
end link

section pairing
variable {m : ℕ}

/-- extension of a finite path to a sequence -/
def ext {n : ℕ} (γ : Fin (n+1) → Fin m) (k : ℕ) : Fin m := γ ⟨min k n, by omega⟩

noncomputable def Ex (C : RevChain m) (n : ℕ) (Φ : (ℕ → Fin m) → ℝ) : ℝ :=
  ∑ γ : Fin (n+1) → Fin m, pathProb C γ * Φ (ext γ)

lemma Ex_last (C : RevChain m) (n : ℕ) (Φ : (ℕ → Fin m) → ℝ)
    (hΦ : ∀ ω ω' : ℕ → Fin m, (∀ k ≤ n, ω k = ω' k) → Φ ω = Φ ω') :
    Ex C (n+1) Φ = Ex C n Φ := by
  unfold Ex
  rw [sum_snoc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have e1 : ∀ x, pathProb C (Fin.snoc (α := fun _ => Fin m) γ x : Fin (n+2) → Fin m) =
      pathProb C γ * C.P (γ (Fin.last n)) x := by
    intro x
    unfold pathProb
    rw [Fin.prod_univ_castSucc]
    have h0 : (Fin.snoc (α := fun _ => Fin m) γ x : Fin (n+2) → Fin m) 0 = γ 0 := by
      have := Fin.snoc_castSucc (α := fun _ => Fin m) x γ 0
      simpa using this
    rw [h0, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  have e2 : ∀ x, Φ (ext (Fin.snoc (α := fun _ => Fin m) γ x : Fin (n+2) → Fin m)) = Φ (ext γ) := by
    intro x
    refine hΦ _ _ fun k hk => ?_
    unfold ext
    have : (⟨min k (n+1), by omega⟩ : Fin (n+2)) = Fin.castSucc ⟨min k n, by omega⟩ := by
      ext; simp; omega
    rw [this, Fin.snoc_castSucc]
  simp only [e1, e2]
  rw [← Finset.sum_mul, ← Finset.mul_sum, C.P_row_sum, mul_one]

lemma Ex_first (C : RevChain m) (n : ℕ) (Φ : (ℕ → Fin m) → ℝ) :
    Ex C (n+1) (fun ω => Φ (fun k => ω (k+1))) = Ex C n Φ := by
  unfold Ex
  rw [sum_cons, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have e1 : ∀ x, pathProb C (Fin.cons x γ : Fin (n+2) → Fin m) =
      C.P (γ 0) x * pathProb C γ := by
    intro x
    unfold pathProb
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]
    linear_combination (∏ k : Fin n, C.P (γ k.castSucc) (γ k.succ)) * C.reversible x (γ 0)
  have e2 : ∀ x, (fun k => ext (Fin.cons x γ : Fin (n+2) → Fin m) (k+1)) = ext γ := by
    intro x
    funext k
    unfold ext
    have : (⟨min (k+1) (n+1), by omega⟩ : Fin (n+2)) = Fin.succ ⟨min k n, by omega⟩ := by
      ext; simp
    rw [this, Fin.cons_succ]
  simp only [e1, e2]
  rw [← Finset.sum_mul, ← Finset.sum_mul, C.P_row_sum, one_mul]

variable {X : Type} [MetricSpace X]

noncomputable def mx (f : Fin m → X) (n : ℕ) (ω : ℕ → Fin m) : ℝ :=
  (range (n+1)).sup' ⟨0, by simp⟩ (fun k => dist (f (ω k)) (f (ω 0)))

lemma mx_nonneg (f : Fin m → X) (n : ℕ) (ω : ℕ → Fin m) : 0 ≤ mx f n ω :=
  le_trans dist_nonneg (Finset.le_sup' (fun k => dist (f (ω k)) (f (ω 0))) (by simp : 0 ∈ range (n+1)))

lemma maxDisp_Ex (C : RevChain m) (f : Fin m → X) (p : ℝ) (n : ℕ) :
    maxDisp C f p n = Ex C n (fun ω => mx f n ω ^ p) := by
  unfold maxDisp Ex
  refine Finset.sum_congr rfl fun γ _ => ?_
  have : pathMaxDist f γ = mx f n (ext γ) := by
    unfold pathMaxDist mx
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ => ?_
      have h1 : γ k = ext γ k := by
        unfold ext; congr 1; ext; simp; omega
      rw [h1]
      exact Finset.le_sup' (fun k => dist (f (ext γ k)) (f (ext γ 0))) (by simp; omega)
    · refine Finset.sup'_le _ _ fun k _ => ?_
      exact Finset.le_sup' (fun k => dist (f (γ k)) (f (γ 0))) (mem_univ ⟨min k n, by omega⟩)
  rw [this]

lemma Ex_shift (C : RevChain m) (k : ℕ) (Φ : (ℕ → Fin m) → ℝ) (n : ℕ) :
    Ex C (n+k) (fun ω => Φ (fun j => ω (n+j))) = Ex C k Φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, show n + 1 + k = (n + k) + 1 by ring,
      ← Ex_first C (n+k) (fun ω => Φ fun j => ω (n+j))]
    refine congrArg (Ex C (n+k+1)) ?_
    funext ω
    refine congrArg Φ ?_
    funext j
    refine congrArg ω ?_
    ring

lemma Ex_ext (C : RevChain m) (n : ℕ) (Φ : (ℕ → Fin m) → ℝ)
    (hΦ : ∀ ω ω' : ℕ → Fin m, (∀ k ≤ n, ω k = ω' k) → Φ ω = Φ ω') (k : ℕ) :
    Ex C (n+k) Φ = Ex C n Φ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, ← add_assoc]
    exact Ex_last C (n+k) Φ fun ω ω' h => hΦ ω ω' fun j hj => h j (by omega)

lemma pathProb_nonneg (C : RevChain m) {n : ℕ} (γ : Fin (n+1) → Fin m) : 0 ≤ pathProb C γ :=
  mul_nonneg (C.π_nonneg _) (Finset.prod_nonneg fun _ _ => C.P_nonneg _ _)

lemma maxDisp_pair (C : RevChain m) (f : Fin m → X) (p : ℝ) (hp : 1 ≤ p) (n k : ℕ) :
    maxDisp C f p (n+k) ≤ 2 ^ (p - 1) * (maxDisp C f p n + maxDisp C f p k) := by
  rw [maxDisp_Ex, maxDisp_Ex, maxDisp_Ex]
  have h1 : Ex C n (fun ω => mx f n ω ^ p) = Ex C (n+k) (fun ω => mx f n ω ^ p) := by
    symm
    refine Ex_ext C n _ (fun ω ω' h => ?_) k
    have : mx f n ω = mx f n ω' := by
      unfold mx
      refine Finset.sup'_congr _ rfl fun j hj => ?_
      rw [h j (by simp at hj; omega), h 0 (by omega)]
    simp only [this]
  have h2 := Ex_shift C k (fun ω => mx f k ω ^ p) n
  rw [h1, ← h2]
  unfold Ex
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  have key : mx f (n+k) (ext γ) ^ p ≤ 2 ^ (p - 1) *
      (mx f n (ext γ) ^ p + mx f k (fun j => ext γ (n+j)) ^ p) := by
    set ω := ext γ
    have ha := mx_nonneg f n ω
    have hb := mx_nonneg f k (fun j => ω (n+j))
    have hle : mx f (n+k) ω ≤ mx f n ω + mx f k (fun j => ω (n+j)) := by
      refine Finset.sup'_le _ _ fun j hj => ?_
      by_cases hjn : j ≤ n
      · have := Finset.le_sup' (fun k => dist (f (ω k)) (f (ω 0)))
          (by simp; omega : j ∈ range (n+1))
        have : dist (f (ω j)) (f (ω 0)) ≤ mx f n ω := this
        linarith
      · obtain ⟨i, rfl⟩ : ∃ i, j = n + i := ⟨j - n, by omega⟩
        have h3 := Finset.le_sup' (fun k => dist (f (ω k)) (f (ω 0)))
          (by simp : n ∈ range (n+1))
        have h3 : dist (f (ω n)) (f (ω 0)) ≤ mx f n ω := h3
        have h4 := Finset.le_sup' (fun j => dist (f (ω (n+j))) (f (ω (n+0))))
          (by simp at hj ⊢; omega : i ∈ range (k+1))
        have h4 : dist (f (ω (n+i))) (f (ω (n+0))) ≤ mx f k (fun j => ω (n+j)) := h4
        have h5 := dist_triangle (f (ω (n+i))) (f (ω n)) (f (ω 0))
        rw [add_zero] at h4
        linarith
    refine (Real.rpow_le_rpow (mx_nonneg _ _ _) hle (by linarith)).trans ?_
    have := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨_, ha⟩ ⟨_, hb⟩ hp
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_left key (pathProb_nonneg C γ)
  linarith

end pairing

section final
variable {m : ℕ} {X : Type} [MetricSpace X]

open Classical in
lemma maxDisp_levels (C : RevChain m) (f : Fin m → X) (p : ℝ) (hp : 1 ≤ p) (ℓ : ℕ → ℝ) (N : ℕ)
    (hℓ : Monotone ℓ) (h0 : ℓ 0 = 0)
    (hS : ∀ x y, ∃ i ≤ N, ℓ i = dist (f x) (f y) ^ (p / 2)) (n : ℕ) :
    maxDisp C f p n = ∑ x, C.π x * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) *
      (1 - tab C.P (fun y => ℓ (i+1) ≤ dist (f x) (f y) ^ (p / 2)) n x) := by
  have hp2 : 0 < p / 2 := by linarith
  have e1 : ∀ γ : Fin (n+1) → Fin m, pathMaxDist f γ ^ p =
      ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) *
        (1 - if ∃ k, ℓ (i+1) ≤ dist (f (γ 0)) (f (γ k)) ^ (p / 2) then 0 else 1) := by
    intro γ
    obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin (n+1))))
      ⟨0, mem_univ 0⟩ (fun k => dist (f (γ k)) (f (γ 0)))
    have hk0' : pathMaxDist f γ = dist (f (γ 0)) (f (γ k0)) := by
      rw [dist_comm]; exact hk0
    have hle : ∀ k, dist (f (γ 0)) (f (γ k)) ≤ pathMaxDist f γ := by
      intro k; rw [dist_comm]
      exact Finset.le_sup' (fun k => dist (f (γ k)) (f (γ 0))) (mem_univ k)
    obtain ⟨j, hj, hj'⟩ := hS (γ 0) (γ k0)
    rw [← hk0'] at hj'
    have hpm : 0 ≤ pathMaxDist f γ := by rw [hk0']; exact dist_nonneg
    rw [← sq_half _ p hpm, ← hj', ← level_sum ℓ hℓ h0 j N hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (∃ k, ℓ (i+1) ≤ dist (f (γ 0)) (f (γ k)) ^ (p / 2)) ↔ ℓ (i+1) ≤ ℓ j := by
      constructor
      · rintro ⟨k, hk⟩
        rw [hj']
        exact hk.trans (Real.rpow_le_rpow dist_nonneg (hle k) hp2.le)
      · intro h
        exact ⟨k0, by rwa [hj', hk0'] at h⟩
    simp only [hiff]
    split_ifs <;> norm_num
  have hC : Ch C.P C.π (1/2) := ⟨C.P_nonneg, C.P_row_sum, C.π_nonneg, C.reversible,
    by norm_num, by norm_num⟩
  unfold maxDisp
  simp only [e1]
  unfold pathProb
  rw [sum_cons]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.cons_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : 1 - tab C.P (fun y => ℓ (i+1) ≤ dist (f x) (f y) ^ (p / 2)) n x =
      ∑ γ : Fin n → Fin m, (∏ k : Fin n, C.P ((Fin.cons x γ : Fin (n+1) → Fin m) k.castSucc)
        ((Fin.cons x γ : Fin (n+1) → Fin m) k.succ)) *
        (1 - if ∃ k, ℓ (i+1) ≤ dist (f x) (f ((Fin.cons x γ : Fin (n+1) → Fin m) k)) ^ (p / 2)
          then 0 else 1) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, path_one hC]
    rw [← path_tab]
  rw [e2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

lemma maxDisp_nonneg' (C : RevChain m) (f : Fin m → X) (p : ℝ) (n : ℕ) :
    0 ≤ maxDisp C f p n := by
  rw [maxDisp_Ex]
  exact Finset.sum_nonneg fun γ _ => mul_nonneg (pathProb_nonneg C γ)
    (Real.rpow_nonneg (mx_nonneg _ _ _) _)

/-- Core: `s ≥ 1`, `p/2 ≤ s`, triangle constants. -/
lemma core (p M : ℝ) (hp : 1 ≤ p) (hM : HasMarkovType X p M) (s : ℝ) (hs : 1 ≤ s)
    (hps : p - 1 ≤ 2 * s - 1)
    (tri : ∀ x y k : X, dist x k ^ (p / 2) ≤
      2 ^ (s - 1) * dist x y ^ (p / 2) + 2 ^ (s - 1) * dist y k ^ (p / 2))
    (tri2 : ∀ x y k : X, dist x k ^ (p / 2) ≤
      3 ^ (s - 1) * dist x y ^ (p / 2) + (3 / 2) ^ (s - 1) * dist y k ^ (p / 2))
    (t : ℕ) (C : RevChain m) (f : Fin m → X) :
    maxDisp C f p t ≤ (88 * Real.exp 1 / 3) ^ s * M ^ p * t * endpointDisp C f p 1 := by
  classical
  have hp0 : p ≠ 0 := by linarith
  have hp2 : p / 2 ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : maxDisp C f p 0 = 0 := by
      unfold maxDisp
      refine Finset.sum_eq_zero fun γ _ => ?_
      have : pathMaxDist f γ = 0 := by
        unfold pathMaxDist
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun k _ => ?_
          rw [show k = 0 from Fin.ext (by omega), dist_self]
        · exact le_trans dist_nonneg
            (Finset.le_sup' (fun k => dist (f (γ k)) (f (γ 0))) (mem_univ 0))
      rw [this, Real.zero_rpow hp0, mul_zero]
    rw [this]; simp
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set q : ℝ := (t : ℝ) / (t + 1) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have hqp : 1 - q = 1 / (t + 1) := by rw [hq]; field_simp; ring
  have hqt : q / (1 - q) = t := by rw [hqp, hq]; field_simp
  have hC : Ch C.P C.π q := ⟨C.P_nonneg, C.P_row_sum, C.π_nonneg, C.reversible, hq0, hq1⟩
  set D : Fin m → Fin m → ℝ := fun x y => dist (f x) (f y) ^ (p / 2) with hDdef
  have hD : ∀ x y, 0 ≤ D x y := fun x y => Real.rpow_nonneg dist_nonneg _
  obtain ⟨ℓ, N, hℓ, h0, hS, -⟩ := levels
    ((Finset.univ : Finset (Fin m × Fin m)).image fun a => D a.1 a.2) (by
      intro v hv
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
      exact hD _ _)
  have hS' : ∀ x y, ∃ i ≤ N, ℓ i = D x y := fun x y =>
    hS _ (Finset.mem_image.2 ⟨(x, y), mem_univ _, rfl⟩)
  have hlev := maxDisp_levels C f p hp ℓ N hℓ h0 hS'
  have hMT := MT_of p M hM f q
  rw [hqt] at hMT
  set E1 := endpointDisp C f p 1 with hE1
  have hE1' : ∑ x, C.π x * ∑ y, C.P x y * D x y ^ 2 = E1 := by
    rw [hE1, endpoint_itr]
    simp only [hDdef, sq_half _ p dist_nonneg]
    rfl
  have hE10 : 0 ≤ E1 := by
    rw [← hE1']
    exact Finset.sum_nonneg fun x _ => mul_nonneg (C.π_nonneg x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (C.P_nonneg x y) (sq_nonneg _))
  set Q := M ^ p * t * E1 with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (Real.rpow_nonneg hM.1 p) ht0.le) hE10
  set z : ℝ := 2 ^ (s - 1) with hz
  have hz1 : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
  have hgeo := main_geo hC D hD (fun x => by simp [hDdef, Real.zero_rpow hp2])
    (fun x y => by simp only [hDdef, dist_comm]) z (3 ^ (s - 1)) ((3 / 2) ^ (s - 1)) hz1
    (by positivity) (by positivity) (fun x y k => tri _ _ _) (fun x y k => tri2 _ _ _)
    (M ^ p * t) hMT Q (by rw [hE1']) ℓ hℓ h0 N
  -- lower bound of the geometric quantity
  have hlow : ∑ n ∈ range t, (1 - q) * q ^ n * maxDisp C f p n + q ^ t * maxDisp C f p t ≤
      ∑ x, C.π x * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) *
        hit C.P q (fun y => ℓ (i+1) ≤ D x y) (fun _ => 1) x := by
    have hdiff : ∀ i, 0 ≤ ℓ (i+1) ^ 2 - ℓ i ^ 2 := by
      intro i
      have h1 := hℓ (Nat.le_succ i)
      have h2 : 0 ≤ ℓ i := h0 ▸ hℓ (Nat.zero_le i)
      have h1 : ℓ i ≤ ℓ (i+1) := h1
      nlinarith
    have e : ∑ n ∈ range t, (1 - q) * q ^ n * maxDisp C f p n + q ^ t * maxDisp C f p t =
        ∑ x, C.π x * ∑ i ∈ range N, (ℓ (i+1) ^ 2 - ℓ i ^ 2) *
          (∑ n ∈ range t, (1 - q) * q ^ n * (1 - tab C.P (fun y => ℓ (i+1) ≤ D x y) n x) +
            q ^ t * (1 - tab C.P (fun y => ℓ (i+1) ≤ D x y) t x)) := by
      simp only [hlev, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => by ring
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hit_tab hC _ t x) (hdiff i))
      (C.π_nonneg x)
  have hW := hlow.trans hgeo
  set F := maxDisp C f p t with hF
  have hF0 : 0 ≤ F := maxDisp_nonneg' C f p t
  have hc36 : (2 * (3 : ℝ) ^ (s - 1) + 4 * (3 / 2) ^ (s - 1) * z ^ 2) ^ 2 ≤ 36 ^ s := by
    have h4 : z ^ 2 = 4 ^ (s - 1) := by
      rw [hz, sq, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h6 : (3 / 2 : ℝ) ^ (s - 1) * z ^ 2 = 6 ^ (s - 1) := by
      rw [h4, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h36 : (36 : ℝ) ^ s = (6 * 6 ^ (s - 1)) ^ 2 := by
      have h66 : (6 : ℝ) * 6 ^ (s - 1) = 6 ^ s := by
        rw [mul_comm, ← Real.rpow_add_one (by norm_num)]; congr 1; ring
      rw [h66, sq, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [mul_assoc, h6, h36]
    have : (3 : ℝ) ^ (s - 1) ≤ 6 ^ (s - 1) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
    refine pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hκ : (2 : ℝ) ^ (p - 1) ≤ 4 ^ s / 2 := by
    have : (4 : ℝ) ^ s / 2 = 2 ^ (2 * s - 1) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_one]; norm_num
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hps
  have h4s : (0 : ℝ) < 4 ^ s := by positivity
  -- pairing
  have hpair : ∀ n ∈ range (t - 1), 2 * F / 4 ^ s ≤
      maxDisp C f p (n+1) + maxDisp C f p (t - 1 - 1 - n + 1) := by
    intro n hn
    have hn' : n < t - 1 := by simpa using hn
    have h1 := maxDisp_pair C f p hp (n+1) (t - 1 - 1 - n + 1)
    rw [show n + 1 + (t - 1 - 1 - n + 1) = t by omega] at h1
    have h2 : 0 ≤ maxDisp C f p (n+1) + maxDisp C f p (t - 1 - 1 - n + 1) :=
      add_nonneg (maxDisp_nonneg' _ _ _ _) (maxDisp_nonneg' _ _ _ _)
    have h3 := h1.trans (mul_le_mul_of_nonneg_right hκ h2)
    rw [div_le_iff₀ h4s]
    linarith
  have hsum : ((t : ℝ) - 1) * (F / 4 ^ s) ≤ ∑ n ∈ range (t - 1), maxDisp C f p (n+1) := by
    have h1 := Finset.sum_le_sum hpair
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun n => maxDisp C f p (n+1)) (t-1),
      Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_sub ht, Nat.cast_one] at h1
    have : ((t : ℝ) - 1) * (2 * F / 4 ^ s) = 2 * (((t : ℝ) - 1) * (F / 4 ^ s)) := by ring
    linarith
  have hlow2 : q ^ t / t * (((t : ℝ) - 1) * (F / 4 ^ s)) ≤
      ∑ n ∈ range t, (1 - q) * q ^ n * maxDisp C f p n := by
    have h1 : ∑ n ∈ range (t - 1), (1 - q) * q ^ (n+1) * maxDisp C f p (n+1) ≤
        ∑ n ∈ range t, (1 - q) * q ^ n * maxDisp C f p n := by
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [Finset.sum_range_succ' (fun n => (1 - q) * q ^ n * maxDisp C f p n) t']
      simp only [Nat.add_sub_cancel]
      have : 0 ≤ (1 - q) * q ^ 0 * maxDisp C f p 0 :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) (maxDisp_nonneg' _ _ _ _)
      linarith
    refine le_trans ?_ h1
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (maxDisp_nonneg' _ _ _ _)
    have hn' : n < t - 1 := by simpa using hn
    have h2 : q ^ t / t = (1 - q) * q ^ (t - 1) := by
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : q = (1 - q) * ((t' + 1 : ℕ) : ℝ) := by rw [hqp, hq]; field_simp
      rw [pow_succ, div_eq_iff ht0.ne']
      linear_combination q ^ t' * this
    rw [h2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) (by linarith)
  have har := arith t ht s hs
  rw [← hq] at har
  set G := q ^ t * (1 + ((t : ℝ) - 1) / t / 4 ^ s) with hG
  have hFG : F * G ≤ 36 ^ s * Q := by
    have e : F * G = q ^ t / t * (((t : ℝ) - 1) * (F / 4 ^ s)) + q ^ t * F := by
      rw [hG]; field_simp; ring
    rw [e]
    calc _ ≤ _ := add_le_add hlow2 le_rfl
      _ ≤ _ := hW
      _ ≤ _ := mul_le_mul_of_nonneg_right hc36 hQ0
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hG0 : 0 < G := by
    have : 0 ≤ ((t : ℝ) - 1) / t / 4 ^ s := div_nonneg (div_nonneg (by linarith) ht0.le) h4s.le
    positivity
  have hfin : F * G ≤ ((88 * Real.exp 1 / 3) ^ s * Q) * G := by
    calc F * G ≤ 36 ^ s * Q := hFG
      _ ≤ ((88 * Real.exp 1 / 3) ^ s * G) * Q := mul_le_mul_of_nonneg_right har hQ0
      _ = _ := by ring
  have := le_of_mul_le_mul_right hfin hG0
  rw [hQ] at this
  linarith

lemma rpow_tri (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (s : ℝ) (hs : 1 ≤ s) (a b c : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c ≤ a + b) :
    c ^ s ≤ (1 / θ) ^ (s - 1) * a ^ s + (1 / (1 - θ)) ^ (s - 1) * b ^ s := by
  have h1' : 0 < 1 - θ := by linarith
  refine (Real.rpow_le_rpow hc0 hc (by linarith)).trans ?_
  have := (convexOn_rpow hs).2 (x := a / θ) (y := b / (1 - θ)) (Set.mem_Ici.2 (by positivity))
    (Set.mem_Ici.2 (by positivity)) h0.le h1'.le (by ring)
  simp only [smul_eq_mul] at this
  have e1 : θ * (a / θ) + (1 - θ) * (b / (1 - θ)) = a + b := by field_simp
  have e2 : ∀ η x : ℝ, 0 < η → 0 ≤ x → η * (x / η) ^ s = (1 / η) ^ (s - 1) * x ^ s := by
    intro η x hη hx
    rw [div_eq_mul_one_div, Real.mul_rpow hx (by positivity),
      Real.rpow_sub (by positivity : (0:ℝ) < 1 / η), Real.rpow_one]
    field_simp
  rw [e1, e2 θ a h0 ha, e2 (1 - θ) b h1' hb] at this
  exact this

theorem general (X : Type) [MetricSpace X] (p M : ℝ)
    (hp : 1 ≤ p) (hM : HasMarkovType X p M) :
    HasMaxMarkovType X p
      ((if p ≤ 2 then (88 * Real.exp 1 / 3) ^ (1 / p)
        else Real.sqrt (88 * Real.exp 1 / 3)) * M) := by
  have hE : (0 : ℝ) ≤ 88 * Real.exp 1 / 3 := by positivity
  have hp0 : p ≠ 0 := by linarith
  split_ifs with h2
  · refine ⟨mul_nonneg (by positivity) hM.1, fun m t C f => ?_⟩
    rw [Real.mul_rpow (by positivity) hM.1, ← Real.rpow_mul hE, one_div_mul_cancel hp0]
    have tr : ∀ x y k : X, dist x k ^ (p / 2) ≤ dist x y ^ (p / 2) + dist y k ^ (p / 2) := by
      intro x y k
      refine (Real.rpow_le_rpow dist_nonneg (dist_triangle x y k) (by linarith)).trans ?_
      exact Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg (by linarith) (by linarith)
    exact core p M hp hM 1 le_rfl (by linarith) (by simpa using tr) (by simpa using tr) t C f
  · push Not at h2
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hM.1, fun m t C f => ?_⟩
    have hK : Real.sqrt (88 * Real.exp 1 / 3) ^ p = (88 * Real.exp 1 / 3) ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hE]; congr 1; ring
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hM.1, hK]
    have hs : 1 ≤ p / 2 := by linarith
    refine core p M hp hM (p / 2) hs (by linarith) ?_ ?_ t C f
    · intro x y k
      have := rpow_tri (1/2) (by norm_num) (by norm_num) (p/2) hs (dist x y) (dist y k) (dist x k)
        dist_nonneg dist_nonneg dist_nonneg (dist_triangle x y k)
      norm_num at this ⊢
      exact this
    · intro x y k
      have := rpow_tri (1/3) (by norm_num) (by norm_num) (p/2) hs (dist x y) (dist y k) (dist x k)
        dist_nonneg dist_nonneg dist_nonneg (dist_triangle x y k)
      norm_num at this ⊢
      exact this

theorem two (X : Type) [MetricSpace X] (M : ℝ)
    (hM : HasMarkovType X 2 M) :
    HasMaxMarkovType X 2 (Real.sqrt (88 * Real.exp 1 / 3) * M) := by
  have := general X 2 M (by norm_num) hM
  rwa [if_pos le_rfl, ← Real.sqrt_eq_rpow] at this
end final

end MMT

theorem solution (X : Type) [MetricSpace X] (p M : ℝ)
    (hp : 1 ≤ p) (hM : HasMarkovType X p M) :
    HasMaxMarkovType X p
      ((if p ≤ 2 then (88 * Real.exp 1 / 3) ^ (1 / p)
        else Real.sqrt (88 * Real.exp 1 / 3)) * M) := MMT.general X p M hp hM
