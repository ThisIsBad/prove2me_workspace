import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.BigOperators
import Definitions.Def_AirrW2NonShannonStar

open Finset
open AirrW2NonShannonStar

namespace Ea2
open Classical in
/-- mass of the fibre of `f` through `x` -/
noncomputable def mass {Ω κ : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → κ) (x : Ω) : ℝ :=
  ∑ y, if f y = f x then w y else 0

noncomputable def ent {Ω κ : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → κ) : ℝ :=
  -∑ x, w x * Real.log (mass w f x)

section basic
variable {Ω κ κ' : Type*} [Fintype Ω] {w : Ω → ℝ}

lemma mass_nonneg (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) (x : Ω) : 0 ≤ mass w f x := by
  classical
  exact Finset.sum_nonneg fun y _ => by split_ifs <;> simp [hw]

lemma le_mass (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) (x : Ω) : w x ≤ mass w f x := by
  classical
  have := Finset.single_le_sum (f := fun y => if f y = f x then w y else 0)
    (fun y _ => by split_ifs <;> simp [hw]) (Finset.mem_univ x)
  simpa [mass] using this

lemma mass_congr {f : Ω → κ} {x y : Ω} (h : f x = f y) : mass w f x = mass w f y := by
  classical
  unfold mass
  rw [h]

lemma ent_congr_supp {f : Ω → κ} {g : Ω → κ'}
    (h : ∀ x y, w x ≠ 0 → w y ≠ 0 → (f x = f y ↔ g x = g y)) : ent w f = ent w g := by
  classical
  unfold ent
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : w x = 0
  · simp [hx]
  · congr 2
    unfold mass
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : w y = 0
    · simp [hy]
    · simp [h y x hy hx]

lemma submod (hw : ∀ x, 0 ≤ w x) {κ1 κ2 κ3 κ4 : Type*}
    (a : Ω → κ1) (b : Ω → κ2) (c : Ω → κ3) (d : Ω → κ4)
    (hc : ∀ x y, c x = c y ↔ a x = a y ∧ b x = b y)
    (had : ∀ x y, a x = a y → d x = d y) (hbd : ∀ x y, b x = b y → d x = d y) :
    ent w c + ent w d ≤ ent w a + ent w b := by
  classical
  -- the ratio estimate
  have key : ∑ x, w x * (mass w a x * mass w b x / (mass w c x * mass w d x)) ≤ ∑ x, w x := by
    have h1 : ∀ x, w x * (mass w a x * mass w b x / (mass w c x * mass w d x)) =
        ∑ u, ∑ v, w u * w v *
          (if a u = a x ∧ b v = b x then w x / (mass w c x * mass w d x) else 0) := by
      intro x
      have : mass w a x * mass w b x =
          ∑ u, ∑ v, w u * w v * (if a u = a x ∧ b v = b x then 1 else 0) := by
        unfold mass
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases h1 : a u = a x <;> by_cases h2 : b v = b x <;> simp [h1, h2]
      rw [mul_div_assoc', this, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have h2 : ∀ u v, ∑ x, w u * w v *
          (if a u = a x ∧ b v = b x then w x / (mass w c x * mass w d x) else 0) ≤
          w u * (if d v = d u then w v else 0) / mass w d u := by
      intro u v
      by_cases hex : ∃ x, a u = a x ∧ b v = b x
      · obtain ⟨z, hz1, hz2⟩ := hex
        have hdz : d z = d u := (had _ _ hz1).symm
        have hdv : d v = d u := (hbd _ _ hz2).trans hdz
        have e1 : ∀ x, (if a u = a x ∧ b v = b x then w x / (mass w c x * mass w d x) else 0)
            = (if c x = c z then w x else 0) / (mass w c z * mass w d u) := by
          intro x
          by_cases hx : c x = c z
          · have hx' := (hc _ _).1 hx
            have : a u = a x ∧ b v = b x := ⟨hz1.trans hx'.1.symm, hz2.trans hx'.2.symm⟩
            rw [if_pos this, if_pos hx, mass_congr hx,
              mass_congr (f := d) ((had _ _ this.1).symm)]
          · have : ¬ (a u = a x ∧ b v = b x) := fun h =>
              hx ((hc _ _).2 ⟨h.1.symm.trans hz1, h.2.symm.trans hz2⟩)
            rw [if_neg this, if_neg hx, zero_div]
        rw [← Finset.mul_sum, Finset.sum_congr rfl fun x _ => e1 x, ← Finset.sum_div,
          if_pos hdv]
        change w u * w v * (mass w c z / (mass w c z * mass w d u)) ≤ _
        have hq : mass w c z / (mass w c z * mass w d u) ≤ 1 / mass w d u := by
          by_cases h0 : mass w c z = 0
          · rw [h0]; simp [mass_nonneg hw]
          · rw [div_mul_eq_div_div, div_self h0]
        calc _ ≤ w u * w v * (1 / mass w d u) :=
              mul_le_mul_of_nonneg_left hq (mul_nonneg (hw u) (hw v))
          _ = _ := by ring
      · push Not at hex
        rw [Finset.sum_eq_zero]
        · exact div_nonneg (mul_nonneg (hw u) (by split_ifs <;> simp [hw])) (mass_nonneg hw _ _)
        · intro x _
          rw [if_neg (fun h => hex x h.1 h.2), mul_zero]
    calc _ = ∑ x, ∑ u, ∑ v, w u * w v *
          (if a u = a x ∧ b v = b x then w x / (mass w c x * mass w d x) else 0) :=
          Finset.sum_congr rfl fun x _ => h1 x
      _ = ∑ u, ∑ v, ∑ x, w u * w v *
          (if a u = a x ∧ b v = b x then w x / (mass w c x * mass w d x) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ ≤ ∑ u, ∑ v, w u * (if d v = d u then w v else 0) / mass w d u :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h2 u v
      _ = ∑ u, w u * (mass w d u / mass w d u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]; rfl
      _ ≤ ∑ u, w u := by
          refine Finset.sum_le_sum fun u _ => ?_
          exact mul_le_of_le_one_right (hw u) (div_self_le_one _)
  have h3 : ∀ x, w x * Real.log (mass w a x) + w x * Real.log (mass w b x)
      - w x * Real.log (mass w c x) - w x * Real.log (mass w d x) ≤
      w x * (mass w a x * mass w b x / (mass w c x * mass w d x)) - w x := by
    intro x
    rcases (hw x).eq_or_lt with h0 | h0
    · simp [← h0]
    · have ha := h0.trans_le (le_mass hw a x)
      have hb := h0.trans_le (le_mass hw b x)
      have hc := h0.trans_le (le_mass hw c x)
      have hd := h0.trans_le (le_mass hw d x)
      have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hb) (mul_pos hc hd))
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul ha.ne' hb.ne',
        Real.log_mul hc.ne' hd.ne'] at hl
      have := mul_le_mul_of_nonneg_left hl h0.le
      linarith
  have h4 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h3 x
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h4
  unfold ent
  linarith

/-- weights of the conditionally independent double over `f` -/
noncomputable def dbl (w : Ω → ℝ) (f : Ω → κ) : Ω × Ω → ℝ := by
  classical
  exact fun p => if f p.1 = f p.2 then w p.1 * w p.2 / mass w f p.1 else 0

lemma dbl_nonneg (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) (p) : 0 ≤ dbl w f p := by
  classical
  unfold dbl
  split_ifs
  · exact div_nonneg (mul_nonneg (hw _) (hw _)) (mass_nonneg hw _ _)
  · exact le_rfl

lemma dbl_supp {f : Ω → κ} {p} (h : dbl w f p ≠ 0) :
    f p.1 = f p.2 ∧ w p.1 ≠ 0 ∧ w p.2 ≠ 0 := by
  classical
  unfold dbl at h
  split_ifs at h with h1
  · refine ⟨h1, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at h
  · exact absurd rfl h

lemma dbl_symm {f : Ω → κ} (x y : Ω) : dbl w f (x, y) = dbl w f (y, x) := by
  classical
  unfold dbl
  by_cases h : f x = f y
  · simp only [h, if_true]; rw [mass_congr h, mul_comm]
  · simp only [h, Ne.symm h, if_false]

lemma dbl_sum_snd (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) (x : Ω) : ∑ y, dbl w f (x, y) = w x := by
  classical
  have : ∀ y, dbl w f (x, y) = w x / mass w f x * (if f y = f x then w y else 0) := by
    intro y
    unfold dbl
    by_cases h : f x = f y
    · simp only [h, if_true]; ring
    · simp only [h, Ne.symm h, if_false, mul_zero]
  rw [Finset.sum_congr rfl fun y _ => this y, ← Finset.mul_sum]
  change _ * mass w f x = _
  by_cases h : mass w f x = 0
  · have := le_mass hw f x
    rw [h] at this
    rw [le_antisymm this (hw x)]; simp
  · field_simp

lemma dbl_sum_fst (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) (y : Ω) : ∑ x, dbl w f (x, y) = w y := by
  rw [Finset.sum_congr rfl fun x _ => dbl_symm x y, dbl_sum_snd hw]

lemma dbl_mass_fst (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) (g : Ω → κ') (p : Ω × Ω) :
    mass (dbl w f) (fun p => g p.1) p = mass w g p.1 := by
  classical
  unfold mass
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : g x = g p.1
  · simp only [h, if_true]; exact dbl_sum_snd hw f x
  · simp [h]

lemma ent_dbl_fst (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) (g : Ω → κ') :
    ent (dbl w f) (fun p => g p.1) = ent w g := by
  classical
  have hm := dbl_mass_fst hw f g
  unfold ent
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hm]
  rw [← Finset.sum_mul, dbl_sum_snd hw]

lemma dbl_mass_snd (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) (g : Ω → κ') (p : Ω × Ω) :
    mass (dbl w f) (fun p => g p.2) p = mass w g p.2 := by
  classical
  unfold mass
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : g x = g p.2
  · simp only [h, if_true]; exact dbl_sum_fst hw f x
  · simp [h]

lemma ent_dbl_snd (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) (g : Ω → κ') :
    ent (dbl w f) (fun p => g p.2) = ent w g := by
  classical
  have hm := dbl_mass_snd hw f g
  unfold ent
  rw [Fintype.sum_prod_type_right]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hm]
  rw [← Finset.sum_mul, dbl_sum_fst hw]

lemma ent_dbl_both (hw : ∀ x, 0 ≤ w x) (f : Ω → κ) {κ1 κ2 : Type*} (g : Ω → κ1) (k : Ω → κ2)
    (hg : ∀ x y, g x = g y → f x = f y) (hk : ∀ x y, k x = k y → f x = f y) :
    ent (dbl w f) (fun p => (g p.1, k p.2)) = ent w g + ent w k - ent w f := by
  classical
  have hm : ∀ p : Ω × Ω, dbl w f p ≠ 0 → mass (dbl w f) (fun p => (g p.1, k p.2)) p =
      mass w g p.1 * mass w k p.2 / mass w f p.1 := by
    intro p hp
    obtain ⟨hf, -, -⟩ := dbl_supp hp
    unfold mass
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : g x = g p.1
    · by_cases h2 : k y = k p.2
      · have e : f x = f y := (hg _ _ h1).trans (hf.trans (hk _ _ h2).symm)
        have := mass_congr (w := w) (hg _ _ h1)
        simp only [h1, h2, if_true, dbl, e]
        rw [this]; rfl
      · simp [h1, h2]
    · simp [h1]
  have e1 := ent_dbl_fst hw f g
  have e2 := ent_dbl_snd hw f k
  have e3 := ent_dbl_fst hw f f
  rw [← e1, ← e2, ← e3]
  have h : ∀ p : Ω × Ω, dbl w f p * Real.log (mass (dbl w f) (fun p => (g p.1, k p.2)) p) =
      dbl w f p * Real.log (mass (dbl w f) (fun p => g p.1) p) +
      dbl w f p * Real.log (mass (dbl w f) (fun p => k p.2) p) -
      dbl w f p * Real.log (mass (dbl w f) (fun p => f p.1) p) := by
    intro p
    by_cases hp : dbl w f p = 0
    · simp [hp]
    · obtain ⟨hf, h1, h2⟩ := dbl_supp hp
      have m1 : mass (dbl w f) (fun p => g p.1) p = mass w g p.1 := dbl_mass_fst hw f g p
      have m2 : mass (dbl w f) (fun p => k p.2) p = mass w k p.2 := dbl_mass_snd hw f k p
      have m3 : mass (dbl w f) (fun p => f p.1) p = mass w f p.1 := dbl_mass_fst hw f f p
      have p1 := ((hw _).lt_of_ne' h1).trans_le (le_mass hw g p.1)
      have p2 := ((hw _).lt_of_ne' h2).trans_le (le_mass hw k p.2)
      have p3 := ((hw _).lt_of_ne' h1).trans_le (le_mass hw f p.1)
      rw [hm p hp, m1, m2, m3, Real.log_div (by positivity) p3.ne', Real.log_mul p1.ne' p2.ne']
      ring
  unfold ent
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring
end basic
section mask

/-- the sub-tuple of the family `V` selected by the bit mask `m` -/
def tup {Ω T : Type} (V : ℕ → Ω → T) (m : ℕ) (x : Ω) : ℕ → Option T :=
  fun i => if m.testBit i then some (V i x) else none

lemma tup_eq {Ω T : Type} {V : ℕ → Ω → T} {m : ℕ} {x y : Ω} :
    tup V m x = tup V m y ↔ ∀ i, m.testBit i = true → V i x = V i y := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [tup, hi] using this
  · intro h
    funext i
    by_cases hi : m.testBit i = true
    · simp [tup, hi, h i hi]
    · simp [tup, hi]

/-- a finite weighted space with a sequence of random variables -/
structure Sy (T : Type) where
  Ω : Type
  ft : Fintype Ω
  w : Ω → ℝ
  hw : ∀ x, 0 ≤ w x
  V : ℕ → Ω → T

/-- joint entropy of the variables selected by a bit mask -/
noncomputable def Sy.H {T : Type} (S : Sy T) (m : ℕ) : ℝ :=
  letI := S.ft
  ent S.w (tup S.V m)

/-- Shannon inequalities -/
def Pm (H : ℕ → ℝ) : Prop :=
  ∀ a b k, H (a ||| b ||| k) + H k ≤ H (a ||| k) + H (b ||| k)

lemma Sy.pm {T : Type} (S : Sy T) : Pm S.H := by
  intro a b k
  letI := S.ft
  refine submod S.hw _ _ _ _ ?_ ?_ ?_
  · intro x y
    simp only [tup_eq, Nat.testBit_or, Bool.or_eq_true]
    constructor
    · intro h
      exact ⟨fun i hi => h i (by tauto), fun i hi => h i (by tauto)⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases hi with (hi | hi) | hi
      · exact h1 i (Or.inl hi)
      · exact h2 i (Or.inl hi)
      · exact h2 i (Or.inr hi)
  · intro x y
    simp only [tup_eq, Nat.testBit_or, Bool.or_eq_true]
    exact fun h i hi => h i (Or.inr hi)
  · intro x y
    simp only [tup_eq, Nat.testBit_or, Bool.or_eq_true]
    exact fun h i hi => h i (Or.inr hi)

/-- `t'` is the image of the mask `t` of new variables under `σ` -/
def Im (N : ℕ) (σ : ℕ → ℕ) (t t' : ℕ) : Prop :=
  t < 2 ^ 10 ∧ t' < 2 ^ 10 ∧
  (∀ i < 10, t.testBit i = true → N.testBit i = true ∧ t'.testBit (σ i) = true) ∧
  (∀ j < 10, t'.testBit j = true → ∃ i < 10, t.testBit i = true ∧ σ i = j)

instance (N σ t t') : Decidable (Im N σ t t') := by unfold Im; infer_instance

lemma Im.fwd {N σ t t'} (h : Im N σ t t') (i : ℕ) (hi : t.testBit i = true) :
    N.testBit i = true ∧ t'.testBit (σ i) = true := by
  by_cases h10 : i < 10
  · exact h.2.2.1 i h10 hi
  · have : t < 2 ^ i := h.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow this] at hi
    exact absurd hi (by simp)

lemma Im.bwd {N σ t t'} (h : Im N σ t t') (j : ℕ) (hj : t'.testBit j = true) :
    ∃ i, t.testBit i = true ∧ σ i = j := by
  by_cases h10 : j < 10
  · obtain ⟨i, -, hi⟩ := h.2.2.2 j h10 hj
    exact ⟨i, hi⟩
  · have : t' < 2 ^ j := h.2.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow this] at hj
    exact absurd hj (by simp)

/-- `H'` is a copy extension of `H`: the new variables (mask `N`) are a copy, over the variables
of the mask `X`, of the variables given by `σ`. -/
structure Cp (H H' : ℕ → ℝ) (X N : ℕ) (σ : ℕ → ℕ) : Prop where
  old : ∀ m, m &&& N = 0 → H' m = H m
  img : ∀ s t t', s &&& X = s → Im N σ t t' → H' (s ||| t) = H (s ||| t')
  big : ∀ s t t', X &&& s = X → s &&& N = 0 → Im N σ t t' →
    H' (s ||| t) = H s + H (X ||| t') - H X

/-- the copy construction -/
noncomputable def Sy.copy {T : Type} (S : Sy T) (X N : ℕ) (σ : ℕ → ℕ) : Sy T :=
  letI := S.ft
  { Ω := S.Ω × S.Ω
    ft := inferInstance
    w := dbl S.w (tup S.V X)
    hw := dbl_nonneg S.hw _
    V := fun i p => if N.testBit i then S.V (σ i) p.2 else S.V i p.1 }

lemma bit_disj {a b : ℕ} (h : a &&& b = 0) {i : ℕ} (hi : a.testBit i = true) :
    b.testBit i = false := by
  have := congrArg (fun n => Nat.testBit n i) h
  simpa [Nat.testBit_and, hi] using this

lemma bit_sub {a b : ℕ} (h : a &&& b = a) {i : ℕ} (hi : a.testBit i = true) :
    b.testBit i = true := by
  have := congrArg (fun n => Nat.testBit n i) h
  simpa [Nat.testBit_and, hi] using this

lemma Sy.cp {T : Type} (S : Sy T) (X N : ℕ) (σ : ℕ → ℕ) (hXN : X &&& N = 0) :
    Cp S.H (S.copy X N σ).H X N σ := by
  letI := S.ft
  letI := (S.copy X N σ).ft
  constructor
  · intro m hm
    refine Eq.trans ?_ (ent_dbl_fst S.hw (tup S.V X) (tup S.V m))
    refine ent_congr_supp fun p q _ _ => ?_
    rw [tup_eq, tup_eq]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    simp [Sy.copy, bit_disj hm hi]
  · intro s t t' hs ht
    refine Eq.trans ?_ (ent_dbl_snd S.hw (tup S.V X) (tup S.V (s ||| t')))
    refine ent_congr_supp fun p q hp hq => ?_
    have hp' := tup_eq.1 (dbl_supp hp).1
    have hq' := tup_eq.1 (dbl_supp hq).1
    rw [tup_eq, tup_eq]
    simp only [Nat.testBit_or, Bool.or_eq_true, Sy.copy]
    constructor
    · rintro h i (hi | hi)
      · have := h i (Or.inl hi)
        have hX := bit_sub hs hi
        simp only [bit_disj hXN hX] at this
        rw [← hp' i hX, ← hq' i hX]; simpa using this
      · obtain ⟨j, hj, rfl⟩ := ht.bwd i hi
        have := h j (Or.inr hj)
        simpa [(ht.fwd j hj).1] using this
    · rintro h i (hi | hi)
      · have := h i (Or.inl hi)
        have hX := bit_sub hs hi
        rw [← hp' i hX, ← hq' i hX] at this
        simpa [bit_disj hXN hX] using this
      · have := h (σ i) (Or.inr (ht.fwd i hi).2)
        simpa [(ht.fwd i hi).1] using this
  · intro s t t' hs hsN ht
    refine Eq.trans ?_ (ent_dbl_both S.hw (tup S.V X) (tup S.V s) (tup S.V (X ||| t')) ?_ ?_)
    · refine ent_congr_supp fun p q hp hq => ?_
      have hp' := tup_eq.1 (dbl_supp hp).1
      have hq' := tup_eq.1 (dbl_supp hq).1
      rw [Prod.mk.injEq, tup_eq, tup_eq, tup_eq]
      simp only [Nat.testBit_or, Bool.or_eq_true, Sy.copy]
      constructor
      · intro h
        have h1 : ∀ i, s.testBit i = true → S.V i p.1 = S.V i q.1 := by
          intro i hi
          have := h i (Or.inl hi)
          simpa [bit_disj hsN hi] using this
        refine ⟨h1, ?_⟩
        rintro i (hi | hi)
        · rw [← hp' i hi, ← hq' i hi]; exact h1 i (bit_sub hs hi)
        · obtain ⟨j, hj, rfl⟩ := ht.bwd i hi
          have := h j (Or.inr hj)
          simpa [(ht.fwd j hj).1] using this
      · rintro ⟨h1, h2⟩ i (hi | hi)
        · simpa [bit_disj hsN hi] using h1 i hi
        · have := h2 (σ i) (Or.inr (ht.fwd i hi).2)
          simpa [(ht.fwd i hi).1] using this
    · intro x y; rw [tup_eq, tup_eq]; exact fun h i hi => h i (bit_sub hs hi)
    · intro x y; rw [tup_eq, tup_eq]; intro h i hi; exact h i (by simp [hi])

end mask

section base
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- the four original variables, as variables with values in a common type -/
def V0 : ℕ → A × B × C × D → A ⊕ B ⊕ C ⊕ D
  | 0, x => Sum.inl x.1
  | 1, x => Sum.inr (Sum.inl x.2.1)
  | 2, x => Sum.inr (Sum.inr (Sum.inl x.2.2.1))
  | _, x => Sum.inr (Sum.inr (Sum.inr x.2.2.2))

noncomputable def S0 (μ : JointDist4 A B C D) : Sy (A ⊕ B ⊕ C ⊕ D) where
  Ω := A × B × C × D
  ft := inferInstance
  w := μ.p
  hw := μ.nonneg
  V := V0

lemma shannonH_eq {Ω κ T : Type} [Fintype Ω] [Fintype κ] (w : Ω → ℝ) (q : κ → ℝ)
    (f : Ω → κ) (g : Ω → T) (hfg : ∀ x y, f x = f y ↔ g x = g y)
    (hq : ∀ F : κ → ℝ, ∑ k, q k * F k = ∑ x, w x * F (f x)) :
    shannonH q = ent w g := by
  classical
  have h1 : ∀ x, q (f x) = mass w g x := by
    intro x
    have := hq (fun k => if k = f x then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [this]
    unfold mass
    exact Finset.sum_congr rfl fun y _ => by simp [hfg]
  unfold shannonH ent
  rw [hq (fun k => Real.log (q k))]
  simp only [h1]

lemma all_bits {m : ℕ} (hm : m < 16) {P : ℕ → Prop} : (∀ i, m.testBit i = true → P i) ↔
    (m.testBit 0 = true → P 0) ∧ (m.testBit 1 = true → P 1) ∧ (m.testBit 2 = true → P 2) ∧
    (m.testBit 3 = true → P 3) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i hi
    by_cases h4 : i < 4
    · interval_cases i
      exacts [h0 hi, h1 hi, h2 hi, h3 hi]
    · have : m < 2 ^ i := hm.trans_le
        (le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ i by omega)))
      rw [Nat.testBit_lt_two_pow this] at hi
      exact absurd hi (by simp)

section swaps
variable {W X Y Z : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype Z]
lemma sw1 (f : W → X → Y → Z → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
lemma sw2 (f : W → X → Y → Z → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
lemma sw3 (f : W → X → Y → Z → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
end swaps

lemma H_A_eq (μ : JointDist4 A B C D) : H_A μ = (S0 μ).H 1 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => x.1) (tup V0 1) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]

lemma H_B_eq (μ : JointDist4 A B C D) : H_B μ = (S0 μ).H 2 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => x.2.1) (tup V0 2) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact (sw1 _)

lemma H_C_eq (μ : JointDist4 A B C D) : H_C μ = (S0 μ).H 4 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => x.2.2.1) (tup V0 4) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact ((sw1 _).trans (sw2 _))

lemma H_D_eq (μ : JointDist4 A B C D) : H_D μ = (S0 μ).H 8 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => x.2.2.2) (tup V0 8) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact (((sw1 _).trans (sw2 _)).trans (sw3 _))

lemma H_AB_eq (μ : JointDist4 A B C D) : H_AB μ = (S0 μ).H 3 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.1, x.2.1)) (tup V0 3) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]

lemma H_AC_eq (μ : JointDist4 A B C D) : H_AC μ = (S0 μ).H 5 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.1, x.2.2.1)) (tup V0 5) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact (sw2 _)

lemma H_AD_eq (μ : JointDist4 A B C D) : H_AD μ = (S0 μ).H 9 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.1, x.2.2.2)) (tup V0 9) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact ((sw2 _).trans (sw3 _))

lemma H_BC_eq (μ : JointDist4 A B C D) : H_BC μ = (S0 μ).H 6 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.2.1, x.2.2.1)) (tup V0 6) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact ((sw2 _).trans (sw1 _))

lemma H_BD_eq (μ : JointDist4 A B C D) : H_BD μ = (S0 μ).H 10 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.2.1, x.2.2.2)) (tup V0 10) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact (((sw2 _).trans (sw1 _)).trans (sw3 _))

lemma H_CD_eq (μ : JointDist4 A B C D) : H_CD μ = (S0 μ).H 12 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.2.2.1, x.2.2.2)) (tup V0 12) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact ((((sw2 _).trans (sw1 _)).trans (sw3 _)).trans (sw2 _))

lemma H_ABC_eq (μ : JointDist4 A B C D) : H_ABC μ = (S0 μ).H 7 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.1, x.2.1, x.2.2.1)) (tup V0 7) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]

lemma H_ABD_eq (μ : JointDist4 A B C D) : H_ABD μ = (S0 μ).H 11 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.1, x.2.1, x.2.2.2)) (tup V0 11) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact (sw3 _)

lemma H_ACD_eq (μ : JointDist4 A B C D) : H_ACD μ = (S0 μ).H 13 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.1, x.2.2.1, x.2.2.2)) (tup V0 13) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact ((sw3 _).trans (sw2 _))

lemma H_BCD_eq (μ : JointDist4 A B C D) : H_BCD μ = (S0 μ).H 14 := by
  refine shannonH_eq μ.p _ (fun x : A × B × C × D => (x.2.1, x.2.2.1, x.2.2.2)) (tup V0 14) (fun x y => ?_) (fun F => ?_)
  · rw [tup_eq, all_bits (by norm_num)]
    simp [V0, Nat.testBit, Prod.ext_iff]
  · simp only [Finset.sum_mul, Fintype.sum_prod_type]
    exact (((sw3 _).trans (sw2 _)).trans (sw1 _))

end base

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma cert (H0 H1 H2 H3 : ℕ → ℝ)
    (c1 : Cp H0 H1 3 48 (fun i => if i = 4 then 3 else 2))
    (c2 : Cp H1 H2 21 192 (fun i => if i = 6 then 1 else 5))
    (c3 : Cp H2 H3 79 256 (fun i => 4))
    (p : Pm H3) :
    0 ≤ 8 * H0 5 + 8 * H0 6 - 10 * H0 7 + 11 * H0 9 + 11 * H0 10 - 14 * H0 11 - 5 * H0 12 - 10 * H0 1 - 10 * H0 2 + 15 * H0 3 - H0 4 - 3 * H0 8 := by
  have q0 : H3 343 + H3 340 ≤ H3 341 + H3 342 := p 1 2 340
  have q1 : H3 291 + H3 288 ≤ H3 289 + H3 290 := p 1 2 288
  have q2 : H3 267 + H3 264 ≤ H3 265 + H3 266 := p 1 2 264
  have e3_267 : H3 267 = H2 27 := c3.img 11 256 16 (by decide) (by decide)
  have e2_27 : H2 27 = H1 27 := c2.old 27 (by decide)
  have e1_27 : H1 27 = H0 11 + H0 11 - H0 3 := c1.big 11 16 8 (by decide) (by decide) (by decide)
  have e3_265 : H3 265 = H2 25 := c3.img 9 256 16 (by decide) (by decide)
  have e3_266 : H3 266 = H2 26 := c3.img 10 256 16 (by decide) (by decide)
  have q3 : H3 215 + H3 212 ≤ H3 213 + H3 214 := p 1 2 212
  have e3_215 : H3 215 = H2 215 := c3.old 215 (by decide)
  have e2_215 : H2 215 = H1 23 + H1 55 - H1 21 := c2.big 23 192 34 (by decide) (by decide) (by decide)
  have e1_23 : H1 23 = H0 7 + H0 11 - H0 3 := c1.big 7 16 8 (by decide) (by decide) (by decide)
  have e1_55 : H1 55 = H0 7 + H0 15 - H0 3 := c1.big 7 48 12 (by decide) (by decide) (by decide)
  have e3_212 : H3 212 = H2 212 := c3.old 212 (by decide)
  have e2_212 : H2 212 = H1 54 := c2.img 20 192 34 (by decide) (by decide)
  have e3_213 : H3 213 = H2 213 := c3.old 213 (by decide)
  have e2_213 : H2 213 = H1 55 := c2.img 21 192 34 (by decide) (by decide)
  have q4 : H3 151 + H3 148 ≤ H3 149 + H3 150 := p 1 2 148
  have e3_151 : H3 151 = H2 151 := c3.old 151 (by decide)
  have e2_151 : H2 151 = H1 23 + H1 53 - H1 21 := c2.big 23 128 32 (by decide) (by decide) (by decide)
  have e3_148 : H3 148 = H2 148 := c3.old 148 (by decide)
  have e2_148 : H2 148 = H1 52 := c2.img 20 128 32 (by decide) (by decide)
  have e3_149 : H3 149 = H2 149 := c3.old 149 (by decide)
  have e2_149 : H2 149 = H1 53 := c2.img 21 128 32 (by decide) (by decide)
  have q5 : H3 75 + H3 72 ≤ H3 73 + H3 74 := p 1 2 72
  have q6 : H3 39 + H3 36 ≤ H3 37 + H3 38 := p 1 2 36
  have e3_39 : H3 39 = H2 39 := c3.old 39 (by decide)
  have e2_39 : H2 39 = H1 39 := c2.old 39 (by decide)
  have e1_39 : H1 39 = H0 7 + H0 7 - H0 3 := c1.big 7 32 4 (by decide) (by decide) (by decide)
  have e3_36 : H3 36 = H2 36 := c3.old 36 (by decide)
  have e2_36 : H2 36 = H1 36 := c2.old 36 (by decide)
  have q7 : H3 213 + H3 208 ≤ H3 209 + H3 212 := p 1 4 208
  have e3_208 : H3 208 = H2 208 := c3.old 208 (by decide)
  have e2_208 : H2 208 = H1 50 := c2.img 16 192 34 (by decide) (by decide)
  have e3_209 : H3 209 = H2 209 := c3.old 209 (by decide)
  have e2_209 : H2 209 = H1 51 := c2.img 17 192 34 (by decide) (by decide)
  have e1_51 : H1 51 = H0 15 := c1.img 3 48 12 (by decide) (by decide)
  have q8 : H3 29 + H3 12 ≤ H3 13 + H3 28 := p 1 16 12
  have e3_12 : H3 12 = H2 12 := c3.old 12 (by decide)
  have e2_12 : H2 12 = H1 12 := c2.old 12 (by decide)
  have e1_12 : H1 12 = H0 12 := c1.old 12 (by decide)
  have e3_28 : H3 28 = H2 28 := c3.old 28 (by decide)
  have q9 : H3 449 + H3 384 ≤ H3 385 + H3 448 := p 1 64 384
  have q10 : H3 375 + H3 310 ≤ H3 311 + H3 374 := p 1 64 310
  have q11 : H3 117 + H3 52 ≤ H3 53 + H3 116 := p 1 64 52
  have e3_117 : H3 117 = H2 117 := c3.old 117 (by decide)
  have e2_117 : H2 117 = H1 53 + H1 23 - H1 21 := c2.big 53 64 2 (by decide) (by decide) (by decide)
  have e3_52 : H3 52 = H2 52 := c3.old 52 (by decide)
  have e2_52 : H2 52 = H1 52 := c2.old 52 (by decide)
  have e3_53 : H3 53 = H2 53 := c3.old 53 (by decide)
  have e2_53 : H2 53 = H1 53 := c2.old 53 (by decide)
  have q12 : H3 79 + H3 14 ≤ H3 15 + H3 78 := p 1 64 14
  have e3_79 : H3 79 = H2 79 := c3.old 79 (by decide)
  have e3_15 : H3 15 = H2 15 := c3.old 15 (by decide)
  have e2_15 : H2 15 = H1 15 := c2.old 15 (by decide)
  have e1_15 : H1 15 = H0 15 := c1.old 15 (by decide)
  have q13 : H3 479 + H3 222 ≤ H3 223 + H3 478 := p 1 256 222
  have e3_479 : H3 479 = H2 223 + H2 95 - H2 79 := c3.big 223 256 16 (by decide) (by decide) (by decide)
  have e1_31 : H1 31 = H0 15 + H0 11 - H0 3 := c1.big 15 16 8 (by decide) (by decide) (by decide)
  have e2_95 : H2 95 = H1 31 + H1 23 - H1 21 := c2.big 31 64 2 (by decide) (by decide) (by decide)
  have e3_223 : H3 223 = H2 223 := c3.old 223 (by decide)
  have q14 : H3 311 + H3 54 ≤ H3 55 + H3 310 := p 1 256 54
  have e3_54 : H3 54 = H2 54 := c3.old 54 (by decide)
  have e2_54 : H2 54 = H1 54 := c2.old 54 (by decide)
  have e3_55 : H3 55 = H2 55 := c3.old 55 (by decide)
  have e2_55 : H2 55 = H1 55 := c2.old 55 (by decide)
  have q15 : H3 54 + H3 48 ≤ H3 50 + H3 52 := p 2 4 48
  have e3_48 : H3 48 = H2 48 := c3.old 48 (by decide)
  have e2_48 : H2 48 = H1 48 := c2.old 48 (by decide)
  have e1_48 : H1 48 = H0 12 := c1.img 0 48 12 (by decide) (by decide)
  have e3_50 : H3 50 = H2 50 := c3.old 50 (by decide)
  have e2_50 : H2 50 = H1 50 := c2.old 50 (by decide)
  have q16 : H3 31 + H3 13 ≤ H3 15 + H3 29 := p 2 16 13
  have e3_31 : H3 31 = H2 31 := c3.old 31 (by decide)
  have e2_31 : H2 31 = H1 31 := c2.old 31 (by decide)
  have q17 : H3 326 + H3 260 ≤ H3 262 + H3 324 := p 2 64 260
  have e3_326 : H3 326 = H2 86 := c3.img 70 256 16 (by decide) (by decide)
  have e3_262 : H3 262 = H2 22 := c3.img 6 256 16 (by decide) (by decide)
  have e2_22 : H2 22 = H1 22 := c2.old 22 (by decide)
  have e3_324 : H3 324 = H2 84 := c3.img 68 256 16 (by decide) (by decide)
  have e2_84 : H2 84 = H1 22 := c2.img 20 64 2 (by decide) (by decide)
  have q18 : H3 210 + H3 144 ≤ H3 146 + H3 208 := p 2 64 144
  have e3_144 : H3 144 = H2 144 := c3.old 144 (by decide)
  have e2_144 : H2 144 = H1 48 := c2.img 16 128 32 (by decide) (by decide)
  have q19 : H3 114 + H3 48 ≤ H3 50 + H3 112 := p 2 64 48
  have q20 : H3 78 + H3 12 ≤ H3 14 + H3 76 := p 2 64 12
  have q21 : H3 471 + H3 341 ≤ H3 343 + H3 469 := p 2 128 341
  have q22 : H3 386 + H3 256 ≤ H3 258 + H3 384 := p 2 128 256
  have e3_256 : H3 256 = H2 16 := c3.img 0 256 16 (by decide) (by decide)
  have e2_16 : H2 16 = H1 16 := c2.old 16 (by decide)
  have e1_16 : H1 16 = H0 8 := c1.img 0 16 8 (by decide) (by decide)
  have e3_258 : H3 258 = H2 18 := c3.img 2 256 16 (by decide) (by decide)
  have e2_18 : H2 18 = H1 18 := c2.old 18 (by decide)
  have e1_18 : H1 18 = H0 10 := c1.img 2 16 8 (by decide) (by decide)
  have q23 : H3 134 + H3 4 ≤ H3 6 + H3 132 := p 2 128 4
  have e3_4 : H3 4 = H2 4 := c3.old 4 (by decide)
  have e2_4 : H2 4 = H1 4 := c2.old 4 (by decide)
  have e1_4 : H1 4 = H0 4 := c1.old 4 (by decide)
  have e3_6 : H3 6 = H2 6 := c3.old 6 (by decide)
  have e2_6 : H2 6 = H1 6 := c2.old 6 (by decide)
  have e1_6 : H1 6 = H0 6 := c1.old 6 (by decide)
  have e3_132 : H3 132 = H2 132 := c3.old 132 (by decide)
  have e2_132 : H2 132 = H1 36 := c2.img 4 128 32 (by decide) (by decide)
  have q24 : H3 374 + H3 116 ≤ H3 118 + H3 372 := p 2 256 116
  have q25 : H3 268 + H3 256 ≤ H3 260 + H3 264 := p 4 8 256
  have e3_268 : H3 268 = H2 28 := c3.img 12 256 16 (by decide) (by decide)
  have q26 : H3 76 + H3 64 ≤ H3 68 + H3 72 := p 4 8 64
  have e3_64 : H3 64 = H2 64 := c3.old 64 (by decide)
  have e2_64 : H2 64 = H1 2 := c2.img 0 64 2 (by decide) (by decide)
  have e1_2 : H1 2 = H0 2 := c1.old 2 (by decide)
  have e3_68 : H3 68 = H2 68 := c3.old 68 (by decide)
  have e2_68 : H2 68 = H1 6 := c2.img 4 64 2 (by decide) (by decide)
  have q27 : H3 342 + H3 322 ≤ H3 326 + H3 338 := p 4 16 322
  have q28 : H3 84 + H3 64 ≤ H3 68 + H3 80 := p 4 16 64
  have e3_84 : H3 84 = H2 84 := c3.old 84 (by decide)
  have e3_80 : H3 80 = H2 80 := c3.old 80 (by decide)
  have e2_80 : H2 80 = H1 18 := c2.img 16 64 2 (by decide) (by decide)
  have q29 : H3 21 + H3 1 ≤ H3 5 + H3 17 := p 4 16 1
  have e3_21 : H3 21 = H2 21 := c3.old 21 (by decide)
  have e2_21 : H2 21 = H1 21 := c2.old 21 (by decide)
  have e3_1 : H3 1 = H2 1 := c3.old 1 (by decide)
  have e2_1 : H2 1 = H1 1 := c2.old 1 (by decide)
  have e1_1 : H1 1 = H0 1 := c1.old 1 (by decide)
  have e3_5 : H3 5 = H2 5 := c3.old 5 (by decide)
  have e2_5 : H2 5 = H1 5 := c2.old 5 (by decide)
  have e1_5 : H1 5 = H0 5 := c1.old 5 (by decide)
  have e3_17 : H3 17 = H2 17 := c3.old 17 (by decide)
  have e2_17 : H2 17 = H1 17 := c2.old 17 (by decide)
  have e1_17 : H1 17 = H0 9 := c1.img 1 16 8 (by decide) (by decide)
  have q30 : H3 118 + H3 82 ≤ H3 86 + H3 114 := p 4 32 82
  have e3_86 : H3 86 = H2 86 := c3.old 86 (by decide)
  have q31 : H3 38 + H3 2 ≤ H3 6 + H3 34 := p 4 32 2
  have e3_2 : H3 2 = H2 2 := c3.old 2 (by decide)
  have e2_2 : H2 2 = H1 2 := c2.old 2 (by decide)
  have e3_34 : H3 34 = H2 34 := c3.old 34 (by decide)
  have e2_34 : H2 34 = H1 34 := c2.old 34 (by decide)
  have e1_34 : H1 34 = H0 6 := c1.img 2 32 4 (by decide) (by decide)
  have q32 : H3 37 + H3 1 ≤ H3 5 + H3 33 := p 4 32 1
  have e3_33 : H3 33 = H2 33 := c3.old 33 (by decide)
  have e2_33 : H2 33 = H1 33 := c2.old 33 (by decide)
  have e1_33 : H1 33 = H0 5 := c1.img 1 32 4 (by decide) (by decide)
  have q33 : H3 79 + H3 11 ≤ H3 15 + H3 75 := p 4 64 11
  have e3_11 : H3 11 = H2 11 := c3.old 11 (by decide)
  have e2_11 : H2 11 = H1 11 := c2.old 11 (by decide)
  have e1_11 : H1 11 = H0 11 := c1.old 11 (by decide)
  have q34 : H3 214 + H3 82 ≤ H3 86 + H3 210 := p 4 128 82
  have q35 : H3 469 + H3 209 ≤ H3 213 + H3 465 := p 4 256 209
  have q36 : H3 390 + H3 130 ≤ H3 134 + H3 386 := p 4 256 130
  have q37 : H3 356 + H3 96 ≤ H3 100 + H3 352 := p 4 256 96
  have q38 : H3 311 + H3 51 ≤ H3 55 + H3 307 := p 4 256 51
  have q39 : H3 26 + H3 2 ≤ H3 10 + H3 18 := p 8 16 2
  have e3_26 : H3 26 = H2 26 := c3.old 26 (by decide)
  have e3_10 : H3 10 = H2 10 := c3.old 10 (by decide)
  have e2_10 : H2 10 = H1 10 := c2.old 10 (by decide)
  have e1_10 : H1 10 = H0 10 := c1.old 10 (by decide)
  have e3_18 : H3 18 = H2 18 := c3.old 18 (by decide)
  have q40 : H3 25 + H3 1 ≤ H3 9 + H3 17 := p 8 16 1
  have e3_25 : H3 25 = H2 25 := c3.old 25 (by decide)
  have e3_9 : H3 9 = H2 9 := c3.old 9 (by decide)
  have e2_9 : H2 9 = H1 9 := c2.old 9 (by decide)
  have e1_9 : H1 9 = H0 9 := c1.old 9 (by decide)
  have q41 : H3 74 + H3 2 ≤ H3 10 + H3 66 := p 8 64 2
  have q42 : H3 73 + H3 1 ≤ H3 9 + H3 65 := p 8 64 1
  have e3_65 : H3 65 = H2 65 := c3.old 65 (by decide)
  have e2_65 : H2 65 = H1 3 := c2.img 1 64 2 (by decide) (by decide)
  have e1_3 : H1 3 = H0 3 := c1.old 3 (by decide)
  have q43 : H3 479 + H3 215 ≤ H3 223 + H3 471 := p 8 256 215
  have q44 : H3 414 + H3 150 ≤ H3 158 + H3 406 := p 8 256 150
  have q45 : H3 383 + H3 119 ≤ H3 127 + H3 375 := p 8 256 119
  have e3_383 : H3 383 = H2 127 + H2 95 - H2 79 := c3.big 127 256 16 (by decide) (by decide) (by decide)
  have e3_119 : H3 119 = H2 119 := c3.old 119 (by decide)
  have e2_119 : H2 119 = H1 55 + H1 23 - H1 21 := c2.big 55 64 2 (by decide) (by decide) (by decide)
  have e3_127 : H3 127 = H2 127 := c3.old 127 (by decide)
  have q46 : H3 372 + H3 324 ≤ H3 340 + H3 356 := p 16 32 324
  have q47 : H3 112 + H3 64 ≤ H3 80 + H3 96 := p 16 32 64
  have q48 : H3 406 + H3 262 ≤ H3 278 + H3 390 := p 16 128 262
  have q49 : H3 146 + H3 2 ≤ H3 18 + H3 130 := p 16 128 2
  have q50 : H3 465 + H3 193 ≤ H3 209 + H3 449 := p 16 256 193
  have e3_193 : H3 193 = H2 193 := c3.old 193 (by decide)
  have e2_193 : H2 193 = H1 35 := c2.img 1 192 34 (by decide) (by decide)
  have e1_35 : H1 35 = H0 7 := c1.img 3 32 4 (by decide) (by decide)
  have q51 : H3 338 + H3 66 ≤ H3 82 + H3 322 := p 16 256 66
  have q52 : H3 307 + H3 35 ≤ H3 51 + H3 291 := p 16 256 35
  have e3_35 : H3 35 = H2 35 := c3.old 35 (by decide)
  have e2_35 : H2 35 = H1 35 := c2.old 35 (by decide)
  have q53 : H3 374 + H3 278 ≤ H3 310 + H3 342 := p 32 64 278
  have q54 : H3 352 + H3 256 ≤ H3 288 + H3 320 := p 32 64 256
  have e3_320 : H3 320 = H2 80 := c3.img 64 256 16 (by decide) (by decide)
  have q55 : H3 100 + H3 4 ≤ H3 36 + H3 68 := p 32 64 4
  have q56 : H3 290 + H3 2 ≤ H3 34 + H3 258 := p 32 256 2
  have q57 : H3 289 + H3 1 ≤ H3 33 + H3 257 := p 32 256 1
  have e3_257 : H3 257 = H2 17 := c3.img 1 256 16 (by decide) (by decide)
  have q58 : H3 478 + H3 158 ≤ H3 222 + H3 414 := p 64 256 158
  have q59 : H3 448 + H3 64 ≤ H3 192 + H3 320 := p 128 256 64
  have e3_192 : H3 192 = H2 192 := c3.old 192 (by decide)
  have e2_192 : H2 192 = H1 34 := c2.img 0 192 34 (by decide) (by decide)
  have q60 : H3 385 + H3 1 ≤ H3 129 + H3 257 := p 128 256 1
  have e3_129 : H3 129 = H2 129 := c3.old 129 (by decide)
  have e2_129 : H2 129 = H1 33 := c2.img 1 128 32 (by decide) (by decide)
  linear_combination (1/2) * q0 + (1/2) * q1 + 2 * q2 + (1/2) * q3 + (1/2) * q4 + 1 * q5 + 1 *
    q6 + 2 * q7 + 2 * q8 + (1/2) * q9 + 1 * q10 + (1/2) * q11 + 1 * q12 + (1/2) * q13 + (1/2) *
    q14 + 1 * q15 + 2 * q16 + 2 * q17 + (1/2) * q18 + (1/2) * q19 + 1 * q20 + (1/2) * q21 +
    (1/2) * q22 + (1/2) * q23 + (1/2) * q24 + 2 * q25 + 1 * q26 + 1 * q27 + 3 * q28 + 5 * q29 +
    (1/2) * q30 + 1 * q31 + 1 * q32 + 1 * q33 + (1/2) * q34 + (1/2) * q35 + (1/2) * q36 + (1/2)
    * q37 + (1/2) * q38 + 2 * q39 + 2 * q40 + 1 * q41 + 1 * q42 + (1/2) * q43 + (1/2) * q44 + 1
    * q45 + (1/2) * q46 + (1/2) * q47 + (1/2) * q48 + (1/2) * q49 + (1/2) * q50 + 1 * q51 +
    (1/2) * q52 + (1/2) * q53 + (1/2) * q54 + (1/2) * q55 + (1/2) * q56 + (1/2) * q57 + (1/2) *
    q58 + (1/2) * q59 + (1/2) * q60 - 2 * e3_267 + 2 * e3_265 + 2 * e3_266 - e3_215 + (3/2) *
    e3_212 - e3_213 - (1/2) * e3_151 - (1/2) * e3_148 + (1/2) * e3_149 - e3_39 - (1/2) * e3_36 -
    (3/2) * e3_208 + 2 * e3_209 - 3 * e3_12 + 2 * e3_28 - (1/2) * e3_117 + (1/2) * e3_52 + (1/2)
    * e3_53 - 2 * e3_79 + 4 * e3_15 - e3_479 + e3_223 - (3/2) * e3_54 + e3_55 - (3/2) * e3_48 +
    (3/2) * e3_50 - 2 * e3_31 - e3_326 + (3/2) * e3_262 + (3/2) * e3_324 - (1/2) * e3_144 - 3 *
    e3_256 + e3_258 - e3_4 + (3/2) * e3_6 + (1/2) * e3_132 - 2 * e3_268 - 5 * e3_64 + (9/2) *
    e3_68 - 3 * e3_84 + (7/2) * e3_80 - 5 * e3_21 - 10 * e3_1 + 6 * e3_5 + 7 * e3_17 + e3_86 - 5
    * e3_2 + (3/2) * e3_34 + (3/2) * e3_33 - e3_11 - 2 * e3_26 + 3 * e3_10 + (5/2) * e3_18 - 2 *
    e3_25 + 3 * e3_9 + e3_65 - e3_383 - e3_119 + e3_127 - (1/2) * e3_193 - (1/2) * e3_35 +
    e3_320 + e3_257 + (1/2) * e3_192 + (1/2) * e3_129 - 2 * e2_27 - e2_215 + (3/2) * e2_212 -
    e2_213 - (1/2) * e2_151 - (1/2) * e2_148 + (1/2) * e2_149 - e2_39 - (1/2) * e2_36 - (3/2) *
    e2_208 + 2 * e2_209 - 3 * e2_12 - (1/2) * e2_117 + (1/2) * e2_52 + (1/2) * e2_53 + 4 * e2_15
    - 2 * e2_95 - (3/2) * e2_54 + e2_55 - (3/2) * e2_48 + (3/2) * e2_50 - 2 * e2_31 + (3/2) *
    e2_22 - (3/2) * e2_84 - (1/2) * e2_144 - 3 * e2_16 + (7/2) * e2_18 - e2_4 + (3/2) * e2_6 +
    (1/2) * e2_132 - 5 * e2_64 + (9/2) * e2_68 + (9/2) * e2_80 - 5 * e2_21 - 10 * e2_1 + 6 *
    e2_5 + 8 * e2_17 - 5 * e2_2 + (3/2) * e2_34 + (3/2) * e2_33 - e2_11 + 3 * e2_10 + 3 * e2_9 +
    e2_65 - e2_119 - (1/2) * e2_193 - (1/2) * e2_35 + (1/2) * e2_192 + (1/2) * e2_129 - 2 *
    e1_27 - 5 * e1_23 - 2 * e1_55 - e1_39 + 2 * e1_51 - 3 * e1_12 + 4 * e1_15 - 4 * e1_31 - 2 *
    e1_48 - 3 * e1_16 + 8 * e1_18 - e1_4 + 6 * e1_6 - 10 * e1_2 - 10 * e1_1 + 6 * e1_5 + 8 *
    e1_17 + 2 * e1_34 + 2 * e1_33 - e1_11 + 3 * e1_10 + 3 * e1_9 + e1_3 - e1_35

end Ea2

theorem solution {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (μ : JointDist4 A B C D) :
    0 ≤ 5 * ingleton μ + I_AB_C μ + 3 * I_AB_D μ + 2 * I_AC_B μ + 2 * I_BC_A μ +
        3 * I_AD_B μ + 3 * I_BD_A μ := by
  let s0 := Ea2.S0 μ
  let s1 := s0.copy 3 48 (fun i => if i = 4 then 3 else 2)
  let s2 := s1.copy 21 192 (fun i => if i = 6 then 1 else 5)
  let s3 := s2.copy 79 256 (fun i => 4)
  have h := Ea2.cert s0.H s1.H s2.H s3.H
    (s0.cp 3 48 (fun i => if i = 4 then 3 else 2) (by decide))
    (s1.cp 21 192 (fun i => if i = 6 then 1 else 5) (by decide))
    (s2.cp 79 256 (fun i => 4) (by decide))
    s3.pm
  simp only [ingleton, I_AB, I_CD, I_AB_C, I_AB_D, I_AC_B, I_BC_A, I_AD_B, I_BD_A,
    Ea2.H_A_eq, Ea2.H_B_eq, Ea2.H_C_eq, Ea2.H_D_eq, Ea2.H_AB_eq, Ea2.H_AC_eq, Ea2.H_AD_eq,
    Ea2.H_BC_eq, Ea2.H_BD_eq, Ea2.H_CD_eq, Ea2.H_ABC_eq, Ea2.H_ABD_eq]
  linarith only [h]
