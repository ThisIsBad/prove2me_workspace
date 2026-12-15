import Mathlib

open scoped BigOperators

namespace GaoCascadePricing.UCB

/-- General cascade parameters, separate from monetary rewards and learning. -/
structure Cascade (J K : ℕ) where
  beta : Fin J → Fin K → ℝ
  alpha : Fin J → Fin K → ℝ
  gamma : Fin J → ℝ
  zeta : Fin J → ℝ

/-- Endpoints are allowed; continuation at the last product is zero. -/
def Cascade.Valid {J K : ℕ} (θ : Cascade J K) : Prop :=
  (∀ j k, θ.beta j k ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ j k, θ.alpha j k ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ j, θ.gamma j ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ j, θ.zeta j ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ j, j.val + 1 = J → θ.gamma j = 0 ∧ θ.zeta j = 0)

abbrev Action (J K : ℕ) := Fin J → Fin K

/-- The six observable states: unexamined, nonclick/exit, nonclick/continue,
click/purchase, click/no-purchase/exit, click/no-purchase/continue. -/
abbrev Observation (J : ℕ) := Fin J → Fin 6

def continued (s : Fin 6) : Prop := s = 2 ∨ s = 5

def examined (s : Fin 6) : Prop := s ≠ 0

def clicked (s : Fin 6) : Prop := s = 3 ∨ s = 4 ∨ s = 5

def bought (s : Fin 6) : Prop := s = 3

def nonclick (s : Fin 6) : Prop := s = 1 ∨ s = 2

def declined (s : Fin 6) : Prop := s = 4 ∨ s = 5

noncomputable def localWeight {J K : ℕ} (θ : Cascade J K)
    (j : Fin J) (k : Fin K) (s : Fin 6) : ℝ :=
  if s = 1 then (1 - θ.beta j k) * (1 - θ.gamma j)
  else if s = 2 then (1 - θ.beta j k) * θ.gamma j
  else if s = 3 then θ.beta j k * θ.alpha j k
  else if s = 4 then θ.beta j k * (1 - θ.alpha j k) * (1 - θ.zeta j)
  else if s = 5 then θ.beta j k * (1 - θ.alpha j k) * θ.zeta j
  else 0

/-- Deterministic examination rule, including the first product. -/
def active {J : ℕ} (o : Observation J) (j : Fin J) : Prop :=
  j.val = 0 ∨ ∃ i : Fin J, i.val + 1 = j.val ∧ continued (o i)

/-- Product of the sequential transition probabilities. Impossible paths have mass zero.
After exit all subsequent states must be unexamined. -/
noncomputable def customerWeight {J K : ℕ} (θ : Cascade J K)
    (p : Action J K) (o : Observation J) : ℝ := by
  classical
  exact ∏ j, if active o j then localWeight θ j (p j) (o j)
    else if o j = 0 then 1 else 0

noncomputable def continuation {J K : ℕ} (θ : Cascade J K)
    (p : Action J K) (j : Fin J) : ℝ :=
  (1 - θ.beta j (p j)) * θ.gamma j +
    θ.beta j (p j) * (1 - θ.alpha j (p j)) * θ.zeta j

noncomputable def reach {J K : ℕ} (θ : Cascade J K)
    (p : Action J K) (j : Fin J) : ℝ :=
  ∏ i ∈ Finset.Iio j, continuation θ p i

/-- Four primitive parameters at the chosen product-price pair. -/
def parameter {J K : ℕ} (θ : Cascade J K) (p : Action J K)
    (j : Fin J) (a : Fin 4) : ℝ :=
  if a = 0 then θ.beta j (p j) else if a = 1 then θ.alpha j (p j)
  else if a = 2 then θ.gamma j else θ.zeta j

end GaoCascadePricing.UCB
