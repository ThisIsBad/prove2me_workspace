import Mathlib

namespace PersonalizedAssortment.IB

/-- A general (single-purchase) choice model on products `Fin n` (Golrezaei, Nazerzadeh and
Rusmevichientong 2014, §2, p. 1536). `prob S i` is `φ_i(S)`, the probability that the customer
buys product `i` when the assortment `S` is offered. It is defined on every assortment (not only
on the feasible ones), because Assumption 1 evaluates it at `S ∪ {j}`. The no-purchase option
(product 0 of the paper) has probability `1 - ∑_{i ∈ S} φ_i(S)`. -/
structure ChoiceModel (n : ℕ) where
  /-- `prob S i = φ_i(S)`. -/
  prob : Finset (Fin n) → Fin n → ℝ
  /-- Purchase probabilities are nonnegative. -/
  prob_nonneg : ∀ S i, 0 ≤ prob S i
  /-- A product that is not offered is never bought. -/
  prob_eq_zero_of_not_mem : ∀ S i, i ∉ S → prob S i = 0
  /-- The purchase probabilities of the offered products sum to at most one. -/
  sum_prob_le_one : ∀ S, ∑ i ∈ S, prob S i ≤ 1

/-- Assumption 1 (Substitutability), p. 1537: for every customer type `z`, every feasible
assortment `S ∈ 𝒮` and all products `i ≠ j`, `φ_i^z(S) ≥ φ_i^z(S ∪ {j})`. -/
def Substitutable {n : ℕ} {Z : Type*} (𝒮 : Finset (Finset (Fin n))) (φ : Z → ChoiceModel n) :
    Prop :=
  ∀ z : Z, ∀ S ∈ 𝒮, ∀ i j : Fin n, i ≠ j → (φ z).prob (insert j S) i ≤ (φ z).prob S i

end PersonalizedAssortment.IB
