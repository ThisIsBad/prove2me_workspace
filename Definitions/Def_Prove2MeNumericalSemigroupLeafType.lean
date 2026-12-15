import Mathlib

namespace Prove2MeNumericalSemigroupLeafType

def NumericalSemigroup (S : Set ℕ) : Prop :=
  0 ∈ S ∧ Sᶜ.Finite ∧ ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S

def Leaf (S : Set ℕ) : Prop :=
  ∀ m ∈ S, 0 < m → (∀ g : ℕ, g ∉ S → g < m) →
    ∃ x ∈ S, ∃ y ∈ S, 0 < x ∧ 0 < y ∧ x+y = m

def memberInt (S : Set ℕ) (z : ℤ) : Prop := ∃ n ∈ S, z = (n : ℤ)

noncomputable def genus (S : Set ℕ) : ℕ := Sᶜ.ncard

noncomputable def semigroupType (S : Set ℕ) : ℕ :=
  {z : ℤ | ¬ memberInt S z ∧
    ∀ n ∈ S, 0 < n → memberInt S (z+(n : ℤ))}.ncard

def proposedBound (g : ℕ) : ℕ :=
  let q := g/4
  let r := g%4
  if r ≤ 1 then 2*q-1 else if r = 2 then 2*q else 2*q+1

end Prove2MeNumericalSemigroupLeafType