import Mathlib

namespace Prove2MePlanarSubtraction

open scoped BigOperators

def Move (d : ℕ×ℕ) : Prop :=
  (d.2=0 ∧ d.1 ∈ ({6,7,8,12,20,28,29,33,38,41,49,57,63} : Finset ℕ)) ∨
    d=(33,1) ∨ d=(62,1)

def Wins (x y : ℕ) : Prop :=
  (Nat.strongRecOn (motive := fun _ => ℕ → Prop) x
    (fun m prev h =>
      ∃ d : ℕ×ℕ, Move d ∧ ∃ hd : 0 < d.1 ∧ d.1 ≤ m,
        d.2 ≤ h ∧ ¬ prev (m-d.1) (by omega) (h-d.2))) y

def LinearMember (b : ℕ×ℕ) (g : List (ℕ×ℕ)) (p : ℕ×ℕ) : Prop :=
  ∃ a : Fin g.length → ℕ,
    p.1=b.1+∑ i, a i*(g.get i).1 ∧
    p.2=b.2+∑ i, a i*(g.get i).2

def Semilinear (S : Set (ℕ×ℕ)) : Prop :=
  ∃ k : ℕ, ∃ b : Fin k → ℕ×ℕ, ∃ g : Fin k → List (ℕ×ℕ),
    S={p | ∃ i, LinearMember (b i) (g i) p}

end Prove2MePlanarSubtraction