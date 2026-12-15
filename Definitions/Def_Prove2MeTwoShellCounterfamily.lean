import Mathlib

namespace Prove2MeTwoShellCounterfamily

def ParityLattice {n : ℕ} (x : Fin n → ℤ) : Prop :=
  (∀ i, Even (x i)) ∨ ∀ i, if i.val = 0 then Even (x i) else Odd (x i)

def shell (n r : ℕ) : Set (Fin n → ℤ) :=
  {x | ParityLattice x ∧ (∑ i, (x i)^2) = (r : ℤ)}

def IsDesign (n r : ℕ) : Prop :=
  (shell n r).Nonempty ∧ (shell n r).Finite ∧
  (∀ i : Fin n, (∑' x : shell n r, x.val i) = 0) ∧
  ∀ i j : Fin n,
    (n : ℤ) * (∑' x : shell n r, x.val i * x.val j) =
      if i = j then ((shell n r).ncard : ℤ) * r else 0

end Prove2MeTwoShellCounterfamily