import Mathlib

namespace Prove2MePlambeckSiegel03312

def Step (P Q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ h h' : ℕ,
    P=l++h::r ∧ Q=l++h'::r ∧
    ((h'=0 ∧ (h=1 ∨ h=2 ∨ h=3)) ∨
      (0 < h' ∧ (h=h'+1 ∨ h=h'+2 ∨ h=h'+4)))

def winsUpTo : ℕ → List ℕ → Prop
  | 0, _ => True
  | fuel+1, P => (¬ ∃ Q, Step P Q) ∨ ∃ Q, Step P Q ∧ ¬ winsUpTo fuel Q

def winning (P : List ℕ) : Prop := winsUpTo P.sum P

def equivalent (P Q : List ℕ) : Prop := ∀ C, winning (C++P) ↔ winning (C++Q)

def heap (j : ℕ) : ℕ := 21+6*j

def normalize (b p x : ℕ) : ℕ := if x < b then x else b+(x-b)%p

def triple (a d e : ℕ) : List ℕ := [a,a+d,a+d+e]

end Prove2MePlambeckSiegel03312