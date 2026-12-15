import Mathlib

namespace Prove2MeLiang03123

def Allowed (h h' : ℕ) : Prop :=
  (h'=0 ∧ (h=1 ∨ h=2 ∨ h=4)) ∨
  (0 < h' ∧ (h=h'+1 ∨ h=h'+3 ∨ h=h'+4))

def Step (P Q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ h h' : ℕ, P=l++h::r ∧ Q=l++h'::r ∧ Allowed h h'

def winsUpTo : ℕ → List ℕ → Prop
  | 0, _ => True
  | fuel+1, P => (¬ ∃ Q, Step P Q) ∨ ∃ Q, Step P Q ∧ ¬ winsUpTo fuel Q

def winning (P : List ℕ) : Prop := winsUpTo P.sum P

def LosesPair (m d : ℕ) : Prop :=
  match d%7 with
  | 0 => m%7=1
  | 1 => m%7=5
  | 2 => m%7=0 ∨ m%7=1
  | 3 => m%7=3 ∨ m%7=4
  | 5 => m%7=2 ∨ m%7=3 ∨ m%7=6
  | _ => False

def normalize (b x : ℕ) : ℕ := if x < b then x else b+(x-b)%7

end Prove2MeLiang03123