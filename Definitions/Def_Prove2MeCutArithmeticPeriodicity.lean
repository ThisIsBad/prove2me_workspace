import Mathlib

namespace Prove2MeCutArithmeticPeriodicity

def Split (C : Set ℕ) (n : ℕ) (parts : List ℕ) : Prop :=
  ∃ d ∈ C, 0 < d ∧ parts.length=d+1 ∧ (∀ p ∈ parts, 0 < p) ∧ parts.sum=n

def Option (C : Set ℕ) (f : ℕ → ℕ) (n g : ℕ) : Prop :=
  ∃ parts, Split C n parts ∧ (parts.map f).foldr Nat.xor 0=g

def SpragueGrundy (C : Set ℕ) (f : ℕ → ℕ) : Prop :=
  f 0=0 ∧ ∀ n : ℕ, 0 < n → ¬ Option C f n (f n) ∧ ∀ g < f n, Option C f n g

def sequence (n : ℕ) : ℕ :=
  if n < 7 then [0,0,1,2,3,1,4][n]!
  else 8*((n-7)/12)+[3,2,4,5,6,7,8,9,7,11,9,8][(n-7)%12]!

def ArithmeticFrom (f : ℕ → ℕ) (start p s : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → f (n+p)=f n+s

end Prove2MeCutArithmeticPeriodicity