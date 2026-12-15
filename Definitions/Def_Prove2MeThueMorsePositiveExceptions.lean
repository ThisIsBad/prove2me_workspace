import Mathlib

namespace Prove2MeThueMorsePositiveExceptions

def thueSign (n : ℕ) : ℤ := (-1 : ℤ)^((Nat.digits 2 n).sum)

def coefficient : ℕ → ℕ → ℤ
  | 0, n => if n=0 then 1 else 0
  | m+1, n => ∑ j ∈ Finset.range (n+1), thueSign j * coefficient m (n-j)

def signInt (x : ℤ) : ℤ := if 0<x then 1 else if x<0 then -1 else 0

noncomputable def exceptionProportion (j N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter (fun n => signInt (coefficient 2 (3*n+j)) ≠ (-1 : ℤ)^j)).card : ℝ)/N

noncomputable def exceptionLowerDensity (j : ℕ) : ℝ :=
  Filter.liminf (exceptionProportion j) Filter.atTop

end Prove2MeThueMorsePositiveExceptions