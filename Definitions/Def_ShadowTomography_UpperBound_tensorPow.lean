import Mathlib

namespace ShadowTomography.UpperBound

/-- The `k`-fold tensor power `ρ^{⊗k}` of a matrix `ρ : Matrix n n ℂ`, indexed by `k`-tuples
`x : Fin k → n` of basis labels: its `(x, y)` entry is `∏ j, ρ (x j) (y j)`.
At `k = 0` it is the `1 × 1` matrix `1`. -/
def tensorPow {n : Type} (ρ : Matrix n n ℂ) (k : ℕ) : Matrix (Fin k → n) (Fin k → n) ℂ :=
  fun x y => ∏ j, ρ (x j) (y j)

end ShadowTomography.UpperBound
