import Mathlib

namespace NondualOpt

/-- A finitely supported probability law on a set `S ⊆ α`: nonnegative weights `w` with finite
support contained in `S`, summing to `1`.
Bullins–Guzmán–Martínez-Rubio–Molina, arXiv:2609.20687, footnote 6, p.9 ("Finitely supported
adversarial laws suffice for the minimax interchanges").

**Formalization Note.** The laws `r_t`, `s_t` of Assumption 3 and Proposition 4 are read as
finitely supported, so every expectation in the game is a finite sum. -/
structure FinLaw {α : Type*} (S : Set α) where
  /-- The weights. -/
  w : α →₀ ℝ
  nonneg : ∀ a, 0 ≤ w a
  supp : ∀ a ∈ w.support, a ∈ S
  sum_one : ∑ a ∈ w.support, w a = 1

end NondualOpt
