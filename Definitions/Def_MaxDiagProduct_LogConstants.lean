import Mathlib
import Definitions.Def_MaxDiagProduct_Filling

namespace MaxDiagProduct

/-!
# The constants `λ_q`, `β_q` and the gap function `G_q`

Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, (3.1), p. 5 (PDF p. 5), and Proposition 5.1, p. 7 (PDF p. 7).

**Formalization Note.** `Real.log` is the natural logarithm. Every theorem has `q ≥ 1`, so no
division by zero occurs.
-/

/-- `λ_q = q (q + 1) log ((q + 1) / q)` ((3.1), p. 5). -/
noncomputable def lam (q : ℕ) : ℝ := (q : ℝ) * ((q : ℝ) + 1) * Real.log (((q : ℝ) + 1) / (q : ℝ))

/-- `β_q = - log q - λ_q / q` ((3.1), p. 5). -/
noncomputable def bet (q : ℕ) : ℝ := -Real.log (q : ℝ) - lam q / (q : ℝ)

/-- `G_q(x) = λ_q h(x) + β_q - log x` (Proposition 5.1, p. 7). -/
noncomputable def gap (q : ℕ) (x : ℝ) : ℝ := lam q * fillH x + bet q - Real.log x

end MaxDiagProduct
