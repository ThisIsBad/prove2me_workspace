import Mathlib
import Definitions.Def_HarrowThesis_UnitaryGates_Entropy

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Fact 2.12**, Harrow, arXiv:quant-ph/0512255v1, p. 72. Let `ρ` be a `d`-dimensional state
and `Π` a `k`-dimensional projector (`k ≥ 1`) with `Tr Πρ = p`. Then measuring `{Π, I − Π}`
yields the state `ΠρΠ + (I − Π)ρ(I − Π)`, whose entropy is no greater than
`−k (p/k) log(p/k) − (d−k) ((1−p)/(d−k)) log((1−p)/(d−k))`
`= H₂(p) + p log k + (1−p) log(d−k) < 1 + log k + (1−p) log d` (2.37);
moreover `H(ρ) ≤ H(ΠρΠ + (I − Π)ρ(I − Π))`, so `H(ρ) ≤ (1 − p) log d + 1 + log k`.
(Logarithms base 2, `0 log 0 = 0`.) -/
theorem fact_2_12 {X : Type} [Fintype X] [DecidableEq X] (ρ P : Matrix X X ℂ) (k : ℕ) (p : ℝ)
    (hρ : HarrowThesis.Resources.IsDensity ρ) (hPh : P.IsHermitian) (hPP : P * P = P) (hk : P.trace = (k : ℂ))
    (hk1 : 1 ≤ k) (hp : (P * ρ).trace = (p : ℂ)) :
    vnEntropy (P * ρ * P + (1 - P) * ρ * (1 - P)) ≤
      -((k : ℝ) * (p / k) * Real.logb 2 (p / k)) -
        ((Fintype.card X : ℝ) - k) * ((1 - p) / ((Fintype.card X : ℝ) - k)) *
          Real.logb 2 ((1 - p) / ((Fintype.card X : ℝ) - k)) ∧
    -((k : ℝ) * (p / k) * Real.logb 2 (p / k)) -
        ((Fintype.card X : ℝ) - k) * ((1 - p) / ((Fintype.card X : ℝ) - k)) *
          Real.logb 2 ((1 - p) / ((Fintype.card X : ℝ) - k)) =
      binEntropy p + p * Real.logb 2 k + (1 - p) * Real.logb 2 ((Fintype.card X : ℝ) - k) ∧
    binEntropy p + p * Real.logb 2 k + (1 - p) * Real.logb 2 ((Fintype.card X : ℝ) - k) <
      1 + Real.logb 2 k + (1 - p) * Real.logb 2 (Fintype.card X) ∧
    vnEntropy ρ ≤ vnEntropy (P * ρ * P + (1 - P) * ρ * (1 - P)) ∧
    vnEntropy ρ ≤ (1 - p) * Real.logb 2 (Fintype.card X) + 1 + Real.logb 2 k := by sorry

end HarrowThesis.UnitaryGates

