import Mathlib

open Set

namespace StrategicObfuscation

/-- **An equilibrium `(e*, α*, Q*)` at resources `σ`.**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Definition 1 and eq. (2), pp.10–11 (PDF pp.10–11).

1. Applicants with bad ideas obfuscate optimally: `e = E α σ`, where `E` is the effort selection.
2. The posterior `Q` is consistent with Bayes' rule (2).
3. The funding probability `α ∈ [0, 1]` maximizes `a · (Q V - c)` over `a ∈ [0, 1]`.

**Formalization Note** Bayes' rule (2) is cross-multiplied: `Q * D = N`, with `D` the denominator of
(2). At `σ = 1`, `e = 0` we have `D = 0`: the report is off path and a perfect Bayesian equilibrium
leaves `Q` free in `[0, 1]`, whereas Lean's `0 / 0 = 0` would pin it. Whenever `D ≠ 0` this is (2). -/
structure IsEquilibrium (π : ℝ → ℝ → ℝ) (V c p : ℝ) (E : ℝ → ℝ → ℝ) (σ e α Q : ℝ) : Prop where
  /-- Clause 1 of Definition 1: `e* = e(α*, σ)`. -/
  effort : e = E α σ
  /-- `α* ∈ [0, 1]`. -/
  mem_alpha : α ∈ Icc (0 : ℝ) 1
  /-- `Q*` is a probability. -/
  mem_belief : Q ∈ Icc (0 : ℝ) 1
  /-- Clause 2 of Definition 1: Bayes' rule (2), cross-multiplied. -/
  bayes : Q * ((1 - π σ 0) * p + (1 - π σ e) * (1 - p)) = (1 - π σ 0) * p
  /-- Clause 3 of Definition 1: `α*` maximizes `a · (Q* V - c)` on `[0, 1]`. -/
  optimal : ∀ a ∈ Icc (0 : ℝ) 1, a * (Q * V - c) ≤ α * (Q * V - c)

end StrategicObfuscation
