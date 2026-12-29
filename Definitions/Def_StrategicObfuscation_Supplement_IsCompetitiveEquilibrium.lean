import Mathlib
import Definitions.Def_StrategicObfuscation_Supplement_competitiveShare

open Set

namespace StrategicObfuscation.Supplement

/-- **An equilibrium with competition `(e∗_C, α∗_C, Q∗_C)`, Definition 3.**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), eqs. (14)–(16) and Definition 3, p.19 (PDF p.19).

With budget `λ` (`lam`):
1. the effort solves the fixed point (15): `e∗_C = e(α∗_C · min{η(e∗_C), 1}, σ)`, with `e(·, σ)` the
   effort selection `E` of (1);
2. `Q∗_C` is consistent with Bayes' rule (16);
3. `α∗_C ∈ [0, 1]` maximizes `β · (Q∗_C V − c)` over `β ∈ [0, 1]`.

**Formalization Note** Clause 3 is printed as `α∗_C ∈ arg max_{β∈[0,1]} αC · (Q∗_C V − c)`, whose
objective does not depend on `β`; the maximand is read as `β · (Q∗_C V − c)`, as in Definition 1
(a typo). Bayes' rule (16) is cross-multiplied, as in the published `IsEquilibrium`: when no proposal
is uncertified the report is off path and `Q∗_C` is free in `[0, 1]`. `min{η, 1}` is
`competitiveShare`. -/
structure IsCompetitiveEquilibrium (π : ℝ → ℝ → ℝ) (V c p : ℝ) (E : ℝ → ℝ → ℝ)
    (σ lam e α Q : ℝ) : Prop where
  /-- `α∗_C ∈ [0, 1]`. -/
  mem_alpha : α ∈ Icc (0 : ℝ) 1
  /-- `Q∗_C` is a probability. -/
  mem_belief : Q ∈ Icc (0 : ℝ) 1
  /-- Clause 1: the fixed point (15). -/
  effort : e = E (α * competitiveShare π p σ lam e) σ
  /-- Clause 2: Bayes' rule (16), cross-multiplied. -/
  bayes : Q * ((1 - π σ 0) * p + (1 - π σ e) * (1 - p)) = (1 - π σ 0) * p
  /-- Clause 3: `α∗_C` maximizes `β · (Q∗_C V − c)` on `[0, 1]`. -/
  optimal : ∀ β ∈ Icc (0 : ℝ) 1, β * (Q * V - c) ≤ α * (Q * V - c)

end StrategicObfuscation.Supplement
