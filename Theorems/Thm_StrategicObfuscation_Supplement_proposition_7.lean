import Mathlib
import Definitions.Def_StrategicObfuscation_IsDetection
import Definitions.Def_StrategicObfuscation_IsEffort
import Definitions.Def_StrategicObfuscation_IsEquilibrium
import Definitions.Def_StrategicObfuscation_Supplement_eta
import Definitions.Def_StrategicObfuscation_Supplement_competitiveShare
import Definitions.Def_StrategicObfuscation_Supplement_IsCompetitiveEquilibrium

open Set

namespace StrategicObfuscation.Supplement

/-- **Proposition 7: the equilibrium with competition (corrected: `e∗_C ≤ e∗`, strict for `λ < λM` and
`e∗ > 0`; `σ < 1`; at `pV = c` only when `e(α, σ) > 0` for `α > 0`; `π(σ, ·)` differentiable).**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Proposition 7, p.20 (PDF p.20).

Let `0 < c < V`, `g > 0`, `0 ≤ p ≤ 1`, `π` a detection probability with `π(σ, ·)`
differentiable on `(0, ∞)`, `E` an effort selection with `pV ≠ c` or `e(α, σ) > 0` for every
`α ∈ (0, 1]`, `σ ∈ [0, 1)`, `(e∗, α∗, Q∗)` a baseline
equilibrium, `λ ≤ 1`, and `λ0 = pπ(σ, 0)`, `λM = pπ(σ, 0) + α∗[1 − pπ(σ, 0) − (1 − p)π(σ, e∗)]`,
`λB = 1 − (1 − p)π(σ, e∗)`. Every equilibrium with competition `(e∗_C, α∗_C, Q∗_C)` at `λ` satisfies:
1. if `λ ∈ (λ0, λM]`: `α∗_C = 1`, `e∗_C` solves (15), `Q∗_C` is given by (16), and `e∗_C ≤ e∗`, with
   `e∗_C < e∗` when `λ < λM` and `e∗ > 0`;
2. if `λ ∈ (λM, λB)`: `α∗_C = α∗/η(e∗)`, `Q∗_C = Q∗` and `e∗_C = e∗`;
3. if `λ ≥ λB`: `e∗_C = e∗`, `α∗_C = α∗` and `Q∗_C = Q∗`.

**Formalization Note** The printed part 1 claims `e∗_C < e∗`: at `λ = λM` one has `η(e∗) = α∗`, so
`e∗` itself solves (15) and `e∗_C = e∗`; when `e∗ = 0` also `e∗_C = 0`. At `pV = c` with `e(1, σ) = 0` every
`α` gives a baseline equilibrium `(0, α, p)` and every `α_C` an equilibrium with competition, so all
three parts fail, and the same happens whenever `e(α, σ) = 0` for some `α > 0`; if `e(α, σ) > 0` for
every `α ∈ (0, 1]` the equilibria at `pV = c` are unique and the proposition holds, so only that case
is excluded; at `σ = 1` off-path beliefs make `(0, 0, 0)` a baseline equilibrium while `(0, 1, 1)`
is an equilibrium with competition when `e(1, 1) = 0`. A kinked `π(σ, ·)` makes `e(·, σ)` constant on an
interval and the baseline and competitive funding probabilities non-unique; Assumption 1 (which
writes `∂²π/∂σ∂e`) excludes it. The paper gives no proof and claims no existence, so the statement is
about every equilibrium with competition. Definition 3's clause 3 is read with maximand
`β · (Q∗_C V − c)` (`IsCompetitiveEquilibrium`). `λ ≤ 1` because the budget funds a fraction `λ` of the
proposals. On `(λM, λB)` the denominator of `η(e∗)` is positive, so `α∗/η(e∗)` is an honest quotient. -/
theorem proposition_7 {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E)
    {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) (hdiff : DifferentiableOn ℝ (π σ) (Ioi 0))
    (hpV : p * V ≠ c ∨ ∀ a ∈ Ioc (0 : ℝ) 1, 0 < E a σ)
    {e α Q : ℝ} (hbase : IsEquilibrium π V c p E σ e α Q) {lam : ℝ} (hlam : lam ≤ 1) :
    (p * π σ 0 < lam →
      lam ≤ p * π σ 0 + α * (1 - p * π σ 0 - (1 - p) * π σ e) →
      ∀ eC αC QC : ℝ, IsCompetitiveEquilibrium π V c p E σ lam eC αC QC →
        αC = 1 ∧ eC = E (αC * competitiveShare π p σ lam eC) σ ∧
        QC * ((1 - π σ 0) * p + (1 - π σ eC) * (1 - p)) = (1 - π σ 0) * p ∧
        eC ≤ e ∧
        (lam < p * π σ 0 + α * (1 - p * π σ 0 - (1 - p) * π σ e) → 0 < e → eC < e)) ∧
    (p * π σ 0 + α * (1 - p * π σ 0 - (1 - p) * π σ e) < lam →
      lam < 1 - (1 - p) * π σ e →
      ∀ eC αC QC : ℝ, IsCompetitiveEquilibrium π V c p E σ lam eC αC QC →
        αC = α / eta π p σ lam e ∧ QC = Q ∧ eC = e) ∧
    (1 - (1 - p) * π σ e ≤ lam →
      ∀ eC αC QC : ℝ, IsCompetitiveEquilibrium π V c p E σ lam eC αC QC →
        eC = e ∧ αC = α ∧ QC = Q) := by sorry

end StrategicObfuscation.Supplement

