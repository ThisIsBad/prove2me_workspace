import Mathlib

namespace CommodityCPC

open MeasureTheory

noncomputable section

/-- **A Bayesian game with real private signals and real actions.** A general object, on which the
Cournot model of Xing–Liu–Zhang–Zhao, *The Bright Side of Price Volatility in Global Commodity
Procurement*, SSRN 4717149 (2023-12-27), Management Science (2024), doi:10.1287/mnsc.2023.00304,
§3, pp. 9–10, is built. Nature draws a state `ω` from `P`; player `i` observes `signal i ω` and
chooses an action in `ℝ`; `payoff i x ω` is player `i`'s payoff at the action profile `x` in
state `ω`.

**Formalization Note.** Actions are unrestricted in sign. -/
structure BayesianGame (I Ω : Type*) [MeasurableSpace Ω] where
  /-- The common prior on the states. -/
  P : Measure Ω
  /-- The private signal of each player. -/
  signal : I → Ω → ℝ
  /-- `payoff i x ω`: the payoff of player `i` at the action profile `x` in the state `ω`. -/
  payoff : I → (I → ℝ) → Ω → ℝ

namespace BayesianGame

variable {I Ω : Type*} [MeasurableSpace Ω] (G : BayesianGame I Ω)

/-- A strategy `q : ℝ → ℝ` of player `i`, applied to the player's own signal, is **admissible** if
it is measurable and the resulting action is square integrable under the prior.

**Formalization Note.** Square integrability is what makes the ex ante payoff of a quadratic
game a genuine (finite) expectation, see `CommodityCPC.Params.game`. -/
def Admissible (i : I) (q : ℝ → ℝ) : Prop :=
  Measurable q ∧ MemLp (fun ω => q (G.signal i ω)) 2 G.P

/-- The payoff of player `i` in the state `ω` when every player `k` follows the strategy `σ k`
on their own signal. -/
def realizedPayoff (i : I) (σ : I → ℝ → ℝ) (ω : Ω) : ℝ :=
  G.payoff i (fun k => σ k (G.signal k ω)) ω

/-- The ex ante expected payoff of player `i` at the strategy profile `σ`. -/
def exAntePayoff (i : I) (σ : I → ℝ → ℝ) : ℝ :=
  ∫ ω, G.realizedPayoff i σ ω ∂G.P

/-- **Bayesian Nash equilibrium**: every strategy of the profile is admissible, and no player can
raise their ex ante expected payoff by a unilateral deviation to *any* admissible strategy.

**Formalization Note.** This is the ex ante form of the interim condition "firm `i` solves
`max_{q_i} E[π_i | f_i]`" of Xing et al., p. 10: a profile of square-integrable strategies is
optimal ex ante among square-integrable strategies iff it is optimal given the signal up to
null sets. -/
def IsBNE [DecidableEq I] (σ : I → ℝ → ℝ) : Prop :=
  (∀ i, G.Admissible i (σ i)) ∧
    ∀ i g, G.Admissible i g →
      G.exAntePayoff i (Function.update σ i g) ≤ G.exAntePayoff i σ

end BayesianGame

end

end CommodityCPC
