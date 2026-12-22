import Mathlib
import Definitions.Def_DelegatedContracting_Model

namespace DelegatedContracting

/-!
# Interdependent values with nested information (NI)

Thereze and Vaidya, *Delegated Contracting*, arXiv:2508.19326v2, Appendix B, "Interdependent
Values" (p. 44, PDF 45).

Types decompose as `θᵢ = (θᵢᶜ, θᵢᵖ)`; player `i`'s payoff is `uᵢ(x, θᵢ, θ₋ᵢᶜ)`; information is
nested: `θ₁ᶜ = ω(θ₂)` for a measurable `ω` (NI).

**Formalization Note.**
* The delegate's type space is `Θ₁c × Θ₁p`, the agent's `Θ₂c × Θ₂p`; `w₁ x θ₁ θ₂ᶜ` and `w₂ x θ₂ θ₁ᶜ`
  are the paper's `u₁(x, θ₁, θ₂ᶜ)` and `u₂(x, θ₂, θ₁ᶜ)`.
* Under (NI) the agent knows `θ₁ᶜ = ω(θ₂)`. `BeliefsKnowNI` requires every belief `μ^C(θ₂)` to
  be concentrated on delegate types with `θ₁ᶜ = ω(θ₂)` (on path this is what Bayes' rule gives;
  the paper's proof uses it at every menu, PDF 46–47). With such beliefs the agent's expected
  payoff from `x` is `w₂(x, θ₂, ω(θ₂))`, the payoff at which the paper's proof evaluates the
  agent's incentive constraints.
-/

open MeasureTheory ProbabilityTheory

variable {Θ₁c Θ₁p Θ₂c Θ₂p X : Type*} [MeasurableSpace Θ₁c] [MeasurableSpace Θ₁p]
  [MeasurableSpace Θ₂c] [MeasurableSpace Θ₂p] [MeasurableSpace X] [MeasurableSpace (Menu X)]

/-- The environment of Appendix B (p. 44): delegate payoff `u₁(x, θ₁, θ₂ᶜ)`, agent payoff
`u₂(x, θ₂, θ₁ᶜ)`, conditional law `κ` of `θ₂` given `θ₁`, default `o`. -/
def Environment.nested (κ : Kernel (Θ₁c × Θ₁p) (Θ₂c × Θ₂p))
    (w₁ : X → Θ₁c × Θ₁p → Θ₂c → ℝ) (w₂ : X → Θ₂c × Θ₂p → Θ₁c → ℝ) (o : X) :
    Environment (Θ₁c × Θ₁p) (Θ₂c × Θ₂p) X :=
  ⟨κ, fun x θ₁ θ₂ => w₁ x θ₁ θ₂.1, fun x θ₁ θ₂ => w₂ x θ₂ θ₁.1, o⟩

/-- Under (NI) the agent's beliefs, at every menu and type `θ₂`, put probability one on delegate
types whose common component is `ω(θ₂)`. -/
def BeliefsKnowNI (ω : Θ₂c × Θ₂p → Θ₁c) (P : Profile (Θ₁c × Θ₁p) (Θ₂c × Θ₂p) X) : Prop :=
  ∀ (C : Menu X) (θ₂ : Θ₂c × Θ₂p), ∀ᵐ θ₁' ∂(P.μ C θ₂), θ₁'.1 = ω θ₂

/-- `Y` is implementable through delegation on `S` in the (NI) environment (p. 44, with the
definition of p. 7): some contracting rights and some perfect Bayesian equilibrium whose beliefs
respect (NI) induce `Y` almost surely on `S`. -/
def ImplementableUnderNI (E : Environment (Θ₁c × Θ₁p) (Θ₂c × Θ₂p) X) (ω : Θ₂c × Θ₂p → Θ₁c)
    (Y : (Θ₁c × Θ₁p) × (Θ₂c × Θ₂p) → X) (S : Set ((Θ₁c × Θ₁p) × (Θ₂c × Θ₂p))) : Prop :=
  ∃ (𝒞 : Set (Menu X)) (P : Profile (Θ₁c × Θ₁p) (Θ₂c × Θ₂p) X),
    IsContractingRights 𝒞 ∧ IsPBE E 𝒞 P ∧ BeliefsKnowNI ω P ∧ ImplementsOn P Y S

/-- The agent's payoff evaluated at the common component the agent knows, `θ₁ᶜ = ω(θ₂)`:
`(x, θ₁, θ₂) ↦ u₂(x, θ₂, ω(θ₂))` (the payoff in the paper's DSIC/EPIR argument, PDF 46). -/
def agentPayoffNI (w₂ : X → Θ₂c × Θ₂p → Θ₁c → ℝ) (ω : Θ₂c × Θ₂p → Θ₁c) :
    X → Θ₁c × Θ₁p → Θ₂c × Θ₂p → ℝ :=
  fun x _ θ₂ => w₂ x θ₂ (ω θ₂)

end DelegatedContracting
