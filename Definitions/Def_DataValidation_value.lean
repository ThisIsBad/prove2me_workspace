import Definitions.Def_DataValidation_Policy

set_option autoImplicit false

namespace DataValidation

open MeasureTheory

/-- `r` is the expected reward of some **valid randomized policy**: a probability space of seeds `ξ`,
independent of `{Ω_e}`, and for each seed a valid deterministic policy, with reward
`∫ W(π_ξ) dμ(ξ)`. arXiv:2611.06773 (sha256 6595f819…), §1, p.1: "we allow policies to sample random
variables other than {Ω_e}_{e∈E} but that are independent of {Ω_e}_{e∈E}".

**Formalization Note.** A policy that samples adaptively is of this form: the seed holds all its random
draws in advance. Taking `π` to be constant gives the deterministic policies. Integrability of
`ξ ↦ W(π_ξ)` is required, since a Bochner integral of a non-integrable function is `0`. -/
def Instance.IsPolicyReward (I : Instance) (r : ℝ) : Prop :=
  ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ : Measure Ξ) (_ : IsProbabilityMeasure μ)
    (π : Ξ → I.Policy),
    (∀ ξ, Instance.IsValidPolicy (π ξ)) ∧
    Integrable (fun ξ => Instance.W (π ξ)) μ ∧
    r = ∫ ξ, Instance.W (π ξ) ∂μ

/-- The **optimal value** of a DVP instance, `sup_π W(π)` over all valid policies, randomized ones
included: the objective `max_{policy π} W(π)` of arXiv:2611.06773 (sha256 6595f819…), §1, p.1.

**Formalization Note.** On a valid instance the set is nonempty (the policy that stops at once) and
bounded above by `∑_{e∈E} w_e`, so this real supremum is a true one. It is not defined through
obtainable sets; `DataValidation.value_eq_max_obtainable` is the bridge at `p ≡ 1`. -/
noncomputable def Instance.value (I : Instance) : ℝ :=
  sSup {r : ℝ | I.IsPolicyReward r}

end DataValidation
