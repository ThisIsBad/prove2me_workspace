import Mathlib
import Definitions.Def_WassersteinDRO_Duality_erealExpectation

open MeasureTheory

namespace WassersteinDRO.Duality

/-- The (nominal) risk of a loss function `ℓ` under a distribution `Q`, Kuhn et al. 2019,
eq. (1), p. 1: `R(Q,ℓ) = E_Q[ℓ(ξ)]`, the expectation of `ℓ` under `Q` taken with the paper's
own convention for non-integrable losses (p. 2: the expectation is `∞` whenever the positive
and negative parts both have infinite expectation; see `erealExpectation`). Valued in `EReal`,
so that `R(Q,ℓ)` is defined for every measurable loss and every `Q`, exactly as in the paper;
for a `Q`-integrable `ℓ` it is the ordinary Bochner integral `∫ ℓ dQ`. This replaces the
retired real-valued `nominalRisk`, whose Bochner integral silently returned `0` for a
non-integrable `ℓ`. -/
noncomputable def nominalRisk {E : Type*} [MeasurableSpace E] (Q : Measure E) (ℓ : E → ℝ) :
    EReal :=
  erealExpectation Q (fun x => ((ℓ x : ℝ) : EReal))

end WassersteinDRO.Duality
