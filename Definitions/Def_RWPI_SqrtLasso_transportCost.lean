import Mathlib

open MeasureTheory

namespace RWPI.SqrtLasso

/-- The optimal transport cost (discrepancy) `D_c(P, Q)` of Blanchet, Kang & Murthy, Eq. (7), p. 8:
`D_c(P, Q) = inf { E_π[c(U, W)] : π ∈ 𝒫(Z × Z), π_U = P, π_W = Q }`.
The infimum ranges over probability measures `π` on `Z × Z` whose first marginal is `P` and whose
second marginal is `Q`. The cost `c` is `[0, ∞]`-valued and the expectation is the lower Lebesgue
integral, so an infinite cost and an infinite expected cost are represented as `⊤`. If no such
coupling exists (e.g. `P` or `Q` is not a probability measure) the value is `⊤`. -/
noncomputable def transportCost {Z : Type*} [MeasurableSpace Z] (c : Z → Z → ENNReal)
    (P Q : Measure Z) : ENNReal :=
  ⨅ (π : Measure (Z × Z)) (_ : IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q),
    ∫⁻ w, c w.1 w.2 ∂π

end RWPI.SqrtLasso
