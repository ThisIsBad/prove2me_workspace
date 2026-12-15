import Mathlib
import Definitions.Def_CalibratedCE_Forecast_IsDist

namespace DecodablePOMDP

open CalibratedCE.Forecast

/-- **Optimal decodability constant** `ρ(K) := max_{D∈𝒟} min_{s∈S} Σ_y K(y | s) D(s | y)` (A.9,
p.20), `𝒟` the column-stochastic decoders from `O` to `S` (`D y s = D(s | y)`).

Dobson, Jog, Shiu (preprint, sha256 c1256cbe…3584b), App. A.9, p.20: "Let D be the set of all
column-stochastic matrices in R^{S×O}, representing decoders from O to S. Recall that
ρ(K) := max_{D∈D} min_{s∈S} ds(D) = max_{D∈D} min_{s∈S} Σ_y K(y|s)D(s|y)."

**Formalization Note.** The outer `max` is a real `⨆` over the decoders, the inner `min` a real
`⨅` over `S`; attainment is a claim of milestone A.9, not part of the definition. -/
noncomputable def optDecodability {S O : Type} [Fintype S] [Fintype O] (Kc : S → O → ℝ) : ℝ :=
  ⨆ D : {D : O → S → ℝ // ∀ y, IsDist (D y)}, ⨅ s, ∑ y, Kc s y * D.1 y s

end DecodablePOMDP
