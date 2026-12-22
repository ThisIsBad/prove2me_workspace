import Mathlib
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_DHRUniq_BipartiteFunctional

namespace KeylQIT.EntMeasures

/-- **Reduced von Neumann entropy** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Equation (5.3), p. 64): `E_vN(ρ) = −tr[tr_H ρ log(tr_H ρ)]`, the von
Neumann entropy of the restriction `tr_H ρ` of `ρ ∈ S(H ⊗ K)` to `K`, **in bits** (`log₂`).

**Formalization Note** `H = ℂ^a`, `K = ℂ^b`; `tr_H` is the published
`WildeQIT.partialTraceLeft`. The logarithm is base 2: the book prints `ln` in (5.3), but Axiom
E1 normalizes an entanglement measure to `log₂ d` on maximally entangled states of `ℂ^d ⊗ ℂ^d`,
and with `ln` `E_vN` would take the value `ln 2 ≠ 1` on a Bell state, so `E_vN` would violate E1
and Theorem 5.1.2 would be false (declared correction). `log σ` is the continuous functional
calculus `cfc (Real.logb 2) σ`; as `Real.logb 2 0 = 0` this gives `0 log 0 = 0`. The value is
only used at states. -/
noncomputable def EvN {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  -(Matrix.trace (WildeQIT.partialTraceLeft ρ * cfc (Real.logb 2) (WildeQIT.partialTraceLeft ρ))).re

/-- `E_vN` as a family of functions over all finite dimensional bipartite systems (the published
`DHRUniq.BipartiteFunctional`). -/
noncomputable def EvNFunctional : DHRUniq.BipartiteFunctional :=
  fun ⦃_a _b : Type⦄ [Fintype _a] [DecidableEq _a] [Fintype _b] [DecidableEq _b] ρ => EvN ρ

end KeylQIT.EntMeasures
