import Mathlib
import Definitions.Def_CriticalEdges_Setting

open Filter

namespace CriticalEdges

/-!
# The extremal parameters γ(ℓ) and γ′(ℓ)

Pongrácz, *Critical edges in labelled complete graphs*, hexagon:2611.00254v1, equation (1) and the display after it, p. 3.

**Formalization Note.** Both parameters take values in `EReal`, where every supremum and `limsup`
exists, so no boundedness has to be assumed and no default value can occur. The normalized counts are
real numbers coerced to `EReal`. The order of the operations is the printed one: `limsup` over `M`,
then the supremum over `N ≥ 2M` and over all labelings, then the minimum over matchings. The value at
`M = 0` does not affect the `limsup`.
-/

/-- `γ(ℓ) = limsup_{M→∞} sup_{N ≥ 2M} max_lab min_{|𝓜| = M} C_lab(𝓜) / binom(2M, 2)`. -/
noncomputable def gamma (ℓ : ℕ) : EReal :=
  limsup (fun M : ℕ => ⨆ (N : ℕ) (_ : 2 * M ≤ N)
    (lab : SimpleGraph.TopEdgeLabeling (Fin N) (LabelSet ℓ)),
      (((minCritical lab M : ℝ) / ((2 * M).choose 2 : ℝ) : ℝ) : EReal)) atTop

/-- `γ′(ℓ) = limsup_{M→∞} max_{lab : E(K_{2M}) → [ℓ]} min_{𝓜 perfect} C_lab(𝓜) / binom(2M, 2)`. -/
noncomputable def gammaPrime (ℓ : ℕ) : EReal :=
  limsup (fun M : ℕ => ⨆ lab : SimpleGraph.TopEdgeLabeling (Fin (2 * M)) (LabelSet ℓ),
      (((minCriticalPerfect lab : ℝ) / ((2 * M).choose 2 : ℝ) : ℝ) : EReal)) atTop

end CriticalEdges
