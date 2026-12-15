import Mathlib
import Definitions.Def_NashVecOpt_SharedConstraint_Game
import Definitions.Def_ApproxNashSet_Model
import Definitions.Def_ApproxNashSet_Algorithm

open scoped Pointwise

namespace ApproxNashSet

/-- **Theorem 4.9 (corrected) — Algorithm 4.8's output contains every Nash equilibrium and
consists of approximate Nash equilibria.**
Feinstein–Hey–Rudloff, arXiv:2310.04176v4, Theorem 4.9, (16), p.11 (proof p.12): "Let Assumptions
4.1 and 4.2 be satisfied. Let X ⊆ R^{Σ ni} be the set computed by Algorithm 4.8 and let
ǫ = ε1 + 2Lε2. Then it holds NE(f, X) ⊆ X ⊆ ǫ NE(f, X)."

Hypotheses: a nonempty finite set of players `ι`; Assumption 4.2 (`X = conv V`, `V` a nonempty
finite set; this implies Assumption 4.1.1, `X` convex and compact); Assumption 4.1.2 (every `fᵢ`
convex on `∏ⱼ ℝ^{nⱼ}`); a common L1-Lipschitz constant `L ≥ 0` of the `fᵢ` on `X` (p.5);
approximation levels `ε₁, ε₂ > 0`; and a run `R` of Algorithm 4.8 with output
`𝒳 = ⋂ᵢ ⋃ⱼ (conv X̂ʲᵢ + B_{ε₂}) ∩ X`. Conclusion:

1. `NE(f, X) ⊆ 𝒳` (as printed);
2. for every `κ ≥ 0` that is a slice modulus of `X`, `𝒳 ⊆ (ε₁ + (2 + κ) L ε₂) NE(f, X)`.

**Formalization Note.** The printed right inclusion with `ε = ε₁ + 2Lε₂` is false for
non-product polytopes. Counterexample: `X = conv{(0,0), (0,1/10), (1,1/10)} ⊆ ℝ × ℝ`,
`f₁(x) = −x₁`, `f₂ = 0`, `L = 1`, `ε₁ = ε₂ = 1/100`: `x̄ = (0, 1/100)` lies in `𝒳` for the run
with `Xbar i` the three vertices and `Xhat` for player 1 the two ends `(0,0), (1,1/10)` of the
efficient edge, but player 1 gains `1/10 > 3/100` by moving to `(1/10, 1/100) ∈ X`. At `κ = 0`
(`X` a product of
its projections, e.g. a box) the corrected constant is the printed `ε₁ + 2Lε₂`. `NE` is the
published `NashVecOpt.SharedConstraint.NE` (Definition 2.1); `ε NE` is the universal form of
Definition 2.2; `‖·‖` is the L1 norm `∑ⱼ ∑ₖ |xⱼₖ|`; the run abstracts the external subroutines of
steps 1–3 by their stated guarantees (see `Run`). -/
theorem theorem_4_9 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (X : Set (Joint n)) (V : Finset (Joint n))
    (hV : V.Nonempty) (hX : X = convexHull ℝ (↑V : Set (Joint n)))
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (L : ℝ) (hL : 0 ≤ L) (hLip : IsL1Lipschitz f X L)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (R : Run n f X V ε₁ ε₂) :
    NashVecOpt.SharedConstraint.NE f X ⊆ R.calX ∧
      ∀ κ : ℝ, 0 ≤ κ → IsSliceModulus X κ →
        R.calX ⊆ epsNE f X (ε₁ + (2 + κ) * L * ε₂) := by sorry

end ApproxNashSet

