import Mathlib
import Definitions.Def_ParetoDDO_Setting

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParetoDDO

/-- **Lemma G.2** (Sutter, Van Parys, Kuhn, arXiv:2010.06606v4, p.50). On a probability space, if random vectors
`z_T`, `T ∈ ℕ`, take values in a compact set `Z ⊆ ℝⁿ`, then there is a deterministic `z∞ ∈ Z` with
`limsup_T P[‖z_T − z∞‖ < ρ] > 0` for all `ρ > 0`.

**Formalization Note** Time is `T ∈ {1, 2, …}`. The `z_T` need not be measurable: probabilities
of events are outer measures, and the `limsup` is taken in `[0, ∞]`. -/
theorem lemma_G_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (Z : Set (Vec n)) (hZ : IsCompact Z) (z : ℕ → Ω → Vec n)
    (hzZ : ∀ T, 1 ≤ T → ∀ ω, z T ω ∈ Z) :
    ∃ zinf ∈ Z, ∀ ρ : ℝ, 0 < ρ → 0 < limsup (fun T => μ {ω | ‖z T ω - zinf‖ < ρ}) atTop := by sorry

end ParetoDDO

