import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_MultiperiodRisk_Bellman_EssInf
import Definitions.Def_ReflectedBSDE_StoppingControl_Setting
import Definitions.Def_ReflectedBSDE_StoppingControl_Control

namespace ReflectedBSDE.StoppingControl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- Theorem 4.1 (El Karoui et al. 1997, p. 712), comparison theorem. Two sets of data
`(ξ, f, S)` and `(ξ', f', S')` each satisfy (i), (ii), (iv) and `S_T ≤ ξ`, at least one of
`f`, `f'` is Lipschitz (iii), and `ξ ≤ ξ'` a.s., `f(t, y, z) ≤ f'(t, y, z)` `dP × dt`-a.e. for
each `(y, z)`, `S_t ≤ S'_t` on `[0, T]` a.s. Then the solutions of the two reflected BSDEs
satisfy `Y_t ≤ Y'_t` for all `t ∈ [0, T]`, a.s. -/
theorem comparison {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
    (T : ℝ≥0) (ξ ξ' : Ω → ℝ) (f f' : ℝ≥0 → Ω → ℝ → (Fin d → ℝ) → ℝ) (S S' : ℝ≥0 → Ω → ℝ)
    (hdata : StandingData (augFiltration hB) P T ξ f S)
    (hdata' : StandingData (augFiltration hB) P T ξ' f' S')
    (hLip : (∃ K : ℝ, IsLipschitzCoeff P T f K) ∨ (∃ K : ℝ, IsLipschitzCoeff P T f' K))
    (hξ : ∀ᵐ ω ∂P, ξ ω ≤ ξ' ω)
    (hf : ∀ (y : ℝ) (z : Fin d → ℝ), ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      f s.toNNReal ω y z ≤ f' s.toNNReal ω y z)
    (hS : ∀ᵐ ω ∂P, ∀ t ≤ T, S t ω ≤ S' t ω)
    (Y : ℝ≥0 → Ω → ℝ) (Z : ℝ≥0 → Ω → Fin d → ℝ) (K : ℝ≥0 → Ω → ℝ)
    (hsol : IsRBSDESolution (augFiltration hB) P T B ξ f S Y Z K)
    (Y' : ℝ≥0 → Ω → ℝ) (Z' : ℝ≥0 → Ω → Fin d → ℝ) (K' : ℝ≥0 → Ω → ℝ)
    (hsol' : IsRBSDESolution (augFiltration hB) P T B ξ' f' S' Y' Z' K') :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω ≤ Y' t ω := by sorry

end ReflectedBSDE.StoppingControl

