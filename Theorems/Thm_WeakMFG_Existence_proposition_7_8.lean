import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_WeakMFG_Existence_Model
import Definitions.Def_WeakMFG_Existence_Hyp
import Definitions.Def_WeakMFG_Existence_Reward
import Definitions.Def_WeakMFG_Existence_FixedPoint

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace WeakMFG.Existence

/-- Proposition 7.8 (Carmona–Lacker, arXiv:1307.1152v2, p. 24): the space `(Q, τ_ψ(C))` of (7.6)
is convex, compact and metrizable; moreover `τ₁(C)` and `τ_ψ(C)` induce the same topology on `Q`.
Formalization Notes: convexity is closure under mixtures `s μ + (1 − s) μ'` of the underlying
measures; `τ₁(C)` on `P_ψ(C)` is `tauTop ψ 1`, `τ_ψ(C)` is the instance `tauTop ψ ψ`. -/
theorem proposition_7_8 {d : ℕ} {T : ℝ≥0} (hT : 0 < T) {ψ : Path d T → ℝ}
    {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
    {A : Set EA} {Ω : Type*} [MeasurableSpace Ω] (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (Xp : Ω → Path d T)
    (hS : Standing B A ψ σ b f g X Xp) :
    (∀ μ ∈ Qset B A σ b Xp, ∀ μ' ∈ Qset B A σ b Xp, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∀ ν : Ppsi ψ, ν.toMeasure = ENNReal.ofReal s • μ.toMeasure +
        ENNReal.ofReal (1 - s) • μ'.toMeasure → ν ∈ Qset B A σ b Xp) ∧
    IsCompact (Qset B A σ b Xp) ∧
    TopologicalSpace.MetrizableSpace (Qset B A σ b Xp) ∧
    TopologicalSpace.induced (Subtype.val : Qset B A σ b Xp → Ppsi ψ) (tauTop ψ (fun _ => 1)) =
      TopologicalSpace.induced (Subtype.val : Qset B A σ b Xp → Ppsi ψ) (tauTop ψ ψ) := by sorry

end WeakMFG.Existence

