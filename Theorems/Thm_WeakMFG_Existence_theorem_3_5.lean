import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_WeakMFG_Existence_Model
import Definitions.Def_WeakMFG_Existence_Hyp
import Definitions.Def_WeakMFG_Existence_Reward

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace WeakMFG.Existence

/-- Theorem 3.5 (Carmona–Lacker, arXiv:1307.1152v2, §3.2, p. 11): suppose (E) and (C) hold. Then
there exists a solution of the MFG (Definition 3.4).
Formalization Notes: the standing assumptions (S) are hypotheses (`Standing`), with D1–D4;
`A` nonempty is a disclosed reading of (S.1) (the page uses it in "A(t, x, μ, z) is always
nonempty", p. 10). -/
theorem theorem_3_5 {d : ℕ} {T : ℝ≥0} (hT : 0 < T) {ψ : Path d T → ℝ}
    {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
    {A : Set EA} {Ω : Type*} [MeasurableSpace Ω] (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (Xp : Ω → Path d T)
    (hS : Standing B A ψ σ b f g X Xp)
    (hA : A.Nonempty) (hE : CondE B A ψ b f g Xp) (hC : CondC σ b f) :
    ∃ (μ : Ppsi ψ) (q : ℝ≥0 → PA A), IsMFGSolution B σ b f g Xp μ q := by sorry

end WeakMFG.Existence

