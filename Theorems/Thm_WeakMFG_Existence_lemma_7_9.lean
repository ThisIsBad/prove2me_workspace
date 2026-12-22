import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_WeakMFG_Existence_Model
import Definitions.Def_WeakMFG_Existence_Hyp
import Definitions.Def_WeakMFG_Existence_Reward
import Definitions.Def_WeakMFG_Existence_FixedPoint
import Definitions.Def_WeakMFG_Existence_UHC

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace WeakMFG.Existence

/-- Lemma 7.9 (Carmona–Lacker, arXiv:1307.1152v2, p. 25): suppose (E). Then for each
`(t, x) ∈ [0, T] × C`, `Q × P(A) × ℝ^d ∋ (μ, q, z) ↦ H(t, x, μ, q, z)` is continuous, and
`Q × ℝ^d ∋ (μ, z) ↦ A(t, x, μ, z)` is upper hemicontinuous.
Formalization Notes: `Q` carries `τ_ψ(C)`; continuity on `Q × P(A) × ℝ^d` is `ContinuousOn` on
`Q ×ˢ univ`; the maximizer set is taken at every `q` (by (S.5) it does not depend on `q`); stated
for every `t ≥ 0`. -/
theorem lemma_7_9 {d : ℕ} {T : ℝ≥0} (hT : 0 < T) {ψ : Path d T → ℝ}
    {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
    {A : Set EA} {Ω : Type*} [MeasurableSpace Ω] (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (Xp : Ω → Path d T)
    (hS : Standing B A ψ σ b f g X Xp)
    (hE : CondE B A ψ b f g Xp) (t : ℝ≥0) (x : Path d T) :
    ContinuousOn (fun p : Ppsi ψ × PA A × (Fin d → ℝ) => Ham σ b f t x p.1 p.2.1 p.2.2)
      (Qset B A σ b Xp ×ˢ Set.univ) ∧
    ∀ (q : PA A) (p : Qset B A σ b Xp × (Fin d → ℝ)),
      UHCAt (fun p : Qset B A σ b Xp × (Fin d → ℝ) => Amax σ b f t x p.1.1 q p.2) p := by sorry

end WeakMFG.Existence

