import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_WeakMFG_Existence_Model
import Definitions.Def_WeakMFG_Existence_Hyp
import Definitions.Def_WeakMFG_Existence_Reward
import Definitions.Def_WeakMFG_Existence_FixedPoint

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace WeakMFG.Existence

/-- §7, pp. 21–22 ((7.1)–(7.4)) and Remark 7.2 (Carmona–Lacker, arXiv:1307.1152v2): under the
standing assumptions only, for `μ ∈ P_ψ(C)`, `ν ∈ M` and the solution `(Y^{μ,ν}, Z^{μ,ν})` of the
BSDE (7.1), (a) the set `𝔸(μ, ν)` of (7.4) is nonempty; (b) every `α ∈ 𝔸(μ, ν)` is an optimal
control, `J^{μ,ν}(β) ≤ J^{μ,ν}(α)` for every `β ∈ 𝔸`; (c) `E[Y^{μ,ν}_0] = J^{μ,ν}(α) = V^{μ,ν}`.
Formalization Notes: `A` nonempty (as in the goal); D5 (`JointProg`), which makes the extension
`f(t, x, μ, ν, a) = ∫ ν(dq) f(t, x, μ, q, a)` measurable; the BSDE solution is a hypothesis, not a
choice; the maximizer set is evaluated at an arbitrary `q₀` (by (S.5) it does not depend on it). -/
theorem optimal_set_7_4 {d : ℕ} {T : ℝ≥0} (hT : 0 < T) {ψ : Path d T → ℝ}
    {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
    {A : Set EA} {Ω : Type*} [MeasurableSpace Ω] (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (Xp : Ω → Path d T)
    (hS : Standing B A ψ σ b f g X Xp)
    (hA : A.Nonempty) (hD5 : JointProg A f)
    (μ : Ppsi ψ) (ν : Mflow A) (Y : ℝ≥0 → Ω → Unit → ℝ) (Z : Fin d → ℝ≥0 → Ω → Unit → ℝ)
    (hYZ : IsBSDE71 B σ b f g Xp μ ν Y Z) (q₀ : PA A) :
    (Aopt B σ b f Xp μ Z q₀).Nonempty ∧
    ∀ α ∈ Aopt B σ b f Xp μ Z q₀,
      (∃ D, IsDensity B σ b Xp μ α D) ∧
      (∀ β : ℝ≥0 → Ω → EA, IsAdmissible B A β →
        ∀ Dα Dβ : Ω → ℝ, IsDensity B σ b Xp μ α Dα → IsDensity B σ b Xp μ β Dβ →
          JrewNu B f g Xp μ ν β Dβ ≤ JrewNu B f g Xp μ ν α Dα) ∧
      (∀ Dα : Ω → ℝ, IsDensity B σ b Xp μ α Dα →
        ∫ ω, Y 0 ω () ∂B.P = JrewNu B f g Xp μ ν α Dα) := by sorry

end WeakMFG.Existence

