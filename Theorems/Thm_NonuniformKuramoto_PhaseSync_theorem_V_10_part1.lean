import Mathlib
import Definitions.Def_NonuniformKuramoto_CondI_Model

namespace NonuniformKuramoto.PhaseSync

/-- Theorem V.10 1) (Dörfler–Bullo, arXiv:0910.5673v4, pp. 26–27): if the graph induced by `P`
has a globally reachable node, `ϕ_max = 0` and `ωᵢ/Dᵢ = ω̄` for all `i`, then for every
`θ(0) ∈ ∆̄(γ)` with `γ ∈ [0, π[` the phases synchronize exponentially to
`θ_∞(t) = c + ω̄ t` for some `c ∈ [θ_min(0), θ_max(0)]`. -/
theorem theorem_V_10_part1 {n : ℕ} (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ) (ωbar : ℝ)
    (hn : 2 ≤ n) (hD : ∀ i, 0 < D i) (hP : ∀ i j, i ≠ j → 0 ≤ P i j)
    (hPii : ∀ i, P i i = 0) (hϕ : ∀ i j, ϕ i j = 0) (hω : ∀ i, ω i / D i = ωbar)
    (hreach : NonuniformKuramoto.CondI.HasGloballyReachableNode P)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγπ : γ < Real.pi)
    (θ : ℝ → Fin n → ℝ) (hsol : NonuniformKuramoto.CondI.IsSolution D ω P ϕ θ) (h0 : NonuniformKuramoto.CondI.ArcClosed γ (θ 0)) :
    ∃ c : ℝ, (∃ i, θ 0 i ≤ c) ∧ (∃ i, c ≤ θ 0 i) ∧
      ∃ C κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 ≤ t → ∀ i,
        |θ t i - (c + ωbar * t)| ≤ C * Real.exp (-κ * t) := by sorry

end NonuniformKuramoto.PhaseSync

