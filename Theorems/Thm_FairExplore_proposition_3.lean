import Mathlib
import Definitions.Def_FairExplore_Program

namespace FairExplore

/-- Proposition 3 (stability of the minimum-norm solution): for any `ε > 0` there is `δ > 0` such
that if `H_t(δ)`, i.e. `θ̂_t(a) ∈ [θ(a) − δ, θ(a) + δ]` for all `a`, then
`q̂^g_t(a) ∈ [q^g_*(a) − ε, q^g_*(a) + ε]` for all `a ∈ A` and `g ∈ G`.
Baek & Farias, *Fair Exploration via Axiomatic Bargaining*, arXiv:2106.02553v2, Proposition 3, p.16 (proof pp.47–50).

**Formalization Note** Stated deterministically for every vector `θ̃` within `δ` of `θ` (the
estimate `θ̂_t` is such a vector on `H_t(δ)`, on every sample path), with `q̂ = qhat A θ̃` and
`q_* = qhat A θ`, the minimum-norm optimal solutions (no uniqueness of the optimum is assumed). -/
theorem proposition_3 {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α]
    (A : γ → Finset α) (hA : ∀ g, (A g).Nonempty) (hG : ∀ a, ∃ g, a ∈ A g)
    (θ : α → ℝ) (hθ : InKClass θ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ' : α → ℝ,
      (∀ a, θ' a ∈ Set.Icc (θ a - δ) (θ a + δ)) →
        ∀ g a, qhat A θ' g a ∈ Set.Icc (qhat A θ g a - ε) (qhat A θ g a + ε) := by sorry

end FairExplore

