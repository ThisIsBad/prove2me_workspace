import Definitions.Def_FreePlayPremium_OptimalPolicies_Problem

open Set Filter
open scoped Topology

namespace FreePlayPremium.OptimalPolicies

theorem proposition_3 (M : Problem) (hM : M.Valid) :
    ∃ q : ControlPath, M.GloballyOptimal q ∧
      StrictAntiOn q.advertising (Icc 0 M.horizon) ∧
      q.advertising M.horizon = 0 ∧
      Tendsto q.advertising (𝓝[>] 0) (𝓝 (q.advertising 0)) ∧
      Tendsto q.advertising (𝓝[<] M.horizon) (𝓝 0) ∧
      ∃ τ : ℝ, 0 ≤ τ ∧ τ < M.horizon ∧
        (∀ t ∈ Ico 0 τ, payment M.players (q.price t) = 0) ∧
        (∀ t ∈ Ioc τ M.horizon, 0 < payment M.players (q.price t)) ∧
        (M.players.up < M.players.down →
          q.price τ = M.players.down ∧
          Tendsto q.price (𝓝[>] τ) (𝓝 M.players.down) ∧
          StrictAntiOn q.price (Icc τ M.horizon) ∧
          q.price M.horizon = max (M.players.down / 2) M.players.up ∧
          Tendsto q.price (𝓝[<] M.horizon)
            (𝓝 (max (M.players.down / 2) M.players.up))) ∧
        (M.players.down < M.players.up →
          ∀ t ∈ Icc τ M.horizon, q.price t = M.players.down) := by sorry

end FreePlayPremium.OptimalPolicies

