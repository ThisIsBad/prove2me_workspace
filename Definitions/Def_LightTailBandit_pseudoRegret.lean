import Mathlib
import Definitions.Def_FoundationsRL_Bandits_pullCount
import Definitions.Def_LightTailBandit_reward

open FoundationsRL.Bandits

namespace LightTailBandit

/-- **The optimal mean `θ_* = max{θ_1, …, θ_K}`** (arXiv:2206.02969v6, §2, p.8).

**Formalization Note.** A supremum over the finite type `Fin K`; every item of the mission assumes
`K ≥ 2`, so it is attained. -/
noncomputable def θstar {K : ℕ} (θ : Fin K → ℝ) : ℝ := ⨆ k, θ k

/-- **The gap `Δ_k = θ_* − θ_k`** of arm `k` (arXiv:2206.02969v6, §2, p.8). -/
noncomputable def gap {K : ℕ} (θ : Fin K → ℝ) (k : Fin K) : ℝ := θstar θ - θ k

/-- **The empirical regret** `R̂(T) = θ_* · T − Σ_{t=1}^T (θ_{a_t} + ϵ_{t,a_t})`
(arXiv:2206.02969v6, §2, p.8), along one sample path (mean vector `θ`, noise row `e`, actions `h`).

**Formalization Note.** Lean rounds `0, …, T−1` are the paper's rounds `1, …, T`. -/
noncomputable def empiricalRegret {K : ℕ} (θ : Fin K → ℝ) (T : ℕ) (e : ℕ → Fin K → ℝ)
    (h : ℕ → Fin K) : ℝ :=
  θstar θ * T - ∑ t ∈ Finset.range T, reward θ e h t

/-- **The pseudo regret** `R(T) = Σ_{k=1}^K n_k Δ_k` (arXiv:2206.02969v6, §2, p.8), where
`n_k = pullCount h T k` is the number of pulls of arm `k` in rounds `0, …, T−1`. -/
noncomputable def pseudoRegret {K : ℕ} (θ : Fin K → ℝ) (T : ℕ) (h : ℕ → Fin K) : ℝ :=
  ∑ k, (pullCount h T k : ℝ) * gap θ k

/-- **The genuine noise** `N(T) = Σ_{t=1}^T ϵ_{t,a_t}` (arXiv:2206.02969v6, §2, p.8), along one
sample path (noise row `e`, actions `h`). -/
def genuineNoise {K : ℕ} (T : ℕ) (e : ℕ → Fin K → ℝ) (h : ℕ → Fin K) : ℝ :=
  ∑ t ∈ Finset.range T, e t (h t)

end LightTailBandit
