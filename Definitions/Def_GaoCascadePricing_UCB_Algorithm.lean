import Definitions.Def_GaoCascadePricing_UCB_Market
import Definitions.Def_GaoCascadePricing_UCB_History

open scoped BigOperators

namespace GaoCascadePricing.UCB

/-- Uncapped confidence radius; calendar time is n+1 for a length-n history. -/
noncomputable def radius (t m : ℕ) : ℝ := Real.sqrt (2 * Real.log t / m)

/-- The printed four bonuses, including the uncapped zeta radius. -/
noncomputable def bonus {J K n : ℕ} (h : History J K n) (p : Action J K)
    (j : Fin J) : ℝ :=
  min (radius (n + 1) (ne h j (p j))) 1 +
  min (radius (n + 1) (nc h j (p j))) 1 +
  (if j.val + 1 < J then min (radius (n + 1) (ng h j)) 1 else 0) +
  (if j.val + 1 < J then radius (n + 1) (nz h j) else 0)

noncomputable def weightedBonus {J K n : ℕ} (θ : Cascade J K)
    (h : History J K n) (p : Action J K) : ℝ :=
  ∑ j, reach θ p j * bonus h p j

noncomputable def objective {J K n : ℕ} (M : Market J K)
    (h : History J K n) (p : Action J K) : ℝ :=
  revenue M (estimate h) p + priceNorm M p * weightedBonus (estimate h) h p

/-- All resolutions of the printed algorithm: test freely before initialization;
afterwards randomize only over exact UCBOPT maximizers. The rule sees only public history. -/
def IsUCBCascade {J K : ℕ} (M : Market J K) (π : Policy J K) : Prop :=
  ∀ n (h : History J K n), Initialized h →
    ∀ p, (π n h) p ≠ 0 → ∀ q, objective M h q ≤ objective M h p

/-- First initialized calendar time of a path, possibly infinity. -/
noncomputable def initializationTime {J K : ℕ}
    (h : ℕ → Action J K × Observation J) : ENat := by
  classical
  exact ⨅ n : ℕ, if Initialized (fun i : Fin n => h i.val) then (n + 1 : ℕ) else ⊤

/-- Regret from period one, including every testing round. -/
noncomputable def regret {J K : ℕ} (M : Market J K) (θ : Cascade J K)
    (π : Policy J K) (T : ℕ) : ℝ :=
  ∑ h : History J K T, historyWeight θ π h *
    ∑ i, (optimalRevenue M θ - revenue M θ (h i).1)

end GaoCascadePricing.UCB
