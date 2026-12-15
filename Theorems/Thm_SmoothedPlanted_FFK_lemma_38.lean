import Definitions.Def_SmoothedPlanted_FFK_Theta
import Definitions.Def_SmoothedPlanted_FFK_Incompatibility

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace SmoothedPlanted.FFK

theorem lemma_38 {n q : ℕ} (Y : CSP (Fin n) q) (k : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (M : Gram (Fin n × Fin q)) (hM : liftedFeasible (incompatibility Y) k Δ M) :
    mass M ≤ (k : ℝ) := by sorry

end SmoothedPlanted.FFK

