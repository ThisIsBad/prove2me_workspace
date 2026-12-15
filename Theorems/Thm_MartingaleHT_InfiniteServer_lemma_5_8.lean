import Mathlib
import Definitions.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.Def_ManyServerQED_Scheduling_Model
import Definitions.Def_ErlangA_Diffusion_SDE
import Definitions.Def_ErlangA_Diffusion_Queue
import Definitions.Def_MartingaleHT_InfiniteServer_Model
import Definitions.Def_MartingaleHT_InfiniteServer_Toolkit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MartingaleHT.InfiniteServer

open BellWilliams2001.ThresholdPolicy ManyServerQED.Scheduling ErlangA.Diffusion

/-- **Lemma 5.8** (SB criterion for square-integrable martingales, p. 238), with the
hypothesis `Mₙ(0) = 0` that its proof (Lenglart–Rebolledo) needs. For each `n ≥ 1` let `Mₙ` be a
square-integrable martingale with paths in `D`, `Mₙ(0) = 0` a.s., with respect to its own
filtration `𝓖ₙ`, with predictable quadratic variation `⟨Mₙ⟩ = Vₙ`. If `(Vₙ(T))` is
stochastically bounded in `ℝ` for each `T > 0`, then `(Mₙ)` is stochastically bounded in `D`. -/
theorem lemma_5_8 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓖 : ℕ → ℝ≥0 → MeasurableSpace Ω) (M V : ℕ → ℝ≥0 → Ω → ℝ)
    (hPQV : ∀ n : ℕ, 1 ≤ n → IsPQV (𝓖 n) P (M n) (V n))
    (hcad : ∀ n : ℕ, 1 ≤ n → ∀ ω, IsCadlag (fun t : ℝ => M n t.toNNReal ω))
    (hM0 : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, M n 0 ω = 0)
    (hV : ∀ T : ℝ, 0 < T → IsSBReal P (fun n ω => V n T.toNNReal ω)) :
    IsSBD P (fun n ω (t : ℝ) (_ : Fin 1) => M n t.toNNReal ω) := by sorry

end MartingaleHT.InfiniteServer

