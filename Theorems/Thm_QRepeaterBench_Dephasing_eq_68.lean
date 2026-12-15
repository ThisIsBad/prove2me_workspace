import Mathlib
import Definitions.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal

namespace QRepeaterBench.Dephasing
theorem eq_68 {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) (hσ : QAlgorithms.IsDensityMatrix σ) (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℝ) (hσU : σ = U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) (hsupp : ∀ i, s i = 0 → (Uᴴ * ρ * U) i i = 0) : QAlgorithms.Papers.Independent.Information100.P54.relativeEntropyBits ρ σ = ENNReal.ofReal (-QAlgorithms.vnEntropy ρ - ∑ i, ((Uᴴ * ρ * U) i i).re * Real.logb 2 (s i)) := by sorry
end QRepeaterBench.Dephasing

