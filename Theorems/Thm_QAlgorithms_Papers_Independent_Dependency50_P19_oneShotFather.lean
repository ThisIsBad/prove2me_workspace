import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Dependency50.P19

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Section V, PDF p.10, Eqs.(31)–(32): one-use entanglement transmission.
The state determining the two purities is constructed from N and W1. -/
theorem oneShotFather {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]
    [Nonempty A] [Nonempty B] [Nonempty E]
    (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (N : Matrix (B × E) A ℂ) (hN : IsIso N)
    (W1 : Matrix A (Fin k × Fin m) ℂ) (hW1 : IsIso W1) :
    ∃ W2 : Matrix A (Fin k × Fin m) ℂ, IsIso W2 ∧
    ∃ T : Matrix.unitaryGroup (Fin k × Fin m) ℂ, W2 = W1 * (T : Matrix _ _ ℂ) ∧
    ∃ V : Matrix ((((Fin k × Fin m) × B)) × Fin k) (Fin m × B) ℂ,
      IsIso V ∧
      traceNorm (fatherOneShotOutput N W2 V - fatherOneShotTarget k
        (fatherResidual k m (fatherSource k m N W1))) ≤
      2 * Real.rpow
        ((2 * ((k*m : ℕ) : ℝ) * Fintype.card E / (m : ℝ)^2) *
          (purity (traceRight (traceLeft (fatherSource k m N W1))) +
           (2 / ((k*m : ℕ) : ℝ)) *
             purity (traceLeft (traceLeft (fatherSource k m N W1))))) (1/4 : ℝ) := by sorry

end QAlgorithms.Papers.Independent.Dependency50.P19

end

