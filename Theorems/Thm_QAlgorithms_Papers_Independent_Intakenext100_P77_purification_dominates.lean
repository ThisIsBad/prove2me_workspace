import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P77

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P77

open scoped BigOperators ComplexConjugate ComplexOrder

open QAlgorithms

-- The repair instruction authorizes imports of pinned accepted definitions.
-- These are definitions only; no imported paper theorem is used here.

open QAlgorithms.Papers.Independent.Dependency50.P47 (Law)

open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Information100.P39 (pushLaw)

open QAlgorithms.Papers.Independent.Support50.P16 (trivialMeasurement)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Section 3.2, PDF p.6: the error-labelled purification has exactly Eve's
mixed-state marginal and dominates its accessible information. Priors include
the uniform code/syndrome ensembles used later; no cloning operation is claimed. -/
theorem purification_dominates {n d : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin d × Qubits (n + n)) ℂ) (e0 : Fin d)
    (iT jT : Qubits n)
    (hpos : 0 < testProbability (coherentBitSymmetrize (attackProbes U e0)) iT jT (fun _ => false)) :
    let E := conditionedSymmetric U e0 iT jT
    (∀ i, traceRight (pureDensity (errorPurification E i)) = probeDensity E i) ∧
    ∀ p : Law (Qubits n),
      ensembleAccessibleInfo p.prob (probeDensity E) id ≤
        ensembleAccessibleInfo p.prob (fun i => pureDensity (errorPurification E i)) id := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P77

end

