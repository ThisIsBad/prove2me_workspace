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

/-- Lemma 3.1, PDF p.6; Appendix D, pp.15--16: pairwise orthogonality, the
source's explicit 'i.e.' conclusion. Zero Fourier vectors remain permitted. -/
theorem fourier_orthogonal {n d : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin d × Qubits (n + n)) ℂ) (e0 : Fin d)
    (iT jT : Qubits n)
    (hpos : 0 < testProbability (coherentBitSymmetrize (attackProbes U e0)) iT jT (fun _ => false))
    (k l : Qubits n) (hkl : k ≠ l) :
    inner ℂ (probeFourierComponent (conditionedSymmetric U e0 iT jT) k)
      (probeFourierComponent (conditionedSymmetric U e0 iT jT) l) = 0 := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P77

end

