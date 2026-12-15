import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P48

namespace QAlgorithms.Papers.Independent.Intakethird100.P48

open scoped BigOperators TensorProduct

noncomputable section

/-- PDF p.3, marginal-independence observation and proof-used parity identity:
all output correlators are input correlators raised to n. Consequently equal
correlators imply equal original/output NL and the same strict distillability.
Scope is the presented parallel-XOR protocol only. -/
theorem parity_correlations (P Q : Behavior) (n : ℕ)
    (hP : IsBinaryNS P) (hQ : IsBinaryNS Q) :
    (∀ x y, binaryCorrelator (parallelOutputLaw (parityProtocol n) P) x y =
      (binaryCorrelator P x y) ^ n) ∧
    ((∀ x y, binaryCorrelator P x y = binaryCorrelator Q x y) →
      nonlocality P = nonlocality Q ∧
      nonlocality (parallelOutputLaw (parityProtocol n) P) =
        nonlocality (parallelOutputLaw (parityProtocol n) Q) ∧
      (StrictlyDistills (parityProtocol n) P ↔ StrictlyDistills (parityProtocol n) Q)) := by sorry

end

end QAlgorithms.Papers.Independent.Intakethird100.P48

