import Definitions.Def_QAlgorithms_Papers_Independent_Renew46_P12

namespace QAlgorithms.Papers.Independent.Renew46.P12

noncomputable section

/-- Lemma 2, PDF p.2: exact synthesis of a normalized arithmetic reflection, with
one reusable clean workspace qubit. As in Theorem 2, kappa+1 repairs the printed
zero-exponent endpoint: even the reflection about a basis vector is not the identity.
No state-preparation unitary is assumed as a hypothesis. -/
theorem exactReflectionSynthesis :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ kappa : ℕ,
      ∀ phi : EuclideanSpace ℂ (Qubits n), IsState phi →
        (∀ i, HasDenominator (Real.sqrt 2) kappa (phi i)) →
      ∃ w : ℕ, w ≤ 1 ∧ ∃ c : Circuit htcxGateSet (n + w),
        ImplementsWithCleanAncillas c.unitary (householderReflection phi) ∧
        (c.size : ℝ) ≤ A * (2 : ℝ) ^ n * (n : ℝ) * ((kappa : ℝ) + 1) := by sorry

end

end QAlgorithms.Papers.Independent.Renew46.P12

