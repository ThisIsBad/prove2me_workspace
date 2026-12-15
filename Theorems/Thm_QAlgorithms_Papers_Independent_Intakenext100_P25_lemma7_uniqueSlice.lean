import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P25

noncomputable section

open scoped ENNReal BigOperators

namespace QAlgorithms.Papers.Independent.Intakenext100.P25

open QAlgorithms.RealRegisters (Hilbert)

/-- Shirokov, arXiv:1810.10922v2, PDF p.18, Lemma 7, equation (46).
The unique slice is chosen before the energy and satisfies the norm bound for
every E>0. Equality is equality on D(sqrt(G)); the environment is arbitrary
separable, including finite dimensional spaces. -/
theorem lemma7_uniqueSlice {K : Type*} [Countable K]
    (G : EnergyObservable) (V : G.root.domain →ₗ[ℂ] Hilbert (ℕ × K))
    (hV : RelativelyBounded G V) (tau : Hilbert K) (htau : ‖tau‖ = 1) :
    ∃! W : G.root.domain →ₗ[ℂ] Hilbert ℕ,
      RelativelyBounded G W ∧
      (∀ E : ℝ, 0 < E → operatorEnergyNorm G W E ≤ operatorEnergyNorm G V E) ∧
      (∀ (x : G.root.domain) (psi : Hilbert ℕ),
        tensorBra psi tau (V x) = inner ℂ psi (W x)) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P25

end

