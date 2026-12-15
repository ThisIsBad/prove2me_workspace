import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P25

noncomputable section

open scoped ENNReal BigOperators

namespace QAlgorithms.Papers.Independent.Intakenext100.P25

open QAlgorithms.RealRegisters (Hilbert)

/-- Shirokov, arXiv:1810.10922v2, PDF p.17, Remark 2. Sublinear aggregate
mass forces every member to be infinitesimal and gives the stated square-root
bound. The converse is asserted only for a finite family. -/
theorem remark2_familyInfinitesimal {K : Type*} [Countable K]
    (G : EnergyObservable) (V : K → (G.root.domain →ₗ[ℂ] Hilbert ℕ))
    (hV : ∀ k : K, RelativelyBounded G (V k)) :
    (∀ (k : K) (E : ℝ), 0 < E →
      operatorEnergyNorm G (V k) E ≤ (familyEnergyMass G V E) ^ (1 / 2 : ℝ)) ∧
    (FamilySublinear G V → ∀ k : K, SqrtEnergyInfinitesimal G (V k)) ∧
    (Finite K → (∀ k : K, SqrtEnergyInfinitesimal G (V k)) → FamilySublinear G V) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P25

end

