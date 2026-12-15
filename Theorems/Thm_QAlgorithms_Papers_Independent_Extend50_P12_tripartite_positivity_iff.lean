import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P12

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Extend50.P12

attribute [local instance] Classical.propDecidable

/-- Proposition 4, PDF p.6, Eqs.(29)-(33) on pp.5-6, and Table I caption p.13.
Both equivalences are retained. For g_S the partition is 1|2|3, as its proof
and the table specify. S is proper but can be empty. -/
theorem tripartite_positivity_iff
    (d : ℕ) (hd : 0 < d) (rho : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ) (hrho : WernerDensity rho)
    (S : Finset (Fin 3)) (hS : S ≠ Finset.univ) :
    (PositiveMap (productInputContraction (r := 1) (m := 2) (transposeRegisterSet S rho)) ↔
      InputOutputBlockPositive (r := 1) (m := 2) (transposeRegisterSet S rho)) ∧
    (PositiveMap (productInputContraction (r := 2) (m := 1) (transposeRegisterSet S rho)) ↔
      InputOutputBlockPositive (r := 2) (m := 1) (transposeRegisterSet S rho)) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P12

end

