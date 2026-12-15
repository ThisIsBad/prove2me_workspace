import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P12

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Extend50.P12

attribute [local instance] Classical.propDecidable

/-- Example 3 and all twelve Table I evaluations, PDF pp.5,13, plus the four
input-transpose relations below Eq.(B5). The coefficients define rho physically;
PSD and trace one are the section's state premise. Both orientations of the
labelled cycles use exactly Eq.(2); the table's alpha_5 contribution to g_3
is A^T B^T, as verified by the kernel |k i k><i j j|. -/
theorem tableI_all_evaluations (d : ℕ) (hd : 0 < d) (a : Fin 6 → ℂ)
    (hpositive : (permutationExpansion d a).PosSemidef)
    (htrace : Matrix.trace (permutationExpansion d a) = 1) :
    let rho := permutationExpansion d a
    (∀ s : Fin 6, ∀ A : LocalMatrix d,
      tripartiteF rho (tableSubsets s) A = tableF a A s) ∧
    (∀ s : Fin 6, ∀ A B : LocalMatrix d,
      tripartiteG rho (tableSubsets s) A B = tableG a A B s) ∧
    (∀ A : LocalMatrix d,
      tripartiteF rho {2} A.transpose = tripartiteF rho {0, 2} A ∧
      tripartiteF rho {1} A.transpose = tripartiteF rho {0, 1} A) ∧
    (∀ A B : LocalMatrix d,
      tripartiteG rho {0, 2} A.transpose B.transpose = tripartiteG rho {1, 2} A B ∧
      tripartiteG rho {0} A.transpose B.transpose = tripartiteG rho {1} A B) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P12

end

