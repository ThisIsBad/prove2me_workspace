import Definitions.Def_QAlgorithms_Papers_Independent_Support21_P06

noncomputable section

namespace QAlgorithms.Papers.Independent.Support21.P06

open scoped BigOperators

open QAlgorithms.Papers.Independent.Renew46.P26 (Adjacent nextPosition)

attribute [local instance] Classical.propDecidable

/-- Proposition 3.6, PDF p.10. The expression is an equality in the actual
finite Hecke quotient. Reduced expressions are arbitrary; no normalizing
factor is inserted. The natural subtraction is bounded since the longest
permutation has maximal length. The q=1 historical attribution is not used. -/
theorem longestIntertwiner
    (n : ℕ) (hn : 0 < n) (q : ℂ) (hq : GenericParameter q)
    (a : ℂ) (ha : a ≠ 0) (r : ReducedExpressions n) :
    WordDefined (r (Fin.revPerm : Equiv.Perm (Fin n))).val (progressionWeight q a) ∧
    tauEvaluatedWord q (r (Fin.revPerm : Equiv.Perm (Fin n))).val
      (progressionWeight q a) =
      ∑ w : Equiv.Perm (Fin n),
        ((-q) ^ (n.choose 2 - permLength w)) • heckeWord q (r w).val := by sorry

end QAlgorithms.Papers.Independent.Support21.P06

end

