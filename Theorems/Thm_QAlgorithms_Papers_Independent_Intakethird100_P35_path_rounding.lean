import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P35

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P35

open scoped BigOperators

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.20, Lemma 1, (57): actual edge-disjoint paths in floor(mkNc).
The source's positive integers m,k are explicit; N is the number of ALL simple
s-to-t paths. Capacities are quantified after m,k and may depend on them. -/
theorem path_rounding {n e : ℕ} (G : EdgeGraph n (Fin e))
    (hSimple : IsSimple G) (s t : Fin n) (hst : s ≠ t)
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (c : Fin e → ℝ) (hc : ∀ a, 0 ≤ c a) :
    ∃ P : Packing G (roundedCopies c m k (pathCount G s t))
      (fun _ : Fin 1 => s) (fun _ : Fin 1 => t),
      ((m * k * pathCount G s t : ℕ) : ℝ) *
        (singlePairFlowValue G c s t - 1 / (k : ℝ)) ≤ (P.count 0 : ℝ) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P35

end

