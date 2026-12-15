import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P35

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P35

open scoped BigOperators

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.27--28, Lemma 3, (121): concurrent total rounding, N=sum_i N_i.
Printed proof (128) says worst; the statement (121), objective (122), and estimate
(127) all say total. We state the lemma's total objective without using (128). -/
theorem total_concurrent_rounding {n e r : ℕ} (G : EdgeGraph n (Fin e))
    (hSimple : IsSimple G) (hr : 0 < r) (s t : Fin r → Fin n)
    (hst : ∀ i, s i ≠ t i) (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (c : Fin e → ℝ) (hc : ∀ a, 0 ≤ c a) :
    ∃ P : Packing G (roundedCopies c m k (sumPathCount G s t)) s t,
      ((m * k * sumPathCount G s t : ℕ) : ℝ) *
        (totalValue G c s t - 1 / (k : ℝ)) ≤ ∑ i, (P.count i : ℝ) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P35

end

