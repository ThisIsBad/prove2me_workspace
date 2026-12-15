import Mathlib
import Definitions.Def_DataValidation_Supplement_Algorithms

set_option autoImplicit false

namespace DataValidation.Supplement

/-- **Theorem 4** (Tinguely--van der Heijden, *Approximation and Hardness for the Data
Validation Problem*, arXiv:2611.06773, sha256 6595f819..., p.2 (PDF p.3), algorithm and proof
pp.9--10 (PDF pp.10--11)). There is a uniform encoded algorithm for every DAG instance with valid
encoded probabilities, including instances with zero probing costs, with approximation factor
`2T / pmin^T` and running time `O(m^2 n)`.

**Formalization Note.** `pmin` is the minimum nonzero success probability, totalized to `1` when
all probabilities are zero; in that branch the optimal value is zero. Thus no positive-edge
hypothesis is added. The output contract is stated for the profit-comparison version analyzed in
the proof, correcting the algorithm prose's cost-comparison typo. The proof printed on p.10 uses
unit-lower-bounded costs in two inequalities although the theorem permits `τ_e = 0`; the theorem
statement retains the paper's full arbitrary-cost domain, leaving the repaired free-probe analysis
to the proof. `IsDAGValid` also retains the paper's explicit remark that the algorithm does
not require transitivity. The additive `+1` totalizes the asymptotic step bound at `m=0`. -/
theorem theorem_4 :
    ∃ (A : PolicyAlgorithm) (C : ℕ), 0 < C ∧
      IsPolicyApproximationOn A
        (fun I => 2 * (I.T : ℝ) / (pmin I) ^ I.T) IsDAGValid ∧
      ∀ I, IsDAGValid I → 0 < I.T →
        A.time I ≤ C * (I.E.card ^ 2 * I.n + 1) := by sorry

end DataValidation.Supplement

