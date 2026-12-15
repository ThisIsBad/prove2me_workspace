import Mathlib
import Definitions.Def_DataValidation_Supplement_Algorithms

set_option autoImplicit false

namespace DataValidation.Supplement

/-- **Theorem 5** (Tinguely--van der Heijden, *Approximation and Hardness for the Data
Validation Problem*, arXiv:2611.06773, sha256 6595f819..., p.3 (PDF p.4), proof pp.10--11
(PDF pp.11--12)). On every deterministic acyclic tournament with positive probing costs, a uniform
encoded algorithm returns an obtainable probing set within budget whose weight is maximum among
all such sets. Its running time is `2^{O(T log T)} n^{O(1)}`.

**Formalization Note.** `IsTournament`, together with validity, is exactly a total-order DAG.
The output is a feasible probing set, not merely a witness that an optimum exists. The constants
`C,d` are absolute and precede the instance. `log` is base two; `T+1` and `n+1` totalize the bound
at small inputs without changing its asymptotic class. The paper's stray `i,j ∈ [m]` is read as
`i,j ∈ [n]`, matching its displayed vertex order. -/
theorem theorem_5 :
    ∃ (A : SetAlgorithm) (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ I, I.IsValid → 0 < I.T → IsTournament I →
        (∀ e ∈ I.E, I.p e = 1 ∧ 0 < I.τ e) →
        FeasibleSet I (A.run I) ∧
          (∀ R : Finset I.Edge, FeasibleSet I R →
            setWeight I R ≤ setWeight I (A.run I)) ∧
          A.time I ≤ Nat.ceil
            (C * (2 : ℝ) ^ (C * I.T * Real.logb 2 (I.T + 1)) * (I.n + 1) ^ d) := by sorry

end DataValidation.Supplement

