import Mathlib
import Definitions.Def_CascadeCC_Analysis

namespace CascadeCC

variable {J : ℕ}

/-- p.ec11, in the proof of Lemma EC.3 (SSRN abstract_id=3362921): the sum over the periods of
E[(δ^v_tj)²] is O(log k), in the explicit form ∑_{t ≤ N} E[(δ^v_tj)²] ≤ 1 + log N.

**Formalization Note** The expectation is under the law of the Cascade Correction policy. The range is
t = 1, …, N (t = s + 1), which contains the printed range 2, …, k − 1 of nonnegative terms. No hypothesis
on `a` or `Y` is needed, since the applied rates lie in [0, u]. -/
theorem second_moment_sum (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (hN : 1 ≤ N) (Y : Fin J → ℕ)
    (j : Fin J) :
    ∑ s ∈ Finset.range N, ccExpect M N Y a (fun ω => (delta M N Y a ω s j) ^ 2) ≤
      1 + Real.log N := by sorry

end CascadeCC

