import Definitions.Def_CandesTao_CompletionI_AdmissiblePair
import Mathlib.Data.Real.Basic

namespace CandesTao.CompletionI

/-- Candès–Tao, Lemma 5.2 (Pair Counting): there is an absolute constant `C > 0` such that
for all `j, k, q ≥ 0` the number of strongly admissible pairs `(s, t)` indexed by
`[j] × {0,1} × {0,…,k}` with `|Q'| = q` is at most `(C j (k+1))^(2j(k+1)+q)`
(the paper's `O(j(k+1))^{2j(k+1)+q}`, with `O(M)^M := (CM)^M`, Section I-H). -/
theorem pair_counting :
    ∃ C : ℝ, 0 < C ∧
      ∀ j k q : ℕ,
        (strongPairCount j k q : ℝ) ≤
          (C * ((j : ℝ) * ((k : ℝ) + 1))) ^ (2 * j * (k + 1) + q) := by sorry

end CandesTao.CompletionI

