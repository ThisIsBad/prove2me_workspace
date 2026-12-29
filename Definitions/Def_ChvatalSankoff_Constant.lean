import Mathlib
import Definitions.Def_TernarySync_Alphabet_EditDistance

set_option autoImplicit false

namespace ChvatalSankoff

/-- The expected length `E L_n` of a longest common subsequence of two independent uniformly random
strings of length `n` over `Σ = {0,1}` (Tomar, Certified upper bounds for the Chvátal–Sankoff
constant, hexagon:2611.00467v1, Section 1, p. 1): the average of `LCS(A, B)` over the `4^n` pairs
`(A, B)`.

**Formalization Note.** `Σ` is `Bool` (`false` is 0, `true` is 1). A string of length `n` is a
function `Fin n → Bool`, read as a list by `List.ofFn`. `LCS` is the published
`TernarySync.Alphabet.lcs`, the largest length of a common sublist. -/
noncomputable def expectedLCS (n : ℕ) : ℝ :=
  (∑ A : Fin n → Bool, ∑ B : Fin n → Bool,
    (TernarySync.Alphabet.lcs (List.ofFn A) (List.ofFn B) : ℝ)) / 4 ^ n

/-- The Chvátal–Sankoff constant `γ₂ = lim_{n → ∞} E L_n / n` for binary strings (Section 1, p. 1).

**Formalization Note.** `limUnder` returns an unspecified real when a limit does not exist. That
the limit exists, so that `gamma2` is the limit, is the separate statement
`ChvatalSankoff.gamma2_limit`. The term `n = 0` is `0 / 0 = 0` and does not affect the limit. -/
noncomputable def gamma2 : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => expectedLCS n / (n : ℝ))

end ChvatalSankoff
