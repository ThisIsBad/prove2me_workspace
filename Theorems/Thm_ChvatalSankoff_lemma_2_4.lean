import Mathlib
import Definitions.Def_ChvatalSankoff_Traceback

set_option autoImplicit false

namespace ChvatalSankoff

/-- **Lemma 2.4** (Tomar, Certified upper bounds for the Chvátal–Sankoff constant, hexagon:2611.00467v1, p. 3). For strings `U, V` and `c ∈ Σ`, `LCS(cU, cV) = 1 + LCS(U, V)`.
Consequently, for `A, B ∈ Σ^n` and `A* = 0^h A`, `B* = 0^h B` with table `L*`,
`L*(h + i, h + j) = h + L(i, j)` for `0 ≤ i, j ≤ n`, and `L*(r, s) = min {r, s}` whenever
`min {r, s} ≤ h`.

**Formalization Note.** `h` is any natural number. The cells `(r, s)` of `L*` satisfy
`0 ≤ r, s ≤ h + n`. -/
theorem lemma_2_4 :
    (∀ (U V : List Bool) (c : Bool),
      TernarySync.Alphabet.lcs (c :: U) (c :: V) = 1 + TernarySync.Alphabet.lcs U V) ∧
    (∀ (h n : ℕ) (A B : List Bool), A.length = n → B.length = n →
      (∀ i j : ℕ, i ≤ n → j ≤ n →
        lcsTable (List.replicate h false ++ A) (List.replicate h false ++ B) (h + i) (h + j) =
          h + lcsTable A B i j) ∧
      (∀ r s : ℕ, r ≤ h + n → s ≤ h + n → min r s ≤ h →
        lcsTable (List.replicate h false ++ A) (List.replicate h false ++ B) r s = min r s)) := by sorry

end ChvatalSankoff

