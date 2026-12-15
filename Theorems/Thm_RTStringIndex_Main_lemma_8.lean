import Mathlib
import Definitions.Def_RTStringIndex_Main_SuffixTree

set_option autoImplicit false

namespace RTStringIndex.Main

/-- **Lemma 8.** Kucherov, Nekrich, STOC 2027 submission #1543 (October 2026), p.18. "For
1 ≤ i ≤ j ≤ d: (a) if |LCP(S_i, L)| < i, then |LCP(S_j, L)| < j; (b) if |LCP(S_i, S)| < i, then
|LCP(S_j, S)| < j." p.18: "Let L denote the set of labels for all nodes with weight at least 2τ.
Let S denote the set of all suffixes in the main text T. Let A = a_1 a_2 ⋯ a_d denote the block of
prepended symbols; thus … S_i = A[d − i + 1..d] S_init."

**Formalization Note.** `L` is `heavyLabels` of the suffix tree of the main text `T` (strings over
`Chr`, so `S_i` is compared letter by letter), `S` is the set of nonempty suffixes of `T`. The main
text `T`, the text `S_init = X` and the threshold `τ` are arbitrary. -/
theorem lemma_8 (T X A : List ℕ) (τ : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hjd : j ≤ A.length) :
    (lcpSet ((Sk A X i).map (fun a => (a : Chr))) (heavyLabels (sufSet T) τ) < i →
      lcpSet ((Sk A X j).map (fun a => (a : Chr))) (heavyLabels (sufSet T) τ) < j) ∧
    (lcpSet (Sk A X i) (suffixes T) < i → lcpSet (Sk A X j) (suffixes T) < j) := by sorry

end RTStringIndex.Main

