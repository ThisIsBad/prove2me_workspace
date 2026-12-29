import Mathlib
import Definitions.Def_NKtLB_Machine

namespace NKtLB.Supplement

/-- **`FewEXP`** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §1.2.2, p.9): "Recall that FewEXP is the set of languages in NEXP where each
positive instance admits at most `2^{poly(n)}` witnesses." There are `k`, `c` and a verifier `M` such
that, with witness length `g = 2^{|x|^k}` and time `c·g + c`: `x ∈ L` iff some `w ∈ {0,1}^g` makes `M`
(input `x`, guess `w`) halt within `c·g + c` steps with output `1`; and for every `x` at most
`2^{c·|x|^k + c}` strings `w ∈ {0,1}^g` are accepted.

**Formalization Note.** Witnesses have length exactly `2^{|x|^k}` (the paper's Claim 76, p.48:
"assume each witness has length exactly `2^{ℓ^α}`"). -/
def FewEXP : Set (Set (List Bool)) :=
  {L | ∃ (M : Machine) (k c : ℕ), ∀ x : List Bool,
    (x ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ (x.length ^ k) ∧
      M.HaltsWith ∅ ⟨x, [], w, []⟩ (c * 2 ^ (x.length ^ k) + c) [Sym.one]) ∧
    Set.ncard {w : List Bool | w.length = 2 ^ (x.length ^ k) ∧
      M.HaltsWith ∅ ⟨x, [], w, []⟩ (c * 2 ^ (x.length ^ k) + c) [Sym.one]} ≤ 2 ^ (c * x.length ^ k + c)}

end NKtLB.Supplement
