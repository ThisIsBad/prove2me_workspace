import Mathlib

open scoped BigOperators

namespace StructBandit

open Classical in
/-- **The information distance** `I(M′, M)` (arXiv:2007.07302v3, Eq. (5), p.11):
`I(M′,M) := ∑_{r∈R} [M′(r) log(M′(r)/M(r)) − M′(r) + M(r)]` if `M′ ≪ M`, and `+∞` otherwise, where
`M′ ≪ M` means `M(r) = 0 ⟹ M′(r) = 0` for all `r`. On probability vectors it is the Kullback–Leibler
divergence.

**Formalization Note.** The value is an extended real (`⊤` = `+∞`). In the finite branch every term
with `M′(r) = 0` is `0 · log(·) − 0 + M(r) = M(r)`, the usual convention `0 log 0 = 0`, and every term with
`M(r) = 0` has `M′(r) = 0` and is `0`; so Lean's `Real.log 0 = 0` and `x / 0 = 0` decide no case. The
page prints a stray bracket ("…+M(r)]"). -/
noncomputable def infoDist {α : Type*} [Fintype α] (M' M : α → ℝ) : EReal :=
  if ∀ r, M r = 0 → M' r = 0 then
    ((∑ r, (M' r * Real.log (M' r / M r) - M' r + M r) : ℝ) : EReal)
  else ⊤

end StructBandit
