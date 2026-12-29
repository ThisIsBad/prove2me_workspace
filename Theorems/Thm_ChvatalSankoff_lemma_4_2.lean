import Mathlib
import Definitions.Def_ChvatalSankoff_Certificate

set_option autoImplicit false

namespace ChvatalSankoff

/-- **Lemma 4.2** (Tomar, Certified upper bounds for the Chvátal–Sankoff constant, hexagon:2611.00467v1, p. 6). Let `S_red` be a set of reduced states that contains `q_0` and is closed
under the accepted transitions of `δ_red`, and let `v : S_red → (0, ∞)` satisfy (4.1) with `δ_red` in
place of `δ`. Then `S = S_red ∪ {q̄ : q ∈ S_red}` and `v(q̄) = v(q)` satisfy the hypotheses of
Theorem 4.1 with the same `λ`.

**Formalization Note.** The extension of `v` to `S` is a function `v'` that agrees with `v` on
`S_red` and has `v'(q̄) = v(q)` for `q ∈ S_red`. The first conjunct says that such an extension
exists (it is well defined), the second that every such extension satisfies the hypotheses on `S`,
`v`, `λ` of Theorem 4.1. The ranges `0 < z < 1/2` and `0 < λ < 1` concern only `z` and `λ`, which do
not change, and are not needed here. -/
theorem lemma_4_2 (h : ℕ) (hh : 2 ≤ h) (z lam : ℝ) (Sred : Set (State h)) (v : State h → ℝ)
    (hred : ∀ q ∈ Sred, q.IsReduced) (hS : IsCertificate deltaRed z lam Sred v) :
    (∃ v' : State h → ℝ, ∀ q ∈ Sred, v' q = v q ∧ v' q.compl = v q) ∧
    (∀ v' : State h → ℝ, (∀ q ∈ Sred, v' q = v q ∧ v' q.compl = v q) →
      IsCertificate delta z lam (Sred ∪ State.compl '' Sred) v') := by sorry

end ChvatalSankoff

