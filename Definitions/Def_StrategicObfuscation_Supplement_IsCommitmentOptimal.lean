import Mathlib
import Definitions.Def_StrategicObfuscation_sponsorPayoff

open Set

namespace StrategicObfuscation.Supplement

/-- **An optimal funding probability under ex-ante commitment, problem (20).**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Online Appendix C, eq. (20), p.viii (PDF p.39): the sponsor commits to `α` before reading the
report and maximizes
`uS(α) ≡ pπ(σ, 0)(V − c) + α[p(1 − π(σ, 0))(V − c) − (1 − p)(1 − π(σ, e(α, σ, g)))c]`.

`α` is optimal when `α ∈ [0, 1]` and `uS(a) ≤ uS(α)` for every `a ∈ [0, 1]`, where `uS(a)` is the
published `sponsorPayoff` at funding probability `a` and effort `e(a, σ)`.

**Formalization Note** The effort responds to the committed probability through the effort selection
`E` (one selection per `g`, as in the base mission). This is membership in the argmax of (20); it does
not assert that a maximizer exists. -/
def IsCommitmentOptimal (π : ℝ → ℝ → ℝ) (V c p : ℝ) (E : ℝ → ℝ → ℝ) (σ α : ℝ) : Prop :=
  α ∈ Icc (0 : ℝ) 1 ∧
    ∀ a ∈ Icc (0 : ℝ) 1, sponsorPayoff π V c p σ a (E a σ) ≤ sponsorPayoff π V c p σ α (E α σ)

end StrategicObfuscation.Supplement
