import Mathlib

namespace StochAutoreg

/-- The last generated token `Z_M` of a trajectory `z : Fin M → Bool`.
Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, §1.1, p.2.

**Formalization Note.** The paper has `M ≥ 1`. For `M = 0` there is no last token and the value is
`false`; every statement about `lastToken` assumes `1 ≤ M`. -/
def lastToken {M : ℕ} (z : Fin M → Bool) : Bool :=
  if h : 0 < M then z ⟨M - 1, Nat.sub_lt h Nat.one_pos⟩ else false

end StochAutoreg
