import Mathlib

set_option autoImplicit false

namespace MixedORAM.PublicRead

/-- The **success probability of a one-message random-access code** (Ciszewski, Ragnoli, *Access
Cost Tradeoffs in Mixed-Mode Oblivious RAM*, STOC 2027 submission (manuscript sha256 a4f849fd…),
Lemma A.2, p. 14): side information `Z` has law `μ`; independently, `X₁, …, X_k` are independent
uniform `w`-bit words (a uniform `X : Fin k → BitVec w`) and `J` is uniform on `Fin k` (the paper's
`[k]`). The encoder sends the `β`-bit message `enc X Z`, which does not depend on `J`; the decoder
outputs `dec (enc X Z) Z J`. The value is `Pr[dec (enc X Z) Z J = X_J]`.

Encoder and decoder are functions of their inputs: any private randomness of either party can be
made part of `Z`, which only gives the decoder more information. -/
noncomputable def raeSuccess {ζ : Type} (k w β : ℕ) [NeZero k] (μ : PMF ζ)
    (enc : (Fin k → BitVec w) → ζ → BitVec β) (dec : BitVec β → ζ → Fin k → BitVec w) :
    ENNReal :=
  (μ.bind fun z =>
    (PMF.uniformOfFintype (Fin k → BitVec w)).bind fun X =>
      (PMF.uniformOfFintype (Fin k)).map fun J => decide (dec (enc X z) z J = X J)) true

end MixedORAM.PublicRead
