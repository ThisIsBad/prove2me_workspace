import Mathlib
import Definitions.Def_LawLocalComp_lawInputEnc
import Definitions.Def_LawLocalComp_IsListRep

namespace LawLocalComp

/-- **A parametrized law map computable in polynomial time.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), Theorem 1.1, p.2 ("They … are polynomial in input bits, 1/ε and logarithmic supplied
resources"); Lemmas 4.1–4.3, pp.6–7; Proposition 7.3, p.13.

`PolyLawMap params pad cls Φ`: one Turing machine, running in time polynomial in the input length,
maps the input `(p, ℓ)` (encoded by `lawInputEnc params pad`) to a list representing `Φ p X`, for
every parameter `p` and every list `ℓ` representing a law `X` in the class `cls`.

**Formalization Note.** Mathlib's `Turing.TM2ComputableInPolyTime` fixes a polynomial for all inputs.
The machine must be correct on every list representing the law (any order, repeated atoms), so it
computes a function of the law. Outputs are rational because the machine returns rationals. -/
def PolyLawMap {P : Type} (params : P → List ℚ) (pad : P → ℕ) (cls : Law → Prop)
    (Φ : P → Law → Law) : Prop :=
  ∃ f : P × List (ℚ × ℚ) → List (ℚ × ℚ),
    Nonempty (Turing.TM2ComputableInPolyTime (lawInputEnc params pad) encPairs f) ∧
      ∀ (p : P) (l : List (ℚ × ℚ)) (X : Law), cls X → IsListRep l X → IsListRep (f (p, l)) (Φ p X)

end LawLocalComp
