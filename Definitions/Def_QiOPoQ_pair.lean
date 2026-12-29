import Mathlib
import Definitions.Def_QAlgorithms_ClassicalStringComputability
import Definitions.Def_QAdvFew_PoQOracle_tup

set_option autoImplicit false

namespace QiOPoQ

open QAlgorithms.Complexity QAdvFew.PoQOracle

/-- The pair `(a, b)` of two strings, the published tuple code `tup [a, b]`. Gheorghiu, Gupte,
Havlíček, Liu, *Verifiable Quantum Advantage and Computation via Quantum Circuit Obfuscation*,
arXiv:2609.40289 (sha256 fe2f9210…). The paper writes algorithms on tuples such as `(1^λ, C)`,
`(1^λ, r, chall, resp)` and `chall = (Ĉ_1, …, Ĉ_t, y)` (§3.2–3.3, pp.14–15; Figure 6, p.21) without
fixing a bit layout. E.g. `Obf(1^λ, C)` is run on `pair (unary λ) (encCirc C)` and a probabilistic
algorithm on input `x` with coins `r` is run on `pair x r`.

**Formalization Note.** One fixed, injective code is used everywhere: `QAdvFew.PoQOracle.tup`,
also for `chall`, for the list of circuits a quantum algorithm generates, and for the inputs of
Verify and PublicVerify. The published `QAlgorithms.Complexity.encStr` is not used: it is not
injective. -/
def pair (a b : Str) : Str := tup [a, b]

open Classical in
/-- Parsing of `tup`: `untuple s = some l` when `s = tup l`, and `none` when `s` is not a tuple
code. **Formalization Note.** `tup` is injective, so the list chosen is the unique one. -/
noncomputable def untuple (s : Str) : Option (List Str) :=
  if h : ∃ l, tup l = s then some h.choose else none

/-- A bit as a one-letter string; a decision algorithm outputs `[true]` (accept, "= 1") or
`[false]`. -/
def bitStr (b : Bool) : Str := [b]

end QiOPoQ
