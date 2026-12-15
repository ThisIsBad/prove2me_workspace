import Mathlib.Analysis.Complex.Basic
import Definitions.Def_WildeQIT_FinDist

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §16.4.1 (Code
Construction), eq. (16.17), p. 490.
-/

namespace WildeQIT.Packing

/-- **Probability of a random code** (Wilde, arXiv:1106.1445v8, eq. (16.17), p. 490). A code
`C = {c_m}_{m ∈ ℳ}` assigns a codeword `c_m ∈ 𝒳` to each message `m`. When the codewords are drawn
independently according to `p_X`, the code `C` has probability
`p(C) = ∏_{m ∈ ℳ} p_X(c_m)`.

**Formalization Note.** A code is a function `c : ι → X` from the finite message set `ι` to the
alphabet `X`; codewords need not be distinct. The expectation `E_C{f(C)}` over the random code is
the finite sum `∑_c codeProb p c * f c`. -/
noncomputable def codeProb {ι X : Type} [Fintype ι] [Fintype X] (p : FinDist X)
    (c : ι → X) : ℝ :=
  ∏ m, p.prob (c m)

end WildeQIT.Packing
