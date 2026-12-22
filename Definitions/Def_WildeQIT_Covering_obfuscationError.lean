import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_WildeQIT_Packing_expectedState
import Definitions.Def_WildeQIT_Covering_fakeState

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Definition 17.2.3
(Obfuscation Error), eq. (17.10), p. 507, and its code version (17.76), p. 514.
-/

open Matrix

namespace WildeQIT.Covering

/-- **Obfuscation error** (Wilde, arXiv:1106.1445v8, Definition 17.2.3, eq. (17.10), p. 507, and
eq. (17.76), p. 514). For an ensemble `{p_X(x), σ_x}` and a fake ensemble given by codewords
`c : M → 𝒳`, `oe(C) = ‖σ(C) − σ‖₁`, the trace norm of the difference between the fake expected
density operator `σ(C)` and the expected density operator `σ`.

**Formalization Note.** `‖·‖₁` is the published `WildeQIT.traceNorm`, unhalved, as in (17.10).
The set version `oe(S)` of Definition 17.2.3 is the instance `M = S`, `c = Subtype.val`. -/
noncomputable def obfuscationError {𝒳 n M : Type} [Fintype 𝒳] [Fintype n] [DecidableEq n]
    [Fintype M] (p : FinDist 𝒳) (σ : 𝒳 → Matrix n n ℂ) (c : M → 𝒳) : ℝ :=
  traceNorm (fakeState σ c - WildeQIT.Packing.expectedState p σ)

end WildeQIT.Covering
