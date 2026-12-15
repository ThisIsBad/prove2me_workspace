import Mathlib.Analysis.Complex.Basic
import Definitions.Def_WildeQIT_FinDist
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Definition 16.2.1
(Ensemble), eq. (16.2), p. 487.
-/

open Matrix
open scoped ComplexOrder

namespace WildeQIT.Packing

/-- **Expected density operator of an ensemble** (Wilde, arXiv:1106.1445v8, Definition 16.2.1,
eq. (16.2), p. 487). For an ensemble `{p_X(x), σ_x}_{x ∈ 𝒳}` on a finite alphabet `𝒳`,
`σ ≡ ∑_{x ∈ 𝒳} p_X(x) σ_x`.

**Formalization Note.** The distribution `p_X` is the published `WildeQIT.FinDist`; the states
`σ_x` are a family of matrices on a finite-dimensional Hilbert space (basis indexed by `n`).
Statements that use this definition assume each `σ_x` is a density operator, as Definition 16.2.1
does. -/
noncomputable def expectedState {X n : Type} [Fintype X] (p : FinDist X)
    (σ : X → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ x, ((p.prob x : ℝ) : ℂ) • σ x

end WildeQIT.Packing
