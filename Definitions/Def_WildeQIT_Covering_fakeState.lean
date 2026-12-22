import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Definition 17.2.2
(Fake Ensemble), eq. (17.9), p. 506, and the code version, eq. (17.65), p. 513.
-/

open Matrix

namespace WildeQIT.Covering

/-- **Fake expected density operator** (Wilde, arXiv:1106.1445v8, Definition 17.2.2, eq. (17.9),
p. 506, and eq. (17.65), p. 513). A fake ensemble `{1/|M|, σ_{c_m}}_{m ∈ M}` picks the states
`σ_{c_m}` of the true ensemble at the codewords `c_m ∈ 𝒳`, `m ∈ M`, with the uniform distribution
on `M`. Its fake expected density operator is
`σ(C) ≡ (1/|M|) ∑_{m ∈ M} σ_{c_m}`.

**Formalization Note.** The fake ensemble is indexed by a finite type `M` through a codeword map
`c : M → 𝒳`, so that codewords may repeat, as in the random code of (17.65). The set version of
(17.9), `σ(S) = (1/|S|) ∑_{s ∈ S} σ_s` for `S ⊆ 𝒳`, is the instance `M = S`, `c = Subtype.val`.
Lean's `(0 : ℂ)⁻¹ = 0` gives the value `0` when `M` is empty, a case the book does not consider. -/
noncomputable def fakeState {𝒳 n M : Type} [Fintype M] (σ : 𝒳 → Matrix n n ℂ)
    (c : M → 𝒳) : Matrix n n ℂ :=
  ((Fintype.card M : ℂ))⁻¹ • ∑ m, σ (c m)

end WildeQIT.Covering
