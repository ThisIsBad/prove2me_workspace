import Mathlib
import Definitions.Def_DHRUniq_IsSchmidtDecomp

namespace DHRUniq

/-- **Representative of `|Ψ_+(ℂ^d)⟩`** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, Definition 8, p. 7: "In an arbitrary bipartite
composite system, we shall refer to any wavefunction with the same Schmidt coefficients as
`|Ψ_+(ℂ^d)⟩` as a representative of `|Ψ_+(ℂ^d)⟩`"), for `d = 1, 2, …`: a wavefunction on `a × b`
with a Schmidt decomposition having exactly `d` coefficients, all equal to `1/d`.

**Formalization Note** `0 < d` excludes the zero vector at `d = 0`, so a representative is a
unit vector. The local spaces `a`, `b` are arbitrary (they must have at least `d` elements, by
orthonormality); the representative of `P_+(ℂ^d)` is `pureState ψ`. -/
def IsMaxEntRep {a b : Type} [Fintype a] [Fintype b] (d : ℕ) (ψ : a × b → ℂ) : Prop :=
  0 < d ∧ ∃ (e : Fin d → a → ℂ) (f : Fin d → b → ℂ),
    IsSchmidtDecomp ψ (fun _ => 1 / (d : ℝ)) e f

end DHRUniq
