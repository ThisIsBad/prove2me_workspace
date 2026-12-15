import Mathlib
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_TomamichelThesis_Smooth_Operators
import Definitions.Def_TomamichelThesis_Smooth_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-- **Lemma A.3**, arXiv:1203.2142v2, p. 154. Let `τ ∈ S≤(H_{XX′AB})` (grouped as `(XA)(X′B)`)
and let `ρ = Π_{XX′} τ Π_{XX′}` be the corresponding coherent classical state, with `ρ ≠ 0` so that
`ρ ∈ S≤` and its min-entropies are defined (Definition 4.1). Then
`H_min(XA|X′B)_τ ≤ H_min(XA|X′B)_ρ ≤ H_min(A|XX′B)_ρ`. -/
theorem lemma_A_3 {x a b : Type} [Fintype x] [Fintype a] [Fintype b]
    [DecidableEq x] [DecidableEq a] [DecidableEq b]
    (τ : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ) (hτ : TomamichelThesis.MinMax.IsSubnormalized τ)
    (hρ : coherentProj x a b * τ * coherentProj x a b ≠ 0) :
    TomamichelThesis.MinMax.Hmin τ ≤ TomamichelThesis.MinMax.Hmin (coherentProj x a b * τ * coherentProj x a b) ∧
      TomamichelThesis.MinMax.Hmin (coherentProj x a b * τ * coherentProj x a b) ≤
        TomamichelThesis.MinMax.Hmin (moveX (coherentProj x a b * τ * coherentProj x a b)) := by sorry

end TomamichelThesis.Smooth

