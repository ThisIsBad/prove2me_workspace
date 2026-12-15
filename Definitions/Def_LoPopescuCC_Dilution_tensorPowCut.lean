import Mathlib
import Definitions.Def_WildeQIT_EntManip_tensorPowVec

namespace LoPopescuCC.Dilution

/-- **`ψ^N` across the cut Alice : Bob** (Lo, Popescu, *The classical communication cost of
entanglement manipulation*, arXiv:quant-ph/9902045v2, Theorem, pp. 4–5, Eq. (9)): the `N`-fold
tensor power of a bipartite vector `ψ ∈ H_A ⊗ H_B`, as a vector of `H_A^{⊗N} ⊗ H_B^{⊗N}`, with
amplitudes `ψ^N(u, v) = ∏_j ψ(u_j, v_j)`.

**Formalization Note** The amplitudes are the published `WildeQIT.EntManip.tensorPowVec`, repackaged
as a vector of `EuclideanSpace`. Alice's `N` factors are grouped in `Fin N → a` and Bob's in
`Fin N → b`, so Schmidt data of `ψ^N` are taken across the cut `A^N : B^N`. The published
`QAlgorithms.tensorPow`, indexed by `Fin N → a × b`, does not split by party. -/
noncomputable def tensorPowCut {a b : Type} (ψ : EuclideanSpace ℂ (a × b)) (N : ℕ) :
    EuclideanSpace ℂ ((Fin N → a) × (Fin N → b)) :=
  WithLp.toLp 2 (WildeQIT.EntManip.tensorPowVec (fun z => ψ z) N)

end LoPopescuCC.Dilution
