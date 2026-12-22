import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.Def_DuanEP_Pure_pureKernel

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
open QAlgorithms.Papers.Independent.Frontier18.P01

namespace DuanEP.Pure

/-- The pure bipartite state with coefficients `ψ : I × J → ℂ` is maximally entangled in a Hilbert
space of finite dimension `d` (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, p. 2: "a two-party maximally entangled state", "a useful
maximally entangled state in some finite Hilbert space"): `d ≥ 1` and its `I`-marginal
`Tr_J |ψ⟩⟨ψ|` equals `(1/d) ∑_{k<d} |u_k⟩⟨u_k|` for some orthonormal family `u_0,…,u_{d−1}` in
`ℓ²(I)`, i.e. `1/d` times the projection onto a `d`-dimensional subspace.

**Formalization Note** The definition is basis-free: the `u_k` are arbitrary orthonormal vectors
of the platform's `QAlgorithms.RealRegisters.Hilbert I = ℓ²(I)`, and `|u⟩⟨u|` is the platform's
`rankOne`. The condition `0 < d` excludes the vacuous `d = 0` (zero marginal). -/
def IsMaximallyEntangled {I J : Type} (ψ : I × J → ℂ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ u : Fin d → Hilbert I, Orthonormal ℂ u ∧
    traceSecond (pureKernel ψ) = fun a a' => (d : ℂ)⁻¹ * ∑ k, rankOne (u k) a a'

end DuanEP.Pure
