import Mathlib

namespace DHRUniq

/-- **Wavefunction.** A unit vector of a finite-dimensional Hilbert space `ℂ^ι` (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, §2,
p. 3: "For a wavefunction `|ψ⟩ ∈ H` the corresponding state will be denoted by
`P_ψ ≡ |ψ⟩⟨ψ|`"; a state has trace one, so a wavefunction has norm one).

**Formalization Note** A vector is a function `ι → ℂ` on a finite type; a bipartite wavefunction
has `ι = a × b`. Every condition of the mission assumes this predicate explicitly, because the
published `ObliviousRSP.pureState` builds in no normalization. -/
def IsUnitVec {ι : Type} [Fintype ι] (ψ : ι → ℂ) : Prop :=
  ∑ z, ‖ψ z‖ ^ 2 = 1

end DHRUniq
