import Mathlib

namespace ObliviousRSP

/-- Leung–Shor, *Oblivious remote state preparation*, arXiv:quant-ph/0201008v1, p.2 ("an ensemble of pure states"): the density matrix `φ = |ψ⟩⟨ψ|` of a pure state
given by a vector `ψ : ι → ℂ`, entrywise `φ i j = ψ i * conj (ψ j)`.

**Formalization Note.** No normalization is built in; the theorems that need a unit vector
assume `star ψ ⬝ᵥ ψ = 1` (it is part of `IsGeneric`). -/
def pureState {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

end ObliviousRSP
