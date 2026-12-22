import Mathlib

namespace DHRUniq

/-- **The wavefunction `|Ψ_+(ℂ^d)⟩ = ∑_{i=1}^d (1/√d) |ψ_i ⊗ ψ_i⟩`** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, Definition 8,
p. 7), on `ℂ^d ⊗ ℂ^d` with the standard basis as the chosen orthonormal basis.

**Formalization Note** `P_+(ℂ²)` of (P1′) is `pureState (psiPlus 2)`. -/
noncomputable def psiPlus (d : ℕ) : Fin d × Fin d → ℂ :=
  fun z => if z.1 = z.2 then ((Real.sqrt d)⁻¹ : ℝ) else 0

end DHRUniq
