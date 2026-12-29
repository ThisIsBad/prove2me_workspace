import Mathlib
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_DeFinettiSDP_Hierarchy_Systems
import Definitions.Def_DeFinettiSDP_Hierarchy_Distortion
open Matrix
open scoped Kronecker ComplexOrder

namespace DeFinettiSDP.Hierarchy

/-- **Lemma D.1** (arXiv:1810.12197v3, p. 29). Let `{P_z}_{z=1}^t` (`t ≥ 1`) be a state two-design
on a `d_B`-dimensional system `B`, and `M_B` the measurement with effects `(d_B/t) P_z`. For every
finite-dimensional system `A` and every Hermitian `ξ` on `A ⊗ B`,
`‖(I_A ⊗ M_B)(ξ)‖₁ ≥ ‖ξ‖₁ / (d_B² (d_B + 1))`. -/
theorem lemma_D_1 {dB t : ℕ} (P : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (ht : 0 < t)
    (hP : IsStateTwoDesign P) :
    ∀ (dA : ℕ) (ξ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ), ξ.IsHermitian →
      WildeQIT.traceNorm ξ / ((dB : ℝ) ^ 2 * ((dB : ℝ) + 1)) ≤
        WildeQIT.traceNorm (measB (designMeas P) ξ) := by sorry

end DeFinettiSDP.Hierarchy

