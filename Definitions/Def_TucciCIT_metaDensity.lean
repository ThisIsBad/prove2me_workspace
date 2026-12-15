import Mathlib
import Definitions.Def_TucciCIT_metaAmplitude

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, eq. (4.1), p.8 (PDF p.8).

The meta density matrix `μ = |ψ_meta⟩⟨ψ_meta|` of the QB net of Fig. 3, acting on
`H_e ⊗ H_x ⊗ H_y` with basis `(e, x, y) ∈ (S_x × S_y) × S_x × S_y`:
`μ_{i,j} = ψ_meta(i) · conj(ψ_meta(j))`, where `ψ_meta` is `metaAmplitude ψ` (eq. (4.2)).

**Formalization Note.** The register order is `e`, then `x`, then `y`. `μ` is the unnormalized
projector onto `ψ_meta`; it is a density matrix exactly when `Σ_{x,y} |ψ(x,y)|² = 1`. -/
def metaDensity {X Y : Type*} [DecidableEq X] [DecidableEq Y] (ψ : Matrix X Y ℂ) :
    Matrix ((X × Y) × X × Y) ((X × Y) × X × Y) ℂ :=
  Matrix.of fun i j => metaAmplitude ψ i * star (metaAmplitude ψ j)

end TucciCIT
