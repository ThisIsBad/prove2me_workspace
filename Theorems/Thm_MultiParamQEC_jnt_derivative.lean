import Mathlib
import Definitions.Def_MultiParamQEC_JNTQEC

open scoped ComplexOrder Matrix Kronecker

namespace MultiParamQEC

/-- **Derivative of the JNT-QEC state at `ω = 0`** (Górecki–Zhou–Jiang–Demkowicz-Dobrzański,
arXiv:1901.00896v4, p.8, first line: "for any `|c_i⟩ ∈ H_C` we have
`2Re⟨c_i|∂_j|ψ_{ω=0}⟩ = 2T Im⟨c_i|(G_j ⊗ 1_{dim(H_A)})|c_0⟩`").

For the effective evolution (20) `|ψ_ω⟩ = exp(−iT Σ_j ω_j Π_C (G_j ⊗ 1) Π_C)|ψ_in⟩` with
`|ψ_in⟩ ∈ H_C`, and `|c_0⟩ = |ψ_{ω=0}⟩`, every `|c⟩ ∈ H_C` satisfies
`2Re⟨c|∂_jψ_{ω=0}⟩ = 2T Im⟨c|(G_j ⊗ 1)|c_0⟩`. The derivative is the genuine derivative of the
family at `ω = 0`. -/
theorem jnt_derivative {d a P : ℕ} (G : Fin P → Matrix (Fin d) (Fin d) ℂ)
    (PiC : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) (hPi : IsCodeProjection PiC)
    (ψin : Fin d × Fin a → ℂ) (hin : PiC *ᵥ ψin = ψin) (T : ℝ) (j : Fin P)
    (c : Fin d × Fin a → ℂ) (hc : PiC *ᵥ c = c) :
    2 * (star c ⬝ᵥ partialDeriv (jntState G PiC ψin T) 0 j).re =
      2 * T * (star c ⬝ᵥ ((G j ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) *ᵥ
        jntState G PiC ψin T 0)).im := by sorry

end MultiParamQEC

