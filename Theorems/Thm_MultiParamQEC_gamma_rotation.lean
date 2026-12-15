import Mathlib
import Definitions.Def_MultiParamQEC_SDP

open scoped ComplexOrder Matrix Kronecker

namespace MultiParamQEC

/-- **Rotating the reference basis makes `Γ√(W⁻¹)` positive semidefinite**
(Górecki–Zhou–Jiang–Demkowicz-Dobrzański, arXiv:1901.00896v4, Sec. 4.2.3, first paragraph, p.9:
"for any full rank matrix `Γ`, the polar decomposition theorem implies that there always exists an
orthonormal matrix `O` such that `OΓ√(W⁻¹) ≥ 0`", and "such a rotation cannot change the
non-negativity of `Q` and at the same time it does not affect the figure of merit
`Tr(W(ΓᵀΓ)⁻¹)`").

For every feasible `(G^R, B, ν)` of (25) with `Γ` invertible, there is a real orthogonal `O` such
that the generators and the `B_i` rotated by `1 ⊕ O` on the reference space are again feasible
(with the same `ν`), the rotated `Γ` is `OΓ`, `OΓ√(W⁻¹)` is (symmetric) positive semidefinite, and
`Tr(W((OΓ)ᵀOΓ)⁻¹) = Tr(W(ΓᵀΓ)⁻¹)`. Here `Rw` is the positive semidefinite square root of `W⁻¹`. -/
theorem gamma_rotation {d P m r : ℕ} (G : Fin P → Matrix (Fin d) (Fin d) ℂ)
    (S : Fin m → Matrix (Fin d) (Fin d) ℂ) (R : Fin r → Matrix (Fin d) (Fin d) ℂ)
    (W : Matrix (Fin P) (Fin P) ℝ) (hW : W.PosDef)
    (Rw : Matrix (Fin P) (Fin P) ℝ) (hRw : Rw.PosSemidef) (hRw2 : Rw * Rw = W⁻¹)
    (GR : Fin P → Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ)
    (B : Fin r → Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ) (ν : Fin m → ℝ)
    (hfeas : IsCodeFeasible G S R GR B ν) (hΓ : (gammaMatrix GR).det ≠ 0) :
    ∃ O : Matrix (Fin P) (Fin P) ℝ, Oᵀ * O = 1 ∧
      IsCodeFeasible G S R (fun i => rotateRef O (GR i)) (fun i => rotateRef O (B i)) ν ∧
      gammaMatrix (fun i => rotateRef O (GR i)) = O * gammaMatrix GR ∧
      (O * gammaMatrix GR * Rw).PosSemidef ∧
      (W * ((O * gammaMatrix GR)ᵀ * (O * gammaMatrix GR))⁻¹).trace =
        (W * ((gammaMatrix GR)ᵀ * gammaMatrix GR)⁻¹).trace := by sorry

end MultiParamQEC

