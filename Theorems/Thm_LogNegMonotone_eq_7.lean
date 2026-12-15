import Mathlib
import Definitions.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

open QAlgorithms

/-- arXiv:quant-ph/0505071v2, Eq. (7) (proof of the Lemma, p. 3): for every positive linear map
`Ψ` (not necessarily completely positive nor trace preserving) and every Hermitian matrix `X`,
`tr|Ψ(X)| ≤ tr Ψ(|X|)`, where `tr|Y| = ‖Y‖₁` and `|X| = √(X†X)`. -/
theorem eq_7 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΨ : IsPositiveMap Ψ)
    (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    traceNorm (Ψ X) ≤ (Ψ (matAbs X)).trace.re := by sorry

end LogNegMonotone

