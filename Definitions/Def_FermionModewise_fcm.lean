import Mathlib

open Matrix

namespace FermionModewise

/-- **Fermion covariance matrix (FCM)** (Botero–Reznik, arXiv:quant-ph/0404176v3, eq. (8), p.5):
`M_αβ = (1/2i) ⟨[γ_α, γ_β]⟩_ψ` for a family of operators `γ` and a state vector `ψ`.

**Formalization Note.** The expectation in the pure state `ψ` is `⟨ψ, X ψ⟩ = star ψ ⬝ᵥ (X *ᵥ ψ)`
(no normalization is applied; it is used for unit `ψ`). The prefactor is `1/(2i)`, as printed,
not `i/2`. For a Hermitian family the number is real (milestone `fcm_real_antisymm`), so taking
the real part `.re` loses nothing. The family `γ` is generic, so the same definition applies to
the quadratures `majorana b` and to any rotated family `Oγ`. -/
noncomputable def fcm {ι ν : Type} [Fintype ι] (γ : ν → Matrix ι ι ℂ) (ψ : ι → ℂ) :
    Matrix ν ν ℝ :=
  Matrix.of fun α β =>
    ((1 / (2 * Complex.I)) * (star ψ ⬝ᵥ ((γ α * γ β - γ β * γ α) *ᵥ ψ))).re

end FermionModewise
