import Mathlib

namespace PetzFisher

/-- The partial derivative `∂_{θ_i} ρ(θ)` of a matrix-valued family `θ ↦ ρ(θ)`, `θ ∈ ℝᵏ`
(Petz–Ghinea, *Introduction to quantum Fisher information*, arXiv:1008.2417v1, §2, eq. (25)–(26),
p.14, and proof of Theorem 2.3, p.15: "We set `B_i(θ) := ∂_{θ_i} ρ(θ)`").

**Formalization Note.** The derivative is taken entrywise: the `(a, b)` entry is the Fréchet
derivative of the scalar function `θ' ↦ ρ(θ')_{ab}` at `θ`, applied to the `i`-th standard basis
vector `Pi.single i 1`. Entrywise differentiation avoids choosing a norm on `Matrix`; all norms on a
finite-dimensional space give the same derivative. Where the entry is not differentiable at `θ`,
Mathlib's `fderiv` is `0`; every statement using it assumes entrywise differentiability on an open
parameter set containing `θ`. -/
noncomputable def partialDeriv {I : Type} {k : ℕ} (ρ : (Fin k → ℝ) → Matrix I I ℂ)
    (θ : Fin k → ℝ) (i : Fin k) : Matrix I I ℂ :=
  fun a b => fderiv ℝ (fun θ' => ρ θ' a b) θ (Pi.single i 1)

end PetzFisher
