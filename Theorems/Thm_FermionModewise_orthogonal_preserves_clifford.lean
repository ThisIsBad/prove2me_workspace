import Mathlib
import Definitions.Def_FermionModewise_IsCanonicalFamily
import Definitions.Def_FermionModewise_majorana
import Definitions.Def_FermionModewise_fcm

open Matrix

namespace FermionModewise

/-- **`O(2N)` acts by canonical transformations** (Botero–Reznik, arXiv:quant-ph/0404176v3, p.4,
and p.5 after (9)): for modes `b` satisfying the anticommutation relations and a real orthogonal
`O` on the quadrature index, the rotated quadratures `γ̃_α = Σ_β O_αβ γ_β` are Hermitian and satisfy
the Clifford algebra (6); the modes `c_i = ½(γ̃_(i,0) − i γ̃_(i,1))` built from them form a canonical
family obtained from `b`, whose quadratures are exactly `γ̃`; and the FCM transforms as
`M̃ = O M Oᵀ` in every state `ψ`.

**Formalization Note.** `O ∈ O(2N)` is `O ∈ Matrix.orthogonalGroup (μ × Fin 2) ℝ`, improper `O`
included. The covariance law holds for every vector `ψ`. -/
theorem orthogonal_preserves_clifford {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ]
    [DecidableEq μ] (b : μ → Matrix ι ι ℂ) (hb : IsCAR b)
    (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (hO : O ∈ Matrix.orthogonalGroup (μ × Fin 2) ℝ)
    (ψ : ι → ℂ) :
    let γt : μ × Fin 2 → Matrix ι ι ℂ := fun p => ∑ q, ((O p q : ℝ) : ℂ) • majorana b q
    let c : μ → Matrix ι ι ℂ := fun i => (1 / 2 : ℂ) • (γt (i, 0) - Complex.I • γt (i, 1))
    (∀ p, (γt p)ᴴ = γt p) ∧
      (∀ p q, γt p * γt q + γt q * γt p = (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ)) ∧
      IsCanonicalFamily b c ∧ majorana c = γt ∧
      fcm γt ψ = O * fcm (majorana b) ψ * Oᵀ := by sorry

end FermionModewise

