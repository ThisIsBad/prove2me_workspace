import Mathlib
import Definitions.Def_HypercliqueFalse_TData

set_option autoImplicit false

namespace HypercliqueFalse

/-- **The auxiliary hyperclique polynomial `T_h`.** Fischer, *The Hyperclique Hypothesis is False*,
arXiv:2611.03880 (held version, sha256 6bd5cf5d…7730), Section 4, p.10:
"T_h(A, B, C, D, E) = Σ_x Σ_{α∈[a], β∈[b], γ∈[c]} (A_{x̂₄}B_{x̂₃})[α, β] · C_{x̂₂}[β, γ] · D_{x̂₁}[γ, α] ·
Π_{ℓ=5}^{h+1} E_{ℓ;x̂_ℓ}[α, β, γ]."

The outer sum ranges over `x₁, x₄ ∈ [M]`, `x₂, x₃ ∈ [N]` and `x₅, …, x_{h+1} ∈ [n]`.

**Formalization Note.** `E ℓ` is evaluated at the tuple `r` with entry `ℓ` removed: entry `j` of
that tuple is `r j` for `j < ℓ` and `r (j + 1)` for `j ≥ ℓ`, i.e. `x̂_{ℓ+5}` restricted to
`x₅, …, x_{h+1}`. -/
def tPoly {h N M a b c n : ℕ} (T : TData h N M a b c n) : ℤ :=
  ∑ x₁ : Fin M, ∑ x₂ : Fin N, ∑ x₃ : Fin N, ∑ x₄ : Fin M, ∑ r : Fin (h - 3) → Fin n,
    ∑ α : Fin a, ∑ β : Fin b, ∑ γ : Fin c,
      (T.A x₁ x₂ x₃ r * T.B x₁ x₂ x₄ r) α β * T.C x₁ x₃ x₄ r β γ * T.D x₂ x₃ x₄ r γ α *
        ∏ ℓ : Fin (h - 3), T.E ℓ x₁ x₂ x₃ x₄
          (fun j => r ⟨if (j : ℕ) < ℓ then j else j + 1, by
            have := j.isLt; have := ℓ.isLt; split <;> omega⟩) α β γ

end HypercliqueFalse
