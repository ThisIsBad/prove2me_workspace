import Mathlib
import Definitions.Def_KeylQIT_GraphCodes_errorSpace

/-!
# Detection of an error configuration — Keyl, arXiv:quant-ph/0202122v1, (4.30), p. 52

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, p. 52 (PDF 53):
"We say that an error correcting code `V : 𝓗₁^{⊗N} → 𝓗₁^{⊗M}` *detects* the *error configuration*
`Z ⊂ Y` if `⟨Vψ, FVφ⟩ = ω(F)⟨ψ, φ⟩  ∀ F ∈ 𝔈(Z)` (4.30) holds", where `ω(F)` does not depend on
`ψ, φ` (as in (4.27)).

Encoding: `V` is a matrix from `(ℂ^d)^{⊗N}` (basis `Fin N → Fin d`) to `(ℂ^d)^{⊗M}` (basis
`Fin M → Fin d`); `⟨x, y⟩ = Σ_i conj(x_i) y_i` (conjugate-linear in the first slot);
`Z : Finset (Fin M)` is the configuration of factor positions (see `errorSpace`). The property (4.30)
is stated for any linear map `V`; for the codes of this section `V` is an isometry (and (4.30) with
`F = 𝟙 ∈ 𝔈(Z)` forces `V^*V` to be a multiple of `𝟙`).
-/

namespace KeylQIT.GraphCodes

open Matrix

/-- `V` *detects* the error configuration `Z` (4.30): for every `F ∈ 𝔈(Z)` there is a number `ω(F)`,
independent of `ψ, φ`, with `⟨Vψ, FVφ⟩ = ω(F)⟨ψ, φ⟩` for all `ψ, φ ∈ (ℂ^d)^{⊗N}`. -/
def Detects {d N M : ℕ} (V : Matrix (Fin M → Fin d) (Fin N → Fin d) ℂ) (Z : Finset (Fin M)) :
    Prop :=
  ∀ F ∈ errorSpace d M Z, ∃ ω : ℂ, ∀ ψ φ : (Fin N → Fin d) → ℂ,
    star (V *ᵥ ψ) ⬝ᵥ (F *ᵥ (V *ᵥ φ)) = ω * (star ψ ⬝ᵥ φ)

end KeylQIT.GraphCodes
