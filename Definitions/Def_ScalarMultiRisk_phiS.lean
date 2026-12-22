import Mathlib
import Definitions.Def_ScalarMultiRisk_piS
import Definitions.Def_QKPSDP_e1

open MeasureTheory

namespace ScalarMultiRisk

/-- **The univariate risk measure `φ^S_t`.** arXiv:1807.10694v5, (4.6), p.22:
`φ^S_t(Z) := π^S_t(Z e₁)` for `Z ∈ L∞(ℝ)`.

**Formalization Note.** `EReal`-valued, as `π^S_t` is; its values are a.s. real for
`S ∈ 𝒮_t` (Proposition 4.9). -/
noncomputable def phiS {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d] (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (t : Fin (T + 1)) (Z : Ω → ℝ) : Ω → EReal :=
  piS A ρ S t fun ω => Z ω • QKPSDP.e1 d

end ScalarMultiRisk
