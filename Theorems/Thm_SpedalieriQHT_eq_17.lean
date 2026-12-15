import Mathlib
import Definitions.Def_HayashiHoeffding_IsDensityOp
import Definitions.Def_SpedalieriQHT_pureState
import Definitions.Def_SpedalieriQHT_pureFidelity
import Definitions.Def_SpedalieriQHT_sOverlap

open HayashiHoeffding (IsDensityOp)

namespace SpedalieriQHT

/-- **Eq. (17).** Let `‖ψ‖ = 1` and let `ρ` be a density operator. If one of the two states is the
pure state `|ψ⟩⟨ψ|` and the other is `ρ`, the infimum of the s-overlap `C_s = Tr(ρ0^s ρ1^{1−s})`
over `0 ≤ s < 1` is the fidelity `F(|ψ⟩, ρ) = ⟨ψ|ρ|ψ⟩`; in particular `C_s ≥ F` for every such `s`.
The first conjunct is the page's case `ρ0 = |ψ⟩⟨ψ|`, `ρ1 = ρ`; the second is `ρ0 = ρ`,
`ρ1 = |ψ⟩⟨ψ|`.

Spedalieri–Braunstein, arXiv:1407.0884v3, Sec. III, Eq. (17), p.3: "Asymmetric testing becomes very
simple when one of the states (or both) is pure. … Let us start by considering the case where only
one of the states is pure, e.g., ρ0 = |ψ0⟩⟨ψ0|. We can write [19] inf_s C_s = F(|ψ0⟩, ρ1), where F
is the fidelity between |ψ0⟩ and ρ1. Eq. (17) implies C_s ≥ F."

**Formalization Note.** The range of `s` in "inf_s" is not printed; it is the range
`0 ≤ s < 1` of (15), where the inequality `C_s ≥ F` is used. `IsGLB` states both that `F` is a
lower bound and that it is the greatest one (the infimum need not be attained). The fidelity is
the squared one, `⟨ψ|ρ|ψ⟩`, as in (21). Powers are `CFC.rpow` (`ρ^0 = 1`). The page's "e.g." is
read as an example, so both placements of the pure state are stated: `C_s` is not symmetric in
`ρ0, ρ1`, and for `ρ1` pure the infimum is approached as `s → 1⁻` instead of `s → 0⁺`. -/
theorem eq_17 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : H) (hψ : ‖ψ‖ = 1) (ρ : H →L[ℂ] H) (hρ : IsDensityOp ρ) :
    IsGLB ((fun s => sOverlap (pureState ψ) ρ s) '' Set.Ico (0 : ℝ) 1) (pureFidelity ψ ρ) ∧
      IsGLB ((fun s => sOverlap ρ (pureState ψ) s) '' Set.Ico (0 : ℝ) 1)
        (pureFidelity ψ ρ) := by sorry

end SpedalieriQHT

