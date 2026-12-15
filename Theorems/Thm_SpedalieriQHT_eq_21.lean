import Mathlib
import Definitions.Def_SpedalieriQHT_pureState
import Definitions.Def_SpedalieriQHT_pureFidelity
import Definitions.Def_SpedalieriQHT_sOverlap
import Definitions.Def_QAlgorithms_Papers_Independent_Next46_P02

open QAlgorithms.Papers.Independent.Next46.P02

namespace SpedalieriQHT

/-- **Eq. (21).** For unit vectors `ψ0, ψ1` and every `0 < s < 1`, the s-overlap of the pure
states `ρ0 = |ψ0⟩⟨ψ0|`, `ρ1 = |ψ1⟩⟨ψ1|` is `C_s = Tr(ρ0 ρ1) = |⟨ψ0|ψ1⟩|²`, and this is also
the fidelity `F(|ψ0⟩, |ψ1⟩) = ⟨ψ0|ρ1|ψ0⟩`.

Spedalieri–Braunstein, arXiv:1407.0884v3, Sec. III, Eq. (21), p.3: "for pure states
ρ0 = |ψ0⟩⟨ψ0| and ρ1 = |ψ1⟩⟨ψ1|, and for any 0 < s < 1, we can write
C_s = Tr(|ψ0⟩⟨ψ0|^s |ψ1⟩⟨ψ1|^{1−s}) = Tr(|ψ0⟩⟨ψ0|ψ1⟩⟨ψ1|) = |⟨ψ0|ψ1⟩|² = F(|ψ0⟩, |ψ1⟩)."

**Formalization Note.** `C_s` is `sOverlap`, the real part of the trace of `ρ0^s ρ1^{1−s}`
with `CFC.rpow` powers, defined for arbitrary operators; the middle expression
`Tr(|ψ0⟩⟨ψ0|ψ1⟩⟨ψ1|)` is the basis-sum trace of the product `ρ0 ρ1`, and its equality with
`|⟨ψ0|ψ1⟩|²` is stated in `ℂ`, so its imaginary part vanishes. The range `0 < s < 1` is the printed one and
cannot be widened: at `s = 0`, `C_0 = Tr ρ1 = 1`. -/
theorem eq_21 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ0 ψ1 : H) (hψ0 : ‖ψ0‖ = 1) (hψ1 : ‖ψ1‖ = 1) (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    sOverlap (pureState ψ0) (pureState ψ1) s =
        (basisOperatorTrace (pureState ψ0 * pureState ψ1)).re ∧
      basisOperatorTrace (pureState ψ0 * pureState ψ1) = ((‖inner ℂ ψ0 ψ1‖ ^ 2 : ℝ) : ℂ) ∧
      pureFidelity ψ0 (pureState ψ1) = ‖inner ℂ ψ0 ψ1‖ ^ 2 := by sorry

end SpedalieriQHT

