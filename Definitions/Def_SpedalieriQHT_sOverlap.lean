import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Next46_P02

open QAlgorithms.Papers.Independent.Next46.P02

namespace SpedalieriQHT

/-- The s-overlap `C_s = Tr(ρ0^s ρ1^{1−s})`.

Spedalieri–Braunstein, arXiv:1407.0884v3, Sec. II B, Eq. (16), p.3: "C_s := Tr(ρ0^s ρ1^{1−s})
is the 's-overlap' between the single-copy states ρ0 and ρ1."

**Formalization Note.** Defined for all bounded operators `ρ0, ρ1` on a complex Hilbert space;
nothing here is special to pure states. The powers are Mathlib's continuous functional calculus
`CFC.rpow` with real exponent, for which `ρ ^ (0 : ℝ) = 1` on positive `ρ` (`CFC.rpow_zero`),
the paper's convention in footnote [20], p.8 ("P(r, 0) = −ln C0 = 0", i.e. `C_0 = Tr ρ1 = 1`).
The trace is the published basis-sum trace `basisOperatorTrace` (`∑' i, ⟨eᵢ, T eᵢ⟫`); that
`ρ0^s ρ1^{1−s}` is trace class for states is a proof obligation, not a hypothesis. `C_s` is
real for states, and Lean records its real part. -/
noncomputable def sOverlap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ0 ρ1 : H →L[ℂ] H) (s : ℝ) : ℝ :=
  (basisOperatorTrace (ρ0 ^ s * ρ1 ^ (1 - s))).re

end SpedalieriQHT
