import Mathlib
import Definitions.Def_HayashiHoeffding_elog
import Definitions.Def_HayashiHoeffding_IsDensityOp
import Definitions.Def_SpedalieriQHT_pureState
import Definitions.Def_SpedalieriQHT_pureFidelity
import Definitions.Def_SpedalieriQHT_qhb
import Definitions.Def_SpedalieriQHT_fidelityBound

open HayashiHoeffding (elog IsDensityOp)

namespace SpedalieriQHT

/-- **Eqs. (18)–(20).** Let `ψ0` be a unit vector of a complex Hilbert space, `ρ0 = |ψ0⟩⟨ψ0|`,
and `r` real.
1. (Eqs. (18)–(19)) For every density operator `ρ1`, with `F = ⟨ψ0|ρ1|ψ0⟩`, the quantum
   Hoeffding bound satisfies `H(r) ≤ H_F(r)`, and `H_F(r) = ln(1/F)` for `r ≥ ln(1/F)`,
   `H_F(r) = +∞` for `r < ln(1/F)`.
2. (Eq. (20)) For every unit vector `ψ1`, with `ρ1 = |ψ1⟩⟨ψ1|`, the bound is tight:
   `H(r) = H_F(r)`.
3. (Eqs. (18)–(19), the pure state in the other place) For every unit vector `ψ1`, with
   `ρ1 = |ψ1⟩⟨ψ1|`, and every density operator `ρ0`, with `F = ⟨ψ1|ρ0|ψ1⟩`, the same bound and
   closed form hold.

Spedalieri–Braunstein, arXiv:1407.0884v3, Sec. III, Eqs. (18)–(20), p.3: "Asymmetric testing
becomes very simple when one of the states (or both) is pure. … only one of the states is pure,
e.g., ρ0 = |ψ0⟩⟨ψ0| … we derive the
fidelity-bound H(r) ≤ H_F(r) := sup_{0≤s<1} (−r s − ln F)/(1 − s). (18) … After a simple
calculation we find H_F(r) = ln 1/F, for r ≥ ln 1/F ; +∞, for r < ln 1/F (19) … in the
discrimination of two pure states, we find that the previous fidelity-bound becomes tight
H(r) = H_F(r). (20)"

**Formalization Note.** `H(r)` is `qhb` (Eq. (15), a supremum in `EReal` over `0 ≤ s < 1` of
`(−r s − ln C_s)/(1 − s)`, `C_s = Tr(ρ0^s ρ1^{1−s})` with `CFC.rpow` powers, so `ρ^0 = 1`);
`H_F(r)` is `fidelityBound` (the supremum (18)); `ln(1/F)` is `-elog F`, `+∞` at `F = 0`. The
fidelity is the squared one, `⟨ψ|ρ|ψ⟩` for the pure `ψ` and the other state `ρ`. `r` is any real
number. The page's "e.g." is read as an example, so clause 3 states the case the page leaves to the
reader; `H(r)` is not symmetric in `ρ0, ρ1`, so it does not follow from clause 1 by relabelling. -/
theorem eq_18_20 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ0 : H) (hψ0 : ‖ψ0‖ = 1) (r : ℝ) :
    (∀ ρ1 : H →L[ℂ] H, IsDensityOp ρ1 →
      qhb (pureState ψ0) ρ1 r ≤ fidelityBound (pureFidelity ψ0 ρ1) r ∧
      fidelityBound (pureFidelity ψ0 ρ1) r =
        if -elog (pureFidelity ψ0 ρ1) ≤ (r : EReal) then -elog (pureFidelity ψ0 ρ1) else ⊤) ∧
    (∀ ψ1 : H, ‖ψ1‖ = 1 →
      qhb (pureState ψ0) (pureState ψ1) r =
        fidelityBound (pureFidelity ψ0 (pureState ψ1)) r) ∧
    (∀ ψ1 : H, ‖ψ1‖ = 1 → ∀ ρ0 : H →L[ℂ] H, IsDensityOp ρ0 →
      qhb ρ0 (pureState ψ1) r ≤ fidelityBound (pureFidelity ψ1 ρ0) r ∧
      fidelityBound (pureFidelity ψ1 ρ0) r =
        if -elog (pureFidelity ψ1 ρ0) ≤ (r : EReal) then -elog (pureFidelity ψ1 ρ0) else ⊤) := by sorry

end SpedalieriQHT

