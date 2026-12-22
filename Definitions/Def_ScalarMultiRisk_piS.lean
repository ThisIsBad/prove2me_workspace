import Mathlib
import Definitions.Def_ScalarMultiRisk_dualTerm
import Definitions.Def_ScalarMultiRisk_Qe

open MeasureTheory

namespace ScalarMultiRisk

/-- **The frictionless risk measure `π^S_t`.** arXiv:1807.10694v5, Definition 4.2, (4.4), p.18:
`π^S_t(X) := ess sup_{ℚ ∈ 𝒬^e(S)} (−β_t(ℚ,S) − 𝔼^ℚ[S_T^T X | F_t])`.

**Formalization Note.** `π^S_t(X)` takes values in `L⁰_t(ℝ) ∪ {−∞}`, encoded as an `EReal`-valued
function. If `𝒬^e(S)` is empty the essential supremum is `−∞`. -/
noncomputable def piS {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (t : Fin (T + 1)) (X : Ω → Fin d → ℝ) : Ω → EReal :=
  essSupE A.P fun Q : Qe A S => dualTerm A ρ S t Q.1 (payoff (S (Fin.last T)) X)

end ScalarMultiRisk
