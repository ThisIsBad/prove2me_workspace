import Mathlib
import Definitions.Def_StatComplexityDM_Disagreement_Coefficient

namespace StatComplexityDM.Disagreement

/-- Proof of Lemma E.2, p. 105, the bound "Altogether, we have" (arXiv:2112.13487v3): for a
class `F ⊆ (Π → [−1, 1])`, a finitely supported `µ = Σ_i w i · δ_{z_i}` on an index set,
`f_z = fz i ∈ F`, `π_z = πz i`, `ρ_µ = Σ_i w i · δ_{πz i}`, and all `Δ ∈ (0, 1]`, `ε ∈ (0, 1]`,
`η > 0`:
`E_{z∼µ}[|f_z(π_z)|] ≤ Δ + ηε²/2 + (1/(2η))(4θ(F, Δ, ε; ρ_µ) log(1/ε) log(1/Δ) + 1)
  + (η/2) E_{z,z′∼µ}[f_z²(π_{z′})]`. -/
theorem decoupling_unit_scale {ι Act : Type*} [Fintype ι] (F : Set (Act → ℝ))
    (hF : ∀ f ∈ F, ∀ π, |f π| ≤ 1) (w : ι → ℝ) (hw : StatComplexityDM.LowerBound.IsDist w) (fz : ι → Act → ℝ)
    (hfz : ∀ i, fz i ∈ F) (πz : ι → Act) (Δ ε η : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    ∑ i, w i * |fz i (πz i)|
      ≤ Δ + η * ε ^ 2 / 2
        + 1 / (2 * η) * (4 * disagreementCoeff F Δ ε w πz * Real.log (1 / ε) * Real.log (1 / Δ) + 1)
        + η / 2 * ∑ i, w i * ∑ j, w j * fz i (πz j) ^ 2 := by sorry

end StatComplexityDM.Disagreement

