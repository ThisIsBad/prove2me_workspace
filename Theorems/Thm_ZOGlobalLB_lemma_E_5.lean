import Mathlib
import Definitions.Def_ZOGlobalLB_Admissible
import Definitions.Def_ZOGlobalLB_ZOAlg

open MeasureTheory
open scoped ENNReal

namespace ZOGlobalLB

/-- **Lemma E.5 (Admissibility conditioning and expected cost).** Xia, Yuan,
arXiv:2610.19652, Lemma E.5, p.73, (146)–(148).

Suppose an unconditioned finite-family law satisfies `P(E_adm) ≥ 3/4` and
`P(success, cost ≤ N₀) ≤ 11/48`. Every algorithm succeeding with probability at least `2/3` on
all admissible fixed families has expected query cost at least `N₀/3` on some such fixed family.

**Formalization Note.**
* The finite-family law is a random family `Fam : Ω' → (Fin n → ℝᵈ → ℝ)` on a probability space
  `(Ω', P)`; `E_adm ⊆ Ω'` is an event on which the family is admissible (class (2)). The
  algorithm `A` has seeds in `(Ω, μ)`, independent of the family: the joint law is `P ⊗ μ`.
* "Success" is eventual success (`ZOAlg.Succeeds`), "cost" is `ZOAlg.cost`.
* The paper takes the probabilities of these events, so they are events: `E_adm`, the success
  event and the cost are stated measurable (`encoding`).
* The conclusion exhibits one admissible family, which implies the worst-case form. -/
theorem lemma_E_5 {d n : ℕ} {Δ H L₀ ε : ℝ} (N₀ : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (Fam : Ω' → Fin n → E d → ℝ) (Eadm : Set Ω') (hEadm : MeasurableSet Eadm)
    (hadm : ∀ ω' ∈ Eadm, Admissible Δ H L₀ (Fam ω')) (hP : (3 / 4 : ℝ≥0∞) ≤ P Eadm)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ZOAlg d n Ω)
    (hSucc_meas : MeasurableSet {p : Ω' × Ω | A.Succeeds ε (Fam p.1) p.2})
    (hcost_meas : Measurable (fun p : Ω' × Ω => A.cost (Fam p.1) p.2))
    (hfast : (P.prod μ) {p : Ω' × Ω | A.Succeeds ε (Fam p.1) p.2 ∧
        A.cost (Fam p.1) p.2 ≤ N₀} ≤ 11 / 48)
    (hsucc : ∀ F : Fin n → E d → ℝ, Admissible Δ H L₀ F →
        (2 / 3 : ℝ≥0∞) ≤ μ {ω | A.Succeeds ε F ω}) :
    ∃ F : Fin n → E d → ℝ, Admissible Δ H L₀ F ∧
      (N₀ : ℝ≥0∞) / 3 ≤ ∫⁻ ω, (A.cost F ω : ℝ≥0∞) ∂μ := by sorry

end ZOGlobalLB

