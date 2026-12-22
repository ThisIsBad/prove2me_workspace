import Mathlib
import Definitions.Def_DelegatedContracting_Model
import Definitions.Def_DelegatedContracting_Interdependent

namespace DelegatedContracting

open MeasureTheory ProbabilityTheory

/-- **Theorem 2** (Thereze and Vaidya, Delegated Contracting, arXiv:2508.19326v2, Theorem 2,
p. 44 (PDF 45)). Suppose (NI) holds. A social choice function `Y` is implementable through
delegation if and only if it satisfies (i) BIC and IIR for the delegate and (ii) DSIC and EPIR for
the agent.

**Formalization Note.**
* Types `θ₁ = (θ₁ᶜ, θ₁ᵖ)`, `θ₂ = (θ₂ᶜ, θ₂ᵖ)` in standard Borel spaces; payoffs `w₁(x, θ₁, θ₂ᶜ)`,
  `w₂(x, θ₂, θ₁ᶜ)`; (NI) is `θ₁ᶜ = ω(θ₂)` `μo`-almost surely with `ω` measurable, and equilibrium
  beliefs know it (`BeliefsKnowNI`).
* (i) is read with the delegate's interdependent payoff and outside option
  `∫ u₁(o, θ₁, θ̂₂ᶜ) μo(θ₁, dθ̂₂)` (PDF 46–47); (ii) with the agent's payoff at the common component he
  knows, `u₂(x, θ₂, ω(θ₂))`, for all `θ₁, θ₂, θ₂'`, as in the paper's proof (PDF 46).
* The corrections of Theorem 1 carry over (implementation at every type profile; `MenusSeparable`,
  which also excludes too coarse a `Σ`, in the "if" direction); see `theorem_1`.
-/
theorem theorem_2 {Θ₁c Θ₁p Θ₂c Θ₂p X : Type*}
    [MeasurableSpace Θ₁c] [StandardBorelSpace Θ₁c] [MeasurableSpace Θ₁p] [StandardBorelSpace Θ₁p]
    [MeasurableSpace Θ₂c] [StandardBorelSpace Θ₂c] [MeasurableSpace Θ₂p] [StandardBorelSpace Θ₂p]
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace (Menu X)] [MeasurableSingletonClass (Menu X)]
    (μo : Measure ((Θ₁c × Θ₁p) × (Θ₂c × Θ₂p))) [IsProbabilityMeasure μo]
    (κ : Kernel (Θ₁c × Θ₁p) (Θ₂c × Θ₂p)) [IsMarkovKernel κ] (hκ : μo.fst ⊗ₘ κ = μo)
    (w₁ : X → Θ₁c × Θ₁p → Θ₂c → ℝ) (w₂ : X → Θ₂c × Θ₂p → Θ₁c → ℝ)
    (hw₁ : Measurable (fun p : X × (Θ₁c × Θ₁p) × Θ₂c => w₁ p.1 p.2.1 p.2.2))
    (hw₂ : Measurable (fun p : X × (Θ₂c × Θ₂p) × Θ₁c => w₂ p.1 p.2.1 p.2.2))
    (ω : Θ₂c × Θ₂p → Θ₁c) (hω : Measurable ω) (hNI : ∀ᵐ θ ∂μo, θ.1.1 = ω θ.2)
    (o : X) (Y : (Θ₁c × Θ₁p) × (Θ₂c × Θ₂p) → X) (hY : Measurable Y) :
    (ImplementableUnderNI (Environment.nested κ w₁ w₂ o) ω Y Set.univ →
        DelegateBICIIR κ (Environment.nested κ w₁ w₂ o).u₁ Y o ∧
          AgentDSICEPIR (agentPayoffNI w₂ ω) Y o) ∧
    (MenusSeparable (agentPayoffNI w₂ ω) Y o →
        DelegateBICIIR κ (Environment.nested κ w₁ w₂ o).u₁ Y o →
        AgentDSICEPIR (agentPayoffNI w₂ ω) Y o →
        ImplementableUnderNI (Environment.nested κ w₁ w₂ o) ω Y Set.univ) := by sorry

end DelegatedContracting

