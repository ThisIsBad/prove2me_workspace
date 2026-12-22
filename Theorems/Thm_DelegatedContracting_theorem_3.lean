import Mathlib
import Definitions.Def_DelegatedContracting_MultiAgent

namespace DelegatedContracting

open MeasureTheory ProbabilityTheory

/-- **Theorem 3** (Thereze and Vaidya, Delegated Contracting, arXiv:2508.19326v2, Theorem 3,
p. 47 (PDF 48)). Suppose (AKM) holds. A social choice function `Y` is implementable through
delegation if and only if it satisfies (i) BIC and IIR for the delegate and (ii) DSIC-D and EPIR-D
for all agents.

**Formalization Note.**
* Agents are indexed by a finite type `ι` (the paper's players `2, …, N+1`); type spaces and the
  outcome space are standard Borel; `μo` is a probability measure on `Θ₁ × Πᵢ Θᵢ`, disintegrated as
  `μo.fst ⊗ₘ κ₁`.
* (AKM) `θ₋ᵢ | θᵢ ⊥ θ₁` is: the joint law of `((θ₁, θᵢ), θ_agents)` is the law of `(θ₁, θᵢ)` composed
  with the kernel `κ i` applied to `θᵢ` alone; DSIC-D and EPIR-D integrate against `κ i θᵢ`.
* Correction (off-support values), as in Theorem 1: implementation is required at every type
  profile (`Set.univ`); for full-support priors this is the paper's notion.
* Menus are transparent mechanisms (`MechMenu`); opting out by any agent yields `o`
  (Formalization Note of `Definitions.Def_DelegatedContracting_MultiAgent`).
-/
theorem theorem_3.{u} {ι : Type} [Fintype ι] [DecidableEq ι] {Θ₁ : Type u} {Θ : ι → Type u}
    {X : Type u} [MeasurableSpace Θ₁] [StandardBorelSpace Θ₁] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, StandardBorelSpace (Θ i)] [MeasurableSpace X] [StandardBorelSpace X]
    (μo : Measure (Θ₁ × ((i : ι) → Θ i))) [IsProbabilityMeasure μo]
    (κ₁ : Kernel Θ₁ ((i : ι) → Θ i)) [IsMarkovKernel κ₁] (hκ₁ : μo.fst ⊗ₘ κ₁ = μo)
    (κ : (i : ι) → Kernel (Θ i) ((j : ι) → Θ j)) [∀ i, IsMarkovKernel (κ i)]
    (hAKM : ∀ i : ι,
      (μo.map (fun θ => (θ.1, θ.2 i))) ⊗ₘ ((κ i).comap Prod.snd measurable_snd) =
        μo.map (fun θ => ((θ.1, θ.2 i), θ.2)))
    (u₁ : X → Θ₁ → ℝ) (u : (i : ι) → X → Θ i → ℝ)
    (hu₁ : Measurable (fun p : X × Θ₁ => u₁ p.1 p.2))
    (hu : ∀ i, Measurable (fun p : X × Θ i => u i p.1 p.2))
    (o : X) (Y : Θ₁ × ((i : ι) → Θ i) → X) (hY : Measurable Y) :
    ImplementableMulti (⟨κ₁, κ, u₁, u, o⟩ : MultiEnvironment ι Θ₁ Θ X) Y Set.univ ↔
      DelegateBICIIRMulti κ₁ u₁ Y o ∧ AgentsDSICDEPIRD κ u Y o := by sorry

end DelegatedContracting

