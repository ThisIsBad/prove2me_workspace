import Mathlib
import Definitions.Def_ResidualsDRO_Wass_Setting
import Definitions.Def_CovariateSAA_Assumptions

open MeasureTheory Filter Topology

namespace CovariateSAA

/-- **Theorem 5** (Kannan, Bayraksan & Luedtke, *Data-Driven Sample Average Approximation with
Covariate Information*, arXiv:2207.13554v1, p.13). Suppose Assumptions 1 to 5 hold. Then
`v̂^ER_n(x) →p v*(x)`, `𝔻(Ŝ^ER_n(x), S*(x)) →p 0`, and `sup_{z ∈ Ŝ^ER_n(x)} g(z; x) →p v*(x)`
for a.e. `x ∈ 𝒳`.

Standing assumptions of pp.5–6 carried as hypotheses: `𝒵` nonempty compact; `𝒴` nonempty,
closed and convex with orthogonal projection `proj`; `E|c(z, f*(x) + Q*(x)ε)| < ∞` for each
`z ∈ 𝒵` and a.e. `x`; `g(·; x)` lower semicontinuous on `𝒵` for a.e. `x`; `Ŝ^ER_n(x)` nonempty (almost surely) for
a.e. `x`; the FI-SAA scenarios lie in `𝒴`; `Q*(xⁱ)` invertible at the data.

**Formalization Note** `→p` is `TendstoInMeasure` (outer measure, no measurability assumed).
The third clause is in event form: since `g(·; x) ≥ v*(x)` on `Ŝ^ER_n(x) ⊆ 𝒵`,
`sup_{Ŝ^ER_n(x)} g(·; x) →p v*(x)` says exactly that for every `δ > 0`,
`P{∃ z ∈ Ŝ^ER_n(x), g(z; x) > v*(x) + δ} → 0`; this avoids a real `⨆` of a possibly unbounded
set. The data are arbitrary random objects on `(Ω, P)`; "a.e. `x`" is `P_X`-a.e. -/
theorem theorem_5_er_saa_consistency {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (PX : Measure (Vec dx)) [IsProbabilityMeasure PX]
    (Pε : Measure (Vec dy)) [IsProbabilityMeasure Pε]
    (D : Data dx dy Ω) (c : Vec dz → Vec dy → ℝ) (Z : Set (Vec dz))
    (𝒴 : Set (Vec dy)) (proj : Vec dy → Vec dy) (L : Vec dz → ℝ)
    (hZc : IsCompact Z) (hZne : Z.Nonempty)
    (h𝒴ne : 𝒴.Nonempty) (h𝒴cl : IsClosed 𝒴) (h𝒴cv : Convex ℝ 𝒴)
    (hproj : ResidualsDRO.Wass.IsNearestPointProj 𝒴 proj)
    (hint : ∀ z ∈ Z, ∀ᵐ x ∂PX, Integrable (fun e => c z (D.fstar x + D.Qstar x e)) Pε)
    (hlsc : ∀ᵐ x ∂PX, LowerSemicontinuousOn (gTrue D Pε c x) Z)
    (hSER : ∀ᵐ x ∂PX, ∀ n : ℕ, ∀ᵐ ω ∂P, (SER D c proj Z x n ω).Nonempty)
    (hFI : ∀ᵐ x ∂PX, ∀ᵐ ω ∂P, ∀ i : ℕ, fiScenario D x ω i ∈ 𝒴)
    (hQ : ∀ᵐ ω ∂P, ∀ i : ℕ, IsUnit (D.Qstar (D.xs i ω)))
    (hA1 : Assumption1 c Z 𝒴 L) (hA2 : Assumption2 P PX Pε D c Z)
    (hA3 : Assumption3 P D) (hA4 : Assumption4 P D) (hA5 : Assumption5 P PX D) :
    ∀ᵐ x ∂PX,
      TendstoInMeasure P (fun n ω => vER D c proj Z x n ω) atTop
        (fun _ => vStar D Pε c Z x) ∧
      TendstoInMeasure P (fun n ω => deviation (SER D c proj Z x n ω) (SStar D Pε c Z x)) atTop
        (fun _ => 0) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto
        (fun n => P {ω | ∃ z ∈ SER D c proj Z x n ω, vStar D Pε c Z x + δ < gTrue D Pε c x z})
        atTop (𝓝 0) := by sorry

end CovariateSAA

