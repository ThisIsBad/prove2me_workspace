import Mathlib
import Definitions.Def_ResidualsDRO_Wass_Setting
import Definitions.Def_CovariateSAA_Assumptions

open MeasureTheory

namespace CovariateSAA

/-- **Proposition 4** (Kannan, Bayraksan & Luedtke, *Data-Driven Sample Average Approximation
with Covariate Information*, arXiv:2207.13554v1, p.12). Suppose Assumptions 1 through 5 hold.
Then, for a.e. `x ∈ 𝒳`, the sequence of objective functions `ĝ^ER_n(·; x)` of the ER-SAA
problem (4) converges in probability to the objective function `g(·; x)` of the true problem (1)
uniformly on the feasible region `𝒵`.

Standing assumptions of pp.5–6 carried as hypotheses: `𝒵` nonempty compact; `𝒴` nonempty,
closed and convex with orthogonal projection `proj`; the FI-SAA scenarios lie in `𝒴`
(`c : 𝒵 × 𝒴 → ℝ`); `Q*(xⁱ)` invertible at the data (`Q*(x̄) ≻ 0` on the support of `X`).

**Formalization Note** The data `(xⁱ, εⁱ)` and the estimates are arbitrary random objects on a
probability space `(Ω, P)`; `→p` is `TendstoInMeasure` and "uniformly on `𝒵` in probability"
is `UnifTendstoInProb` (event form). "a.e. `x`" is `P_X`-a.e. -/
theorem proposition_4 {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (PX : Measure (Vec dx)) [IsProbabilityMeasure PX]
    (Pε : Measure (Vec dy)) [IsProbabilityMeasure Pε]
    (D : Data dx dy Ω) (c : Vec dz → Vec dy → ℝ) (Z : Set (Vec dz))
    (𝒴 : Set (Vec dy)) (proj : Vec dy → Vec dy) (L : Vec dz → ℝ)
    (hZc : IsCompact Z) (hZne : Z.Nonempty)
    (h𝒴ne : 𝒴.Nonempty) (h𝒴cl : IsClosed 𝒴) (h𝒴cv : Convex ℝ 𝒴)
    (hproj : ResidualsDRO.Wass.IsNearestPointProj 𝒴 proj)
    (hFI : ∀ᵐ x ∂PX, ∀ᵐ ω ∂P, ∀ i : ℕ, fiScenario D x ω i ∈ 𝒴)
    (hQ : ∀ᵐ ω ∂P, ∀ i : ℕ, IsUnit (D.Qstar (D.xs i ω)))
    (hA1 : Assumption1 c Z 𝒴 L) (hA2 : Assumption2 P PX Pε D c Z)
    (hA3 : Assumption3 P D) (hA4 : Assumption4 P D) (hA5 : Assumption5 P PX D) :
    ∀ᵐ x ∂PX,
      UnifTendstoInProb P (fun n ω z => gER D c proj x n ω z) (gTrue D Pε c x) Z := by sorry

end CovariateSAA

