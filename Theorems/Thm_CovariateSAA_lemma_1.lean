import Mathlib
import Definitions.Def_ResidualsDRO_Wass_Setting
import Definitions.Def_CovariateSAA_Assumptions

namespace CovariateSAA

/-- **Lemma 1** (Kannan, Bayraksan & Luedtke, *Data-Driven Sample Average Approximation with
Covariate Information*, arXiv:2207.13554v1, p.9). Suppose Assumption 1 holds. Then
`sup_{z ∈ 𝒵} |ĝ^ER_n(z; x) − g*_n(z; x)| ≤ (sup_{z ∈ 𝒵} L(z)) ((1/n) Σ_{i=1}^n ‖ε̃ⁱ_n(x)‖)`.

The statement is deterministic: it holds for every sample size `n`, sample point `ω` and
covariate `x`, given that the FI-SAA scenarios `f*(x) + Q*(x)εⁱ` lie in `𝒴` (the paper's cost
`c` is defined on `𝒵 × 𝒴` only, and p.6 states these scenarios are contained in `𝒴`).

**Formalization Note** `proj` is the orthogonal projection onto the nonempty convex set `𝒴`
(p.5–6), given as a nearest-point map. The supremum over `𝒵` on the left is written as a bound
for every `z ∈ 𝒵`; `sup_{z∈𝒵} L(z)` is `sSup (L '' Z)`, finite by Assumption 1. -/
theorem lemma_1 {dx dy dz : ℕ} {Ω : Type*} (D : Data dx dy Ω) (c : Vec dz → Vec dy → ℝ)
    (Z : Set (Vec dz)) (𝒴 : Set (Vec dy)) (proj : Vec dy → Vec dy)
    (h𝒴 : Convex ℝ 𝒴) (hproj : ResidualsDRO.Wass.IsNearestPointProj 𝒴 proj)
    (L : Vec dz → ℝ) (hA1 : Assumption1 c Z 𝒴 L)
    (x : Vec dx) (n : ℕ) (ω : Ω) (hFI : ∀ i : Fin n, fiScenario D x ω i ∈ 𝒴) :
    ∀ z ∈ Z, |gER D c proj x n ω z - gFI D c x n ω z| ≤
      sSup (L '' Z) * empMean n (fun i => ‖epsTilde D x n ω i‖) := by sorry

end CovariateSAA

