import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace RiskDistMDP.DPP

/-- A measure on `ℝ` lies in `𝒫_b(ℝ)` (arXiv:2203.09612v4, §2, p.5): it is a probability measure
whose support is contained in `[-n, n]` for some `n ∈ ℕ`, i.e. `𝒫_b(ℝ) = ⋃_n 𝒫([-n,n])`. -/
def InPb (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ n : ℕ, μ (Icc (-(n : ℝ)) n)ᶜ = 0

/-- A measure on `ℝ²` lies in `𝒫_b(ℝ²)` (arXiv:2203.09612v4, §2, p.5, "in a similar manner"):
a probability measure supported in `[-n, n]²` for some `n ∈ ℕ`. -/
def InPb2 (ζ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure ζ ∧ ∃ n : ℕ, ζ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n)ᶜ = 0

/-- **Law-invariant convex risk measure at the level of distributions** (arXiv:2203.09612v4,
Definition 2.3, p.7), with axiom (iii) corrected. A functional `σ : 𝒫_b(ℝ) → (−∞, ∞]` such that
for all `μ, μ' ∈ 𝒫_b(ℝ)`:

* (o) `σ(μ) ≠ −∞` (the codomain is `(−∞, ∞]`);
* (i) `σ(μ ∗ δ_c) = σ(μ) + c` for every `c ∈ ℝ`;
* (ii) `μ((−∞,r]) ≥ μ'((−∞,r])` for all `r` implies `σ(μ) ≤ σ(μ')`;
* (iii) for `ζ ∈ 𝒫_b(ℝ²)` with marginals `ζ₀, ζ₁` and `θ ∈ [0,1]`, writing `ζ_θ` for the law of
  `(1 − θ) r₀ + θ r₁` under `ζ`, `σ(ζ_θ) ≤ (1 − θ) σ(ζ₀) + θ σ(ζ₁)`.

**Formalization Note** `σ` is a function on all of `Measure ℝ` with values in `EReal`; the axioms
are imposed only on `𝒫_b(ℝ)` (`InPb`), and its values elsewhere are irrelevant. `μ ∗ δ_c` is the
push-forward of `μ` under `r ↦ r + c`; `ζ_θ` is the push-forward of `ζ` under
`(r₀, r₁) ↦ (1 − θ) r₀ + θ r₁`, which is the measure the page characterizes by its distribution
function. The printed (iii) reads `σ(ζ_θ) ≤ θ σ(ζ₀) + (1 − θ) σ(ζ₁)`: the weights are crossed. With
the printed weights, (iii) at `θ = 0`, `ζ = δ_{(1,0)}` gives `σ(δ₁) ≤ σ(δ₀)` while (i) gives
`σ(δ₁) = σ(δ₀) + 1`, so `σ(δ₀) = +∞` for every such `σ`, contradicting Assumption 2.6; the
corrected weights are those of Definition 2.2 (iii) and Remark 2.5. EReal products use
`0 · (+∞) = 0`. -/
def IsDistRiskMeasure (σ : Measure ℝ → EReal) : Prop :=
  (∀ μ, InPb μ → σ μ ≠ ⊥) ∧
  (∀ μ, InPb μ → ∀ c : ℝ, σ (μ.map (fun r => r + c)) = σ μ + c) ∧
  (∀ μ μ', InPb μ → InPb μ' → (∀ r : ℝ, μ' (Iic r) ≤ μ (Iic r)) → σ μ ≤ σ μ') ∧
  (∀ ζ : Measure (ℝ × ℝ), InPb2 ζ → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    σ (ζ.map (fun p => (1 - θ) * p.1 + θ * p.2)) ≤
      ((1 - θ : ℝ) : EReal) * σ (ζ.map Prod.fst) + (θ : EReal) * σ (ζ.map Prod.snd))

/-- A distribution-level risk measure is **normalized** (arXiv:2203.09612v4, Definition 2.3, p.7)
if `σ(δ₀) = 0`. -/
def Normalized (σ : Measure ℝ → EReal) : Prop :=
  σ (Measure.dirac 0) = 0

end RiskDistMDP.DPP
