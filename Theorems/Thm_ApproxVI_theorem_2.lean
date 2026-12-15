import Mathlib
import Definitions.Def_ApproxVI_wNorm
import Definitions.Def_ApproxVI_euclNorm
import Definitions.Def_ApproxVI_IsAVI

namespace ApproxVI

open MeasureTheory Filter

/-- **Theorem 2** (corrected), Ramaswamy & Bhatnagar, *Analyzing Approximate Value Iteration
Algorithms*, arXiv:1709.04673v5, p.16. Under (AV1)–(AV5) (§3.1, p.7) the AVI recursion (5)
(p.6) is stable, `sup_n ‖Jₙ‖ < ∞` a.s., and almost surely
`limsup_n ‖Jₙ − J*‖_ν ≤ ε/(1 − α)`.

The printed convergence clause ("converges to … some point in `{J | ‖TJ − J‖_ν ≤ ε}`") is
false: a two-state discounted Bellman operator with swapped transitions, `γ = 0.9`, `ε = 1`,
`a(n) = (n+1)^{−0.51}`, `M ≡ 0` and errors switching between `(1, 1)` and `(1, −1)` satisfies
(AV1)–(AV5) while `‖TJₙ − Jₙ‖_∞ ≈ 1.8 > ε` infinitely often. The second clause above replaces
it; its radius is attained by `T J = J* + α(J − J*)` with constant errors.

Hypotheses:
* (AV1): `‖Tx − Ty‖_ν ≤ α‖x − y‖_ν`, `0 < α < 1`, weights `νᵢ > 0`; `J*` with `T J* = J*`;
* (AV3): almost surely `limsup ‖εₙ‖_ν ≤ ε` for a fixed `ε > 0`;
* (AV4): `a(n) ≥ 0`, `Σ a(n) = ∞`, `Σ a(n)² < ∞`;
* (AV5): `(Mₙ, ℱₙ)` a square-integrable martingale difference sequence,
  `E[Mₙ₊₁ | ℱₙ] = 0`, `E[‖Mₙ₊₁‖² | ℱₙ] ≤ K(1 + ‖Jₙ‖²)` with `K > 0`;
* the recursion (5) on every sample path, `J₀` and `εₙ` `ℱₙ`-measurable, `Mₙ₊₁`
  `ℱₙ₊₁`-measurable.

**Formalization Note** `ℝ^d` is `Fin d → ℝ`; `‖·‖` is the Euclidean norm `euclNorm`. `T` is
any map satisfying (AV1) (the page's `T` is the Bellman operator (3)); (AV2) is not assumed
because (AV1) implies it. The filtration is any filtration to which the data are adapted (the
page's `ℱₙ = σ⟨J_m, ε_m | m ≤ n⟩` is one; adaptedness of `J_{n+1}` then follows from the
recursion). Each `limsup … ≤ b` is written `∀ δ > 0, eventually … ≤ b + δ`. -/
theorem theorem_2 {d : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (α : ℝ) (hα : 0 < α ∧ α < 1)
    (T : (Fin d → ℝ) → (Fin d → ℝ))
    (hT : ∀ x y, wNorm ν (T x - T y) ≤ α * wNorm ν (x - y))
    (Jstar : Fin d → ℝ) (hJstar : T Jstar = Jstar)
    (ε : ℝ) (hε : 0 < ε)
    (a : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop)
    (ha_sq : Summable fun n => a n ^ 2)
    (J e M : ℕ → Ω → Fin d → ℝ)
    (hAVI : ∀ ω, IsAVI T a (fun n => J n ω) (fun n => e n ω) (fun n => M n ω))
    (hJ0 : StronglyMeasurable[ℱ 0] (J 0))
    (he_adapt : ∀ n, StronglyMeasurable[ℱ n] (e n))
    (hM_adapt : ∀ n, StronglyMeasurable[ℱ (n + 1)] (M (n + 1)))
    (hM_sq : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_mds : ∀ n, μ[M (n + 1) | ℱ n] =ᵐ[μ] 0)
    (K : ℝ) (hK : 0 < K)
    (hM_var : ∀ n, μ[fun ω => euclNorm (M (n + 1) ω) ^ 2 | ℱ n]
      ≤ᵐ[μ] fun ω => K * (1 + euclNorm (J n ω) ^ 2))
    (hAV3 : ∀ᵐ ω ∂μ, ∀ δ > 0, ∀ᶠ n in atTop, wNorm ν (e n ω) ≤ ε + δ) :
    ∀ᵐ ω ∂μ, (∃ C : ℝ, ∀ n, euclNorm (J n ω) ≤ C) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, wNorm ν (J n ω - Jstar) ≤ ε / (1 - α) + δ := by sorry

end ApproxVI

