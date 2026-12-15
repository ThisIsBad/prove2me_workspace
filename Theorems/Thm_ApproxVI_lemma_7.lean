import Mathlib
import Definitions.Def_ApproxVI_euclNorm
import Definitions.Def_ApproxVI_tSeq

namespace ApproxVI

open MeasureTheory Filter Topology

/-- **Lemma 7**, Ramaswamy & Bhatnagar, *Analyzing Approximate Value Iteration Algorithms*,
arXiv:1709.04673v5, p.27: let `{t_{m(n)}, t_{l(n)}}` be such that `t_{l(n)} > t_{m(n)}`,
`t_{m(n+1)} > t_{l(n)}` and `lim (t_{l(n)} − t_{m(n)}) = 0`. Fix `c > 0` and let
`ψₙ := ‖Σ_{i=m(n)}^{l(n)−1} a(i) M_{i+1}‖`. Then `P({ψₙ > c} i.o.) = 0` within the context of
the projective scheme (18).

"Within the context of the projective scheme" (proof, p.27): the step sizes satisfy (AV4);
`(Mₙ, ℱₙ)` is a square-integrable martingale difference sequence with
`E[‖Mₙ₊₁‖² | ℱₙ] ≤ K(1 + ‖xₙ‖²)` ((AV5) at the projective iterates `xₙ`); and almost surely
`sup ‖xₙ‖ ≤ C₁ < ∞`.

**Formalization Note** `‖·‖` is the Euclidean norm; `tₙ = Σ_{m<n} a(m)` (`tSeq`). The block
indices `m(n), l(n)` may depend on the sample point (the proof of Lemma 4 on p.28 applies the
lemma to such indices); their hypotheses are required for every sample point.
`P({ψₙ > c} i.o.) = 0` is written `∀ᵐ ω, ∀ᶠ n, ψₙ(ω) ≤ c`. The iterates `xₙ` enter only
through the conditional variance bound and the almost-sure bound `C₁`. -/
theorem lemma_7 {d : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    (a : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop)
    (ha_sq : Summable fun n => a n ^ 2)
    (M x : ℕ → Ω → Fin d → ℝ)
    (hM_adapt : ∀ n, StronglyMeasurable[ℱ (n + 1)] (M (n + 1)))
    (hM_sq : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_mds : ∀ n, μ[M (n + 1) | ℱ n] =ᵐ[μ] 0)
    (K : ℝ) (hK : 0 < K)
    (hM_var : ∀ n, μ[fun ω => euclNorm (M (n + 1) ω) ^ 2 | ℱ n]
      ≤ᵐ[μ] fun ω => K * (1 + euclNorm (x n ω) ^ 2))
    (C₁ : ℝ) (hx_bdd : ∀ᵐ ω ∂μ, ∀ n, euclNorm (x n ω) ≤ C₁)
    (m l : ℕ → Ω → ℕ)
    (hml : ∀ ω n, tSeq a (m n ω) < tSeq a (l n ω))
    (hlm : ∀ ω n, tSeq a (l n ω) < tSeq a (m (n + 1) ω))
    (hlim : ∀ ω, Tendsto (fun n => tSeq a (l n ω) - tSeq a (m n ω)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      euclNorm (∑ i ∈ Finset.Ico (m n ω) (l n ω), a i • M (i + 1) ω) ≤ c := by sorry

end ApproxVI

