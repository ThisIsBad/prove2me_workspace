import Mathlib
import Definitions.Def_PolarizedLearning_Model

open MeasureTheory Filter Topology

namespace PolarizedLearning

/-- **The consumption rate converges almost surely to a fixed point of the mean consumption map**,
Kadiyala–Shin, *Social Learning and Content Quality under Polarization*, MSOM (2024),
doi:10.1287/msom.2022.0533, e-companion, (EC.3) and conditions (A1.1)–(A1.5), p. ec1 (PDF 33), and
proof of Theorem 2, p. ec2 (PDF 34): "These conditions imply that the process
`{x_t : t ≥ 1}` converges with probability one", with `h(x*, q) = 0` at the limit.

Let `v_1, v_2, …` be `{0,1}`-valued and adapted to a filtration `(ℱ_t)`, let
`n_t = Σ_{s=1}^{t−1} v_s`, and let `k` be continuous on `[0,1]` with
`E[v_t | ℱ_{t−1}] = k(n_t / t)` almost surely for every `t ≥ 2`. Then almost surely there is
`x_∞ ∈ [0,1]` with `k(x_∞) = x_∞` such that the consumption rate `x_t = n_t/(t − 1)` and
`n_t / t` both converge to `x_∞`.

**Formalization Note.** The paper applies Kushner–Yin (2003), Ch. 5, Thm 2.1 to the model's own
drift `h(x, q) = k(x) − x` of (EC.4); here `k` is any function continuous on `[0,1]`. The
conditional law is stated at `n_t / t`, the statistic of (4)–(5), so no bias term `β_t` appears.
For `t ≤ 1` the quotients use Lean's `a / 0 = 0`; only the limit is asserted. -/
theorem consumptionRate_converges {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (v : ℕ → Ω → ℝ)
    (hv01 : ∀ t ω, v t ω = 0 ∨ v t ω = 1) (hadapt : Adapted ℱ v)
    (k : ℝ → ℝ) (hk : ContinuousOn k (Set.Icc 0 1))
    (hlaw : ∀ t : ℕ, 2 ≤ t →
      μ[v t | ℱ (t - 1)] =ᵐ[μ] fun ω => k (viewCount v t ω / (t : ℝ))) :
    ∀ᵐ ω ∂μ, ∃ xInf ∈ Set.Icc (0 : ℝ) 1, k xInf = xInf ∧
      Tendsto (fun t : ℕ => viewCount v t ω / ((t : ℝ) - 1)) atTop (𝓝 xInf) ∧
      Tendsto (fun t : ℕ => viewCount v t ω / (t : ℝ)) atTop (𝓝 xInf) := by sorry

end PolarizedLearning

