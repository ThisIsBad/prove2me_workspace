import Mathlib
import Definitions.Def_PolarizedLearning_Model

open MeasureTheory Filter Topology

namespace PolarizedLearning

/-- **Theorem 2 (incomplete learning under polarization)**, Kadiyala–Shin, *Social Learning and
Content Quality under Polarization*, MSOM (2024), doi:10.1287/msom.2022.0533, §4.1.2, p. 14
(PDF 14), with Assumption 1 (p. 14) and the model of §3.2–§3.4 (pp. 8–14).

Fix the parameters (`p > 0`, `ϵ > 0`, `1/2 < α < 1`), the true quality `q ∈ {H, L}`, and a belief
kernel `Ψ` carried by the ML beliefs `Π(x)`, satisfying Assumption 1 where `Π(x)` is not a singleton,
with `x ↦ ∫ f(π, q) dΨ(x)(π)` continuous on `[0,1]`. Let `v_1, v_2, …` be `{0,1}`-valued
consumption decisions adapted to `(ℱ_t)` whose conditional consumption probability given
`ℱ_{t−1}` is `L + (H − L) ∫ f(π, q) dΨ(n_t/t)(π) + p(2u − 1)` for `t ≥ 2` ((EC.4)). Then there is a
random variable `Q_∞` such that, almost surely, the average quality estimate
`q̄_t = L + (H − L) ∫ f(π, q) dΨ(n_t/t)(π)` converges to `Q_∞`, with `Q_∞ < H` if `q = H` and
`Q_∞ > L` if `q = L`.

**Formalization Note.** The process is given through its one-step conditional law, which the
primitive model (signals, group memberships, outside options and beliefs drawn afresh) induces.
For `t ≤ 1` the quotient `n_t / t` uses Lean's `a / 0 = 0`; only the limit is asserted. -/
theorem theorem_2 (P : Params) (q : Quality) (Ψ : ℝ → Measure ℝ)
    (hΨ : IsBeliefKernel P Ψ) (hA1 : Assumption1 P Ψ)
    (hcont : ContinuousOn (fun x => ∫ π, f P.al π q ∂(Ψ x)) (Set.Icc 0 1))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (v : ℕ → Ω → ℝ)
    (hv01 : ∀ t ω, v t ω = 0 ∨ v t ω = 1) (hadapt : Adapted ℱ v)
    (hlaw : ∀ t : ℕ, 2 ≤ t →
      μ[v t | ℱ (t - 1)] =ᵐ[μ] fun ω => meanConsumption P q Ψ (viewCount v t ω / (t : ℝ))) :
    ∃ QInf : Ω → ℝ, ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℕ => avgQuality P q Ψ (viewCount v t ω / (t : ℝ))) atTop (𝓝 (QInf ω)) ∧
      (q = .high → QInf ω < P.H) ∧ (q = .low → P.L < QInf ω) := by sorry

end PolarizedLearning

