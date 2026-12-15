import Mathlib
import Definitions.Def_StationaryBwK_Benchmark
import Definitions.Def_StationaryBwK_Play
import Definitions.Def_StationaryBwK_Model
import Definitions.Def_StationaryBwK_Regret

open MeasureTheory

namespace StationaryBwK

/-- **Lemma 5.1** (Fikioris & Tardos, arXiv:2302.14686v2, Lemma 5.1, (6), p.9; proof pp.15–16).
Against any adaptive adversary (no stationarity is assumed), let the player run Algorithm 1 with
subroutines satisfying (4) and (5). Then for every `δ > 0`, with probability at least `1 − δ`, for
**every** distribution of actions `A ∈ Δ([K])` with `max_{i,t} E_{a∼A}[c_{t,i}(a)] ≤ ρ`,
`REW ≥ Σ_{t=1}^{T} E_{a∼A}[r_t(a)] − Err(δ)`, where
`Err(δ) = Reg_max(T, δ/3) + Reg_min(T, δ/3) + (1 + 1/ρ)√(2T log(3TK/δ)) + 1/ρ` (`lagrErr`).

**Formalization Note.** The event does not depend on `A` (the proof's three events do not), so the
statement quantifies over `A` inside the event; the proof of Theorem 5.2 applies it to an `A` that
depends on the realized history. The printed error `Reg_max(T, δ) + Reg_min(T, δ)` is defined only up
to `O(·)`; `Err(δ)` is the error the proof on pp.15–16 yields with `δ₁ = δ₂ = δ₃ = δ/3`. -/
theorem lemma_5_1 {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ m0) {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (a₀ : Fin K) (R : ℕ → Ω → Fin K → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ)
    (A : ℕ → Ω → Fin K) (I : ℕ → Ω → Option (Fin d))
    (hEnv : IsBwKEnvironment ℋ T a₀ R C) (hPlayer : IsBwKPlayer μ ℋ T R C A I)
    (Regmax Regmin : ℝ → ℝ) (h4 : MaxRegretBound μ T B R C A I Regmax)
    (h5 : MinRegretBound μ T B R C A I Regmin) :
    ∀ δ : ℝ, 0 < δ → ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ p ∈ stdSimplex ℝ (Fin K),
        (∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
          expect p (fun a => cCond μ ℋ C t i a ω) ≤ rho T B) →
        ∑ t ∈ Finset.Icc 1 T, expect p (fun a => rCond μ ℋ R t a ω) -
            lagrErr T K (rho T B) Regmax Regmin δ ≤ rew T B R C A ω := by sorry

end StationaryBwK

