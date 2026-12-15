import Mathlib
import Definitions.Def_StationaryBwK_Benchmark
import Definitions.Def_StationaryBwK_StationarySeq
import Definitions.Def_StationaryBwK_Play
import Definitions.Def_StationaryBwK_Model
import Definitions.Def_StationaryBwK_Regret

open MeasureTheory

namespace StationaryBwK

/-- **Theorem 5.2** (Fikioris & Tardos, *Approximately Stationary Bandits with Knapsacks*,
arXiv:2302.14686v2, Theorem 5.2, p.10; proof pp.15–18). Against an adaptive `(σr, σc)`-stationary
adversary, the reward of Algorithm 1 satisfies, for any `δ > 0`, with probability at least `1 − δ`,
`REW ≥ (ρ + σr (σc − ρ)⁺) OPT_FD − Err(δ)`, where
`Err(δ) = Reg_max(T, δ/3) + Reg_min(T, δ/3) + (1 + 1/ρ)√(2T log(3TK/δ)) + 1/ρ`.

Setting: `T ≥ 1` rounds, `d` resources with budget `0 < B ≤ T` each, `ρ = B/T`, `K` actions
including a null action `a₀`, `σr, σc ∈ [0, 1]`; `R, C` the adversary's rewards and consumptions,
`A, I` the choices of `Alg_max` and `Alg_min`, whose guarantees (4) and (5) hold with the functions
`Regmax`, `Regmin`.

**Formalization Note.** The printed error `Reg_max(T, δ) + Reg_min(T, δ)` is defined only up to
`O(·)` in (4)–(5); `Err(δ)` (`lagrErr`) is the explicit error the proof yields. Algorithm 1's
subroutines enter only through (4) and (5). `OPT_FD` is the random variable `optFDRand`. -/
theorem theorem_5_2 {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ m0) {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (a₀ : Fin K) (R : ℕ → Ω → Fin K → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ)
    (A : ℕ → Ω → Fin K) (I : ℕ → Ω → Option (Fin d))
    (hEnv : IsBwKEnvironment ℋ T a₀ R C) (hPlayer : IsBwKPlayer μ ℋ T R C A I)
    (σr σc : ℝ) (hσr₀ : 0 ≤ σr) (hσr₁ : σr ≤ 1) (hσc₀ : 0 ≤ σc) (hσc₁ : σc ≤ 1)
    (hStat : IsStationaryAdversary μ ℋ T σr σc R C)
    (Regmax Regmin : ℝ → ℝ) (h4 : MaxRegretBound μ T B R C A I Regmax)
    (h5 : MinRegretBound μ T B R C A I Regmin) :
    ∀ δ : ℝ, 0 < δ → ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E,
        (rho T B + σr * max (σc - rho T B) 0) * optFDRand μ ℋ T B R C ω -
            lagrErr T K (rho T B) Regmax Regmin δ ≤ rew T B R C A ω := by sorry

end StationaryBwK

