import Mathlib
import Definitions.Def_StationaryBwK_Play
import Definitions.Def_StationaryBwK_Model

open MeasureTheory

namespace StationaryBwK

/-- **`Z_τ(a)` is a martingale with bounded increments** (Fikioris & Tardos, arXiv:2302.14686v2,
proof of Lemma 5.1, p.16: "We notice that for every `a`, `Z_τ(a)` is a martingale" and
"`|Z_τ(a) − Z_{τ−1}(a)| ≤ 1 + 1/ρ`"). Against any adaptive adversary and any player satisfying the
model of §2 and Algorithm 1, for every action `a`, the process
`Z_τ(a) = Σ_{t=1}^{τ} (R_t(a) − r_t(a)) + Σ_{t=1}^{τ} (1[I_t > 0]/ρ) (c_{t,I_t}(a) − C_{t,I_t}(a))`,
`τ ∈ {0} ∪ [T]`, is a martingale with respect to the history, and almost surely
`|Z_τ(a) − Z_{τ−1}(a)| ≤ 1 + 1/ρ` for `τ ∈ [T]`.

**Formalization Note.** The process is indexed by `ℕ` and stopped at `T` (`Z_{min(τ,T)}(a)`), so
it is constant after round `T`. The printed `C_{t,I_t}(A)` is read as `C_{t,I_t}(a)`. The
martingale property uses the player's no-knowledge condition (`IsBwKPlayer`). -/
theorem martingale_Z {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ m0) {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (a₀ : Fin K) (R : ℕ → Ω → Fin K → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ)
    (A : ℕ → Ω → Fin K) (I : ℕ → Ω → Option (Fin d))
    (hEnv : IsBwKEnvironment ℋ T a₀ R C) (hPlayer : IsBwKPlayer μ ℋ T R C A I) (a : Fin K) :
    Martingale
        (fun τ ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (min τ T) a ω) ℋ μ ∧
      ∀ τ ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
        |zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I τ a ω -
            zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (τ - 1) a ω| ≤ 1 + 1 / rho T B := by sorry

end StationaryBwK

