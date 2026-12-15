import Mathlib
import Definitions.Def_StationaryBwK_Play
import Definitions.Def_StationaryBwK_Model
import Definitions.Def_StationaryBwK_Regret

open MeasureTheory

namespace StationaryBwK

/-- **Azuma–Hoeffding with a union bound** (Fikioris & Tardos, arXiv:2302.14686v2, proof of
Lemma 5.1, p.16). Against any adaptive adversary and any player satisfying the model of §2 and
Algorithm 1: for any `δ₃ > 0`, with probability at least `1 − δ₃`, for all `T′ ∈ [T]` and all
`a ∈ [K]`, `Z_{T′}(a) − Z_0(a) ≥ −(1 + 1/ρ) √(2T log(TK/δ₃))`.

**Formalization Note.** "With probability at least `1 − δ₃`" is a measurable event of measure at
least `1 − δ₃`. The printed chain continues with `≥ −Reg_max(T, δ₃)`, an `O(·)` absorption that is
not part of this statement. -/
theorem azuma_Z {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ m0) {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (a₀ : Fin K) (R : ℕ → Ω → Fin K → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ)
    (A : ℕ → Ω → Fin K) (I : ℕ → Ω → Option (Fin d))
    (hEnv : IsBwKEnvironment ℋ T a₀ R C) (hPlayer : IsBwKPlayer μ ℋ T R C A I) :
    ∀ δ₃ : ℝ, 0 < δ₃ → ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ₃ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ T' ∈ Finset.Icc 1 T, ∀ a : Fin K,
        -azumaTerm T K (rho T B) δ₃ ≤
          zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I T' a ω -
            zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I 0 a ω := by sorry

end StationaryBwK

