import Mathlib
import Definitions.Def_FoundationsRL_GeneralDM_Protocol

namespace StatComplexityDM.LowerBound

open FoundationsRL.GeneralDM

/-- A probability distribution on a finite type: nonnegative weights summing to one
(`Δ(X)`, arXiv:2112.13487v3, §2, p. 10). -/
def IsDist {X : Type*} [Fintype X] (μ : X → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- A model is a probability kernel from decisions to outcomes, `M : Π → Δ(R × O)`
(§1.1, p. 5; §2, p. 9), on finite alphabets: every `m π` is a probability vector. -/
def IsModel {S Y : Type*} [Fintype Y] (m : S → Y → ℝ) : Prop :=
  ∀ π, IsDist (m π)

/-- `piStar` selects a maximizer of every model's mean reward, `π_M := arg max_{π∈Π} f^M(π)` (p. 5). -/
def IsArgmaxSel {S Y : Type*} [Fintype S] [Fintype Y] (rew : Y → ℝ)
    (piStar : (S → Y → ℝ) → S) : Prop :=
  ∀ m π, fM rew m π ≤ fM rew m (piStar m)

/-- The L∞-localized class (12), p. 12: with `g^M(π) := f^M(π_M) − f^M(π)`,
`M^∞_ε(M̄) = {M ∈ M : |g^M(π) − g^{M̄}(π)| ≤ ε ∀ π ∈ Π}`. -/
def linfLocalized {S Y : Type*} [Fintype S] [Fintype Y] (𝓜 : Set (S → Y → ℝ)) (rew : Y → ℝ)
    (piStar : (S → Y → ℝ) → S) (mbar : S → Y → ℝ) (ε : ℝ) : Set (S → Y → ℝ) :=
  {m ∈ 𝓜 | ∀ π, |(fM rew m (piStar m) - fM rew m π) - (fM rew mbar (piStar mbar) - fM rew mbar π)| ≤ ε}

end StatComplexityDM.LowerBound
