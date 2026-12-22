import Mathlib
import Definitions.Def_ScaleInvRM_RegretMatching

namespace ScaleInvRM

/-- Section 3 claim, scale invariance of IR-PRM(+) (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, p. 6 (PDF 8): "Algorithm 2 is only
scale-invariant with the setting r(1) = 0"; definition of scale invariance, p. 5 (PDF 7)).
(1) IR-PRM and IR-PRM+ initialized with `r̃(1) = 0` are scale-invariant: for every `c > 0`, the run on the
scaled utilities `c·u(t)` and scaled predictions `c·m(t)` plays the same strategies `x(t)` at every
round as the run on `u(t)`, `m(t)`, when the arbitrary initial strategy `x̃(1)` is chosen the same.
(2) Only with that setting: on `n ≥ 2` actions, for every initialization `r̃(1) ≥ 0`, `r̃(1) ≠ 0`, there
are `c > 0`, utilities and predictions on which the two runs play different strategies at some round.

**Formalization Note.** The only arbitrary choice of a run with `r̃(1) = 0` is `x̃(1)` (line 3); the
fallback of line 14 is `x̃(t+1) = x(t)`. "The same rule for the arbitrary choices" is `x̃'(1) = x̃(1)`.
A run with `r̃(1) ≠ 0` has no arbitrary choice, so (2) quantifies over every pair of runs. The
predictions are scaled with the utilities, as the definition of scale invariance requires for a
predictive algorithm. Part (2) assumes `n ≥ 2`: with one action every algorithm plays the only strategy
and is scale-invariant, so the printed "only" fails at `n = 1` (DISPROOF.md). -/
theorem scale_invariance {ι : Type} [Fintype ι] [Nonempty ι] (plus : Bool) :
    (∀ c : ℝ, 0 < c → ∀ m u rt xt mm r x rt' xt' mm' r' x' : ℕ → ι → ℝ,
      IsIRPRMRun plus m u rt xt mm r x → rt 1 = 0 →
      IsIRPRMRun plus (fun t => c • m t) (fun t => c • u t) rt' xt' mm' r' x' → rt' 1 = 0 →
      xt' 1 = xt 1 → ∀ t : ℕ, 1 ≤ t → x' t = x t) ∧
    (2 ≤ Fintype.card ι → ∀ r₀ : ι → ℝ, (∀ i, 0 ≤ r₀ i) → r₀ ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ m u : ℕ → ι → ℝ, ∀ rt xt mm r x rt' xt' mm' r' x' : ℕ → ι → ℝ,
        IsIRPRMRun plus m u rt xt mm r x → rt 1 = r₀ →
        IsIRPRMRun plus (fun t => c • m t) (fun t => c • u t) rt' xt' mm' r' x' → rt' 1 = r₀ →
        ∃ t : ℕ, 1 ≤ t ∧ x' t ≠ x t) := by sorry

end ScaleInvRM

