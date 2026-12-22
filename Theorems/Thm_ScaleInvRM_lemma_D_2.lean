import Mathlib
import Definitions.Def_ScaleInvRM_RegretMatching
import Definitions.Def_ScaleInvRM_VIP

namespace ScaleInvRM

/-- Lemma D.2 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Lemma D.2, p. 27 (PDF 29)), corrected: bounded predictions.
IR-PRM+ initialized with `r̃(1) = 0` satisfies the one-step improvement property (Assumption 5.6) on
`Δ(n)` along every run whose predictions are bounded: there is `c > 0`, independent of the horizon,
with `c · max_{x' ∈ Δ} ⟨m̂(t), x' − x̃(t)⟩ ≤ ‖x(t) − x̃(t)‖₂ · √(∑_{τ=1}^T ‖u(τ) − m̂(τ)‖₂²)` for all
`T` and `t ≤ T`.

**Formalization Note.** `m̂` (`mm`) is the prediction after line 6 of Algorithm 2 (the one Assumption 5.2
calls `m(t)`). The constant `c` may depend on the run (instance-dependent, not `T`-dependent, as `≳`
allows, p. 15). Without bounded predictions the property fails (DISPROOF.md); in Section 5 the
predictions `F(x̃(t))` are bounded because `F` is continuous on a compact set. -/
theorem lemma_D_2 {ι : Type} [Fintype ι] [Nonempty ι] (m u rt xt mm r x : ℕ → ι → ℝ)
    (h : IsIRPRMRun true m u rt xt mm r x) (h0 : rt 1 = 0)
    (hm : ∃ B : ℝ, ∀ t : ℕ, 1 ≤ t → l2 (m t) ≤ B) :
    OneStepImprovement (stdSimplex ℝ ι) xt mm x u := by sorry

end ScaleInvRM

