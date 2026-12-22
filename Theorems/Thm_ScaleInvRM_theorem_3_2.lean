import Mathlib
import Definitions.Def_ScaleInvRM_RegretMatching

namespace ScaleInvRM

/-- Theorem 3.2 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Theorem 3.2 (RVU bound for IR-PRM(+)), p. 7 (PDF 9)).
For IR-PRM and IR-PRM+ with any initialization `r̃(1) ≥ 0`, any predictions and any utilities, for every
horizon `T`:
`max_{x* ∈ Δ(n)} ∑_{t=1}^T ⟨x* − x(t), u(t)⟩ ≤ √(‖r̃(1)‖₂² + ∑_{t=1}^T ‖g(t)‖₂²) − (1/(2n)) ∑_{t=1}^T ‖[r̃(t)]₊‖₂ ‖x(t) − x̃(t)‖₂²`,
with `g(t) = u(t) − m̂(t) − ⟨u(t) − m̂(t), x(t)⟩1` and `n = |ι|`.

**Formalization Note.** `m̂(t)` (`mm`) is the prediction after line 6 of Algorithm 2 (`0` when
`[r̃(t)]₊ = 0`), which is the `m(t)` that `g(t)` uses. The square root covers only the first two terms
(last display of the proof, p. 7). Both algorithms are covered by the flag `plus`. -/
theorem theorem_3_2 {ι : Type} [Fintype ι] [Nonempty ι] (plus : Bool)
    (m u rt xt mm r x : ℕ → ι → ℝ) (h : IsIRPRMRun plus m u rt xt mm r x) (T : ℕ) :
    regret (stdSimplex ℝ ι) x u T ≤
      Real.sqrt (l2 (rt 1) ^ 2 + ∑ t ∈ Finset.Icc 1 T, l2 (instRegret (u t - mm t) (x t)) ^ 2) -
        (1 / (2 * (Fintype.card ι : ℝ))) *
          ∑ t ∈ Finset.Icc 1 T, l2 (posPart (rt t)) * l2 (x t - xt t) ^ 2 := by sorry

end ScaleInvRM

