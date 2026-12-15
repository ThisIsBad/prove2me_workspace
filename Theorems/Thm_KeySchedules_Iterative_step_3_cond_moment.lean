import Mathlib
import Definitions.Def_KeySchedules_Iterative_Schedule

namespace KeySchedules.Iterative

/-- Proof of Lemma 3.2, Step 3 (p. 13): for every pair `(s, z)` with `Pr[E_{s,z}] > 0` and every
`θ ≥ 0`, `E[e^{θX} | E_{s,z}] ≤ e^{2r²θ/|S|} F(θ)`, where `F(θ) = E e^{θX}` and `φ` is uniform. -/
theorem step_3_cond_moment {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S]
    [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (s : S) (z : Fin r → S) (hpos : ∃ φ : Equiv.Perm S, statePath φ r s = z)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    condMgf Out h s z θ
      ≤ Real.exp (2 * (r : ℝ) ^ 2 * θ / (Fintype.card S : ℝ)) * mgfF Out h θ := by sorry

end KeySchedules.Iterative

