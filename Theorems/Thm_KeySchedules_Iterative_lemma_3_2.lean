import Mathlib
import Definitions.Def_KeySchedules_Iterative_Schedule

namespace KeySchedules.Iterative

/-- Lemma 3.2 (p. 11): for the key schedule (8) and `h : G^r → [0, 1]`, for every `u ≥ 0`,
`Pr_φ[E_{s←S} h(KS_φ(s)) > (e − 1) E_{k←G^r} h(k) + (2r²/|S|)(u + 1)] ≤ e^{−u}`, for `φ`
uniform on the permutations of `S`; stated as a count of permutations. -/
theorem lemma_3_2 {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1) (u : ℝ) (hu : 0 ≤ u) :
    ({φ : Equiv.Perm S | avgX Out h φ >
        (Real.exp 1 - 1) * alphaMean h + 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ) * (u + 1)}.ncard
        : ℝ)
      ≤ Real.exp (-u) * (Fintype.card (Equiv.Perm S) : ℝ) := by sorry

end KeySchedules.Iterative

