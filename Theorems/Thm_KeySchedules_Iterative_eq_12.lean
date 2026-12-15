import Mathlib
import Definitions.Def_KeySchedules_Iterative_Schedule

namespace KeySchedules.Iterative

/-- Proof of Lemma 3.2, Step 1, Eq. (12) (p. 12): for `h : G^r → [0, 1]` and balanced `Out`,
every master key `s` has `E_φ h(KS_φ(s)) ≤ α + r(r − 1)/|S|`, and averaging over `s`,
`μ = E_φ X(φ) ≤ α + r(r − 1)/|S|`, where `α = E_{k←G^r} h(k)`. No `r ≤ |S|` is assumed. -/
theorem eq_12 {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1) :
    (∀ s : S,
      (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, h (KS Out r φ s)
        ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ)) ∧
    meanMu Out h ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by sorry

end KeySchedules.Iterative

