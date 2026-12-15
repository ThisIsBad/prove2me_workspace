import Mathlib
import Definitions.Def_KeySchedules_Iterative_Schedule

namespace KeySchedules.Iterative

/-- Proof of Lemma 3.2, Step 3 (p. 13): for `θ ≥ 0`,
* `F′(θ) = E[X e^{θX}]`;
* `E[X e^{θX}] = (1/|S|) ∑_{s,z} h̃(z) Pr[E_{s,z}] E[e^{θX} | E_{s,z}]`, the sum over the pairs
  with `Pr[E_{s,z}] > 0`;
* `E[X e^{θX}] ≤ μ e^{2r²θ/|S|} F(θ)`;
* `log F(θ) ≤ (μ|S|/(2r²)) (e^{2r²θ/|S|} − 1)`. -/
theorem step_3_log_F {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S]
    [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    HasDerivAt (mgfF Out h)
      ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (θ * avgX Out h φ)) θ ∧
    (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (θ * avgX Out h φ)
      = (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
          ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z},
            htilde Out h z *
              (({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
                (Fintype.card (Equiv.Perm S) : ℝ)) * condMgf Out h s z θ ∧
    (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (θ * avgX Out h φ)
      ≤ meanMu Out h * Real.exp (2 * (r : ℝ) ^ 2 * θ / (Fintype.card S : ℝ)) * mgfF Out h θ ∧
    Real.log (mgfF Out h θ)
      ≤ meanMu Out h * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2) *
          (Real.exp (2 * (r : ℝ) ^ 2 * θ / (Fintype.card S : ℝ)) - 1) := by sorry

end KeySchedules.Iterative

