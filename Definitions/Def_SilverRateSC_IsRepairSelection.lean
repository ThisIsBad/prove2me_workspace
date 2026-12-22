import Mathlib

open Classical

namespace SilverRateSC

/-- The start `j*` of the shortest suffix `h_{j*}, …, h_r` whose stepsizes sum to more than
`S_0/8`: the largest `j ≤ r` with `∑_{t=j}^r h_t > S_0/8`. -/
noncomputable def suffixStart (S₀ : ℝ) (r : ℕ) (h : ℕ → ℝ) : ℕ :=
  Nat.findGreatest (fun j => S₀ / 8 < ∑ t ∈ Finset.Icc j r, h t) r

/-- **The repair checkpoint selection rule** (§4.2). For stepsizes `h_1, …, h_r ≥ 0` of the
unselected tail with `S := h_1 + ⋯ + h_r ≥ S_0 > 0`, select `q ∈ {1, 2}` checkpoints from the
shortest suffix whose stepsizes sum to more than `S_0/8`:
* if this suffix contains a stepsize `h_t ≥ S_0/16`, select one such index as the only
  checkpoint `t_1`;
* otherwise, select `t_1 < t_2` in the suffix with `b_1, b_2 ≥ S_0/(64 r²)` and
  `s_2 := ∑_{t=t_1+1}^{t_2−1} h_t ≤ min{b_1, b_2}`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §4.2, "Repair checkpoint selection rule", p. 18.

**Formalization Note** The rule is nondeterministic, so it is a predicate on the selected list
`ts = [t_1]` or `[t_1, t_2]` (1-based positions). The suffix starts at `suffixStart S₀ r h`
(`Nat.findGreatest`; under `S > S_0/8` it is at least `1`). -/
def IsRepairSelection (S₀ : ℝ) (r : ℕ) (h : ℕ → ℝ) (ts : List ℕ) : Prop :=
  ((∃ t, suffixStart S₀ r h ≤ t ∧ t ≤ r ∧ S₀ / 16 ≤ h t) ∧
      ∃ t₁, ts = [t₁] ∧ suffixStart S₀ r h ≤ t₁ ∧ t₁ ≤ r ∧ S₀ / 16 ≤ h t₁) ∨
    ((¬ ∃ t, suffixStart S₀ r h ≤ t ∧ t ≤ r ∧ S₀ / 16 ≤ h t) ∧
      ∃ t₁ t₂, ts = [t₁, t₂] ∧ t₁ < t₂ ∧ suffixStart S₀ r h ≤ t₁ ∧ t₂ ≤ r ∧
        S₀ / (64 * (r : ℝ) ^ 2) ≤ h t₁ ∧ S₀ / (64 * (r : ℝ) ^ 2) ≤ h t₂ ∧
        ∑ t ∈ Finset.Ioo t₁ t₂, h t ≤ min (h t₁) (h t₂))

end SilverRateSC
