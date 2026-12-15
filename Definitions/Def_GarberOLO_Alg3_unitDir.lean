import Mathlib

namespace GarberOLO.Alg3

/-- **The normalized vector v̄** (Lemma 1).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, Lemma 1, p. 6: "for any vector v ∈ ℝᵈ we denote v̄ := v/‖v‖ if ‖v‖ > 0; 0 if ‖v‖ = 0".

`unitDir v` is `‖v‖⁻¹ • v` for `v ≠ 0` and `0` for `v = 0` (`v ≠ 0 ↔ ‖v‖ > 0`). -/
noncomputable def unitDir {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if v = 0 then 0 else ‖v‖⁻¹ • v

end GarberOLO.Alg3
