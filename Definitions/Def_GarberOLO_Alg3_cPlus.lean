import Mathlib

namespace GarberOLO.Alg3

/-- **The nonnegative part c⁺ of a vector** (Lemma 1).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, Lemma 1, p. 6: "Given c ∈ ℝᵈ write c = c⁺ + c⁻ where c⁺ equals to c on all non-negative
coordinates of c and zero everywhere else".

`cPlus c` has coordinates `max (c i) 0`. -/
noncomputable def cPlus {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => max (c i) 0)

end GarberOLO.Alg3
