import Mathlib

namespace GarberOLO.Alg3

/-- **The negative part c⁻ of a vector** (Lemma 1).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, Lemma 1, p. 6: "c⁻ equals c on all negative coordinates and zero everywhere else".

`cMinus c` has coordinates `min (c i) 0` (so `c = cPlus c + cMinus c` and `cMinus c ≤ 0`). -/
noncomputable def cMinus {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => min (c i) 0)

end GarberOLO.Alg3
