import Mathlib

namespace ShadowBootstrap

open Classical in
/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma 7.2, p.28 ([HKOT23, Proposition 2.4]): "selecting one output using pairwise distances".
Among the `R + 1` outputs `X_0, …, X_R`, return the first `X_i` such that more than half of all
outputs (itself included) lie within distance `2r` of it, and `X_0` if there is none.

**Formalization Note** Only pairwise distances and the radius `r` are used. The space is a
pseudometric space: the trace distance between pure states, applied to unit vectors, ignores a
global phase. -/
noncomputable def select {X : Type} [PseudoMetricSpace X] {R : ℕ} (r : ℝ) (v : Fin (R + 1) → X) :
    X :=
  match (List.finRange (R + 1)).find? (fun i =>
      decide (R + 1 < 2 * (Finset.univ.filter fun j => dist (v i) (v j) ≤ 2 * r).card)) with
  | some i => v i
  | none => v 0

end ShadowBootstrap
