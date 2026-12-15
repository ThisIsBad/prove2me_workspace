import Mathlib

namespace GarberOLO.Alg3

/-- **The output of the Separation-or-Decomposition procedure** (Lemma 5).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, Lemma 5, pp. 9–10: the procedure either "declare[s] Problem (4) feasible and return[s] the
vector w", or "complete[s] N iterations without declaring Problem (4) feasible", in which case
"(v₁, s₁), …, (v_N, s_N) [are] the outputs of the extended approximation oracle gathered
throughout the run of the algorithm".

A value `o : SDOut d N` records: `o.isSep` (`true` when a vector `w` was returned),
`o.w` (the returned vector; meaningful when `o.isSep = true`), `o.vs` (the N oracle outputs
`(vᵢ, sᵢ)` in order; meaningful when `o.isSep = false`), and `o.calls`, the number of
iterations executed, which is the number of calls to the extended oracle, hence to O_K. -/
structure SDOut (d N : ℕ) where
  /-- `true` iff the procedure returned a separating vector. -/
  isSep : Bool
  /-- The returned vector `w` (when `isSep = true`). -/
  w : EuclideanSpace ℝ (Fin d)
  /-- The oracle outputs `(vᵢ, sᵢ)`, `i = 1, …, N` (when `isSep = false`). -/
  vs : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  /-- The number of iterations executed (= oracle calls). -/
  calls : ℕ

end GarberOLO.Alg3
