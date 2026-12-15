import Mathlib
import Definitions.Def_L1ResistanceCount_Counting_Graph

open scoped BigOperators

namespace L1ResistanceCount.Counting

abbrev Vector (n : ℕ) := Fin n → ℝ

def dot {n : ℕ} (x y : Vector n) : ℝ := ∑ v, x v * y v

def unitVector {n : ℕ} (s : Fin n) : Vector n := fun v => if v = s then 1 else 0

def differenceVector {n : ℕ} (s t : Fin n) : Vector n := unitVector s - unitVector t

def quadratic {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (x : Vector n) : ℝ :=
  dot x (L.mulVec x)

def nonnegative {n : ℕ} (x : Vector n) : Prop := ∀ v, 0 ≤ x v

noncomputable def support {n : ℕ} (x : Vector n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => x v ≠ 0)

/-- The source's constrained quadratic objective, including its linear term. -/
noncomputable def obstacleObjective {n m : ℕ} (G : WeightedGraph n m) (lam : ℝ)
    (s : Fin n) (z : Vector n) : ℝ :=
  quadratic G.laplacian z / 2 - z s + lam * ∑ v, z v

def IsObstacleMinimizer {n m : ℕ} (G : WeightedGraph n m) (lam : ℝ)
    (s : Fin n) (z : Vector n) : Prop :=
  nonnegative z ∧ ∀ y, nonnegative y → obstacleObjective G lam s z ≤ obstacleObjective G lam s y

/-- The mathematical optimizer, chosen only if it exists uniquely. Its total default
outside that domain is zero; Lemma 3.1 separately asserts existence and uniqueness.
This choice is not an instruction of the arithmetic RAM. -/
noncomputable def obstaclePotential {n m : ℕ} (G : WeightedGraph n m) (lam : ℝ)
    (s : Fin n) : Vector n := by
  classical
  exact if h : ∃! z, IsObstacleMinimizer G lam s z then h.exists.choose else 0

def residual {n m : ℕ} (G : WeightedGraph n m) (s : Fin n) (z : Vector n) : Vector n :=
  unitVector s - G.laplacian.mulVec z

noncomputable def exactResidual {n m : ℕ} (G : WeightedGraph n m) (lam : ℝ) (s : Fin n) : Vector n :=
  residual G s (obstaclePotential G lam s)

noncomputable def regularizedResistance {n m : ℕ} (G : WeightedGraph n m)
    (lam : ℝ) (s t : Fin n) : ℝ :=
  dot (differenceVector s t) (obstaclePotential G lam s - obstaclePotential G lam t)

def degree {n m : ℕ} (G : WeightedGraph n m) (v : Fin n) : ℝ :=
  ∑ e, if G.head e = v ∨ G.tail e = v then G.w e else 0

/-- Zero on an empty vertex type; all source uses assume connectedness. -/
noncomputable def maximumDegree {n m : ℕ} (G : WeightedGraph n m) : ℝ :=
  sSup (Set.range (degree G))

/-- Thresholding is a genuine coordinate formula, rather than a vector assumed to
satisfy the rounding theorem. The equality case is discarded. -/
noncomputable def roundedPotential {n : ℕ} (x : Vector n) (ξ : ℝ) : Vector n :=
  fun v => if 2 * ξ < x v then x v else 0

end L1ResistanceCount.Counting
