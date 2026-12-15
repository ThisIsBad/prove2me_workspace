import Mathlib
import Definitions.Def_ProxAlg_FixedPoint_Basic
import Definitions.Def_RockafellarMaxMono_Shared_ProperConvex

namespace ErrBoundQG.ProxLin

open scoped InnerProductSpace
open Filter

abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The convex-composite objective (5.1). -/
noncomputable def phi {n m : ℕ} (g : En n → EReal) (h : En m → ℝ)
    (c : En n → En m) (x : En n) : EReal :=
  g x + ((h (c x) : ℝ) : EReal)

/-- The linearized objective in §5. -/
noncomputable def phiLin {n m : ℕ} (g : En n → EReal) (h : En m → ℝ)
    (c : En n → En m) (x y : En n) : EReal :=
  g y + ((h (c x + fderiv ℝ c x (y - x)) : ℝ) : EReal)

/-- The quadratically regularized linearization in §5. -/
noncomputable def phiT {n m : ℕ} (g : En n → EReal) (h : En m → ℝ)
    (c : En n → En m) (t : ℝ) (x y : En n) : EReal :=
  phiLin g h c x y + ((‖x - y‖ ^ 2 / (2 * t) : ℝ) : EReal)

/-- A minimizer of the prox-linear subproblem. -/
def IsProxLinPoint {n m : ℕ} (g : En n → EReal) (h : En m → ℝ)
    (c : En n → En m) (t : ℝ) (x p : En n) : Prop :=
  ∀ y, phiT g h c t x p ≤ phiT g h c t x y

/-- The paper's first-order subdifferential for the composite objective. -/
def subdiffPhi {n m : ℕ} (g : En n → EReal) (h : En m → ℝ)
    (c : En n → En m) (x : En n) : Set (En n) :=
  {u | ∃ z ∈ ProxAlg.FixedPoint.subdifferential g x,
       ∃ w ∈ ProxAlg.FixedPoint.subdifferential
         (fun y : En m => ((h y : ℝ) : EReal)) (c x),
         u = z + ContinuousLinearMap.adjoint (fderiv ℝ c x) w}

/-- Stationarity is zero in the paper's composite subdifferential. -/
def IsStationary {n m : ℕ} (g : En n → EReal) (h : En m → ℝ)
    (c : En n → En m) (x : En n) : Prop :=
  0 ∈ subdiffPhi g h c x

/-- The prox-gradient map, represented as a set to preserve its argmin meaning. -/
def proxGradMap {n m : ℕ} (g : En n → EReal) (h : En m → ℝ)
    (c : En n → En m) (t : ℝ) (x : En n) : Set (En n) :=
  {u | ∃ p, IsProxLinPoint g h c t x p ∧ u = t⁻¹ • (x - p)}

/-- Definition 5.7. The universal form treats distance to an empty image as +∞. -/
def IsSubregularAt {n m : ℕ} (F : En n → Set (En m))
    (xbar : En n) (ybar : En m) (l : ℝ) : Prop :=
  ybar ∈ F xbar ∧ 0 < l ∧
    ∃ X ∈ nhds xbar, ∀ x ∈ X, ∀ v ∈ F x,
      Metric.infDist x {z | ybar ∈ F z} ≤ l * ‖ybar - v‖

end ErrBoundQG.ProxLin
