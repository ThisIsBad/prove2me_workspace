import Definitions.Def_ShapeSOS_ConvexConsistency_Geometry
import Definitions.Def_RobustPMI_Hierarchy_Model

set_option autoImplicit false
open scoped BigOperators

namespace ShapeSOS.ConvexConsistency
noncomputable section
open MvPolynomial

/-- Integer degree cap: the zero polynomial is allowed even under negative caps. -/
def degreeCap {n : ℕ} (k : ℤ) (p : Poly n) : Prop :=
  p = 0 ∨ (p.totalDegree : ℤ) ≤ k

def sosCap {n : ℕ} (k : ℤ) (p : Poly n) : Prop :=
  RobustPMI.Hierarchy.IsSOSPoly p ∧ degreeCap k p

def sosMatrixCap {n : ℕ} (k : ℤ) (S : PMat n) : Prop :=
  RobustPMI.Hierarchy.IsSOSMat S ∧ ∀ i j, degreeCap k (S i j)

/-- Theorem 3.1, exactly including the empty pair sum when n=1. -/
def theta (n d : ℕ) : Poly n :=
  (∑ i, X i ^ 2) + ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    (8 * X i ^ (2*d+2) + X i ^ (2*d) * X j ^ 2 +
      X i ^ 2 * X j ^ (2*d) + 8 * X j ^ (2*d+2))

abbrev JointPoly (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℝ

/-- yᵀM(x)y as one joint polynomial, not a family with numerical y. -/
def jointQuadratic {n : ℕ} (M : PMat n) : JointPoly n :=
  ∑ i, ∑ j, X (Sum.inr i) * rename Sum.inl (M i j) * X (Sum.inr j)

def phi (n d : ℕ) : JointPoly n :=
  ∑ i : Fin n, X (Sum.inr i) ^ 2 * (1 + ∑ j : Fin n, X (Sum.inl j) ^ (2*d))

/-- Zero-based version of the geometric entries, with endpoints supplied explicitly. -/
def geometricEntries (n : ℕ) (first last : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then first else if i.val + 1 = n then last
  else first * Real.rpow (last / first) ((i.val : ℝ) / ((n : ℝ) - 1))

/-- All small compatible sizes are included; diagonal boundary cases take precedence. -/
def geometricMatrix (n : ℕ) (first last : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = j then
      if i.val < 2 ∨ n ≤ i.val + 2 then geometricEntries n first last i / 2
      else geometricEntries n first last i
    else if i.val + 2 = j.val then
      -(first * Real.rpow (last / first) (((i.val : ℝ) + 1) / ((n : ℝ) - 1))) / 2
    else if j.val + 2 = i.val then
      -(first * Real.rpow (last / first) (((j.val : ℝ) + 1) / ((n : ℝ) - 1))) / 2
    else 0

end
end ShapeSOS.ConvexConsistency
