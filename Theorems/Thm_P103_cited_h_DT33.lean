import Mathlib
import Definitions.Def_P1_03_homPoly
import Definitions.Def_P1_03_IsRegularHom
import Definitions.Def_P1_03_IsEigenvalue
import Definitions.Def_P1_03_IsRightEigenvector
import Definitions.Def_P1_03_IsLeftEigenvector
import Definitions.Def_P1_03_IsSimpleEigenvalue
import Definitions.Def_P1_03_DAlpha
import Definitions.Def_P1_03_DBeta

/-!
# Theorem 2.13 of Anguas, Bueno, Dopico,
"A comparison of eigenvalue condition numbers for matrix polynomials",
Linear Algebra Appl. 564 (2019), https://doi.org/10.1016/j.laa.2018.11.031
-/


open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

theorem cited_h_DT33 :
    ∀ (n' m' : ℕ) (A : Fin (m' + 1) → Matrix (Fin n') (Fin n') ℂ) (a b : ℂ)
      (x' y' : Fin n' → ℂ),
      IsRegularHom A → IsEigenvalue A a b →
      IsLeftEigenvector A a b y' → IsRightEigenvector A a b x' →
      ((Matrix.rank (homPoly A a b) = n' - 1 ∧
          star y' ⬝ᵥ ((conj b • DAlpha A a b - conj a • DBeta A a b) *ᵥ x') ≠ 0) ↔
        IsSimpleEigenvalue A a b) := by sorry

