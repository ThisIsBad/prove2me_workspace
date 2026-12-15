import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Basic
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_CFC
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Inner
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_NonSingular
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Order
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Proj
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Reindex
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Trace
import Definitions.Def_QuantumInfo_ForMathlib_IsMaximalSelfAdjoint
import Definitions.Def_QuantumInfo_ForMathlib_Matrix
import Definitions.Def_QuantumInfo_ForMathlib_Misc
import Definitions.Def_QuantumInfo_ForMathlib_Tactic_Commutes_Attribute
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.TietzeExtension

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-! # Properties of the matrix logarithm and exponential

In particular, operator monotonicity and concavity of the matrix logarithm.
These are proved using `inv_antitone`, so, first showing that the matrix inverse
is operator antitone for positive definite matrices.
-/

@[expose] public section

variable {d d₂ 𝕜 : Type*}

variable [Fintype d] [DecidableEq d] [Fintype d₂] [DecidableEq d₂]

variable [RCLike 𝕜]

variable {A B : HermitianMat d 𝕜} {x : ℝ}

noncomputable section

namespace HermitianMat

section exp

/-- Matrix exponential of a Hermitian matrix, as given by the continuous
functional calculus with `Real.exp` -/
def exp (A : HermitianMat d 𝕜) : HermitianMat d 𝕜 :=
  A.cfc Real.exp

variable (A) in
instance nonSingular_exp : NonSingular A.exp := by
  exact cfc_nonSingular A Real.exp (fun i ↦ by positivity)

end exp

/-- Matrix logarithm (base e) of a Hermitian matrix, as given by the elementwise
  real logarithm of the diagonal in a diagonalized form, using `Real.log`

  Note that this means that the nullspace of the image includes all of the nullspace of the
  original matrix. This contrasts to the standard definition, which is typically defined for
  positive *definite* matrices, and the nullspace of the image is exactly the
  (λ=1)-eigenspace of the original matrix. (We also get the (λ=-1)-eigenspace here!)

  It coincides with a standard definition if A is positive definite. -/
def log (A : HermitianMat d 𝕜) : HermitianMat d 𝕜 :=
  A.cfc Real.log
