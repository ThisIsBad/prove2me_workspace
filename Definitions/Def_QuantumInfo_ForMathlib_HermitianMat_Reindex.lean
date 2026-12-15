import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Basic
import Definitions.Def_QuantumInfo_ForMathlib_Matrix
import Definitions.Def_QuantumInfo_ForMathlib_Misc
import Definitions.Def_QuantumInfo_ForMathlib_Tactic_Commutes_Attribute
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.Order.CompletePartialOrder

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-!
Much like `Matrix.reindex` and `Matrix.submatrix`, we can reindex a Hermitian matrix to get another
Hermitian matrix; however, this only makes sense when both permutations are the same, accordingly,
`HermitianMat.reindex` only takes one `Equiv` argument (as opposed to `Matrix.reindex`'s two).

This file then gives relevant lemmas for simplifying this.
-/

@[expose] public section

namespace HermitianMat

variable {d d₂ d₃ d₄ 𝕜 : Type*} [RCLike 𝕜]

variable (A B : HermitianMat d 𝕜) (e : d ≃ d₂)

def reindex (e : d ≃ d₂) : HermitianMat d₂ 𝕜 :=
  ⟨A.mat.reindex e e, A.H.submatrix e.symm⟩

@[simp]
lemma mat_reindex : (A.reindex e).mat = A.mat.reindex e e := by
  rfl

end HermitianMat
