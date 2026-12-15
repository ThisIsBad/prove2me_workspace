import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Basic
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Order
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Reindex
import Definitions.Def_QuantumInfo_ForMathlib_HermitianMat_Trace
import Definitions.Def_QuantumInfo_ForMathlib_IsMaximalSelfAdjoint
import Definitions.Def_QuantumInfo_ForMathlib_Matrix
import Definitions.Def_QuantumInfo_ForMathlib_Misc
import Definitions.Def_QuantumInfo_ForMathlib_Tactic_Commutes_Attribute
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.Order.CompletePartialOrder

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

@[expose] public section

noncomputable section

namespace HermitianMat

variable {n m R 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

variable [CommRing R] [StarRing R] [RCLike 𝕜]

variable (A : HermitianMat n R) (B : HermitianMat m R)

class NonSingular (A : HermitianMat n R) : Prop where
  isUnit : IsUnit A.mat

@[simp]
lemma isUnit_mat_of_nonSingular [NonSingular A] : IsUnit A.mat :=
  NonSingular.isUnit

lemma nonsingular_iff_isUnit : NonSingular A ↔ IsUnit A.mat := by
  exact Iff.intro (fun h ↦ h.isUnit) NonSingular.mk

instance instHasInv_of_invertible [i : Invertible A.mat] : NonSingular A :=
  ⟨isUnit_of_invertible _⟩

instance instInvertible_of_hasInv [h : NonSingular A] : Invertible A.mat :=
  h.isUnit.invertible

instance : NonSingular (1 : HermitianMat n R) :=
  instHasInv_of_invertible (i := invertibleOne)

variable {A : HermitianMat n 𝕜} {B : HermitianMat m 𝕜} {C : Matrix n n 𝕜}

open ComplexOrder

lemma nonSingular_iff_zero_notMem_spectrum : NonSingular A ↔ 0 ∉ spectrum ℝ A.mat := by
  simp [nonsingular_iff_isUnit, spectrum, resolventSet]

lemma nonSingular_iff_eigenvalue_ne_zero : NonSingular A ↔ ∀ i, A.H.eigenvalues i ≠ 0 := by
  simp [nonSingular_iff_zero_notMem_spectrum, A.H.spectrum_real_eq_range_eigenvalues]

lemma nonSingular_iff_det_ne_zero : NonSingular A ↔ A.mat.det ≠ 0 := by
  simp [Matrix.isUnit_iff_isUnit_det, nonsingular_iff_isUnit]

@[simp]
lemma nonSingular_iff_neg : NonSingular (-A) ↔ NonSingular A := by
  simp [nonSingular_iff_det_ne_zero, Matrix.det_neg]

@[simp]
lemma nonSingular_iff_inv : NonSingular (A⁻¹) ↔ NonSingular A := by
  rw [nonsingular_iff_isUnit, nonsingular_iff_isUnit]
  exact Matrix.isUnit_nonsing_inv_iff

@[simp]
lemma nonSingular_iff_kronecker [Nonempty n] [Nonempty m] :
    NonSingular (A ⊗ₖ B) ↔ NonSingular A ∧ NonSingular B := by
  simp [nonSingular_iff_det_ne_zero, Matrix.det_kronecker]

lemma nonSingular_iff_conj (hC : IsUnit C) : NonSingular (A.conj C) ↔ NonSingular A := by
  simp_all [Matrix.isUnit_iff_isUnit_det, nonsingular_iff_isUnit]

section fwd

variable [NonSingular A] [NonSingular B]

instance nonSingular_neg : NonSingular (-A) := by
  rwa [nonSingular_iff_neg]

instance nonSingular_inv : NonSingular (A⁻¹) := by
  rwa [nonSingular_iff_inv]

instance nonSingular_kron [Nonempty n] [Nonempty m] : NonSingular (A ⊗ₖ B) :=
  nonSingular_iff_kronecker.mpr ⟨inferInstance, inferInstance⟩

instance nonSingular_conj_isometry {B : HermitianMat n 𝕜} [NonSingular B] :
    NonSingular (A.conj B.mat) := by
  simpa [nonSingular_iff_conj]

end fwd

end HermitianMat
