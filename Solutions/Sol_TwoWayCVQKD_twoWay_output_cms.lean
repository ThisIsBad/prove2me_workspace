import Mathlib
import Definitions.Def_TwoWayCVQKD_twoWaySourceCov
import Definitions.Def_TwoWayCVQKD_twoWayBob
import Definitions.Def_TwoWayCVQKD_twoWayEve
import Definitions.Def_TwoWayCVQKD_condCov
import Definitions.Def_TwoWayCVQKD_aliceQ
import Definitions.Def_TwoWayCVQKD_twoWayBobCM
import Definitions.Def_TwoWayCVQKD_twoWayEveCM
import Definitions.Def_TwoWayCVQKD_rateDR
import Definitions.Def_TwoWayCVQKD_rateRR
import Definitions.Def_TwoWayCVQKD_oneWayBobCM
import Definitions.Def_TwoWayCVQKD_oneWayEveCM
import Definitions.Def_TwoWayCVQKD_muCoef
import Definitions.Def_TwoWayCVQKD_thetaCoef
section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open TwoWayCVQKD Filter
open scoped Topology

namespace Sx

section Bf
variable {S : Type*} [Fintype S] (Sg : Matrix S S ℝ)
/-- covariance form -/
def Bf (x y : S → ℝ) : ℝ := x ⬝ᵥ (Sg.mulVec y)
lemma cc_apply {ι κ : Type*} (x : ι → S → ℝ) (y : κ → S → ℝ) (i : ι) (j : κ) : crossCov Sg x y i j = Bf Sg (x i) (y j) := rfl
lemma Bf_al (x y z : S → ℝ) : Bf Sg (x + y) z = Bf Sg x z + Bf Sg y z := by simp [Bf, add_dotProduct]
lemma Bf_ar (x y z : S → ℝ) : Bf Sg x (y + z) = Bf Sg x y + Bf Sg x z := by simp [Bf, Matrix.mulVec_add, dotProduct_add]
lemma Bf_sl (x y z : S → ℝ) : Bf Sg (x - y) z = Bf Sg x z - Bf Sg y z := by simp [Bf, sub_dotProduct]
lemma Bf_sr (x y z : S → ℝ) : Bf Sg x (y - z) = Bf Sg x y - Bf Sg x z := by simp [Bf, Matrix.mulVec_sub, dotProduct_sub]
lemma Bf_ml (a : ℝ) (y z : S → ℝ) : Bf Sg (a • y) z = a * Bf Sg y z := by simp [Bf]
lemma Bf_mr (a : ℝ) (y z : S → ℝ) : Bf Sg y (a • z) = a * Bf Sg y z := by simp [Bf, Matrix.mulVec_smul]
lemma Bf_e [DecidableEq S] (i j : S) : Bf Sg (Pi.single i 1) (Pi.single j 1) = Sg i j := by simp [Bf]
end Bf

lemma cond_apply {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Sg : Matrix S S ℝ) (x : ι → S → ℝ) (y : κ → S → ℝ) (a : ℝ) (h : crossCov Sg y y = a • 1) (i j : ι) :
    condCov Sg x y i j = Bf Sg (x i) (x j) - a⁻¹ * ∑ k, Bf Sg (x i) (y k) * Bf Sg (y k) (x j) := by
  have hi : (crossCov Sg y y)⁻¹ = a⁻¹ • 1 := by
    rw [h]
    by_cases ha : a = 0
    · subst ha; simp
    · apply Matrix.inv_eq_right_inv; simp [smul_smul, ha]
  unfold condCov
  rw [hi, Matrix.sub_apply, cc_apply]
  congr 1
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
  rfl

lemma cc_psd {S ι : Type*} [Fintype S] [Fintype ι] (Sg : Matrix S S ℝ) (h : Sg.PosSemidef) (x : ι → S → ℝ) :
    (crossCov Sg x x).PosSemidef := by
  have : crossCov Sg x x = (Matrix.of x) * Sg * (Matrix.of x).conjTranspose := by
    ext i j
    rw [Matrix.mul_assoc]
    simp [crossCov, Matrix.mul_apply, dotProduct, Matrix.mulVec]
  rw [this]
  exact h.mul_mul_conjTranspose_same _

lemma cond_psd {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Sg : Matrix S S ℝ) (hS : Sg.PosSemidef) (x : ι → S → ℝ) (y : κ → S → ℝ) (a : ℝ) (ha : 0 < a)
    (h : crossCov Sg y y = a • 1) : (condCov Sg x y).PosSemidef := by
  have hpd : (crossCov Sg y y).PosDef := by
    rw [h]; exact Matrix.PosDef.one.smul ha
  have hs : ∀ u v, Bf Sg u v = Bf Sg v u := by
    intro u v
    have ht : Sg.transpose = Sg := by have := hS.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    unfold Bf
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, dotProduct_comm]
  have h1 := cc_psd Sg hS (Sum.elim x y)
  have h2 : crossCov Sg (Sum.elim x y) (Sum.elim x y) =
      Matrix.fromBlocks (crossCov Sg x x) (crossCov Sg x y) (crossCov Sg x y).conjTranspose (crossCov Sg y y) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [cc_apply]
    exact hs _ _
  rw [h2] at h1
  have hu : IsUnit (crossCov Sg y y).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  letI := Matrix.invertibleOfIsUnitDet _ hu
  have h3 := (Matrix.PosDef.fromBlocks₂₂ (crossCov Sg x x) (crossCov Sg x y) hpd).mp h1
  have h4 : crossCov Sg y x = (crossCov Sg x y).conjTranspose := by
    ext i j; simp [cc_apply]; exact hs _ _
  unfold condCov
  rw [h4]
  exact h3

lemma epr_psd (V : ℝ) (hV : 1 ≤ V) : (eprCov V).PosSemidef := by
  have hk : 0 ≤ Real.sqrt (V^2-1) := Real.sqrt_nonneg _
  have hkV : 0 ≤ V - Real.sqrt (V^2-1) := by
    rw [sub_nonneg, Real.sqrt_le_iff]; constructor <;> nlinarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [eprCov, modeBlocks, zMat, Matrix.conjTranspose_apply]
  · intro x
    have : star x ⬝ᵥ (eprCov V).mulVec x = (V - Real.sqrt (V^2-1)) * (x (0,0)^2 + x (0,1)^2 + x (1,0)^2+x (1,1)^2) + Real.sqrt (V^2-1) * ((x (0,0) + x (1,0))^2 + (x (0,1) - x (1,1))^2) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, eprCov, modeBlocks, zMat]
      simp
      ring
    rw [this]
    positivity

lemma diag_psd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (D : Matrix n n ℝ) (hA : A.PosSemidef) (hD : D.PosSemidef) : (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.IsHermitian.fromBlocks hA.1 (by simp) hD.1
  · intro x
    have h1 := hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 := hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    have : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D).mulVec x = star (x ∘ Sum.inl) ⬝ᵥ A.mulVec (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ D.mulVec (x ∘ Sum.inr) := by
      rw [Matrix.fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [this]; exact add_nonneg h1 h2

lemma one_src_psd (V W : ℝ) (hV : 1 ≤ V) (hW : 1 ≤ W) : (oneWaySourceCov V W).PosSemidef :=
  diag_psd _ _ (Matrix.PosSemidef.one.smul (by linarith)) (diag_psd _ _ Matrix.PosSemidef.one
    (diag_psd _ _ (epr_psd W hW) Matrix.PosSemidef.one))

lemma two_src_psd (x V W : ℝ) (hx : 0 ≤ x) (hV : 1 ≤ V) (hW : 1 ≤ W) : (twoWaySourceCov x V W).PosSemidef :=
  diag_psd _ _ (Matrix.PosSemidef.one.smul hx) (diag_psd _ _ (epr_psd V hV)
    (diag_psd _ _ (epr_psd W hW) (diag_psd _ _ (epr_psd W hW) (diag_psd _ _ Matrix.PosSemidef.one Matrix.PosSemidef.one))))

end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx
lemma sm_phi (T W : ℝ) (hT0 : 0 ≤ T) : phiCoef T W = Real.sqrt T * Real.sqrt (W^2-1) := by
  unfold phiCoef; exact Real.sqrt_mul hT0 _
lemma sm_mu (T W V : ℝ) (hT1 : T ≤ 1) : muCoef T W V = (W - V) * (Real.sqrt (1-T) * Real.sqrt T) := by
  unfold muCoef; rw [Real.sqrt_mul (by linarith)]
lemma sm_th (T W : ℝ) (hT1 : T ≤ 1) : thetaCoef T W = Real.sqrt (1-T) * Real.sqrt (W^2-1) := by
  unfold thetaCoef; rw [Real.sqrt_mul (by linarith)]

/-- Kronecker delta and quadrature sign -/
def dl (k l : Fin 2) : ℝ := if k = l then 1 else 0
def zt (k : Fin 2) : ℝ := if k = 0 then 1 else -1

lemma epr00 (V : ℝ) (k l : Fin 2) : eprCov V (0,k) (0,l) = V * dl k l := by
  fin_cases k <;> fin_cases l <;> simp [eprCov, modeBlocks, dl]
lemma epr11 (V : ℝ) (k l : Fin 2) : eprCov V (1,k) (1,l) = V * dl k l := by
  fin_cases k <;> fin_cases l <;> simp [eprCov, modeBlocks, dl]
lemma epr01 (V : ℝ) (k l : Fin 2) : eprCov V (0,k) (1,l) = Real.sqrt (V^2-1) * (zt k * dl k l) := by
  fin_cases k <;> fin_cases l <;> simp [eprCov, modeBlocks, dl, zt, zMat]
lemma epr10 (V : ℝ) (k l : Fin 2) : eprCov V (1,k) (0,l) = Real.sqrt (V^2-1) * (zt k * dl k l) := by
  fin_cases k <;> fin_cases l <;> simp [eprCov, modeBlocks, dl, zt, zMat]
lemma one1 (k l : Fin 2) : (1 : Matrix (QuadratureIndex 1) (QuadratureIndex 1) ℝ) (0,k) (0,l) = dl k l := by
  simp [Matrix.one_apply, dl]
lemma one2 (k l : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) ℝ) k l = dl k l := by
  simp [Matrix.one_apply, dl]
lemma dl_comm (k l : Fin 2) : dl k l = dl l k := by simp [dl, eq_comm]
lemma zt_dl (k l : Fin 2) : zt l * dl k l = zt k * dl k l := by
  by_cases h : k = l
  · subst h; rfl
  · simp [dl, h]

section oneway
variable (T V W : ℝ)
lemma oE0 (k : Fin 2) : oneWayEve T (0,k) = Real.sqrt T • Pi.single (Sum.inr (Sum.inr (Sum.inl (0, k)))) 1 -
   Real.sqrt (1-T) • (Pi.single (Sum.inl k) 1 + Pi.single (Sum.inr (Sum.inl (0, k))) 1) := rfl
lemma oE1 (k : Fin 2) : oneWayEve T (1,k) = Pi.single (Sum.inr (Sum.inr (Sum.inl (1, k)))) 1 := rfl
lemma oBe (k : Fin 2) : oneWayBob T (0,k) = Real.sqrt T • (Pi.single (Sum.inl k) 1 + Pi.single (Sum.inr (Sum.inl (0, k))) 1) +
  Real.sqrt (1-T) • Pi.single (Sum.inr (Sum.inr (Sum.inl (0, k)))) 1 := rfl
lemma oAe (k : Fin 2) : (aliceVar k : OneWaySrc → ℝ) = Pi.single (Sum.inl k) 1 := rfl
variable (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
include hT0 hT1
lemma o00 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (0,k)) (oneWayEve T (0,l)) = ((1-T)*V+T*W) * dl k l := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  rw [oE0, oE0]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (W * dl k l) * h1 + (V * dl k l) * h2
omit hT0 hT1 in
lemma o01 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (0,k)) (oneWayEve T (1,l)) = Real.sqrt T * Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [oE0, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma o10 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (1,k)) (oneWayEve T (0,l)) = Real.sqrt T * Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [oE0, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma o11 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (1,k)) (oneWayEve T (1,l)) = W * dl k l := by
  rw [oE1, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
lemma oBB (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayBob T (0,k)) (oneWayBob T (0,l)) = ((1-T)*W+T*V) * dl k l := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  rw [oBe, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (V * dl k l) * h1 + (W * dl k l) * h2
omit hT0 hT1 in
lemma o0B (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (0,k)) (oneWayBob T (0,l)) = Real.sqrt T * Real.sqrt (1-T) * (W-V) * dl k l := by
  rw [oE0, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma oB0 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayBob T (0,k)) (oneWayEve T (0,l)) = Real.sqrt T * Real.sqrt (1-T) * (W-V) * dl k l := by
  rw [oE0, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma o1B (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (1,k)) (oneWayBob T (0,l)) = Real.sqrt (1-T) * Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [oE1, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  ring
omit hT0 hT1 in
lemma oB1 (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayBob T (0,k)) (oneWayEve T (1,l)) = Real.sqrt (1-T) * Real.sqrt (W^2-1) * (zt k * dl k l) := by
  rw [oE1, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  ring
omit hT0 hT1 in
lemma oAA (k l : Fin 2) : Bf (oneWaySourceCov V W) (aliceVar k) (aliceVar l) = (V-1) * dl k l := by
  rw [oAe, oAe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
omit hT0 hT1 in
lemma o0A (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (0,k)) (aliceVar l) = -Real.sqrt (1-T) * (V-1) * dl k l := by
  rw [oAe, oE0]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma oA0 (k l : Fin 2) : Bf (oneWaySourceCov V W) (aliceVar k) (oneWayEve T (0,l)) = -Real.sqrt (1-T) * (V-1) * dl k l := by
  rw [oAe, oE0]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma o1A (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayEve T (1,k)) (aliceVar l) = 0 := by
  rw [oAe, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
omit hT0 hT1 in
lemma oA1 (k l : Fin 2) : Bf (oneWaySourceCov V W) (aliceVar k) (oneWayEve T (1,l)) = 0 := by
  rw [oAe, oE1]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
omit hT0 hT1 in
lemma oBA (k l : Fin 2) : Bf (oneWaySourceCov V W) (oneWayBob T (0,k)) (aliceVar l) = Real.sqrt T * (V-1) * dl k l := by
  rw [oAe, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
omit hT0 hT1 in
lemma oAB (k l : Fin 2) : Bf (oneWaySourceCov V W) (aliceVar k) (oneWayBob T (0,l)) = Real.sqrt T * (V-1) * dl k l := by
  rw [oAe, oBe]; simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]; ring
end oneway
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex interleavedSymplecticForm)
open TwoWayCVQKD Filter Sx
open scoped Topology
namespace Sx
section twoway
def twZ0 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, k)))))) 1
def twZ1 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0, k)))))) 1
def tc1 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inl (1, k))) 1
def te1 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inr (Sum.inl (0, k)))) 1
def te2 (k : Fin 2) : TwoWaySrc → ℝ := Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, k))))) 1
variable (T x V W : ℝ) (k l : Fin 2)
lemma ev0 : twoWayEve T (0,k) = Real.sqrt T • te1 k - Real.sqrt (1-T) • tc1 k := rfl
lemma ev1 : twoWayEve T (1,k) = Pi.single (Sum.inr (Sum.inr (Sum.inl (1, k)))) 1 := rfl
lemma ev2 : twoWayEve T (2,k) = Real.sqrt T • te2 k - Real.sqrt (1-T) • (Real.sqrt T • tc1 k + Real.sqrt (1-T) • te1 k + Pi.single (Sum.inl k) 1) := rfl
lemma ev3 : twoWayEve T (3,k) = Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, k))))) 1 := rfl
lemma evB : twoWayBob T (0,k) = Pi.single (Sum.inr (Sum.inl (0, k))) 1 := rfl
lemma evC : twoWayBob T (1,k) = Real.sqrt T • (Real.sqrt T • tc1 k + Real.sqrt (1-T) • te1 k + Pi.single (Sum.inl k) 1) + Real.sqrt (1-T) • te2 k := rfl
lemma evA : (aliceVar k : TwoWaySrc → ℝ) = Pi.single (Sum.inl k) 1 := rfl
lemma evY : twZ0 k = Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, k)))))) 1 := rfl
lemma evZ : twZ1 k = Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0, k)))))) 1 := rfl
lemma w00 : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayEve T (0,l)) = (Real.sqrt (1-T)^2*V+Real.sqrt T^2*W) * dl k l := by
  rw [ev0, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w01 : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayEve T (1,l)) = (Real.sqrt T*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev0, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w02 : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayEve T (2,l)) = (-Real.sqrt (1-T)^2*Real.sqrt T*(W-V)) * dl k l := by
  rw [ev0, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w03 : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayEve T (3,l)) = 0 := by
  rw [ev0, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w11 : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayEve T (1,l)) = W * dl k l := by
  rw [ev1, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w12 : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayEve T (2,l)) = (-Real.sqrt (1-T)^2*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev1, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w13 : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayEve T (3,l)) = 0 := by
  rw [ev1, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w22 : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayEve T (2,l)) = (Real.sqrt T^2*W+Real.sqrt (1-T)^2*(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)) * dl k l := by
  rw [ev2, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w23 : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayEve T (3,l)) = (Real.sqrt T*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev2, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w33 : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayEve T (3,l)) = W * dl k l := by
  rw [ev3, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0B : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayBob T (0,l)) = (-Real.sqrt (1-T)*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [ev0, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1B : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayBob T (0,l)) = 0 := by
  rw [ev1, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2B : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayBob T (0,l)) = (-Real.sqrt (1-T)*Real.sqrt T*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [ev2, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3B : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayBob T (0,l)) = 0 := by
  rw [ev3, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0C : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twoWayBob T (1,l)) = (Real.sqrt T^2*Real.sqrt (1-T)*(W-V)) * dl k l := by
  rw [ev0, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1C : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayBob T (1,l)) = (Real.sqrt T*Real.sqrt (1-T)*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev1, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2C : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayBob T (1,l)) = (Real.sqrt T*Real.sqrt (1-T)*(W-(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x))) * dl k l := by
  rw [ev2, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3C : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayBob T (1,l)) = (Real.sqrt (1-T)*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev3, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBB : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayBob T (0,l)) = V * dl k l := by
  rw [evB, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBC : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayBob T (1,l)) = (Real.sqrt T^2*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [evB, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCC : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayBob T (1,l)) = (Real.sqrt T^2*(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x)+Real.sqrt (1-T)^2*W) * dl k l := by
  rw [evC, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0A : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (aliceVar l) = 0 := by
  rw [ev0, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1A : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (aliceVar l) = 0 := by
  rw [ev1, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2A : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (aliceVar l) = (-Real.sqrt (1-T)*x) * dl k l := by
  rw [ev2, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3A : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (aliceVar l) = 0 := by
  rw [ev3, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBA : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (aliceVar l) = 0 := by
  rw [evB, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCA : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (aliceVar l) = (Real.sqrt T*x) * dl k l := by
  rw [evC, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAA : Bf (twoWaySourceCov x V W) (aliceVar k) (aliceVar l) = x * dl k l := by
  rw [evA, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYY : Bf (twoWaySourceCov x V W) (twZ0 k) (twZ0 l) = 1 * dl k l := by
  rw [evY, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZZ : Bf (twoWaySourceCov x V W) (twZ1 k) (twZ1 l) = 1 * dl k l := by
  rw [evZ, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0Y : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twZ0 l) = 0 := by
  rw [ev0, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w0Z : Bf (twoWaySourceCov x V W) (twoWayEve T (0,k)) (twZ1 l) = 0 := by
  rw [ev0, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1Y : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twZ0 l) = 0 := by
  rw [ev1, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w1Z : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twZ1 l) = 0 := by
  rw [ev1, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2Y : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twZ0 l) = 0 := by
  rw [ev2, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w2Z : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twZ1 l) = 0 := by
  rw [ev2, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3Y : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twZ0 l) = 0 := by
  rw [ev3, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w3Z : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twZ1 l) = 0 := by
  rw [ev3, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBY : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twZ0 l) = 0 := by
  rw [evB, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wBZ : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twZ1 l) = 0 := by
  rw [evB, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCY : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twZ0 l) = 0 := by
  rw [evC, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCZ : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twZ1 l) = 0 := by
  rw [evC, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAY : Bf (twoWaySourceCov x V W) (aliceVar k) (twZ0 l) = 0 := by
  rw [evA, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAZ : Bf (twoWaySourceCov x V W) (aliceVar k) (twZ1 l) = 0 := by
  rw [evA, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYZ : Bf (twoWaySourceCov x V W) (twZ0 k) (twZ1 l) = 0 := by
  rw [evY, evZ]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w10 : Bf (twoWaySourceCov x V W) (twoWayEve T (1,k)) (twoWayEve T (0,l)) = (Real.sqrt T*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev1, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w20 : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayEve T (0,l)) = (-Real.sqrt (1-T)^2*Real.sqrt T*(W-V)) * dl k l := by
  rw [ev2, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w30 : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayEve T (0,l)) = 0 := by
  rw [ev3, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w21 : Bf (twoWaySourceCov x V W) (twoWayEve T (2,k)) (twoWayEve T (1,l)) = (-Real.sqrt (1-T)^2*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev2, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w31 : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayEve T (1,l)) = 0 := by
  rw [ev3, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma w32 : Bf (twoWaySourceCov x V W) (twoWayEve T (3,k)) (twoWayEve T (2,l)) = (Real.sqrt T*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [ev3, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wB0 : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayEve T (0,l)) = (-Real.sqrt (1-T)*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [evB, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wB1 : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayEve T (1,l)) = 0 := by
  rw [evB, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wB2 : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayEve T (2,l)) = (-Real.sqrt (1-T)*Real.sqrt T*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [evB, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wB3 : Bf (twoWaySourceCov x V W) (twoWayBob T (0,k)) (twoWayEve T (3,l)) = 0 := by
  rw [evB, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wC0 : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayEve T (0,l)) = (Real.sqrt T^2*Real.sqrt (1-T)*(W-V)) * dl k l := by
  rw [evC, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wC1 : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayEve T (1,l)) = (Real.sqrt T*Real.sqrt (1-T)*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [evC, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wC2 : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayEve T (2,l)) = (Real.sqrt T*Real.sqrt (1-T)*(W-(Real.sqrt T^2*V+Real.sqrt (1-T)^2*W+x))) * dl k l := by
  rw [evC, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wC3 : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayEve T (3,l)) = (Real.sqrt (1-T)*Real.sqrt (W^2-1)) * (zt k * dl k l) := by
  rw [evC, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wCB : Bf (twoWaySourceCov x V W) (twoWayBob T (1,k)) (twoWayBob T (0,l)) = (Real.sqrt T^2*Real.sqrt (V^2-1)) * (zt k * dl k l) := by
  rw [evC, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wA0 : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayEve T (0,l)) = 0 := by
  rw [evA, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wA1 : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayEve T (1,l)) = 0 := by
  rw [evA, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wA2 : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayEve T (2,l)) = (-Real.sqrt (1-T)*x) * dl k l := by
  rw [evA, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wA3 : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayEve T (3,l)) = 0 := by
  rw [evA, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAB : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayBob T (0,l)) = 0 := by
  rw [evA, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wAC : Bf (twoWaySourceCov x V W) (aliceVar k) (twoWayBob T (1,l)) = (Real.sqrt T*x) * dl k l := by
  rw [evA, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wY0 : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayEve T (0,l)) = 0 := by
  rw [evY, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZ0 : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayEve T (0,l)) = 0 := by
  rw [evZ, ev0]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wY1 : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayEve T (1,l)) = 0 := by
  rw [evY, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZ1 : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayEve T (1,l)) = 0 := by
  rw [evZ, ev1]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wY2 : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayEve T (2,l)) = 0 := by
  rw [evY, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZ2 : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayEve T (2,l)) = 0 := by
  rw [evZ, ev2]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wY3 : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayEve T (3,l)) = 0 := by
  rw [evY, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZ3 : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayEve T (3,l)) = 0 := by
  rw [evZ, ev3]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYB : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayBob T (0,l)) = 0 := by
  rw [evY, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZB : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayBob T (0,l)) = 0 := by
  rw [evZ, evB]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYC : Bf (twoWaySourceCov x V W) (twZ0 k) (twoWayBob T (1,l)) = 0 := by
  rw [evY, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZC : Bf (twoWaySourceCov x V W) (twZ1 k) (twoWayBob T (1,l)) = 0 := by
  rw [evZ, evC]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wYA : Bf (twoWaySourceCov x V W) (twZ0 k) (aliceVar l) = 0 := by
  rw [evY, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZA : Bf (twoWaySourceCov x V W) (twZ1 k) (aliceVar l) = 0 := by
  rw [evZ, evA]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
lemma wZY : Bf (twoWaySourceCov x V W) (twZ1 k) (twZ0 l) = 0 := by
  rw [evZ, evY]; (try simp only [tc1, te1, te2]); simp only [Bf_al, Bf_ar, Bf_sl, Bf_sr, Bf_ml, Bf_mr, Bf_e, oneWaySourceCov, twoWaySourceCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, epr00, epr01, epr10, epr11, one1, one2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;> ring
end twoway
end Sx

end

section
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)
open TwoWayCVQKD Sx
namespace Sx
lemma z_a (a b : Fin 2) : zMat a b = zt a * dl a b := by
  fin_cases a <;> fin_cases b <;> simp [zMat, zt, dl]
/-- first diagonal entry selector -/
def se (x y : ℝ) (a : Fin 2) : ℝ := if a = 0 then x else y
lemma d_a (x y : ℝ) (a b : Fin 2) : (Matrix.diagonal ![x, y]) a b = se x y a * dl a b := by
  fin_cases a <;> fin_cases b <;> simp [se, dl]
lemma d_q (a b : Fin 2) : dl a 0 * dl 0 b = se 1 0 a * dl a b := by
  fin_cases a <;> fin_cases b <;> simp [se, dl]
lemma d_p (a b : Fin 2) : dl a 0 * dl 0 b + dl a 1 * dl 1 b = dl a b := by
  fin_cases a <;> fin_cases b <;> simp [dl]
lemma se_a (x y : ℝ) (a : Fin 2) : se x y a = y + (x - y) * se 1 0 a := by
  fin_cases a <;> simp [se]
lemma se_s (x : ℝ) (a : Fin 2) : se x x a = x := by
  fin_cases a <;> simp [se]
lemma ext1 {A B : Cov 1} (h : ∀ a b, A (0,a) (0,b) = B (0,a) (0,b)) : A = B := by
  ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i; fin_cases j; exact h a b
lemma ext2 {A B : Cov 2} (h00 : ∀ a b, A (0,a) (0,b) = B (0,a) (0,b)) (h01 : ∀ a b, A (0,a) (1,b) = B (0,a) (1,b))
    (h10 : ∀ a b, A (1,a) (0,b) = B (1,a) (0,b)) (h11 : ∀ a b, A (1,a) (1,b) = B (1,a) (1,b)) : A = B := by
  ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j
  exacts [h00 a b, h01 a b, h10 a b, h11 a b]
lemma ext3 {A B : Cov 3} (h : ∀ i j a b, A (i,a) (j,b) = B (i,a) (j,b)) : A = B := by
  ext ⟨i, a⟩ ⟨j, b⟩; exact h i j a b
lemma ext4 {A B : Cov 4} (h00 : ∀ a b, A (0,a) (0,b) = B (0,a) (0,b)) (h01 : ∀ a b, A (0,a) (1,b) = B (0,a) (1,b)) (h02 : ∀ a b, A (0,a) (2,b) = B (0,a) (2,b)) (h03 : ∀ a b, A (0,a) (3,b) = B (0,a) (3,b)) (h10 : ∀ a b, A (1,a) (0,b) = B (1,a) (0,b)) (h11 : ∀ a b, A (1,a) (1,b) = B (1,a) (1,b)) (h12 : ∀ a b, A (1,a) (2,b) = B (1,a) (2,b)) (h13 : ∀ a b, A (1,a) (3,b) = B (1,a) (3,b)) (h20 : ∀ a b, A (2,a) (0,b) = B (2,a) (0,b)) (h21 : ∀ a b, A (2,a) (1,b) = B (2,a) (1,b)) (h22 : ∀ a b, A (2,a) (2,b) = B (2,a) (2,b)) (h23 : ∀ a b, A (2,a) (3,b) = B (2,a) (3,b)) (h30 : ∀ a b, A (3,a) (0,b) = B (3,a) (0,b)) (h31 : ∀ a b, A (3,a) (1,b) = B (3,a) (1,b)) (h32 : ∀ a b, A (3,a) (2,b) = B (3,a) (2,b)) (h33 : ∀ a b, A (3,a) (3,b) = B (3,a) (3,b)) : A = B := by
  ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j
  exacts [h00 a b, h01 a b, h02 a b, h03 a b, h10 a b, h11 a b, h12 a b, h13 a b, h20 a b, h21 a b, h22 a b, h23 a b, h30 a b, h31 a b, h32 a b, h33 a b]
end Sx

theorem solution (Vbar V T W : ℝ) (hVbar : 0 ≤ Vbar) (hV : 1 ≤ V) (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1) (hW : 1 ≤ W) :
    let Sg := twoWaySourceCov Vbar V W
    crossCov Sg (twoWayBob T) (twoWayBob T) = twoWayBobCM T W V Vbar Vbar ∧
    crossCov Sg (twoWayEve T) (twoWayEve T) = twoWayEveCM T W V Vbar Vbar ∧
    condCov Sg (twoWayBob T) aliceQ = twoWayBobCM T W V 0 Vbar ∧
    condCov Sg (twoWayBob T) aliceVar = twoWayBobCM T W V 0 0 ∧
    condCov Sg (twoWayEve T) aliceQ = twoWayEveCM T W V 0 Vbar ∧
    condCov Sg (twoWayEve T) aliceVar = twoWayEveCM T W V 0 0 := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0
  have h2 : Real.sqrt (1-T) ^ 2 = 1-T := Real.sq_sqrt (by linarith)
  have hQ : crossCov (twoWaySourceCov Vbar V W) aliceQ aliceQ = Vbar • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [cc_apply, aliceQ, wAA, dl]
  have hQP : crossCov (twoWaySourceCov Vbar V W) aliceVar aliceVar = Vbar • 1 := by
    ext i j; simp [cc_apply, wAA, dl, Matrix.one_apply]
  have hi : Vbar⁻¹ * Vbar * Vbar = Vbar := inv_mul_mul_self Vbar
  intro Sg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ext2
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (0,a)) (twoWayBob T (0,b)) = (V • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      rw [wBB]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (0,a)) (twoWayBob T (1,b)) = ((T * Real.sqrt (V ^ 2 - 1)) • zMat) a b
      rw [wBC]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (1,a)) (twoWayBob T (0,b)) = ((T * Real.sqrt (V ^ 2 - 1)) • zMat) a b
      rw [wCB]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (1,a)) (twoWayBob T (1,b)) = ((T ^ 2 * V + (1 - T ^ 2) * W) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + T • (Matrix.diagonal ![Vbar, Vbar] : Matrix (Fin 2) (Fin 2) ℝ)) a b
      rw [wCC]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
  · apply ext4
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (0,b)) = (eVar T W V • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      rw [w00]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (1,b)) = (phiCoef T W • zMat) a b
      rw [w01]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (2,b)) = ((-Real.sqrt (1 - T) * muCoef T W V) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      rw [w02]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; linear_combination (Real.sqrt T * (W-V) * dl a b) * h2
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (3,b)) = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      rw [w03]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (0,b)) = (phiCoef T W • zMat) a b
      rw [w10]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (1,b)) = (W • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      rw [w11]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (2,b)) = ((-Real.sqrt (1 - T) * thetaCoef T W) • zMat) a b
      rw [w12]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; linear_combination (Real.sqrt (W^2-1) * (zt a * dl a b)) * h2
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (3,b)) = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      rw [w13]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (0,b)) = ((-Real.sqrt (1 - T) * muCoef T W V) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      rw [w20]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; linear_combination (Real.sqrt T * (W-V) * dl a b) * h2
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (1,b)) = ((-Real.sqrt (1 - T) * thetaCoef T W) • zMat) a b
      rw [w21]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; linear_combination (Real.sqrt (W^2-1) * (zt a * dl a b)) * h2
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (2,b)) = ((T * (1 - T) * V + (1 - T) ^ 2 * W + T * W) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - T) • (Matrix.diagonal ![Vbar, Vbar] : Matrix (Fin 2) (Fin 2) ℝ)) a b
      rw [w22]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (3,b)) = (phiCoef T W • zMat) a b
      rw [w23]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (0,b)) = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      rw [w30]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (1,b)) = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      rw [w31]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (2,b)) = (phiCoef T W • zMat) a b
      rw [w32]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
    · intro a b
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (3,b)) = (W • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      rw [w33]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s]; try ring
  · apply ext2
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (0,a)) (twoWayBob T (0,b)) - _ = (V • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [wBB]; simp only [wBA, wAB, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (0,a)) (twoWayBob T (1,b)) - _ = ((T * Real.sqrt (V ^ 2 - 1)) • zMat) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [wBC]; simp only [wBA, wAC, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (1,a)) (twoWayBob T (0,b)) - _ = ((T * Real.sqrt (V ^ 2 - 1)) • zMat) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [wCB]; simp only [wCA, wAB, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (1,a)) (twoWayBob T (1,b)) - _ = ((T ^ 2 * V + (1 - T ^ 2) * W) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + T • (Matrix.diagonal ![0, Vbar] : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [wCC]; simp only [wCA, wAC, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      rw [se_a]
      linear_combination (-(T)* se 1 0 a * dl a b) * hi + (-(Vbar)⁻¹*(Vbar)*(Vbar)*(T)) * d_q a b + (-(Vbar)⁻¹*(Vbar)*(Vbar)*(dl a 0 * dl 0 b)) * h1
  · apply ext2
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (0,a)) (twoWayBob T (0,b)) - _ = (V • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [wBB]; simp only [wBA, wAB, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (0,a)) (twoWayBob T (1,b)) - _ = ((T * Real.sqrt (V ^ 2 - 1)) • zMat) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [wBC]; simp only [wBA, wAC, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (1,a)) (twoWayBob T (0,b)) - _ = ((T * Real.sqrt (V ^ 2 - 1)) • zMat) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [wCB]; simp only [wCA, wAB, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayBob T (1,a)) (twoWayBob T (1,b)) - _ = ((T ^ 2 * V + (1 - T ^ 2) * W) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + T • (Matrix.diagonal ![0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [wCC]; simp only [wCA, wAC, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (-(T) * dl a b) * hi + (-(Vbar)⁻¹*(Vbar)*(Vbar)*(T)) * d_p a b + (-(Vbar)⁻¹*(Vbar)*(Vbar)*(dl a 0 * dl 0 b + dl a 1 * dl 1 b)) * h1
  · apply ext4
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (0,b)) - _ = (eVar T W V • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w00]; simp only [w0A, wA0, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (1,b)) - _ = (phiCoef T W • zMat) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w01]; simp only [w0A, wA1, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (2,b)) - _ = ((-Real.sqrt (1 - T) * muCoef T W V) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w02]; simp only [w0A, wA2, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (Real.sqrt T * (W-V) * dl a b) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (3,b)) - _ = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w03]; simp only [w0A, wA3, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (0,b)) - _ = (phiCoef T W • zMat) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w10]; simp only [w1A, wA0, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (1,b)) - _ = (W • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w11]; simp only [w1A, wA1, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (2,b)) - _ = ((-Real.sqrt (1 - T) * thetaCoef T W) • zMat) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w12]; simp only [w1A, wA2, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (Real.sqrt (W^2-1) * (zt a * dl a b)) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (3,b)) - _ = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w13]; simp only [w1A, wA3, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (0,b)) - _ = ((-Real.sqrt (1 - T) * muCoef T W V) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w20]; simp only [w2A, wA0, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (Real.sqrt T * (W-V) * dl a b) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (1,b)) - _ = ((-Real.sqrt (1 - T) * thetaCoef T W) • zMat) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w21]; simp only [w2A, wA1, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (Real.sqrt (W^2-1) * (zt a * dl a b)) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (2,b)) - _ = ((T * (1 - T) * V + (1 - T) ^ 2 * W + T * W) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - T) • (Matrix.diagonal ![0, Vbar] : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w22]; simp only [w2A, wA2, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      rw [se_a]
      linear_combination (-(1-T)* se 1 0 a * dl a b) * hi + (-(Vbar)⁻¹*(Vbar)*(Vbar)*(1-T)) * d_q a b + (-(Vbar)⁻¹*(Vbar)*(Vbar)*(dl a 0 * dl 0 b)) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (3,b)) - _ = (phiCoef T W • zMat) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w23]; simp only [w2A, wA3, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (0,b)) - _ = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w30]; simp only [w3A, wA0, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (1,b)) - _ = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w31]; simp only [w3A, wA1, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (2,b)) - _ = (phiCoef T W • zMat) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w32]; simp only [w3A, wA2, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQ]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (3,b)) - _ = (W • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Finset.univ_unique, Finset.sum_singleton, aliceQ]
      rw [w33]; simp only [w3A, wA3, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
  · apply ext4
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (0,b)) - _ = (eVar T W V • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w00]; simp only [w0A, wA0, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (1,b)) - _ = (phiCoef T W • zMat) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w01]; simp only [w0A, wA1, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (2,b)) - _ = ((-Real.sqrt (1 - T) * muCoef T W V) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w02]; simp only [w0A, wA2, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (Real.sqrt T * (W-V) * dl a b) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (0,a)) (twoWayEve T (3,b)) - _ = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w03]; simp only [w0A, wA3, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (0,b)) - _ = (phiCoef T W • zMat) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w10]; simp only [w1A, wA0, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (1,b)) - _ = (W • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w11]; simp only [w1A, wA1, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (2,b)) - _ = ((-Real.sqrt (1 - T) * thetaCoef T W) • zMat) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w12]; simp only [w1A, wA2, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (Real.sqrt (W^2-1) * (zt a * dl a b)) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (1,a)) (twoWayEve T (3,b)) - _ = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w13]; simp only [w1A, wA3, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (0,b)) - _ = ((-Real.sqrt (1 - T) * muCoef T W V) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w20]; simp only [w2A, wA0, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (Real.sqrt T * (W-V) * dl a b) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (1,b)) - _ = ((-Real.sqrt (1 - T) * thetaCoef T W) • zMat) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w21]; simp only [w2A, wA1, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (Real.sqrt (W^2-1) * (zt a * dl a b)) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (2,b)) - _ = ((T * (1 - T) * V + (1 - T) ^ 2 * W + T * W) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - T) • (Matrix.diagonal ![0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w22]; simp only [w2A, wA2, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination (-(1-T) * dl a b) * hi + (-(Vbar)⁻¹*(Vbar)*(Vbar)*(1-T)) * d_p a b + (-(Vbar)⁻¹*(Vbar)*(Vbar)*(dl a 0 * dl 0 b + dl a 1 * dl 1 b)) * h2
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (2,a)) (twoWayEve T (3,b)) - _ = (phiCoef T W • zMat) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w23]; simp only [w2A, wA3, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (0,b)) - _ = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w30]; simp only [w3A, wA0, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (1,b)) - _ = (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w31]; simp only [w3A, wA1, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (2,b)) - _ = (phiCoef T W • zMat) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w32]; simp only [w3A, wA2, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring
    · intro a b
      rw [cond_apply _ _ _ _ hQP]
      change Bf (twoWaySourceCov Vbar V W) (twoWayEve T (3,a)) (twoWayEve T (3,b)) - _ = (W • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b
      simp only [Fin.sum_univ_two, aliceQ]
      rw [w33]; simp only [w3A, wA3, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul, one2, z_a, d_a, eVar, bVar, sm_phi _ _ hT0, sm_mu _ _ _ hT1, sm_th _ _ hT1, h1, h2, se_s, mul_zero, zero_mul, add_zero, sub_zero]
      try ring

end

