import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_IndefPOMFG_Coeffs
import Definitions.Def_IndefPOMFG_Space
import Definitions.Def_IndefPOMFG_NPlayer
import Definitions.Def_IndefPOMFG_Limiting
import Definitions.Def_IndefPOMFG_Compensator

open MeasureTheory Set Peng1990.SMP
open scoped NNReal ENNReal Matrix

namespace IndefPOMFG.Schur


lemma sumElim_dot {ι κ : Type*} [Fintype ι] [Fintype κ] (a c : ι → ℝ) (b e : κ → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c e = a ⬝ᵥ c + b ⬝ᵥ e := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma block_val {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (M : Matrix κ κ ℝ) (v : ι → ℝ) (y : κ → ℝ) :
    Sum.elim v y ⬝ᵥ (Matrix.fromBlocks Q S Sᵀ M *ᵥ Sum.elim v y) =
      v ⬝ᵥ (Q *ᵥ v) + 2 * ((Sᵀ *ᵥ v) ⬝ᵥ y) + y ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dot]
  have h1 : v ⬝ᵥ (S *ᵥ y) = (Sᵀ *ᵥ v) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h2 : y ⬝ᵥ (Sᵀ *ᵥ v) = (Sᵀ *ᵥ v) ⬝ᵥ y := dotProduct_comm _ _
  rw [dotProduct_add, dotProduct_add, h1, h2]
  ring

lemma schur_val {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (M : Matrix κ κ ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((Q - S * M⁻¹ * Sᵀ) *ᵥ v) = v ⬝ᵥ (Q *ᵥ v) - (Sᵀ *ᵥ v) ⬝ᵥ (M⁻¹ *ᵥ (Sᵀ *ᵥ v)) := by
  have h1 : v ⬝ᵥ (S *ᵥ (M⁻¹ *ᵥ (Sᵀ *ᵥ v))) = (Sᵀ *ᵥ v) ⬝ᵥ (M⁻¹ *ᵥ (Sᵀ *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]

lemma schur_fwd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (M : Matrix κ κ ℝ) (hM : IsUnit M.det)
    (h : QNonneg (Matrix.fromBlocks Q S Sᵀ M)) : QNonneg (Q - S * M⁻¹ * Sᵀ) := by
  intro v
  have hb := h (Sum.elim v (-(M⁻¹ *ᵥ (Sᵀ *ᵥ v))))
  rw [block_val] at hb
  rw [schur_val]
  have hMM : M *ᵥ (M⁻¹ *ᵥ (Sᵀ *ᵥ v)) = Sᵀ *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  rw [Matrix.mulVec_neg, hMM] at hb
  have e1 : (Sᵀ *ᵥ v) ⬝ᵥ -(M⁻¹ *ᵥ (Sᵀ *ᵥ v)) = -((Sᵀ *ᵥ v) ⬝ᵥ (M⁻¹ *ᵥ (Sᵀ *ᵥ v))) :=
    dotProduct_neg _ _
  have e2 : -(M⁻¹ *ᵥ (Sᵀ *ᵥ v)) ⬝ᵥ -(Sᵀ *ᵥ v) = (Sᵀ *ᵥ v) ⬝ᵥ (M⁻¹ *ᵥ (Sᵀ *ᵥ v)) := by
    rw [neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
  rw [e1, e2] at hb
  linarith

lemma schur_bwd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (M : Matrix κ κ ℝ) (hM : IsUnit M.det)
    (hsym : M.IsSymm) (hpos : ∀ z : κ → ℝ, 0 ≤ z ⬝ᵥ (M *ᵥ z))
    (h : QNonneg (Q - S * M⁻¹ * Sᵀ)) : QNonneg (Matrix.fromBlocks Q S Sᵀ M) := by
  intro x
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    ext (i | i) <;> rfl
  rw [hx, block_val]
  set v := x ∘ Sum.inl
  set y := x ∘ Sum.inr
  set w := Sᵀ *ᵥ v
  have hs := h v
  rw [schur_val] at hs
  have hz := hpos (y + M⁻¹ *ᵥ w)
  have hMM : M *ᵥ (M⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  have hsy : (M⁻¹ *ᵥ w) ⬝ᵥ (M *ᵥ y) = w ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, hMM]
  rw [Matrix.mulVec_add, hMM, add_dotProduct, dotProduct_add, dotProduct_add, hsy,
    dotProduct_comm y w] at hz
  have e : (M⁻¹ *ᵥ w) ⬝ᵥ w = w ⬝ᵥ (M⁻¹ *ᵥ w) := dotProduct_comm _ _
  have hs' : 0 ≤ v ⬝ᵥ (Q *ᵥ v) - w ⬝ᵥ (M⁻¹ *ᵥ w) := hs
  linarith


lemma dot_self_nonneg {κ : Type*} [Fintype κ] (z : κ → ℝ) : 0 ≤ z ⬝ᵥ z := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

lemma unit_of_pd {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) (lam : ℝ)
    (hlam : 0 < lam) (h : ∀ v : κ → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) : IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have h0 : M *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
  have := h (a - b)
  rw [h0, dotProduct_zero] at this
  have h2 : (a - b) ⬝ᵥ (a - b) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hlam hc
    linarith
  have h3 : (a - b) ⬝ᵥ (a - b) = 0 := le_antisymm h2 (dot_self_nonneg _)
  rw [dotProduct_self_eq_zero] at h3
  exact sub_eq_zero.mp h3

end IndefPOMFG.Schur

open IndefPOMFG IndefPOMFG.Schur

theorem solution {n m d : ℕ} (c : Coeffs n m d) (h1 : H1 c) (h2 : H2 c)
    (P : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) (hP : ∃ Pdot, IsUpsilon c P Pdot) :
    IsRelaxedCompensator c P ↔ CondRC c P := by
  have hunit : UnifPD c.T (RPm c P) → ∀ t ≤ c.T, IsUnit (RPm c P t).det := by
    rintro ⟨lam, hlam, h⟩ t ht
    exact unit_of_pd _ lam hlam (h t ht)
  have hpos : UnifPD c.T (RPm c P) → ∀ t ≤ c.T, ∀ z, 0 ≤ z ⬝ᵥ (RPm c P t *ᵥ z) := by
    rintro ⟨lam, hlam, h⟩ t ht z
    exact le_trans (mul_nonneg hlam.le (dot_self_nonneg z)) (h t ht z)
  constructor
  · rintro ⟨Pdot, hU, hblock, hR, hL⟩
    exact ⟨Pdot, hU, fun t ht => schur_fwd _ _ _ (hunit hR t ht) (hblock t ht), hL, hR⟩
  · rintro ⟨Pdot, hU, hschur, hL, hR⟩
    refine ⟨Pdot, hU, fun t ht => ?_, hR, hL⟩
    have hsym : (RPm c P t).IsSymm := by
      have hRs := h2.R_symm t ht
      have hPs := hU.2 t ht
      unfold RPm
      refine Matrix.IsSymm.add hRs ?_
      unfold Matrix.IsSymm at hPs ⊢
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPs,
        Matrix.mul_assoc]
    exact schur_bwd _ _ _ (hunit hR t ht) hsym (hpos hR t ht) (hschur t ht)
