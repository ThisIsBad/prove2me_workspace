import Definitions.Def_Yamashita2026_Defs
import Mathlib

open Matrix Yamashita2026
open scoped ComplexOrder

/-- The two smallest eigenvalues bound every product of two distinct eigenvalues. -/
lemma yh_lam_le {d : ℕ} (ω : Mat d) (hω : ω.PosSemidef) (i j : Fin d) (hij : i ≠ j) :
    lam ω 0 * lam ω 1 ≤ hω.1.eigenvalues i * hω.1.eigenvalues j := by
  classical
  have key : ∀ a b : Fin (Fintype.card (Fin d)), a < b →
      lam ω 0 * lam ω 1 ≤ hω.1.eigenvalues₀ a * hω.1.eigenvalues₀ b := by
    intro a b hab
    have hab' : a.1 < b.1 := hab
    have hb := b.2
    have h0 : 0 < Fintype.card (Fin d) := by omega
    have h1 : 1 < Fintype.card (Fin d) := by omega
    have hnn : ∀ c, 0 ≤ hω.1.eigenvalues₀ c := by
      intro c
      have := hω.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) c)
      simpa [Matrix.IsHermitian.eigenvalues] using this
    have e0 : lam ω 0 ≤ hω.1.eigenvalues₀ b := by
      unfold lam; rw [dif_pos hω.1, dif_pos h0]
      apply hω.1.eigenvalues₀_antitone
      show b.1 ≤ _
      simp only []; omega
    have e1 : lam ω 1 ≤ hω.1.eigenvalues₀ a := by
      unfold lam; rw [dif_pos hω.1, dif_pos h1]
      apply hω.1.eigenvalues₀_antitone
      show a.1 ≤ _
      simp only []; omega
    have n1 : 0 ≤ lam ω 1 := by
      unfold lam; rw [dif_pos hω.1, dif_pos h1]; exact hnn _
    calc lam ω 0 * lam ω 1 ≤ hω.1.eigenvalues₀ b * hω.1.eigenvalues₀ a :=
          mul_le_mul e0 e1 n1 (hnn _)
      _ = _ := mul_comm _ _
  unfold Matrix.IsHermitian.eigenvalues
  set e := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card (Fin d)) ≃ Fin d)
  have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key _ _ h
  · rw [mul_comm (hω.1.eigenvalues₀ _)]; exact key _ _ h

/-- Weighted Lagrange identity. -/
lemma yh_lagrange {d : ℕ} (w : Fin d → ℝ) (a b : Fin d → ℂ) :
    (∑ k, w k * ‖a k‖ ^ 2) * (∑ k, w k * ‖b k‖ ^ 2) - ‖∑ k, (w k : ℂ) * (star (a k) * b k)‖ ^ 2
      = (1 / 2) * ∑ k, ∑ l, w k * w l * ‖a k * b l - a l * b k‖ ^ 2 := by
  have h1 : ‖∑ k, (w k : ℂ) * (star (a k) * b k)‖ ^ 2
      = ∑ k, ∑ l, w k * w l * ((star (a k) * b k) * star (star (a l) * b l)).re := by
    have : ((‖∑ k, (w k : ℂ) * (star (a k) * b k)‖ ^ 2 : ℝ) : ℂ)
        = ∑ k, ∑ l, (w k * w l : ℂ) * ((star (a k) * b k) * star (star (a l) * b l)) := by
      push_cast
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [map_mul, Complex.conj_ofReal, Complex.star_def]; ring
    have h2 := congrArg Complex.re this
    rw [Complex.ofReal_re] at h2
    rw [h2, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have h3 : ∀ k l, ‖a k * b l - a l * b k‖ ^ 2 = ‖a k‖ ^ 2 * ‖b l‖ ^ 2 + ‖a l‖ ^ 2 * ‖b k‖ ^ 2
      - 2 * ((star (a k) * b k) * star (star (a l) * b l)).re := by
    intro k l
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have h4 : ∑ k, ∑ l, w k * w l * (‖a l‖ ^ 2 * ‖b k‖ ^ 2)
      = ∑ k, ∑ l, w k * w l * (‖a k‖ ^ 2 * ‖b l‖ ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h5 : (∑ k, w k * ‖a k‖ ^ 2) * (∑ k, w k * ‖b k‖ ^ 2)
      = ∑ k, ∑ l, w k * w l * (‖a k‖ ^ 2 * ‖b l‖ ^ 2) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h6 : ∑ k, ∑ l, w k * w l * ‖a k * b l - a l * b k‖ ^ 2
      = ∑ k, ∑ l, w k * w l * (‖a k‖ ^ 2 * ‖b l‖ ^ 2)
        + ∑ k, ∑ l, w k * w l * (‖a l‖ ^ 2 * ‖b k‖ ^ 2)
        - 2 * ∑ k, ∑ l, w k * w l * ((star (a k) * b k) * star (star (a l) * b l)).re := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h3]; ring
  rw [h5, h1, h6, h4]; ring

lemma yh_conj_form {d : ℕ} (W M : Mat d) (a b : Fin d → ℂ) :
    star (W *ᵥ a) ⬝ᵥ (M *ᵥ (W *ᵥ b)) = star a ⬝ᵥ ((Wᴴ * M * W) *ᵥ b) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]

lemma yh_diag_form {d : ℕ} (w : Fin d → ℝ) (a b : Fin d → ℂ) :
    star a ⬝ᵥ ((diagonal (fun k => (w k : ℂ))) *ᵥ b) = ∑ k, (w k : ℂ) * (star (a k) * b k) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma yh_diag_form_self {d : ℕ} (w : Fin d → ℝ) (a : Fin d → ℂ) :
    (star a ⬝ᵥ ((diagonal (fun k => (w k : ℂ))) *ᵥ a)).re = ∑ k, w k * ‖a k‖ ^ 2 := by
  rw [yh_diag_form, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_ofReal_mul]
  congr 1
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Gram determinant bound. -/
lemma yh_gram {d : ℕ} (ω : Mat d) (hω : ω.PosSemidef) (φ v : Fin d → ℂ) :
    lam ω 0 * lam ω 1 * ((star φ ⬝ᵥ φ).re * (star v ⬝ᵥ v).re - ‖star φ ⬝ᵥ v‖ ^ 2)
      ≤ (star φ ⬝ᵥ (ω *ᵥ φ)).re * (star v ⬝ᵥ (ω *ᵥ v)).re - ‖star φ ⬝ᵥ (ω *ᵥ v)‖ ^ 2 := by
  classical
  set U : Mat d := (hω.1.eigenvectorUnitary : Mat d) with hU
  have hUU : U * Uᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff.mp hω.1.eigenvectorUnitary.2)
    simpa [star_eq_conjTranspose] using this
  have hUU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hUU
  set w := hω.1.eigenvalues with hw
  have hD : Uᴴ * ω * U = diagonal (fun k => (w k : ℂ)) := by
    have h := hω.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h2 : ω = U * diagonal (fun k => (w k : ℂ)) * Uᴴ := h
    calc Uᴴ * ω * U = Uᴴ * (U * diagonal (fun k => (w k : ℂ)) * Uᴴ) * U := by rw [← h2]
      _ = (Uᴴ * U) * diagonal (fun k => (w k : ℂ)) * (Uᴴ * U) := by simp only [mul_assoc]
      _ = _ := by rw [hUU']; simp
  have h1 : Uᴴ * 1 * U = diagonal (fun k => (((fun _ => 1 : Fin d → ℝ) k : ℝ) : ℂ)) := by
    simp [hUU']
  obtain ⟨a, rfl⟩ : ∃ a, φ = U *ᵥ a := ⟨Uᴴ *ᵥ φ, by rw [mulVec_mulVec, hUU, one_mulVec]⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = U *ᵥ b := ⟨Uᴴ *ᵥ v, by rw [mulVec_mulVec, hUU, one_mulVec]⟩
  have hone : ∀ x y : Fin d → ℂ, star (U *ᵥ x) ⬝ᵥ (U *ᵥ y)
      = star x ⬝ᵥ (diagonal (fun k => (((fun _ => 1 : Fin d → ℝ) k : ℝ) : ℂ)) *ᵥ y) := by
    intro x y
    rw [← h1, ← yh_conj_form, one_mulVec]
  rw [hone, hone, hone, yh_conj_form, yh_conj_form, yh_conj_form, hD]
  rw [yh_diag_form_self, yh_diag_form_self, yh_diag_form_self, yh_diag_form_self,
    yh_diag_form, yh_diag_form, yh_lagrange, yh_lagrange]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hkl : k = l
  · subst hkl; simp
  · rw [one_mul, one_mul]
    exact mul_le_mul_of_nonneg_right (yh_lam_le ω hω k l hkl) (sq_nonneg _)

theorem solution {d : ℕ} (ω : Mat d) (hω : ω.PosDef) (φ ψ : Fin d → ℂ)
    (hφ : star φ ⬝ᵥ φ = 1) (hψ : star ψ ⬝ᵥ ψ = 1) (hφψ : star φ ⬝ᵥ ψ = 0) (z : ℂ) :
    lam ω 0 * lam ω 1 / (star φ ⬝ᵥ (ω *ᵥ φ)).re
      ≤ (star (ψ + z • φ) ⬝ᵥ (ω *ᵥ (ψ + z • φ))).re := by
  have hne : φ ≠ 0 := by rintro rfl; simp at hφ
  have hpos : 0 < (star φ ⬝ᵥ (ω *ᵥ φ)).re := by
    have := hω.dotProduct_mulVec_pos hne
    exact (Complex.lt_def.mp this).1
  have hψφ : star ψ ⬝ᵥ φ = 0 := by
    rw [star_dotProduct, hφψ, star_zero]
  have h1 : star φ ⬝ᵥ (ψ + z • φ) = z := by
    rw [dotProduct_add, dotProduct_smul, hφψ, hφ]; simp
  have h2 : star (ψ + z • φ) ⬝ᵥ (ψ + z • φ) = 1 + star z * z := by
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hφψ, hφ, hψ, hψφ, smul_eq_mul]
    ring
  have h3 := yh_gram ω hω.posSemidef φ (ψ + z • φ)
  have h4 : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, h2, hφ, Complex.add_re, h4, Complex.one_re] at h3
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg ‖star φ ⬝ᵥ (ω *ᵥ (ψ + z • φ))‖]
