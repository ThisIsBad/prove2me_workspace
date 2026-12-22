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

lemma yh_unit {d : ℕ} (W : Mat d) (hW : W ∈ unitaryGroup (Fin d) ℂ) :
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  have h := mem_unitaryGroup_iff.mp hW
  rw [star_eq_conjTranspose] at h
  exact ⟨mul_eq_one_comm.mp h, h⟩

lemma yh_single_form {d : ℕ} (M : Mat d) (i : Fin d) (b : Fin d → ℂ) :
    star (Pi.single i 1 : Fin d → ℂ) ⬝ᵥ (M *ᵥ b) = (M *ᵥ b) i := by
  have : star (Pi.single i 1 : Fin d → ℂ) = Pi.single i 1 := by
    ext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [this, single_one_dotProduct]

lemma yh_diag_pos {d : ℕ} (ω W : Mat d) (hω : ω.PosDef) (hW : W ∈ unitaryGroup (Fin d) ℂ)
    (i : Fin d) : 0 < ((Wᴴ * ω * W) i i).re := by
  have hW1 := (yh_unit W hW).1
  have hne : W *ᵥ (Pi.single i 1) ≠ 0 := by
    intro h
    have h2 := congrArg (fun v => (Wᴴ *ᵥ v) i) h
    simp only [mulVec_mulVec, hW1, one_mulVec, mulVec_zero] at h2
    simp at h2
  have h := hω.dotProduct_mulVec_pos hne
  rw [yh_conj_form, yh_single_form, mulVec_single_one] at h
  exact (Complex.lt_def.mp h).1

lemma yh_trace_conj {d : ℕ} (W M : Mat d) (hW : W ∈ unitaryGroup (Fin d) ℂ) :
    (Wᴴ * M * W).trace = M.trace := by
  rw [mul_assoc, trace_mul_comm, mul_assoc, (yh_unit W hW).2, mul_one]

lemma yh_weighted {d : ℕ} (ω X W : Mat d) (hω : ω.PosDef)
    (hW : W ∈ unitaryGroup (Fin d) ℂ) :
    lam ω 0 * lam ω 1 * ∑ i, ∑ j,
        (if i = j then 0 else ‖(Wᴴ * X * W) i j‖ ^ 2 / ((Wᴴ * ω * W) i i).re)
      ≤ (expect ω (Xᴴ * X)).re := by
  classical
  obtain ⟨hW1, hW2⟩ := yh_unit W hW
  set X' := Wᴴ * X * W with hX'
  set ω' := Wᴴ * ω * W with hω'
  have htr : expect ω (Xᴴ * X) = ∑ i, (X' * ω' * X'ᴴ) i i := by
    have : X' * ω' * X'ᴴ = Wᴴ * (X * ω * Xᴴ) * W := by
      rw [hX', hω']
      simp only [conjTranspose_mul, conjTranspose_conjTranspose]
      calc Wᴴ * X * W * (Wᴴ * ω * W) * (Wᴴ * (Xᴴ * W))
          = Wᴴ * X * (W * Wᴴ) * ω * (W * Wᴴ) * Xᴴ * W := by simp only [mul_assoc]
        _ = _ := by rw [hW2]; simp only [mul_assoc, mul_one, one_mul]
    change _ = (X' * ω' * X'ᴴ).trace
    rw [this, yh_trace_conj _ _ hW, expect, mul_assoc X, trace_mul_comm X, mul_assoc]
  rw [htr, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp : 0 < (ω' i i).re := yh_diag_pos ω W hω hW i
  have h := yh_gram ω hω.posSemidef (W *ᵥ (Pi.single i 1)) (W *ᵥ (star (X' i)))
  have hone : ∀ x y : Fin d → ℂ, star (W *ᵥ x) ⬝ᵥ (W *ᵥ y) = star x ⬝ᵥ ((1 : Mat d) *ᵥ y) := by
    intro x y
    have := yh_conj_form W 1 x y
    rwa [mul_one, hW1, one_mulVec] at this
  rw [hone, hone, hone, yh_conj_form, yh_conj_form, yh_conj_form] at h
  rw [yh_single_form, yh_single_form, yh_single_form, yh_single_form, ← hω'] at h
  have e1 : ((1 : Mat d) *ᵥ (Pi.single i 1)) i = 1 := by simp
  have e2 : ((1 : Mat d) *ᵥ (star (X' i))) i = star (X' i i) := by simp
  have e3 : (ω' *ᵥ (Pi.single i 1)) i = ω' i i := by rw [mulVec_single_one]; rfl
  have e4 : star (star (X' i)) ⬝ᵥ (ω' *ᵥ (star (X' i))) = (X' * ω' * X'ᴴ) i i := by
    rw [star_star, mul_assoc]; rfl
  have e5 : (star (star (X' i)) ⬝ᵥ ((1 : Mat d) *ᵥ (star (X' i)))).re = ∑ j, ‖X' i j‖ ^ 2 := by
    rw [one_mulVec, star_star, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [e1, e2, e3, e4, e5, norm_star, Complex.one_re, one_mul] at h
  have e6 : ∑ j, (if i = j then 0 else ‖X' i j‖ ^ 2 / (ω' i i).re)
      = (∑ j, ‖X' i j‖ ^ 2 - ‖X' i i‖ ^ 2) / (ω' i i).re := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => ‖X' i j‖ ^ 2) (Finset.mem_univ i)]
    simp only [if_true, zero_add, add_sub_cancel_left]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj).symm]
  rw [e6, ← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [sq_nonneg ‖(ω' *ᵥ (star (X' i))) i‖]

theorem solution {d : ℕ} (ω X W : Mat d) (hω : ω.PosDef)
    (hW : W ∈ unitaryGroup (Fin d) ℂ) :
    lam ω 0 * lam ω 1 * ∑ i, ∑ j,
        (if i = j then 0 else ‖(Wᴴ * X * W) i j‖ ^ 2 / ((Wᴴ * ω * W) i i).re)
      ≤ (expect ω (Xᴴ * X)).re :=
  yh_weighted ω X W hω hW
