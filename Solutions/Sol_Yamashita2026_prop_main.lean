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

/-- Symmetric functions of the singular values of a skew-Hermitian matrix. -/
lemma yh_sv {d : ℕ} (C : Mat d) (hC : Cᴴ = -C) (hH : (Complex.I • C).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (singularValues C i) = ∑ i, f |hH.eigenvalues i| := by
  classical
  set U : Mat d := (hH.eigenvectorUnitary : Mat d) with hU
  set h := hH.eigenvalues with hh
  obtain ⟨hU1, hU2⟩ := yh_unit U hH.eigenvectorUnitary.2
  have hs : Complex.I • C = U * diagonal (fun k => (h k : ℂ)) * Uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have h1 : Cᴴ * C = U * (diagonal (fun k => (((h k) ^ 2 : ℝ) : ℂ)) * Uᴴ) := by
    have e1 : Cᴴ * C = (Complex.I • C) * (Complex.I • C) := by
      rw [hC, smul_mul_smul_comm, Complex.I_mul_I, neg_mul, neg_one_smul]
    rw [e1, hs]
    calc U * diagonal (fun k => (h k : ℂ)) * Uᴴ * (U * diagonal (fun k => (h k : ℂ)) * Uᴴ)
        = U * (diagonal (fun k => (h k : ℂ)) * (Uᴴ * U) * diagonal (fun k => (h k : ℂ))) * Uᴴ := by
          simp only [mul_assoc]
      _ = _ := by
          rw [hU1, mul_one, diagonal_mul_diagonal, mul_assoc]
          congr 3
          funext k; push_cast; ring
  have h2 : (Cᴴ * C).charpoly = (diagonal (fun k => (((h k) ^ 2 : ℝ) : ℂ))).charpoly := by
    rw [h1, charpoly_mul_comm, mul_assoc, hU1, mul_one]
  have h3 := (isHermitian_conjTranspose_mul_self C).roots_charpoly_eq_eigenvalues
  rw [h2, charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero _)] at h3
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h3
  have h4 := congrArg (fun m => (m.map (fun z : ℂ => f (Real.sqrt z.re))).sum) h3
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, RCLike.ofReal] at h4
  have h5 : ∑ i, f (Real.sqrt (h i ^ 2))
      = ∑ i, f (Real.sqrt ((isHermitian_conjTranspose_mul_self C).eigenvalues i)) := by
    first | exact h4 | simpa [Finset.sum] using h4
  simp only [Real.sqrt_sq_eq_abs] at h5
  exact h5.symm

lemma yh_skew_herm {d : ℕ} (C : Mat d) (hC : Cᴴ = -C) : (Complex.I • C).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, hC, Complex.star_def, Complex.conj_I, neg_smul_neg]

lemma yh_schatten_one {d : ℕ} (C : Mat d) : schatten 1 C = ∑ i, singularValues C i := by
  unfold schatten; simp

lemma yh_sv_nonneg {d : ℕ} (C : Mat d) (i : Fin d) : 0 ≤ singularValues C i := Real.sqrt_nonneg _

/-- Trace duality: the trace norm is attained at a unitary. -/
lemma yh_trace_dual {d : ℕ} (C : Mat d) (hC : Cᴴ = -C) :
    ∃ K ∈ unitaryGroup (Fin d) ℂ, (K * C).trace = (schatten 1 C : ℂ) := by
  classical
  have hH := yh_skew_herm C hC
  set U : Mat d := (hH.eigenvectorUnitary : Mat d) with hU
  set h := hH.eigenvalues with hh
  obtain ⟨hU1, hU2⟩ := yh_unit U hH.eigenvectorUnitary.2
  have hs : Complex.I • C = U * diagonal (fun k => (h k : ℂ)) * Uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hsv : schatten 1 C = ∑ i, |h i| := by
    rw [yh_schatten_one]; exact yh_sv C hC hH (fun x => x)
  set s : Fin d → ℂ := fun k => if 0 ≤ h k then 1 else -1 with hs'
  have hss : ∀ k, s k * star (s k) = 1 := by
    intro k; simp only [hs']; split_ifs <;> simp
  have hsh : ∀ k, s k * (h k : ℂ) = ((|h k| : ℝ) : ℂ) := by
    intro k; simp only [hs']; split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul]
    · rw [abs_of_neg (not_le.mp h0)]; push_cast; ring
  refine ⟨U * diagonal (fun k => Complex.I * s k) * Uᴴ, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
    calc U * diagonal (fun k => Complex.I * s k) * Uᴴ
          * (U * (diagonal (star fun k => Complex.I * s k) * Uᴴ))
        = U * (diagonal (fun k => Complex.I * s k) * (Uᴴ * U)
            * diagonal (star fun k => Complex.I * s k)) * Uᴴ := by simp only [mul_assoc]
      _ = U * 1 * Uᴴ := by
          rw [hU1, mul_one, diagonal_mul_diagonal, ← diagonal_one]
          congr 3
          funext k
          have := hss k
          rw [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def]
          linear_combination (-Complex.I * Complex.I) * this + (-1 : ℂ) * Complex.I_mul_I
      _ = 1 := by rw [mul_one, hU2]
  · have e : U * diagonal (fun k => Complex.I * s k) * Uᴴ * C
        = U * (diagonal (fun k => ((|h k| : ℝ) : ℂ)) * Uᴴ) := by
      have e0 : diagonal (fun k => Complex.I * s k) = Complex.I • diagonal s := by
        rw [← diagonal_smul]; rfl
      rw [e0, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm, hs]
      calc U * diagonal s * Uᴴ * (U * diagonal (fun k => (h k : ℂ)) * Uᴴ)
          = U * (diagonal s * (Uᴴ * U) * diagonal (fun k => (h k : ℂ)) * Uᴴ) := by
            simp only [mul_assoc]
        _ = _ := by
            rw [hU1, mul_one, diagonal_mul_diagonal]
            congr 3
            funext k; exact hsh k
    rw [e, trace_mul_comm, mul_assoc, hU1, mul_one, trace_diagonal, hsv]
    push_cast; rfl

/-- Pure real Cauchy-Schwarz estimate behind the trace norm bound. -/
lemma yh_real_core {d : ℕ} (w y : Fin d → ℝ) (x k : Fin d → Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (hk : ∀ i j, 0 ≤ k i j) (hx : ∀ i j, 0 ≤ x i j)
    (hsym : ∀ i j, y i ≠ y j → x i j = x j i)
    (hr : ∀ i, ∑ j, k i j ^ 2 ≤ 1) (hc : ∀ j, ∑ i, k i j ^ 2 ≤ 1) :
    (∑ i, ∑ j, k i j * (x j i * |y i - y j|)) ^ 2
      ≤ 4 * (∑ i, ∑ j, if i = j then 0 else x i j ^ 2 / w i) * ∑ i, w i * y i ^ 2 := by
  classical
  set z : Fin d → Fin d → ℝ := fun i j => if y i = y j then 0 else x i j with hz
  have hz0 : ∀ i j, 0 ≤ z i j := by
    intro i j; simp only [hz]; split_ifs; exacts [le_rfl, hx i j]
  have hzs : ∀ i j, z i j = z j i := by
    intro i j; simp only [hz]
    by_cases h : y i = y j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]; exact hsym i j h
  have s1 : ∑ i, ∑ j, k i j * (x j i * |y i - y j|)
      ≤ ∑ i, ∑ j, z i j * (|y i| * (k i j + k j i)) := by
    have a1 : ∑ i, ∑ j, z i j * (|y i| * (k i j + k j i))
        = ∑ i, ∑ j, z i j * (|y i| * k i j) + ∑ i, ∑ j, z i j * (|y j| * k i j) := by
      have a2 : ∑ i, ∑ j, z i j * (|y j| * k i j) = ∑ i, ∑ j, z i j * (|y i| * k j i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hzs j i]
      rw [a2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [a1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have a3 : x j i * |y i - y j| = z i j * |y i - y j| := by
      rw [hzs i j]; simp only [hz]
      by_cases h : y j = y i
      · rw [if_pos h, h]; simp
      · rw [if_neg h]
    rw [a3]
    have a4 : |y i - y j| ≤ |y i| + |y j| := abs_sub _ _
    have a5 := mul_le_mul_of_nonneg_left a4 (mul_nonneg (hk i j) (hz0 i j))
    linarith
  have s0 : 0 ≤ ∑ i, ∑ j, k i j * (x j i * |y i - y j|) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hk i j) (mul_nonneg (hx j i) (abs_nonneg _))
  have s2 : (∑ i, ∑ j, z i j * (|y i| * (k i j + k j i))) ^ 2
      ≤ (∑ i, ∑ j, z i j ^ 2 / w i) * ∑ i, ∑ j, w i * (y i ^ 2 * (k i j + k j i) ^ 2) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ ?_ ?_ ?_
    · intro p _; exact div_nonneg (sq_nonneg _) (hw _).le
    · intro p _; exact mul_nonneg (hw _).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · intro p _
      have := (hw p.1).ne'
      rw [mul_pow, mul_pow, sq_abs]; field_simp
  have s3 : ∑ i, ∑ j, z i j ^ 2 / w i ≤ ∑ i, ∑ j, if i = j then 0 else x i j ^ 2 / w i := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [hz]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      split_ifs
      · have := hw i; have := sq_nonneg (x i j); simp; positivity
      · exact le_rfl
  have s4 : ∑ i, ∑ j, w i * (y i ^ 2 * (k i j + k j i) ^ 2) ≤ 4 * ∑ i, w i * y i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have b1 : ∑ j, (k i j + k j i) ^ 2 ≤ 4 := by
      have : ∑ j, (k i j + k j i) ^ 2 ≤ ∑ j, (2 * k i j ^ 2 + 2 * k j i ^ 2) :=
        Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (k i j - k j i)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      linarith [hr i, hc i]
    calc ∑ j, w i * (y i ^ 2 * (k i j + k j i) ^ 2)
        = w i * y i ^ 2 * ∑ j, (k i j + k j i) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ w i * y i ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left b1 (mul_nonneg (hw i).le (sq_nonneg _))
      _ = _ := by ring
  have t1 : 0 ≤ ∑ i, ∑ j, z i j ^ 2 / w i :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw i).le
  have t2 : 0 ≤ ∑ i, w i * y i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  calc (∑ i, ∑ j, k i j * (x j i * |y i - y j|)) ^ 2
      ≤ (∑ i, ∑ j, z i j * (|y i| * (k i j + k j i))) ^ 2 := pow_le_pow_left₀ s0 s1 2
    _ ≤ _ := s2
    _ ≤ (∑ i, ∑ j, z i j ^ 2 / w i) * (4 * ∑ i, w i * y i ^ 2) :=
        mul_le_mul_of_nonneg_left s4 t1
    _ ≤ (∑ i, ∑ j, if i = j then 0 else x i j ^ 2 / w i) * (4 * ∑ i, w i * y i ^ 2) :=
        mul_le_mul_of_nonneg_right s3 (by linarith)
    _ = _ := by ring

lemma yh_unitary_row {d : ℕ} (K : Mat d) (hK : K * Kᴴ = 1) (i : Fin d) :
    ∑ j, ‖K i j‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Mat d => (M i i).re) hK
  simp only [mul_apply, conjTranspose_apply, one_apply_eq, Complex.one_re, Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma yh_lam_prod_nonneg {d : ℕ} (ω : Mat d) (hω : ω.PosSemidef) : 0 ≤ lam ω 0 * lam ω 1 := by
  have hnn : ∀ c, 0 ≤ hω.1.eigenvalues₀ c := by
    intro c
    have := hω.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) c)
    simpa [Matrix.IsHermitian.eigenvalues] using this
  have : ∀ k, 0 ≤ lam ω k := by
    intro k; unfold lam; split_ifs <;> first | exact hnn _ | exact le_rfl
  exact mul_nonneg (this 0) (this 1)

lemma yh_tracenorm {d : ℕ} (ω X Y : Mat d) (hω : ω.PosDef) (hY : Y.IsHermitian)
    (hXY : comm X Y = comm Xᴴ Y) :
    lam ω 0 * lam ω 1 / 4 * schatten 1 (comm X Y) ^ 2
      ≤ (expect ω (Xᴴ * X)).re * (expect ω (Yᴴ * Y)).re := by
  classical
  have hskew : (comm X Y)ᴴ = -(comm X Y) := by
    conv_rhs => rw [hXY]
    unfold Yamashita2026.comm
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hY.eq, neg_sub]
  obtain ⟨K, hK, hKtr⟩ := yh_trace_dual (comm X Y) hskew
  set W : Mat d := (hY.eigenvectorUnitary : Mat d) with hWdef
  have hW : W ∈ unitaryGroup (Fin d) ℂ := hY.eigenvectorUnitary.2
  set y := hY.eigenvalues with hy
  obtain ⟨hW1, hW2⟩ := yh_unit W hW
  obtain ⟨hK1, hK2⟩ := yh_unit K hK
  have hspec : Y = W * diagonal (fun k => (y k : ℂ)) * Wᴴ := by
    have h := hY.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have ins : ∀ M N : Mat d, Wᴴ * (M * N) * W = (Wᴴ * M * W) * (Wᴴ * N * W) := by
    intro M N
    calc Wᴴ * (M * N) * W = Wᴴ * M * 1 * N * W := by simp only [mul_assoc, one_mul]
      _ = Wᴴ * M * (W * Wᴴ) * N * W := by rw [hW2]
      _ = _ := by simp only [mul_assoc]
  have hD : Wᴴ * Y * W = diagonal (fun k => (y k : ℂ)) := by
    conv_lhs => rw [hspec]
    calc Wᴴ * (W * diagonal (fun k => (y k : ℂ)) * Wᴴ) * W
        = (Wᴴ * W) * diagonal (fun k => (y k : ℂ)) * (Wᴴ * W) := by simp only [mul_assoc]
      _ = _ := by rw [hW1, one_mul, mul_one]
  set X' := Wᴴ * X * W with hX'
  set K' := Wᴴ * K * W with hK'
  have hKK : K' * K'ᴴ = 1 := by
    rw [hK', conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc Wᴴ,
      ← ins, hK2, mul_one, hW1]
  have hKK' : K'ᴴ * K'ᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hKK
  have comE : ∀ Z : Mat d, ∀ i j, (Wᴴ * (comm Z Y) * W) i j
      = (Wᴴ * Z * W) i j * ((y j : ℂ) - y i) := by
    intro Z i j
    have : Wᴴ * (comm Z Y) * W = (Wᴴ * Z * W) * diagonal (fun k => (y k : ℂ))
        - diagonal (fun k => (y k : ℂ)) * (Wᴴ * Z * W) := by
      unfold Yamashita2026.comm
      rw [mul_sub, sub_mul, ins, ins, hD]
    rw [this, Matrix.sub_apply, mul_diagonal, diagonal_mul]; ring
  have hXs : (Wᴴ * Xᴴ * W) = X'ᴴ := by
    rw [hX', conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  have hsym : ∀ i j, y i ≠ y j → ‖X' i j‖ = ‖X' j i‖ := by
    intro i j hij
    have h1 := comE X i j
    have h2 := comE Xᴴ i j
    rw [← hXY, h1, hXs] at h2
    have h3 : ((y j : ℂ) - y i) ≠ 0 := by
      intro h; apply hij
      exact_mod_cast (sub_eq_zero.mp h).symm
    have h4 := mul_right_cancel₀ h3 h2
    exact (congrArg norm h4).trans (norm_star _)
  have hT : schatten 1 (comm X Y) ≤ ∑ i, ∑ j, ‖K' i j‖ * (‖X' j i‖ * |y i - y j|) := by
    have e1 : (schatten 1 (comm X Y) : ℂ) = (K' * (Wᴴ * (comm X Y) * W)).trace := by
      rw [← ins, yh_trace_conj _ _ hW, hKtr]
    have e2 : schatten 1 (comm X Y) ≤ ‖(schatten 1 (comm X Y) : ℂ)‖ := by
      rw [Complex.norm_real]; exact le_abs_self _
    refine e2.trans ?_
    rw [e1]
    unfold trace
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [diag_apply, mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, comE, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hT0 : 0 ≤ schatten 1 (comm X Y) := by
    rw [yh_schatten_one]; exact Finset.sum_nonneg fun i _ => yh_sv_nonneg _ i
  have hYY : (expect ω (Yᴴ * Y)).re = ∑ i, ((Wᴴ * ω * W) i i).re * y i ^ 2 := by
    rw [hY.eq, expect, ← yh_trace_conj W _ hW, ins, ins, hD, diagonal_mul_diagonal, trace,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_diagonal, ← Complex.ofReal_mul, Complex.re_mul_ofReal]; ring
  have core := yh_real_core (fun i => ((Wᴴ * ω * W) i i).re) y (fun i j => ‖X' i j‖)
    (fun i j => ‖K' i j‖) (fun i => yh_diag_pos ω W hω hW i) (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _) hsym (fun i => (yh_unitary_row K' hKK i).le)
    (fun j => by
      have := yh_unitary_row K'ᴴ hKK' j
      simp only [conjTranspose_apply, norm_star] at this
      exact this.le)
  have wt := yh_weighted ω X W hω hW
  have hsq := (pow_le_pow_left₀ hT0 hT 2).trans core
  have hl := yh_lam_prod_nonneg ω hω.posSemidef
  have hYn : 0 ≤ ∑ i, ((Wᴴ * ω * W) i i).re * y i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (yh_diag_pos ω W hω hW i).le (sq_nonneg _)
  rw [hYY]
  have f1 := mul_le_mul_of_nonneg_left hsq (div_nonneg hl (by norm_num : (0:ℝ) ≤ 4))
  have f2 := mul_le_mul_of_nonneg_right wt hYn
  refine f1.trans (le_trans (le_of_eq ?_) f2)
  ring

lemma yh_expect_star {d : ℕ} (ρ X : Mat d) (hρ : ρ.IsHermitian) :
    expect ρ Xᴴ = star (expect ρ X) := by
  unfold expect
  rw [← trace_conjTranspose, conjTranspose_mul, hρ.eq, trace_mul_comm]

lemma yh_normsq_trace {d : ℕ} (P : Mat d) : ((P * Pᴴ).trace).re = ∑ i, ∑ j, ‖P i j‖ ^ 2 := by
  unfold trace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

lemma yh_sqrt {d : ℕ} (ω : Mat d) (hω : ω.PosSemidef) : ∃ M : Mat d, ω = Mᴴ * M := by
  classical
  have h := hω.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have h2 : ω = (hω.1.eigenvectorUnitary : Mat d)
      * diagonal (fun k => (hω.1.eigenvalues k : ℂ)) * (hω.1.eigenvectorUnitary : Mat d)ᴴ := h
  refine ⟨diagonal (fun k => ((Real.sqrt (hω.1.eigenvalues k) : ℝ) : ℂ))
    * (hω.1.eigenvectorUnitary : Mat d)ᴴ, ?_⟩
  conv_lhs => rw [h2]
  rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, mul_assoc,
    mul_assoc, ← mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
  congr 3
  funext k
  have e : ∀ x : ℝ, star ((x : ℝ) : ℂ) = x := Complex.conj_ofReal
  rw [Pi.star_apply, e, ← Complex.ofReal_mul, Real.mul_self_sqrt (hω.eigenvalues_nonneg k)]

/-- Cauchy-Schwarz for the state inner product. -/
lemma yh_cs {d : ℕ} (ω A B : Mat d) (hω : ω.PosSemidef) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ‖expect ω (A * B)‖ ^ 2 ≤ (expect ω (Aᴴ * A)).re * (expect ω (Bᴴ * B)).re := by
  classical
  obtain ⟨M, hM⟩ := yh_sqrt ω hω
  have h1 : ∀ Z : Mat d, Z.IsHermitian → (expect ω (Zᴴ * Z)).re = ∑ i, ∑ j, ‖(M * Z) i j‖ ^ 2 := by
    intro Z hZ
    rw [← yh_normsq_trace, conjTranspose_mul, hZ.eq, expect, hM]
    congr 1
    rw [mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have h2 : expect ω (A * B) = ∑ i, ∑ j, (M * A) i j * star ((M * B) i j) := by
    have : expect ω (A * B) = ((M * A) * (M * B)ᴴ).trace := by
      rw [conjTranspose_mul, hB.eq, expect, hM, mul_assoc, trace_mul_comm]
      simp only [mul_assoc]
    rw [this]; rfl
  rw [h1 A hA, h1 B hB, h2]
  have h3 : ‖∑ i, ∑ j, (M * A) i j * star ((M * B) i j)‖
      ≤ ∑ i, ∑ j, ‖(M * A) i j‖ * ‖(M * B) i j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_star]
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma yh_cor {d : ℕ} (ω A B : Mat d) (hω : ω.PosDef) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    lam ω 0 * lam ω 1 / 4 * schatten 1 (comm A B) ^ 2
      ≤ (expect ω (Aᴴ * A)).re * (expect ω (Bᴴ * B)).re - ‖expect ω (A * B)‖ ^ 2 := by
  classical
  have hcs := yh_cs ω A B hω.posSemidef hA hB
  by_cases hβ : (expect ω (Bᴴ * B)).re = 0
  · have h := yh_tracenorm ω A B hω hB (by rw [hA.eq])
    rw [hβ, mul_zero] at h hcs ⊢
    linarith
  set β := (expect ω (Bᴴ * B)).re with hβd
  set c := expect ω (A * B) with hc
  have hBA : expect ω (B * A) = star c := by
    rw [hc, ← yh_expect_star ω _ hω.1, conjTranspose_mul, hA.eq, hB.eq]
  set z : ℂ := star c / (β : ℂ) with hz
  have hcomm : ∀ t : ℂ, comm (A - t • B) B = comm A B := by
    intro t; unfold Yamashita2026.comm
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; abel
  have hadj : (A - z • B)ᴴ = A - star z • B := by
    rw [conjTranspose_sub, conjTranspose_smul, hA.eq, hB.eq]
  have h := yh_tracenorm ω (A - z • B) B hω hB (by rw [hadj, hcomm, hcomm])
  rw [hcomm] at h
  refine h.trans (le_of_eq ?_)
  have hBB : expect ω (B * B) = (β : ℂ) := by
    have h := yh_expect_star ω (B * B) hω.1
    rw [conjTranspose_mul, hB.eq] at h
    rw [hβd, hB.eq]
    exact (Complex.conj_eq_iff_re.mp h.symm).symm
  have e : expect ω ((A - z • B)ᴴ * (A - z • B))
      = expect ω (Aᴴ * A) - z * c - star z * star c + star z * z * β := by
    rw [hadj, ← hBA, hc, ← hBB, hA.eq]
    unfold expect
    have : ω * ((A - star z • B) * (A - z • B)) = ω * (A * A) - z • (ω * (A * B))
        - star z • (ω * (B * A)) + (star z * z) • (ω * (B * B)) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      rw [mul_comm (star z) z]
      abel
    rw [this, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul]
    simp only [smul_eq_mul]
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  have hzc : z * c = ((‖c‖ ^ 2 / β : ℝ) : ℂ) := by
    rw [hz, div_mul_eq_mul_div, hcc]; push_cast; rfl
  have hzc' : star z * star c = ((‖c‖ ^ 2 / β : ℝ) : ℂ) := by
    rw [← star_mul', hzc, Complex.star_def, Complex.conj_ofReal]
  have hzz : star z * z * β = ((‖c‖ ^ 2 / β : ℝ) : ℂ) := by
    have : z * (β : ℂ) = star c := by rw [hz]; field_simp
    rw [mul_assoc, this, hzc']
  rw [e, hzc, hzc', hzz]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  field_simp
  ring

lemma yh_posDef {d : ℕ} (ω : Mat d) (hω : ω.PosSemidef) (h0 : lam ω 0 ≠ 0) : ω.PosDef := by
  classical
  rw [hω.1.posDef_iff_eigenvalues_pos]
  intro i
  have hd : 0 < Fintype.card (Fin d) := by rw [Fintype.card_fin]; exact i.pos
  have hl : lam ω 0 = hω.1.eigenvalues₀ ⟨Fintype.card (Fin d) - 1 - 0, by omega⟩ := by
    unfold lam; rw [dif_pos hω.1, dif_pos hd]
  have h1 : lam ω 0 ≤ hω.1.eigenvalues i := by
    rw [hl]; unfold Matrix.IsHermitian.eigenvalues
    apply hω.1.eigenvalues₀_antitone
    generalize (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i = q
    have := q.2
    show q.1 ≤ _
    simp only []; omega
  have h2 : 0 ≤ lam ω 0 := by
    rw [hl]
    have := hω.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _)
      ⟨Fintype.card (Fin d) - 1 - 0, by omega⟩)
    simpa [Matrix.IsHermitian.eigenvalues] using this
  exact lt_of_lt_of_le (lt_of_le_of_ne h2 (Ne.symm h0)) h1

lemma yh_cor_psd {d : ℕ} (ω A B : Mat d) (hω : ω.PosSemidef) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    lam ω 0 * lam ω 1 / 4 * schatten 1 (comm A B) ^ 2
      ≤ (expect ω (Aᴴ * A)).re * (expect ω (Bᴴ * B)).re - ‖expect ω (A * B)‖ ^ 2 := by
  by_cases h0 : lam ω 0 = 0
  · have := yh_cs ω A B hω hA hB
    rw [h0]; linarith
  · exact yh_cor ω A B (yh_posDef ω hω h0) hA hB

lemma yh_center {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    expect ρ ((A - (expect ρ A).re • (1 : Mat d)) * (B - (expect ρ B).re • (1 : Mat d)))
      = expect ρ (A * B) - ((expect ρ A).re * (expect ρ B).re : ℝ) := by
  have real : ∀ X : Mat d, X.IsHermitian → expect ρ X = ((expect ρ X).re : ℂ) := by
    intro X hX
    have h := yh_expect_star ρ X hρ.1.1
    rw [hX.eq] at h
    exact (Complex.conj_eq_iff_re.mp h.symm).symm
  have hAr := real A hA
  have hBr := real B hB
  set a := (expect ρ A).re
  set b := (expect ρ B).re
  have ht := hρ.2
  unfold expect at *
  have : ρ * ((A - a • (1 : Mat d)) * (B - b • (1 : Mat d)))
      = ρ * (A * B) - b • (ρ * A) - a • (ρ * B) + (a * b) • ρ := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_sub]
    rw [mul_comm a b]
    abel
  rw [this, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, hAr, hBr, ht]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma yh_rs {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ‖expect ρ ((A - (expect ρ A).re • (1 : Mat d)) * (B - (expect ρ B).re • (1 : Mat d)))‖ ^ 2
      = covariance ρ A B ^ 2 + ‖expect ρ (comm A B)‖ ^ 2 / 4 := by
  rw [yh_center ρ A B hρ hA hB]
  have hBA : expect ρ (B * A) = star (expect ρ (A * B)) := by
    rw [← yh_expect_star ρ _ hρ.1.1, conjTranspose_mul, hA.eq, hB.eq]
  have h1 : expect ρ (comm A B) = expect ρ (A * B) - expect ρ (B * A) := by
    unfold expect Yamashita2026.comm; rw [mul_sub, trace_sub]
  have h2 : expect ρ (A * B + B * A) = expect ρ (A * B) + expect ρ (B * A) := by
    unfold expect; rw [mul_add, trace_add]
  unfold covariance
  rw [h1, h2, hBA]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The trace-norm refinement of the Robertson-Schroedinger relation. -/
lemma yh_main_one {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ‖expect ρ (comm A B)‖ ^ 2 / 4 + covariance ρ A B ^ 2
      + lam ρ 0 * lam ρ 1 / 4 * schatten 1 (comm A B) ^ 2
      ≤ variance ρ A * variance ρ B := by
  have hc : ∀ Z : Mat d, Z.IsHermitian → ∀ t : ℝ, (Z - t • (1 : Mat d)).IsHermitian := by
    intro Z hZ t
    unfold Matrix.IsHermitian
    rw [conjTranspose_sub, conjTranspose_smul, hZ.eq, conjTranspose_one, star_trivial]
  have hv : ∀ Z : Mat d, Z.IsHermitian →
      (expect ρ ((Z - (expect ρ Z).re • (1 : Mat d))ᴴ * (Z - (expect ρ Z).re • (1 : Mat d)))).re
        = variance ρ Z := by
    intro Z hZ
    rw [(hc Z hZ _).eq, yh_center ρ Z Z hρ hZ hZ, Complex.sub_re, Complex.ofReal_re, variance]
    ring
  have hcomm : ∀ s t : ℝ, comm (A - s • (1 : Mat d)) (B - t • (1 : Mat d)) = comm A B := by
    intro s t; unfold Yamashita2026.comm
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_sub, mul_comm t s]
    abel
  have h := yh_cor_psd ρ _ _ hρ.1 (hc A hA (expect ρ A).re) (hc B hB (expect ρ B).re)
  rw [hcomm, hv A hA, hv B hB, yh_rs ρ A B hρ hA hB] at h
  linarith

lemma yh_comm_skew {d : ℕ} (A B : Mat d) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (comm A B)ᴴ = -(comm A B) := by
  unfold Yamashita2026.comm
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.eq, hB.eq, neg_sub]

lemma yh_comm_trace {d : ℕ} (A B : Mat d) : (comm A B).trace = 0 := by
  unfold Yamashita2026.comm; rw [trace_sub, trace_mul_comm, sub_self]

/-- Each singular value of a traceless skew-Hermitian matrix is at most half the trace norm. -/
lemma yh_half {d : ℕ} (C : Mat d) (hC : Cᴴ = -C) (ht : C.trace = 0) (i : Fin d) :
    singularValues C i ≤ schatten 1 C / 2 := by
  classical
  have hH := yh_skew_herm C hC
  have hsum : ∑ k, hH.eigenvalues k = 0 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [trace_smul, ht, smul_zero] at h
    have h2 : ((∑ k, hH.eigenvalues k : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sum]; exact h.symm
    exact Complex.ofReal_eq_zero.mp h2
  have hT : schatten 1 C = ∑ k, |hH.eigenvalues k| := by
    rw [yh_schatten_one]; exact yh_sv C hC hH (fun x => x)
  have hle : ∀ k, |hH.eigenvalues k| ≤ schatten 1 C / 2 := by
    intro k
    rw [hT, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
    have h1 : |hH.eigenvalues k| = |∑ j ∈ Finset.univ.erase k, hH.eigenvalues j| := by
      rw [eq_neg_of_add_eq_zero_left hsum, abs_neg]
    have h2 := Finset.abs_sum_le_sum_abs (fun j => hH.eigenvalues j) (Finset.univ.erase k)
    linarith
  have h := yh_sv C hC hH (fun x => max (x - schatten 1 C / 2) 0)
  have hz : ∑ k, max (|hH.eigenvalues k| - schatten 1 C / 2) 0 = 0 :=
    Finset.sum_eq_zero fun k _ => max_eq_right (by linarith [hle k])
  rw [hz] at h
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => le_max_right _ _)).mp h i
    (Finset.mem_univ i)
  have := le_max_left (singularValues C i - schatten 1 C / 2) 0
  rw [h3] at this
  linarith

lemma yh_schatten_p {d : ℕ} (C : Mat d) (hC : Cᴴ = -C) (ht : C.trace = 0) (p : ℝ) (hp : 1 ≤ p) :
    schatten p C ^ 2 ≤ (4 : ℝ) ^ (1 / p) * (schatten 1 C ^ 2 / 4) := by
  have hp0 : 0 < p := by linarith
  set T := schatten 1 C / 2 with hT
  have hsum : ∑ i, singularValues C i = 2 * T := by rw [← yh_schatten_one]; ring
  have hT0 : 0 ≤ T := by
    have : 0 ≤ ∑ i, singularValues C i := Finset.sum_nonneg fun i _ => yh_sv_nonneg C i
    linarith
  have hsplit : ∀ x : ℝ, 0 ≤ x → x ^ p = x * x ^ (p - 1) := by
    intro x hx
    have := Real.rpow_add' hx (y := 1) (z := p - 1) (by simpa using hp0.ne')
    rw [Real.rpow_one] at this
    rw [← this]; congr 1; ring
  have h1 : ∑ i, singularValues C i ^ p ≤ 2 * T ^ p := by
    calc ∑ i, singularValues C i ^ p ≤ ∑ i, singularValues C i * T ^ (p - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hsplit _ (yh_sv_nonneg C i)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (yh_sv_nonneg C i)
            (yh_half C hC ht i) (by linarith)) (yh_sv_nonneg C i)
      _ = 2 * T ^ p := by rw [← Finset.sum_mul, hsum, hsplit T hT0]; ring
  have h0 : 0 ≤ ∑ i, singularValues C i ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (yh_sv_nonneg C i) _
  have h2 : schatten p C ≤ (2 : ℝ) ^ (1 / p) * T := by
    unfold schatten
    refine (Real.rpow_le_rpow h0 h1 (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hT0 _), ← Real.rpow_mul hT0,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h3 : 0 ≤ schatten p C := Real.rpow_nonneg h0 _
  refine (pow_le_pow_left₀ h3 h2 2).trans (le_of_eq ?_)
  have h4 : ((2 : ℝ) ^ (1 / p)) ^ 2 = 4 ^ (1 / p) := by
    rw [sq, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [mul_pow, h4, hT]; ring

lemma yh_schatten_inf {d : ℕ} (C : Mat d) (hC : Cᴴ = -C) (ht : C.trace = 0) :
    schattenInf C ^ 2 ≤ schatten 1 C ^ 2 / 4 := by
  have h0 : 0 ≤ schattenInf C := Real.iSup_nonneg fun i => yh_sv_nonneg C i
  have hT : 0 ≤ schatten 1 C := by
    rw [yh_schatten_one]; exact Finset.sum_nonneg fun i _ => yh_sv_nonneg C i
  have h1 : schattenInf C ≤ schatten 1 C / 2 :=
    Real.iSup_le (fun i => yh_half C hC ht i) (by linarith)
  refine (pow_le_pow_left₀ h0 h1 2).trans (le_of_eq (by ring))

lemma yh_main {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (p : ℝ) (hp : 1 ≤ p) :
    ‖expect ρ (comm A B)‖ ^ 2 / 4 + covariance ρ A B ^ 2
      + lam ρ 0 * lam ρ 1 / (4 : ℝ) ^ (1 / p) * schatten p (comm A B) ^ 2
      ≤ variance ρ A * variance ρ B := by
  have h := yh_main_one ρ A B hρ hA hB
  have h1 := yh_schatten_p _ (yh_comm_skew A B hA hB) (yh_comm_trace A B) p hp
  have hl := yh_lam_prod_nonneg ρ hρ.1
  have h4 : (0 : ℝ) < 4 ^ (1 / p) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hl h4.le)
  have h3 : lam ρ 0 * lam ρ 1 / (4 : ℝ) ^ (1 / p)
      * ((4 : ℝ) ^ (1 / p) * (schatten 1 (comm A B) ^ 2 / 4))
      = lam ρ 0 * lam ρ 1 / 4 * schatten 1 (comm A B) ^ 2 := by
    field_simp
  linarith

lemma yh_main_inf {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ‖expect ρ (comm A B)‖ ^ 2 / 4 + covariance ρ A B ^ 2
      + lam ρ 0 * lam ρ 1 * schattenInf (comm A B) ^ 2
      ≤ variance ρ A * variance ρ B := by
  have h := yh_main_one ρ A B hρ hA hB
  have h1 := yh_schatten_inf _ (yh_comm_skew A B hA hB) (yh_comm_trace A B)
  have h2 := mul_le_mul_of_nonneg_left h1 (yh_lam_prod_nonneg ρ hρ.1)
  linarith

theorem solution {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (p : ℝ) (hp : 1 ≤ p) :
    lam ρ 0 * lam ρ 1 / (4 : ℝ) ^ (1 / p) * schatten p (comm A B) ^ 2
      ≤ variance ρ A * variance ρ B :=
  le_trans (le_add_of_nonneg_left (by positivity)) (yh_main ρ A B hρ hA hB p hp)
