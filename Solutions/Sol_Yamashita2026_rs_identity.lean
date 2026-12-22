import Definitions.Def_Yamashita2026_Defs
import Mathlib

open Matrix Yamashita2026
open scoped ComplexOrder

/-- Expectation of a product of Hermitian matrices taken in the reverse order. -/
lemma yh_expect_star {d : ℕ} (ρ X : Mat d) (hρ : ρ.IsHermitian) :
    expect ρ Xᴴ = star (expect ρ X) := by
  unfold expect
  rw [← trace_conjTranspose, conjTranspose_mul, hρ.eq, trace_mul_comm]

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

theorem solution {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ‖expect ρ ((A - (expect ρ A).re • (1 : Mat d)) * (B - (expect ρ B).re • (1 : Mat d)))‖ ^ 2
      = covariance ρ A B ^ 2 + ‖expect ρ (comm A B)‖ ^ 2 / 4 :=
  yh_rs ρ A B hρ hA hB
