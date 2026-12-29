import Mathlib
import Definitions.Def_DeFinettiSDP_Hierarchy_Distortion

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
open WildeQIT (IsDensityOperator traceNorm)
open DeFinettiSDP.Hierarchy

/-! ### Two-designs from phase vectors and a basis -/

abbrev PhT := rootsOfUnity 4 ℂ

noncomputable instance : Fintype PhT := Fintype.ofFinite _

noncomputable def phI : PhT := rootsOfUnity.mkOfPowEq Complex.I Complex.I_pow_four

lemma phI_coe : ((phI : ℂˣ) : ℂ) = Complex.I := rootsOfUnity.coe_mkOfPowEq _

noncomputable def phV {d : ℕ} (θ : Fin d → PhT) (i : Fin d) : ℂ := ((θ i : ℂˣ) : ℂ)

lemma phV_mul_star {d : ℕ} (θ : Fin d → PhT) (i : Fin d) : phV θ i * star (phV θ i) = 1 := by
  have h : ‖phV θ i‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity (θ i).2
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

lemma phV_shift {d : ℕ} (a : Fin d) (θ : Fin d → PhT) (i : Fin d) :
    phV (Pi.mulSingle a phI * θ) i = (if i = a then Complex.I else 1) * phV θ i := by
  unfold phV
  rw [Pi.mul_apply]
  by_cases h : i = a
  · subst h
    rw [Pi.mulSingle_eq_same, if_pos rfl, ← phI_coe]
    simp
  · rw [Pi.mulSingle_eq_of_ne h, if_neg h, one_mul, one_mul]

lemma phase_shift_zero {d : ℕ} (a i j k l : Fin d)
    (h : (if i = a then Complex.I else 1) * (if j = a then Complex.I else 1) *
      star (if k = a then Complex.I else 1) * star (if l = a then Complex.I else 1) ≠ 1) :
    ∑ θ : Fin d → PhT, phV θ i * phV θ j * star (phV θ k) * star (phV θ l) = 0 := by
  set c := (if i = a then Complex.I else 1) * (if j = a then Complex.I else 1) *
      star (if k = a then Complex.I else 1) * star (if l = a then Complex.I else 1) with hc
  set S := ∑ θ : Fin d → PhT, phV θ i * phV θ j * star (phV θ k) * star (phV θ l) with hS
  have h1 : S = c * S := by
    conv_lhs => rw [hS]
    rw [← Equiv.sum_comp (Equiv.mulLeft (Pi.mulSingle a phI : Fin d → PhT)), hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Equiv.coe_mulLeft, phV_shift, phV_shift, phV_shift, phV_shift, star_mul', star_mul', hc]
    ring
  have h2 : (c - 1) * S = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h)

lemma phase_sum {d : ℕ} (i j k l : Fin d) :
    ∑ θ : Fin d → PhT, phV θ i * phV θ j * star (phV θ k) * star (phV θ l) =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (Fintype.card (Fin d → PhT) : ℂ) else 0 := by
  have hI : (Complex.I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hI2 : (-1 : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  split_ifs with h
  · have : ∀ θ : Fin d → PhT, phV θ i * phV θ j * star (phV θ k) * star (phV θ l) = 1 := by
      intro θ
      have hi := phV_mul_star θ i
      have hj := phV_mul_star θ j
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · calc _ = (phV θ i * star (phV θ i)) * (phV θ j * star (phV θ j)) := by ring
          _ = 1 := by rw [hi, hj, one_mul]
      · calc _ = (phV θ i * star (phV θ i)) * (phV θ j * star (phV θ j)) := by ring
          _ = 1 := by rw [hi, hj, one_mul]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [not_or] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hik : i = k
    · have hjl : l ≠ j := fun e => h1 ⟨hik, e.symm⟩
      subst hik
      apply phase_shift_zero j
      rw [if_pos rfl, if_neg hjl]
      by_cases hij : i = j
      · rw [if_pos hij]; simpa using hI
      · rw [if_neg hij]; simpa using hI
    · by_cases hil : i = l
      · have hjk : k ≠ j := fun e => h2 ⟨hil, e.symm⟩
        subst hil
        apply phase_shift_zero j
        rw [if_pos rfl, if_neg hjk]
        by_cases hij : i = j
        · rw [if_pos hij]; simpa using hI
        · rw [if_neg hij]; simpa using hI
      · apply phase_shift_zero i
        rw [if_pos rfl, if_neg (Ne.symm hik), if_neg (Ne.symm hil)]
        by_cases hij : j = i
        · rw [if_pos hij]; simpa using hI2
        · rw [if_neg hij]; simpa using hI

noncomputable def dPsi {d : ℕ} : (Fin d → PhT) × (Fin d ⊕ Fin d × Fin d) → Fin d → ℂ
  | (_, Sum.inl a) => fun i => if i = a then 1 else 0
  | (θ, Sum.inr _) => fun i => ((Real.sqrt d)⁻¹ : ℝ) * phV θ i

lemma dPsi_norm {d : ℕ} (hd : 1 ≤ d) (κ : (Fin d → PhT) × (Fin d ⊕ Fin d × Fin d)) :
    ∑ i, ‖dPsi κ i‖ ^ 2 = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rcases κ with ⟨θ, a | b⟩
  · simp only [dPsi]
    rw [Finset.sum_eq_single a] <;> simp +contextual
  · simp only [dPsi]
    have : ∀ i, ‖(((Real.sqrt d)⁻¹ : ℝ) : ℂ) * phV θ i‖ ^ 2 = (d : ℝ)⁻¹ := by
      intro i
      have h : ‖phV θ i‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity (θ i).2
      rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hd0.le]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hd0.ne'

lemma dPsi_sum {d : ℕ} (hd : 1 ≤ d) (i j k l : Fin d) :
    ∑ κ : (Fin d → PhT) × (Fin d ⊕ Fin d × Fin d),
      dPsi κ i * star (dPsi κ k) * (dPsi κ j * star (dPsi κ l)) =
      (Fintype.card (Fin d → PhT) : ℂ) *
        ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  rw [Fintype.sum_prod_type]
  have h1 : ∀ θ : Fin d → PhT, ∑ y : Fin d ⊕ Fin d × Fin d,
      dPsi (θ, y) i * star (dPsi (θ, y) k) * (dPsi (θ, y) j * star (dPsi (θ, y) l)) =
      (if i = k ∧ i = j ∧ i = l then 1 else 0) +
        phV θ i * phV θ j * star (phV θ k) * star (phV θ l) := by
    intro θ
    rw [Fintype.sum_sum_type]
    congr 1
    · simp only [dPsi]
      rw [Finset.sum_eq_single i]
      · by_cases h1 : i = k <;> by_cases h2 : i = j <;> by_cases h3 : i = l <;>
          simp [h1, h2, h3, eq_comm] <;> simp_all [eq_comm]
      · intro b _ hb
        rw [if_neg (Ne.symm hb)]; simp
      · simp
    · simp only [dPsi, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      have h2 : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd0.le]; push_cast; rfl
      calc _ = ((d : ℂ) * (d : ℂ)) * ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)) *
            ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)) *
            (phV θ i * phV θ j * (starRingEnd ℂ) (phV θ k) * (starRingEnd ℂ) (phV θ l)) := by
              push_cast; ring
        _ = _ := by
              rw [h2]; field_simp
  simp only [h1]
  rw [Finset.sum_add_distrib, phase_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> by_cases hil : i = l <;> by_cases hjk : j = k <;>
    simp_all <;> try ring
  all_goals exact fun h => hjk h.symm

theorem solution :
    ∀ d : ℕ, 1 ≤ d → ∃ (t : ℕ) (P : Fin t → Matrix (Fin d) (Fin d) ℂ),
      0 < t ∧ DeFinettiSDP.Hierarchy.IsStateTwoDesign P := by
  intro d hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdc1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  let K := (Fin d → PhT) × (Fin d ⊕ Fin d × Fin d)
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  have hN : 0 < Fintype.card (Fin d → PhT) := Fintype.card_pos
  have hNc : (Fintype.card (Fin d → PhT) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcard : Fintype.card K = Fintype.card (Fin d → PhT) * (d + d * d) := by
    simp only [K, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  refine ⟨Fintype.card K, fun z => Matrix.vecMulVec (dPsi (e.symm z)) (star (dPsi (e.symm z))),
    ?_, fun z => ⟨_, dPsi_norm hd _, rfl⟩, ?_⟩
  · rw [hcard]; exact Nat.mul_pos hN (by omega)
  · rw [e.symm.sum_comp (fun κ => Matrix.vecMulVec (dPsi κ) (star (dPsi κ)) ⊗ₖ
      Matrix.vecMulVec (dPsi κ) (star (dPsi κ)))]
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [dPsi_sum hd, hcard]
    simp only [DeFinettiSDP.Hierarchy.Psym, DeFinettiSDP.Hierarchy.swapMat, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul]
    push_cast
    have : (d : ℂ) + d * d ≠ 0 := by
      rw [show (d : ℂ) + d * d = d * (d + 1) by ring]; exact mul_ne_zero hdc hdc1
    field_simp
    ring
