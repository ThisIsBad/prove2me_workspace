import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P01

open scoped Matrix ComplexConjugate ComplexOrder

namespace Fa11I

open QAlgorithms Matrix
open QAlgorithms.Papers.Independent.Frontier30.P01
open QAlgorithms.Papers.Independent

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section CfcDiag
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem aeval_diag (q : Polynomial ℝ) (d : n → ℝ) :
    Polynomial.aeval (diagonal (fun i => (d i : ℂ))) q =
      diagonal (fun i => ((q.eval (d i) : ℝ) : ℂ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, diagonal_add]
    congr 1; funext i; simp
  | monomial k c =>
    rw [Polynomial.aeval_monomial, diagonal_pow, Matrix.algebraMap_eq_diagonal,
      diagonal_mul_diagonal]
    congr 1; funext i
    simp [Polynomial.eval_monomial]

theorem aeval_conj (q : Polynomial ℝ) (V : Matrix n n ℂ) (hV : star V * V = 1)
    (X : Matrix n n ℂ) :
    Polynomial.aeval (V * X * star V) q = V * Polynomial.aeval X q * star V := by
  have hV' : V * star V = 1 := mul_eq_one_comm.mp hV
  have hpow : ∀ k : ℕ, (V * X * star V) ^ k = V * X ^ k * star V := by
    intro k
    induction k with
    | zero => simp [hV']
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc V * X ^ k * star V * (V * X * star V) = V * X ^ k * (star V * V) * X * star V := by
            simp only [mul_assoc]
        _ = V * (X ^ k * X) * star V := by rw [hV, mul_one]; simp only [mul_assoc]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hpow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem cfc_conj_diag (f : ℝ → ℝ) (V : Matrix n n ℂ) (hV : star V * V = 1) (d : n → ℝ) :
    cfc f (V * diagonal (fun i => (d i : ℂ)) * star V) =
      V * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * star V := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℝ, ∀ i, q.eval (d i) = f (d i) := by
    refine ⟨Lagrange.interpolate (Finset.univ.image d) id f, fun i => ?_⟩
    have := Lagrange.eval_interpolate_at_node (s := Finset.univ.image d) (v := id) (r := f)
      (i := d i) (Set.injOn_id _) (Finset.mem_image_of_mem d (Finset.mem_univ i))
    simpa using this
  have hVmem : V ∈ unitary (Matrix n n ℂ) := by
    rw [Unitary.mem_iff]; exact ⟨hV, mul_eq_one_comm.mp hV⟩
  have hA : IsSelfAdjoint (V * diagonal (fun i => (d i : ℂ)) * star V) := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, ← mul_assoc]
    congr 2
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext i; simp
  have hspec : spectrum ℝ (V * diagonal (fun i => (d i : ℂ)) * star V) ⊆ Set.range d := by
    intro x hx
    have h0 := Unitary.spectrum_star_right_conjugate (R := ℝ)
      (a := diagonal (fun i => (d i : ℂ))) (U := ⟨V, hVmem⟩)
    change spectrum ℝ (V * diagonal (fun i => (d i : ℂ)) * star V) = _ at h0
    rw [h0] at hx
    have h1 : algebraMap ℝ ℂ x ∈ spectrum ℂ (diagonal (fun i => (d i : ℂ))) :=
      (spectrum.algebraMap_mem_iff ℂ).mpr hx
    rw [_root_.spectrum_diagonal] at h1
    obtain ⟨i, hi⟩ := h1
    exact ⟨i, by simpa using hi⟩
  rw [cfc_congr (f := f) (g := fun x => q.eval x) (fun x hx => ?_)]
  · rw [cfc_polynomial q _ hA, aeval_conj q V hV, aeval_diag]
    simp only [hq]
  · obtain ⟨i, rfl⟩ := hspec hx
    exact (hq i).symm

end CfcDiag

section Pinch
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

theorem pinch (C : Matrix n m ℂ) (w : n → ℝ) (hw : ∀ i, 0 < w i) (hws : ∑ i, w i ≤ 1) :
    (diagonal (fun i => (((∑ j, ‖C i j‖ ^ 2) / w i : ℝ) : ℂ)) - C * Cᴴ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.sub ?_ (isHermitian_mul_conjTranspose_self C)
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    congr 1; funext i; simp
  · intro y
    set u : m → ℂ := Cᴴ *ᵥ y with hu
    have h1 : star y ⬝ᵥ ((C * Cᴴ) *ᵥ y) = ∑ j, ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have : star y ᵥ* C = star u := by
        rw [hu, Matrix.star_mulVec, conjTranspose_conjTranspose]
      rw [this]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.conj_mul']; push_cast; ring
    have h2 : star y ⬝ᵥ (diagonal (fun i => (((∑ j, ‖C i j‖ ^ 2) / w i : ℝ) : ℂ)) *ᵥ y) =
        ∑ i, ((((∑ j, ‖C i j‖ ^ 2) / w i) * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, Complex.conj_mul']; push_cast; ring
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2]
    have hineq : ∑ j, ‖u j‖ ^ 2 ≤ ∑ i, ((∑ j, ‖C i j‖ ^ 2) / w i) * ‖y i‖ ^ 2 := by
      have hj : ∀ j, ‖u j‖ ^ 2 ≤ ∑ i, (‖C i j‖ * ‖y i‖) ^ 2 / w i := by
        intro j
        have hn : ‖u j‖ ≤ ∑ i, ‖C i j‖ * ‖y i‖ := by
          rw [hu]
          simp only [mulVec, dotProduct, conjTranspose_apply]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_star]
        have hCS := Finset.sq_sum_div_le_sum_sq_div Finset.univ
          (fun i => ‖C i j‖ * ‖y i‖) (g := w) (fun i _ => hw i)
        have hpos : 0 ≤ ∑ i, (‖C i j‖ * ‖y i‖) ^ 2 / w i :=
          Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le
        have hS : 0 ≤ ∑ i, ‖C i j‖ * ‖y i‖ :=
          Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        rcases (Finset.sum_nonneg (fun i _ => (hw i).le) : (0:ℝ) ≤ ∑ i, w i).eq_or_lt with h0 | h0
        · -- no indices with positive weight: the index type is empty
          have hempty : IsEmpty n := by
            by_contra hne
            rw [not_isEmpty_iff] at hne
            obtain ⟨i0⟩ := hne
            have := Finset.single_le_sum (f := w) (fun i _ => (hw i).le) (Finset.mem_univ i0)
            linarith [hw i0]
          have : ‖u j‖ ≤ 0 := by simpa using hn
          have h00 : ‖u j‖ = 0 := le_antisymm this (norm_nonneg _)
          rw [h00]; simp
        · have hsq : ‖u j‖ ^ 2 ≤ (∑ i, ‖C i j‖ * ‖y i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn 2
          have h3 : (∑ i, ‖C i j‖ * ‖y i‖) ^ 2 ≤ (∑ i, (‖C i j‖ * ‖y i‖) ^ 2 / w i) * ∑ i, w i := by
            rw [div_le_iff₀ h0] at hCS; exact hCS
          have h4 : (∑ i, (‖C i j‖ * ‖y i‖) ^ 2 / w i) * ∑ i, w i ≤
              ∑ i, (‖C i j‖ * ‖y i‖) ^ 2 / w i := by
            calc _ ≤ (∑ i, (‖C i j‖ * ‖y i‖) ^ 2 / w i) * 1 :=
                  mul_le_mul_of_nonneg_left hws hpos
              _ = _ := mul_one _
          linarith
      calc ∑ j, ‖u j‖ ^ 2 ≤ ∑ j, ∑ i, (‖C i j‖ * ‖y i‖) ^ 2 / w i :=
            Finset.sum_le_sum fun j _ => hj j
        _ = ∑ i, ((∑ j, ‖C i j‖ ^ 2) / w i) * ‖y i‖ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr hineq

end Pinch

section Holevo
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem conj_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : star U * U = 1) (d₁ d₂ : n → ℂ) :
    U * diagonal d₁ * star U * (U * diagonal d₂ * star U) =
      U * diagonal (fun i => d₁ i * d₂ i) * star U := by
  calc U * diagonal d₁ * star U * (U * diagonal d₂ * star U)
      = U * diagonal d₁ * (star U * U) * diagonal d₂ * star U := by simp only [mul_assoc]
    _ = U * diagonal (fun i => d₁ i * d₂ i) * star U := by
        rw [hU, mul_one, mul_assoc U (diagonal d₁), diagonal_mul_diagonal]

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- Core operator inequality, for every `t > 0`. -/
theorem core_ineq [Nonempty A] (C : Matrix A B ℂ) (U : Matrix A A ℂ) (hU : star U * U = 1)
    (l : A → ℝ) (hρ : C * Cᴴ = U * diagonal (fun k => (l k : ℂ)) * star U)
    (t : ℝ) (ht : 0 < t) :
    ∑ k, l k * Real.log (l k + t) ≤
      ∑ j, ∑ i, ‖C i j‖ ^ 2 * Real.log ((∑ j', ‖C i j'‖ ^ 2 + t) /
        ((‖C i j‖ ^ 2 + t) / (∑ i', ‖C i' j‖ ^ 2 + Fintype.card A * t))) := by
  have hc0 : ∀ j, 0 ≤ ∑ i', ‖C i' j‖ ^ 2 := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hden : ∀ j, 0 < ∑ i', ‖C i' j‖ ^ 2 + Fintype.card A * t :=
    fun j => add_pos_of_nonneg_of_pos (hc0 j) (mul_pos ha ht)
  obtain ⟨w, hwdef⟩ : ∃ w : B → A → ℝ, ∀ j i,
      w j i = (‖C i j‖ ^ 2 + t) / (∑ i', ‖C i' j‖ ^ 2 + Fintype.card A * t) := ⟨_, fun _ _ => rfl⟩
  have hwpos : ∀ j i, 0 < w j i := fun j i => by
    rw [hwdef]; exact div_pos (by positivity) (hden j)
  have hwsum : ∀ j, ∑ i, w j i = 1 := by
    intro j
    simp only [hwdef, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact div_self (hden j).ne'
  have hwle : ∀ j i, w j i ≤ 1 := fun j i =>
    (hwsum j) ▸ Finset.single_le_sum (fun i _ => (hwpos j i).le) (Finset.mem_univ i)
  obtain ⟨r, hrdef⟩ : ∃ r : A → ℝ, ∀ i, r i = ∑ j', ‖C i j'‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hU' : U * star U = 1 := mul_eq_one_comm.mp hU
  -- perturbed state
  have hρt' : C * Cᴴ + diagonal (fun _ => (t : ℂ)) =
      U * diagonal (fun k => ((l k + t : ℝ) : ℂ)) * star U := by
    have hd : diagonal (fun k => ((l k + t : ℝ) : ℂ)) =
        diagonal (fun k => (l k : ℂ)) + (t : ℂ) • (1 : Matrix A A ℂ) := by
      rw [smul_one_eq_diagonal, diagonal_add]; congr 1; funext k; push_cast; ring
    rw [hρ, hd, mul_add, add_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hU',
      smul_one_eq_diagonal]
  have hpos : IsStrictlyPositive (C * Cᴴ + diagonal (fun _ => (t : ℂ))) := by
    apply Matrix.PosDef.isStrictlyPositive
    refine Matrix.PosDef.posSemidef_add (posSemidef_self_mul_conjTranspose C) ?_
    rw [Matrix.posDef_diagonal_iff]
    intro _; exact_mod_cast ht
  have hle : ∀ j, C * Cᴴ + diagonal (fun _ => (t : ℂ)) ≤
      diagonal (fun i => (((r i + t) / w j i : ℝ) : ℂ)) := by
    intro j
    rw [Matrix.le_iff]
    have h1 : (diagonal (fun i => ((r i / w j i : ℝ) : ℂ)) - C * Cᴴ).PosSemidef := by
      have := pinch C (w j) (hwpos j) (le_of_eq (hwsum j))
      simp only [← hrdef] at this
      exact this
    have h2 : (diagonal (fun i => ((t / w j i : ℝ) : ℂ)) -
        diagonal (fun _ => (t : ℂ))).PosSemidef := by
      rw [diagonal_sub]
      apply Matrix.PosSemidef.diagonal
      intro i
      have : t ≤ t / w j i := by
        rw [le_div_iff₀ (hwpos j i)]; nlinarith [hwle j i, hwpos j i]
      show (0:ℂ) ≤ ((t / w j i : ℝ) : ℂ) - (t : ℂ)
      rw [← Complex.ofReal_sub]; exact_mod_cast sub_nonneg.mpr this
    have : diagonal (fun i => (((r i + t) / w j i : ℝ) : ℂ)) -
        (C * Cᴴ + diagonal (fun _ => (t : ℂ))) =
        (diagonal (fun i => ((r i / w j i : ℝ) : ℂ)) - C * Cᴴ) +
        (diagonal (fun i => ((t / w j i : ℝ) : ℂ)) - diagonal (fun _ => (t : ℂ))) := by
      have hsplit : diagonal (fun i => (((r i + t) / w j i : ℝ) : ℂ)) =
          diagonal (fun i => ((r i / w j i : ℝ) : ℂ)) +
            diagonal (fun i => ((t / w j i : ℝ) : ℂ)) := by
        rw [diagonal_add]; congr 1; funext i; push_cast; ring
      rw [hsplit]; abel
    rw [this]; exact h1.add h2
  have hLρ : cfc Real.log (C * Cᴴ + diagonal (fun _ => (t : ℂ))) =
      U * diagonal (fun k => ((Real.log (l k + t) : ℝ) : ℂ)) * star U := by
    rw [hρt', cfc_conj_diag _ U hU]
  have hLD : ∀ j, cfc Real.log (diagonal (fun i => (((r i + t) / w j i : ℝ) : ℂ))) =
      diagonal (fun i => ((Real.log ((r i + t) / w j i) : ℝ) : ℂ)) := by
    intro j
    have := cfc_conj_diag Real.log (1 : Matrix A A ℂ) (by simp) (fun i => (r i + t) / w j i)
    simpa using this
  obtain ⟨L, hL⟩ : ∃ L, L = cfc Real.log (C * Cᴴ + diagonal (fun _ => (t : ℂ))) := ⟨_, rfl⟩
  have hq : ∀ j, (star (fun i => C i j) ⬝ᵥ (L *ᵥ (fun i => C i j))).re ≤
      ∑ i, ‖C i j‖ ^ 2 * Real.log ((r i + t) / w j i) := by
    intro j
    have h := CFC.log_le_log (hle j) hpos
    rw [Matrix.le_iff] at h
    change (cfc Real.log (diagonal (fun i => (((r i + t) / w j i : ℝ) : ℂ))) -
      cfc Real.log (C * Cᴴ + diagonal (fun _ => (t : ℂ)))).PosSemidef at h
    rw [hLD j, ← hL] at h
    have h3 := h.dotProduct_mulVec_nonneg (fun i => C i j)
    rw [Matrix.sub_mulVec, dotProduct_sub] at h3
    have h4 : star (fun i => C i j) ⬝ᵥ (diagonal (fun i => ((Real.log ((r i + t) / w j i) : ℝ) : ℂ))
        *ᵥ (fun i => C i j)) = ((∑ i, ‖C i j‖ ^ 2 * Real.log ((r i + t) / w j i) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, Complex.conj_mul']; ring
    have h5 := (Complex.nonneg_iff.mp h3).1
    rw [Complex.sub_re, h4, Complex.ofReal_re] at h5
    linarith
  have hsum : ∑ j, (star (fun i => C i j) ⬝ᵥ (L *ᵥ (fun i => C i j))).re =
      ∑ k, l k * Real.log (l k + t) := by
    have e1 : ∑ j, star (fun i => C i j) ⬝ᵥ (L *ᵥ (fun i => C i j)) = (L * (C * Cᴴ)).trace := by
      simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        conjTranspose_apply, Pi.star_apply, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have e2 : (L * (C * Cᴴ)).trace = ∑ k, (((l k * Real.log (l k + t)) : ℝ) : ℂ) := by
      rw [hL, hLρ, hρ, conj_mul_conj U hU, Matrix.trace_mul_cycle, hU, one_mul, trace_diagonal]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [← Complex.re_sum, e1, e2, Complex.re_sum]
    simp
  calc ∑ k, l k * Real.log (l k + t)
      = ∑ j, (star (fun i => C i j) ⬝ᵥ (L *ᵥ (fun i => C i j))).re := hsum.symm
    _ ≤ ∑ j, ∑ i, ‖C i j‖ ^ 2 * Real.log ((r i + t) / w j i) :=
        Finset.sum_le_sum fun j _ => hq j
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hrdef, hwdef]

end Holevo

section Lim
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem term_tendsto (P r c κ : ℝ) (hP : 0 ≤ P) (hr : 0 < P → 0 < r) (hc : 0 < P → 0 < c) :
    Filter.Tendsto (fun t : ℝ => P * Real.log ((r + t) / ((P + t) / (c + κ * t))))
      (nhds 0) (nhds (P * Real.log (r / (P / c)))) := by
  rcases hP.eq_or_lt with h0 | hpos
  · subst h0; simp
  · have hr' := hr hpos
    have hc' := hc hpos
    have hcont : ContinuousAt (fun t : ℝ => P * Real.log ((r + t) / ((P + t) / (c + κ * t)))) 0 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log
      · apply ContinuousAt.div (by fun_prop)
        · apply ContinuousAt.div (by fun_prop) (by fun_prop)
          simp; exact hc'.ne'
        · simp; exact ⟨hpos.ne', hc'.ne'⟩
      · simp; exact ⟨hr'.ne', hpos.ne', hc'.ne'⟩
    have := hcont.tendsto
    simpa using this

theorem holevo_bound [Nonempty A] (V : Matrix A B ℂ) :
    ∑ i, Real.negMulLog (∑ j, ‖V i j‖ ^ 2) + ∑ j, Real.negMulLog (∑ i, ‖V i j‖ ^ 2) -
      ∑ i, ∑ j, Real.negMulLog (‖V i j‖ ^ 2) ≤
      ∑ k, Real.negMulLog ((isHermitian_mul_conjTranspose_self V).eigenvalues k) := by
  set hH := isHermitian_mul_conjTranspose_self V
  set U : Matrix A A ℂ := (hH.eigenvectorUnitary : Matrix A A ℂ) with hUdef
  set l := hH.eigenvalues with hl
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hρ : V * Vᴴ = U * diagonal (fun k => (l k : ℂ)) * star U := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [h]; rfl
  have hl0 : ∀ k, 0 ≤ l k := (posSemidef_self_mul_conjTranspose V).eigenvalues_nonneg
  set F : ℝ → ℝ := fun t => ∑ j, ∑ i, ‖V i j‖ ^ 2 * Real.log ((∑ j', ‖V i j'‖ ^ 2 + t) /
        ((‖V i j‖ ^ 2 + t) / (∑ i', ‖V i' j‖ ^ 2 + Fintype.card A * t))) with hF
  have hle : ∀ t > 0, ∑ k, l k * Real.log (l k) ≤ F t := by
    intro t ht
    refine le_trans ?_ (core_ineq V U hU l hρ t ht)
    refine Finset.sum_le_sum fun k _ => ?_
    rcases (hl0 k).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by linarith)) hpos.le
  have hlim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j, ∑ i, ‖V i j‖ ^ 2 * Real.log ((∑ j', ‖V i j'‖ ^ 2) /
        (‖V i j‖ ^ 2 / ∑ i', ‖V i' j‖ ^ 2)))) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    apply tendsto_finsetSum _ fun j _ => ?_
    apply tendsto_finsetSum _ fun i _ => ?_
    apply term_tendsto _ _ _ _ (sq_nonneg _)
    · intro h
      exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun j' => ‖V i j'‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    · intro h
      exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun i' => ‖V i' j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hmain : ∑ k, l k * Real.log (l k) ≤ ∑ j, ∑ i, ‖V i j‖ ^ 2 *
      Real.log ((∑ j', ‖V i j'‖ ^ 2) / (‖V i j‖ ^ 2 / ∑ i', ‖V i' j‖ ^ 2)) :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hle t ht)
  -- rewrite the right side
  have hterm : ∀ i j, ‖V i j‖ ^ 2 * Real.log ((∑ j', ‖V i j'‖ ^ 2) / (‖V i j‖ ^ 2 / ∑ i', ‖V i' j‖ ^ 2))
      = ‖V i j‖ ^ 2 * Real.log (∑ j', ‖V i j'‖ ^ 2) + ‖V i j‖ ^ 2 * Real.log (∑ i', ‖V i' j‖ ^ 2)
        + Real.negMulLog (‖V i j‖ ^ 2) := by
    intro i j
    rcases (sq_nonneg ‖V i j‖).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hr : 0 < ∑ j', ‖V i j'‖ ^ 2 := lt_of_lt_of_le hpos (Finset.single_le_sum
        (f := fun j' => ‖V i j'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      have hc : 0 < ∑ i', ‖V i' j‖ ^ 2 := lt_of_lt_of_le hpos (Finset.single_le_sum
        (f := fun i' => ‖V i' j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      rw [Real.log_div hr.ne' (div_pos hpos hc).ne', Real.log_div hpos.ne' hc.ne', Real.negMulLog]
      ring
  have hR : ∑ j, ∑ i, ‖V i j‖ ^ 2 * Real.log ((∑ j', ‖V i j'‖ ^ 2) / (‖V i j‖ ^ 2 / ∑ i', ‖V i' j‖ ^ 2))
      = -(∑ i, Real.negMulLog (∑ j, ‖V i j‖ ^ 2)) - ∑ j, Real.negMulLog (∑ i, ‖V i j‖ ^ 2) +
        ∑ i, ∑ j, Real.negMulLog (‖V i j‖ ^ 2) := by
    simp only [hterm, Finset.sum_add_distrib]
    have e1 : ∑ j, ∑ i, ‖V i j‖ ^ 2 * Real.log (∑ j', ‖V i j'‖ ^ 2) =
        ∑ i, (∑ j, ‖V i j‖ ^ 2) * Real.log (∑ j', ‖V i j'‖ ^ 2) := by
      rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    have e2 : ∑ j, ∑ i, ‖V i j‖ ^ 2 * Real.log (∑ i', ‖V i' j‖ ^ 2) =
        ∑ j, (∑ i, ‖V i j‖ ^ 2) * Real.log (∑ i', ‖V i' j‖ ^ 2) := by
      simp only [Finset.sum_mul]
    have e3 : ∑ j, ∑ i, Real.negMulLog (‖V i j‖ ^ 2) = ∑ i, ∑ j, Real.negMulLog (‖V i j‖ ^ 2) :=
      Finset.sum_comm
    rw [e1, e2, e3]
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
    ring
  have hL : ∑ k, l k * Real.log (l k) = -∑ k, Real.negMulLog (l k) := by
    simp [Real.negMulLog]
  rw [hR, hL] at hmain
  linarith

end Lim

lemma sum_eig_eq {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (hH : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = ∑ i, g (d i) := by
  have hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
    rw [hA, charpoly_mul_comm, ← mul_assoc]
    have : Uᴴ * U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hU
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [this, one_mul, charpoly_diagonal]
  have hr : A.charpoly.roots = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [hr] at h2
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) h2
  simp only [Multiset.map_map] at h3
  have e1 : ∀ (h : n → ℝ), ∑ i, g (h i) =
      (Multiset.map (fun i => g (h i)) Finset.univ.val).sum := fun h => rfl
  rw [e1, e1]
  simpa [Function.comp_def] using h3.symm

lemma trace_cfc_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  have : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.coe_star_mul_self _
  rw [this, one_mul, trace_diagonal]
  rfl

lemma vn_mul_log {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian) :
    vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (hH.eigenvalues i) := by
  unfold vnEntropy
  rw [trace_cfc_eq A hH]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Real.log 2 ≠ 0 := by positivity
  simp only [Real.negMulLog, Real.logb]
  field_simp

lemma vn_decomp {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (d i) := by
  have hH : A.IsHermitian := by
    rw [hA]
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      ← mul_assoc]
    congr 3
    ext i
    simp
  rw [vn_mul_log A hH, sum_eig_eq A U hU d hA hH]

lemma vn_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    vnEntropy (diagonal fun i => ((d i : ℝ) : ℂ)) * Real.log 2 =
      ∑ i, Real.negMulLog (d i) :=
  vn_decomp _ 1 (Submonoid.one_mem _) d (by simp)

section CMI
variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

theorem classicalState_eq {I : Type} [DecidableEq I] (P : I → ℝ) :
    classicalState P = diagonal (fun x => (P x : ℂ)) := by
  ext x y; simp [classicalState, diagonal_apply]

theorem cmi_classical (P : (A × B) × E → ℝ) :
    Dependency50.P19.conditionalMutual (classicalState P) * Real.log 2 =
      ∑ y : A × E, Real.negMulLog (∑ j, P ((y.1, j), y.2)) +
      ∑ y : B × E, Real.negMulLog (∑ i, P ((i, y.1), y.2)) -
      ∑ m : E, Real.negMulLog (∑ x, P (x, m)) - ∑ x, Real.negMulLog (P x) := by
  rw [classicalState_eq]
  simp only [Dependency50.P19.conditionalMutual]
  have hAE : (fun i j : A × E => ∑ b, (diagonal (fun x => (P x : ℂ))) ((i.1, b), i.2) ((j.1, b), j.2)
      : Matrix (A × E) (A × E) ℂ) = diagonal (fun y => ((∑ j, P ((y.1, j), y.2) : ℝ) : ℂ)) := by
    ext ⟨i, m⟩ ⟨i', m'⟩
    by_cases h : (i, m) = (i', m')
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [diagonal_apply]
    · have h' : ¬ (i = i' ∧ m = m') := by simpa using h
      simp only [diagonal_apply, Prod.mk.injEq, and_true, true_and, if_neg h',
        Finset.sum_const_zero]
  have hBE : (fun i j : B × E => ∑ a, (diagonal (fun x => (P x : ℂ))) ((a, i.1), i.2) ((a, j.1), j.2)
      : Matrix (B × E) (B × E) ℂ) = diagonal (fun y => ((∑ i, P ((i, y.1), y.2) : ℝ) : ℂ)) := by
    ext ⟨j, m⟩ ⟨j', m'⟩
    by_cases h : (j, m) = (j', m')
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [diagonal_apply]
    · have h' : ¬ (j = j' ∧ m = m') := by simpa using h
      simp only [diagonal_apply, Prod.mk.injEq, and_true, true_and, if_neg h',
        Finset.sum_const_zero]
  have hE : traceLeft (diagonal (fun x => (P x : ℂ))) =
      diagonal (fun m => ((∑ x, P (x, m) : ℝ) : ℂ)) := by
    ext m m'
    by_cases h : m = m'
    · subst h; simp [traceLeft, diagonal_apply]
    · simp [traceLeft, diagonal_apply, h]
  rw [hAE, hBE, hE]
  simp only [add_mul, sub_mul, vn_diagonal]

end CMI

section Ens
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem traceRight_pure (v : EuclideanSpace ℂ (A × B)) :
    traceRight (pureDensity v) = (Matrix.of fun i j => v (i, j)) * (Matrix.of fun i j => v (i, j))ᴴ := by
  ext i i'
  simp [traceRight, pureDensity, Matrix.mul_apply, conjTranspose_apply]

theorem norm_sq_sum (v : EuclideanSpace ℂ (A × B)) (hv : ‖v‖ = 1) :
    ∑ i, ∑ j, ‖v (i, j)‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv
  rw [← hv, Fintype.sum_prod_type]

theorem cmi_ens [Nonempty A] {f : ℕ} (q : Fin f → ℝ) (hq : ∀ m, 0 ≤ q m)
    (v : Fin f → EuclideanSpace ℂ (A × B)) (hv : ∀ m, ‖v m‖ = 1) :
    Dependency50.P19.conditionalMutual
      (classicalState (fun x : (A × B) × Fin f => q x.2 * ‖v x.2 x.1‖ ^ 2)) ≤
      ∑ m, q m * vnEntropy (traceRight (pureDensity (v m))) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← mul_le_mul_iff_of_pos_right hlog, cmi_classical, Finset.sum_mul]
  have hn := fun m => norm_sq_sum (v m) (hv m)
  have hn' : ∀ m, ∑ j, ∑ i, ‖v m (i, j)‖ ^ 2 = 1 := fun m => by
    rw [Finset.sum_comm]; exact hn m
  have s1 : ∑ y : A × Fin f, Real.negMulLog (∑ j, q y.2 * ‖v y.2 (y.1, j)‖ ^ 2) =
      ∑ m, (Real.negMulLog (q m) + q m * ∑ i, Real.negMulLog (∑ j, ‖v m (i, j)‖ ^ 2)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [← Finset.mul_sum, Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hn m, ← Finset.mul_sum]; ring
  have s2 : ∑ y : B × Fin f, Real.negMulLog (∑ i, q y.2 * ‖v y.2 (i, y.1)‖ ^ 2) =
      ∑ m, (Real.negMulLog (q m) + q m * ∑ j, Real.negMulLog (∑ i, ‖v m (i, j)‖ ^ 2)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [← Finset.mul_sum, Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hn' m, ← Finset.mul_sum]; ring
  have s3 : ∑ m : Fin f, Real.negMulLog (∑ x : A × B, q m * ‖v m x‖ ^ 2) =
      ∑ m, Real.negMulLog (q m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, Fintype.sum_prod_type, hn m, mul_one]
  have s4 : ∑ x : (A × B) × Fin f, Real.negMulLog (q x.2 * ‖v x.2 x.1‖ ^ 2) =
      ∑ m, (Real.negMulLog (q m) + q m * ∑ i, ∑ j, Real.negMulLog (‖v m (i, j)‖ ^ 2)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Fintype.sum_prod_type,
      Fintype.sum_prod_type, hn m]; ring
  simp only at s1 s2 s4
  rw [s1, s2, s3, s4]
  have hb : ∀ m, ∑ i, Real.negMulLog (∑ j, ‖v m (i, j)‖ ^ 2) +
      ∑ j, Real.negMulLog (∑ i, ‖v m (i, j)‖ ^ 2) - ∑ i, ∑ j, Real.negMulLog (‖v m (i, j)‖ ^ 2) ≤
      vnEntropy (traceRight (pureDensity (v m))) * Real.log 2 := by
    intro m
    rw [traceRight_pure, vn_mul_log _ (isHermitian_mul_conjTranspose_self _)]
    have := holevo_bound (Matrix.of fun i j => v m (i, j))
    simpa using this
  have : ∑ m, q m * vnEntropy (traceRight (pureDensity (v m))) * Real.log 2 ≥
      ∑ m, q m * (∑ i, Real.negMulLog (∑ j, ‖v m (i, j)‖ ^ 2) +
      ∑ j, Real.negMulLog (∑ i, ‖v m (i, j)‖ ^ 2) - ∑ i, ∑ j, Real.negMulLog (‖v m (i, j)‖ ^ 2)) := by
    refine Finset.sum_le_sum fun m _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb m) (hq m)
  refine le_of_eq_of_le ?_ this
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end Ens

theorem pinv_absorb {n : Type*} [Fintype n] [DecidableEq n] {A P : Matrix n n ℂ}
    (h1 : A * P * A = A) {m : Type*} [Fintype m]
    (Y : Matrix n m ℂ) (hY : Y * Yᴴ = A) : A * P * Y = Y := by
  have hV : (Y - A * P * Y) * (Y - A * P * Y)ᴴ = 0 := by
    have : Y - A * P * Y = (1 - A * P) * Y := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [this, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (1 - A * P) Y, hY,
      Matrix.sub_mul, Matrix.one_mul, h1, sub_self, Matrix.zero_mul]
  have := Matrix.self_mul_conjTranspose_eq_zero.mp hV
  exact (sub_eq_zero.mp this).symm

theorem dd {n m : Type*} [Fintype n] [DecidableEq n] (a b : n → ℂ) (Y : Matrix n m ℂ) :
    diagonal a * (diagonal b * Y) = diagonal (fun i => a i * b i) * Y := by
  rw [← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem hjw {X : Type} [Fintype X] [DecidableEq X] {e f : ℕ} (hf : 0 < f)
    (p : X × Fin e → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hdet : ∀ x k l, 0 < p (x, k) → 0 < p (x, l) → k = l)
    (q : Fin f → ℝ) (hq : ∀ m, 0 ≤ q m) (v : Fin f → EuclideanSpace ℂ X)
    (havg : ∑ m, q m • pureDensity (v m) = traceRight (pureDensity (qqqVector p))) :
    ∃ W : Fin e → Fin f → ℝ, IsStochastic W ∧
      ∀ x m, ∑ k, p (x, k) * W k m = q m * ‖v m x‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : Fin e → ℝ, ∀ k, w k = ∑ x, p (x, k) := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ k, 0 ≤ w k := fun k => by rw [hw]; exact Finset.sum_nonneg fun x _ => hp _
  have hwz : ∀ k, w k = 0 → ∀ x, p (x, k) = 0 := by
    intro k hk x
    rw [hw] at hk
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp (x, k))).mp hk x (Finset.mem_univ x)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix X (Fin e) ℂ, ∀ x k, Φ x k = (Real.sqrt (p (x, k)) : ℂ) :=
    ⟨Matrix.of fun x k => (Real.sqrt (p (x, k)) : ℂ), fun _ _ => rfl⟩
  obtain ⟨Um, hUm⟩ : ∃ Um : Matrix X (Fin f) ℂ, ∀ x m, Um x m = (Real.sqrt (q m) : ℂ) * v m x :=
    ⟨Matrix.of fun x m => (Real.sqrt (q m) : ℂ) * v m x, fun _ _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = traceRight (pureDensity (qqqVector p)) := ⟨_, rfl⟩
  have F1 : Φ * Φᴴ = ρ := by
    ext x y
    rw [hρ, Matrix.mul_apply]
    simp only [traceRight, pureDensity, qqqVector, Matrix.of_apply, conjTranspose_apply, hΦ]
    rfl
  have F2 : Um * Umᴴ = ρ := by
    ext x y
    rw [hρ, ← havg, Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [conjTranspose_apply, hUm, Matrix.smul_apply, pureDensity, Matrix.of_apply,
      star_mul', RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    have : ((Real.sqrt (q m) : ℂ)) * (Real.sqrt (q m) : ℂ) = (q m : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq m)]
    rw [Complex.real_smul]
    linear_combination (v m x * (starRingEnd ℂ) (v m y)) * this
  have F3 : Φᴴ * Φ = diagonal (fun k => (w k : ℂ)) := by
    ext k l
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [conjTranspose_apply, hΦ, RCLike.star_def, Complex.conj_ofReal]
    split_ifs with h
    · subst h
      rw [hw, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp _)]
    · refine Finset.sum_eq_zero fun x _ => ?_
      rcases (hp (x, k)).eq_or_lt with h1 | h1
      · rw [← h1]; simp
      · rcases (hp (x, l)).eq_or_lt with h2 | h2
        · rw [← h2]; simp
        · exact absurd (hdet x k l h1 h2) h
  have F4 : Φ * diagonal (fun k => ((w k * (w k)⁻¹ : ℝ) : ℂ)) = Φ := by
    ext x k
    rw [mul_diagonal]
    by_cases h : w k = 0
    · rw [hΦ, hwz k h x]; simp
    · rw [mul_inv_cancel₀ h]; simp
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin e) (Fin e) ℂ, D = diagonal (fun k => (((w k)⁻¹ : ℝ) : ℂ)) :=
    ⟨_, rfl⟩
  have hDH : Dᴴ = D := by
    rw [hD, diagonal_conjTranspose]; congr 1; funext k; simp
  have hid1 : ∀ k, (w k : ℂ) * ((((w k)⁻¹ : ℝ) : ℂ) * ((((w k)⁻¹ : ℝ) : ℂ) * (w k : ℂ))) =
      ((w k * (w k)⁻¹ : ℝ) : ℂ) := by
    intro k
    by_cases h : w k = 0
    · simp [h]
    · push_cast; field_simp
  have hid2 : ∀ k, (w k : ℂ) * ((((w k)⁻¹ : ℝ) : ℂ) * (((w k)⁻¹ : ℝ) : ℂ)) =
      (((w k)⁻¹ : ℝ) : ℂ) := by
    intro k
    by_cases h : w k = 0
    · simp [h]
    · push_cast; field_simp
  have hid3 : ∀ k, (((w k)⁻¹ : ℝ) : ℂ) * ((w k : ℂ) * ((w k : ℂ) * (((w k)⁻¹ : ℝ) : ℂ))) =
      ((w k * (w k)⁻¹ : ℝ) : ℂ) := by
    intro k
    by_cases h : w k = 0
    · simp [h]
    · push_cast; field_simp
  have hρPρ : ρ * (Φ * D * D * Φᴴ) * ρ = ρ := by
    rw [← F1]
    calc Φ * Φᴴ * (Φ * D * D * Φᴴ) * (Φ * Φᴴ)
        = Φ * ((Φᴴ * Φ) * (D * (D * ((Φᴴ * Φ) * Φᴴ)))) := by simp only [Matrix.mul_assoc]
      _ = Φ * diagonal (fun k => ((w k * (w k)⁻¹ : ℝ) : ℂ)) * Φᴴ := by
        rw [F3, hD, dd, dd, Matrix.mul_assoc, dd]
        refine congrArg (fun M => Φ * (M * Φᴴ)) (congrArg diagonal (funext fun k => ?_))
        rcases eq_or_ne (w k) 0 with h | h
        · simp [h]
        · have hc : (w k : ℂ) ≠ 0 := by exact_mod_cast h
          push_cast; field_simp
      _ = Φ * Φᴴ := by rw [F4]
  have hAbs := pinv_absorb hρPρ Um F2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin e) (Fin f) ℂ, C = D * Φᴴ * Um := ⟨_, rfl⟩
  have hΦC : Φ * C = Um := by
    rw [← hAbs, ← F1, hC]
    calc Φ * (D * Φᴴ * Um) = Φ * (diagonal (fun k => (((w k)⁻¹ : ℝ) : ℂ)) * (Φᴴ * Um)) := by
          rw [hD, Matrix.mul_assoc]
      _ = Φ * ((Φᴴ * Φ) * (D * (D * (Φᴴ * Um)))) := by
          rw [F3, hD, dd, dd]
          refine congrArg (fun M => Φ * (M * (Φᴴ * Um))) (congrArg diagonal (funext fun k => ?_))
          rcases eq_or_ne (w k) 0 with h | h
          · simp [h]
          · have hc : (w k : ℂ) ≠ 0 := by exact_mod_cast h
            push_cast; field_simp
      _ = Φ * Φᴴ * (Φ * D * D * Φᴴ) * Um := by simp only [Matrix.mul_assoc]
  have hCC : C * Cᴴ = diagonal (fun k => ((w k * (w k)⁻¹ : ℝ) : ℂ)) := by
    rw [hC, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDH]
    calc D * Φᴴ * Um * (Umᴴ * (Φ * D)) = D * (Φᴴ * ((Um * Umᴴ) * (Φ * D))) := by
          simp only [Matrix.mul_assoc]
      _ = D * ((Φᴴ * Φ) * ((Φᴴ * Φ) * D)) := by
          rw [F2, ← F1]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [F3, hD]
          simp only [diagonal_mul_diagonal]
          refine congrArg diagonal (funext fun k => ?_)
          rcases eq_or_ne (w k) 0 with h | h
          · simp [h]
          · have hc : (w k : ℂ) ≠ 0 := by exact_mod_cast h
            push_cast; field_simp
  -- the stochastic map
  let W : Fin e → Fin f → ℝ := fun k m =>
    if w k = 0 then (if m = ⟨0, hf⟩ then 1 else 0) else ‖C k m‖ ^ 2
  have hrow : ∀ k, w k ≠ 0 → ∑ m, ‖C k m‖ ^ 2 = 1 := by
    intro k hk
    have h := congrFun (congrFun hCC k) k
    rw [Matrix.mul_apply, diagonal_apply_eq, mul_inv_cancel₀ hk] at h
    have h2 : ∑ m, C k m * Cᴴ m k = ((∑ m, ‖C k m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [conjTranspose_apply, RCLike.star_def, Complex.mul_conj']
      push_cast; rfl
    rw [h2] at h
    exact_mod_cast h
  refine ⟨W, ⟨fun k m => ?_, fun k => ?_⟩, fun x m => ?_⟩
  · simp only [W]; split_ifs <;> positivity
  · simp only [W]
    split_ifs with h
    · simp
    · exact hrow k h
  · -- processed law
    have hU : Um x m = ∑ k, (Real.sqrt (p (x, k)) : ℂ) * C k m := by
      rw [← hΦC, Matrix.mul_apply]; simp only [hΦ]
    have hnorm : ‖Um x m‖ ^ 2 = q m * ‖v m x‖ ^ 2 := by
      rw [hUm, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hq m)]
    rw [← hnorm, hU]
    by_cases hex : ∃ k0, 0 < p (x, k0)
    · obtain ⟨k0, hk0⟩ := hex
      have hzero : ∀ k, k ≠ k0 → p (x, k) = 0 := by
        intro k hk
        rcases (hp (x, k)).eq_or_lt with h | h
        · exact h.symm
        · exact absurd (hdet x k k0 h hk0) hk
      have hwk0 : w k0 ≠ 0 := by
        intro h; have := hwz k0 h x; linarith
      rw [Finset.sum_eq_single k0, Finset.sum_eq_single k0]
      · simp only [W, if_neg hwk0]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (hp _)]
      · intro k _ hk; rw [hzero k hk]; simp
      · simp
      · intro k _ hk; rw [hzero k hk]; simp
      · simp
    · simp only [not_exists, not_lt] at hex
      have hz : ∀ k, p (x, k) = 0 := fun k => le_antisymm (hex k) (hp _)
      simp [hz]

theorem vn_nonneg_pure {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (v : EuclideanSpace ℂ (A × B)) (hv : ‖v‖ = 1) :
    0 ≤ vnEntropy (traceRight (pureDensity v)) := by
  rw [traceRight_pure]
  set V : Matrix A B ℂ := Matrix.of fun i j => v (i, j) with hV
  have hH := isHermitian_mul_conjTranspose_self V
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h0 : ∀ k, 0 ≤ hH.eigenvalues k := (posSemidef_self_mul_conjTranspose V).eigenvalues_nonneg
  have htr : ∑ k, hH.eigenvalues k = 1 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    have h2 : (V * Vᴴ).trace = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, hV,
        Matrix.of_apply, RCLike.star_def, Complex.mul_conj']
      rw [← Fintype.sum_prod_type' (fun i j => ((‖v (i, j)‖ : ℂ) ^ 2))]
      exact_mod_cast hv
    rw [h2] at h1
    have h3 := congrArg Complex.re h1.symm
    simpa [Complex.re_sum] using h3
  have h1 : ∀ k, hH.eigenvalues k ≤ 1 := fun k => htr ▸
    Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k)
  have := vn_mul_log (V * Vᴴ) hH
  have hs : 0 ≤ ∑ k, Real.negMulLog (hH.eigenvalues k) :=
    Finset.sum_nonneg fun k _ => Real.negMulLog_nonneg (h0 k) (h1 k)
  nlinarith

theorem formation_nonempty {X E' : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype E']
    {e : ℕ} (p : X × Fin e → ℝ) (hp : ∀ x, 0 ≤ p x) (htot : ∑ x, p x = 1) :
    ∃ ens : Information100.P08.PureEnsemble X,
      Information100.P08.pureAverage ens = traceRight (pureDensity (qqqVector p)) := by
  classical
  obtain ⟨x0⟩ := ‹Nonempty X›
  obtain ⟨w, hw⟩ : ∃ w : Fin e → ℝ, ∀ k, w k = ∑ x, p (x, k) := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ k, 0 ≤ w k := fun k => by rw [hw]; exact Finset.sum_nonneg fun x _ => hp _
  have hwz : ∀ k, w k = 0 → ∀ x, p (x, k) = 0 := by
    intro k hk x
    rw [hw] at hk
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp (x, k))).mp hk x (Finset.mem_univ x)
  let vec : Fin e → EuclideanSpace ℂ X := fun k =>
    if w k = 0 then EuclideanSpace.single x0 1
    else WithLp.toLp 2 (fun x => ((Real.sqrt (p (x, k)) / Real.sqrt (w k) : ℝ) : ℂ))
  refine ⟨⟨e, w, vec, hw0, ?_, ?_⟩, ?_⟩
  · simp only [hw]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type' (fun x k => p (x, k))]
    exact htot
  · intro k
    simp only [vec]
    split_ifs with h
    · simp
    · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      have hwpos : 0 < w k := lt_of_le_of_ne (hw0 k) (Ne.symm h)
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (hp _), Real.sq_sqrt (hw0 k), ← Finset.sum_div, ← hw k]
      exact div_self h
  · ext x y
    simp only [Information100.P08.pureAverage, Matrix.sum_apply, Matrix.smul_apply,
      traceRight, pureDensity, qqqVector, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [vec]
    split_ifs with h
    · rw [h, hwz k h x, hwz k h y]; simp
    · have hwpos : 0 < w k := lt_of_le_of_ne (hw0 k) (Ne.symm h)
      have hs : Real.sqrt (w k) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
      simp only [Complex.conj_ofReal]
      rw [Complex.real_smul]
      push_cast
      have hsq : ((Real.sqrt (w k) : ℂ)) ^ 2 = (w k : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hw0 k)]
      have hs' : (Real.sqrt (w k) : ℂ) ≠ 0 := by exact_mod_cast hs
      field_simp
      rw [hsq]; ring

end

end Fa11I

open QAlgorithms QAlgorithms.Papers.Independent QAlgorithms.Papers.Independent.Frontier30.P01

theorem solution {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (p : ((Fin a × Fin b) × Fin e) → ℝ) (hnonneg : ∀ x, 0 ≤ p x)
    (htotal : ∑ x, p x = 1) (hdet : EveDetermined p) :
    classicalIntrinsic p ≤ Information100.P08.formation
      (traceRight (pureDensity (qqqVector p))) := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have hdet' : ∀ x k l, 0 < p (x, k) → 0 < p (x, l) → k = l :=
    fun x k l h1 h2 => hdet x.1 x.2 k l h1 h2
  unfold classicalIntrinsic Information100.P08.formation Information100.P08.pureRoof
  have hNonneg : ∀ r ∈ {r | ∃ ens : Information100.P08.PureEnsemble (Fin a × Fin b),
      Information100.P08.pureAverage ens = traceRight (pureDensity (qqqVector p)) ∧
      r = ∑ x, ens.prob x * vnEntropy (traceRight (pureDensity (ens.vector x)))}, 0 ≤ r := by
    rintro r ⟨ens, -, rfl⟩
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (ens.nonneg x) (Fa11I.vn_nonneg_pure _ (ens.normalized x))
  by_cases hbdd : BddBelow (classicalIntrinsicValues p)
  · obtain ⟨ens0, h0⟩ := Fa11I.formation_nonempty (E' := Fin e) p hnonneg htotal
    refine le_csInf ⟨_, ens0, h0, rfl⟩ ?_
    rintro r ⟨ens, havg, rfl⟩
    have hf : 0 < ens.size := by
      rcases Nat.eq_zero_or_pos ens.size with h | h
      · have := ens.total
        have hempty : (Finset.univ : Finset (Fin ens.size)) = ∅ := by
          rw [Finset.univ_eq_empty_iff, h]; exact Fin.isEmpty'
        rw [hempty, Finset.sum_empty] at this
        norm_num at this
      · exact h
    obtain ⟨W, hW, hlaw⟩ := Fa11I.hjw hf p hnonneg hdet' ens.prob ens.nonneg ens.vector havg
    have hmem : Dependency50.P19.conditionalMutual (classicalState (processedLaw p W)) ∈
        classicalIntrinsicValues p := ⟨ens.size, hf, W, hW, rfl⟩
    have hlaw' : processedLaw p W = fun x => ens.prob x.2 * ‖ens.vector x.2 x.1‖ ^ 2 := by
      funext x; exact hlaw x.1 x.2
    calc sInf (classicalIntrinsicValues p)
        ≤ Dependency50.P19.conditionalMutual (classicalState (processedLaw p W)) :=
          csInf_le hbdd hmem
      _ ≤ _ := by
          rw [hlaw']
          exact Fa11I.cmi_ens ens.prob ens.nonneg ens.vector ens.normalized
  · rw [Real.sInf_of_not_bddBelow hbdd]
    exact Real.sInf_nonneg hNonneg
