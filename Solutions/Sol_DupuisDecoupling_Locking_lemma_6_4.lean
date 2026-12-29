import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic
import Definitions.Def_QAdvFew_PoQOracle_Supplement_haarU

set_option autoImplicit false

section part_A
open Matrix
open scoped ComplexOrder Kronecker


namespace LockAux
open DupuisDecoupling.Locking DupuisDecoupling.Decoupling

lemma scalar_bound (N a : ℝ) (hN : 2 ≤ N) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min (Real.log N) (a * (N / (N - 1)) * Real.log N) ≤
      a * Real.log N + 2 * Real.negMulLog (1 - a) + 2 * Real.negMulLog a := by
  have hN0 : 0 < N := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h1 := Real.negMulLog_nonneg ha0 ha1
  have h2 := Real.negMulLog_nonneg (x := 1 - a) (by linarith) (by linarith)
  have small : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / N → b * Real.log N ≤ Real.negMulLog b := by
    intro b hb hbN
    rcases hb.eq_or_lt with rfl | hb
    · simp
    · have : Real.log b ≤ Real.log (1 / N) := Real.log_le_log hb hbN
      rw [one_div, Real.log_inv] at this
      unfold Real.negMulLog; nlinarith
  have hfrac : a * (N / (N - 1)) = a + a / (N - 1) := by
    field_simp [show N - 1 ≠ 0 by linarith]; ring
  have mid : ∀ b : ℝ, 1 / N ≤ b → b ≤ 1 / 2 →
      Real.log N / N ≤ 2 * (Real.negMulLog b + Real.negMulLog (1 - b)) := by
    intro b hb hb2
    have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
    have e1 : Real.log (N * b) ≤ N * b - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_mul hN0.ne' hb0.ne'] at e1
    have e2 : Real.log (1 - b) ≤ (1 - b) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have e3 : Real.log b ≤ 0 := Real.log_nonpos hb0.le (by linarith)
    have e4 : Real.log N / N ≤ (-Real.log b + N * b) / N := by
      apply div_le_div_of_nonneg_right _ hN0.le; linarith
    have e5 : (-Real.log b + N * b) / N = 1 / N * (-Real.log b) + b := by field_simp
    have e6 : 1 / N * (-Real.log b) ≤ b * (-Real.log b) :=
      mul_le_mul_of_nonneg_right hb (by linarith)
    have e7 : b / 2 ≤ Real.negMulLog (1 - b) := by unfold Real.negMulLog; nlinarith
    have e8 : 0 ≤ Real.negMulLog b := Real.negMulLog_nonneg hb0.le (by linarith)
    have e9 : Real.negMulLog b = b * (-Real.log b) := by unfold Real.negMulLog; ring
    linarith
  by_cases c1 : 1 - 1 / N ≤ a
  · refine (min_le_left _ _).trans ?_
    have := small (1 - a) (by linarith) (by linarith)
    linarith
  · push Not at c1
    refine (min_le_right _ _).trans ?_
    rw [hfrac, add_mul]
    have hN1 : 0 < N - 1 := by linarith
    have k1 : a / (N - 1) ≤ 1 / N := by
      rw [div_le_iff₀ hN1]
      have : 1 / N * (N - 1) = 1 - 1 / N := by field_simp
      linarith
    have k2 : a / (N - 1) ≤ a := div_le_self ha0 (by linarith)
    by_cases c2 : a ≤ 1 / N
    · have := small a ha0 c2
      have := mul_le_mul_of_nonneg_right k2 hlog
      linarith
    · push Not at c2
      have k3 := mul_le_mul_of_nonneg_right k1 hlog
      have k4 : 1 / N * Real.log N = Real.log N / N := by ring
      by_cases c3 : a ≤ 1 / 2
      · have := mid a c2.le c3; linarith
      · have := mid (1 - a) (by linarith) (by linarith)
        rw [sub_sub_cancel] at this; linarith

/-- chord bound for `x log x` on `[1,N]` -/
lemma chord (N f : ℝ) (hN : 1 < N) (h1 : 1 ≤ f) (h2 : f ≤ N) :
    f * Real.log f ≤ (f - 1) * (N / (N - 1)) * Real.log N := by
  have hN1 : 0 < N - 1 := by linarith
  have hcv := Real.convexOn_mul_log.2
  have hc := @hcv 1 (Set.mem_Ici.mpr zero_le_one) N (Set.mem_Ici.mpr (by linarith))
    ((N - f) / (N - 1)) ((f - 1) / (N - 1)) (div_nonneg (by linarith) hN1.le)
    (div_nonneg (by linarith) hN1.le) (by field_simp; ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hc
  have e : (N - f) / (N - 1) + (f - 1) / (N - 1) * N = f := by field_simp; ring
  rw [e] at hc
  refine hc.trans (le_of_eq (by ring))

lemma eta_eq (x : ℝ) : eta x = Real.negMulLog x / Real.log 2 := by
  unfold eta Real.negMulLog Real.logb; ring

lemma mi_bound {X Y : Type} [Fintype X] [Fintype Y] (P : X → Y → ℝ) (hP : ∀ x y, 0 ≤ P x y)
    (hP1 : ∑ x, ∑ y, P x y = 1) (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y) (hr1 : ∑ y, r y = 1)
    (N : ℕ) (hN : 1 ≤ N) (hdom : ∀ x y, P x y ≤ N * ((∑ y', P x y') * r y)) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ha : ∑ x, ∑ y, max (P x y - (∑ y', P x y') * r y) 0 ≤ a) :
    mutualInfo P ≤ a * Real.logb 2 N + 2 * eta (1 - a) + 2 * eta a := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set p : X → ℝ := fun x => ∑ y', P x y' with hp
  set q : Y → ℝ := fun y => ∑ x, P x y with hq
  have hp0 : ∀ x, 0 ≤ p x := fun x => Finset.sum_nonneg fun y _ => hP x y
  have hq0 : ∀ y, 0 ≤ q y := fun y => Finset.sum_nonneg fun x _ => hP x y
  have hq1 : ∑ y, q y = 1 := by rw [← hP1, Finset.sum_comm]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- each term
  set T : X → Y → ℝ := fun x y => P x y * (Real.log (P x y) - Real.log (p x) - Real.log (r y)) with hT
  have gibbs : ∑ y, Real.negMulLog (q y) ≤ ∑ y, -(q y * Real.log (r y)) := by
    have : ∀ y, Real.negMulLog (q y) ≤ -(q y * Real.log (r y)) + (r y - q y) := by
      intro y
      rcases (hq0 y).eq_or_lt with h | h
      · rw [← h]; simp [hr y]
      · have hry : 0 < r y := by
          rcases (hr y).eq_or_lt with h' | h'
          · exfalso
            have : q y ≤ 0 := Finset.sum_nonpos fun x _ => by
              have := hdom x y; rw [← h'] at this; simpa using this
            linarith
          · exact h'
        have := Real.log_le_sub_one_of_pos (div_pos hry h)
        rw [Real.log_div hry.ne' h.ne'] at this
        have h3 := mul_le_mul_of_nonneg_left this h.le
        have h4 : q y * (r y / q y - 1) = r y - q y := by field_simp
        unfold Real.negMulLog; nlinarith
    calc _ ≤ ∑ y, (-(q y * Real.log (r y)) + (r y - q y)) := Finset.sum_le_sum fun y _ => this y
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hr1, hq1]; ring
  have hI : mutualInfo P * Real.log 2 ≤ ∑ x, ∑ y, T x y := by
    unfold mutualInfo shannon
    simp_rw [eta_eq]
    rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← add_div, ← sub_div,
      div_mul_cancel₀ _ hl2.ne', Fintype.sum_prod_type]
    have e1 : ∑ x, ∑ y, T x y = ∑ x, ∑ y, (P x y * Real.log (P x y)) - ∑ x, ∑ y, P x y * Real.log (p x)
        - ∑ x, ∑ y, P x y * Real.log (r y) := by
      simp only [hT, mul_sub, Finset.sum_sub_distrib]
    have e2 : ∑ x, ∑ y, P x y * Real.log (p x) = - ∑ x, Real.negMulLog (p x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]; unfold Real.negMulLog; ring
    have e3 : ∑ x, ∑ y, P x y * Real.log (r y) = ∑ y, q y * Real.log (r y) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul]
    have e4 : ∑ x, ∑ y, Real.negMulLog (P x y) = - ∑ x, ∑ y, P x y * Real.log (P x y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by unfold Real.negMulLog; ring
    rw [Finset.sum_neg_distrib] at gibbs
    change ∑ x, Real.negMulLog (p x) + ∑ y, Real.negMulLog (q y) - ∑ x, ∑ y, Real.negMulLog (P x y) ≤ _
    rw [e1, e2, e3, e4]; linarith
  have hpos : ∀ x y, 0 < P x y → 0 < p x ∧ 0 < r y := by
    intro x y h
    have h1 := hdom x y
    have h2 : 0 < (N:ℝ) * (p x * r y) := lt_of_lt_of_le h h1
    have h3 : 0 < p x * r y := by
      by_contra hc; push Not at hc; nlinarith
    constructor
    · rcases (hp0 x).eq_or_lt with h' | h'
      · rw [← h'] at h3; simp at h3
      · exact h'
    · rcases (hr y).eq_or_lt with h' | h'
      · rw [← h'] at h3; simp at h3
      · exact h'
  have b1 : ∑ x, ∑ y, T x y ≤ Real.log N := by
    calc _ ≤ ∑ x, ∑ y, P x y * Real.log N := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          rcases (hP x y).eq_or_lt with h | h
          · simp [hT, ← h]
          · obtain ⟨h1, h2⟩ := hpos x y h
            refine mul_le_mul_of_nonneg_left ?_ h.le
            have := Real.log_le_log h (hdom x y)
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne'] at this
            linarith
      _ = _ := by simp_rw [← Finset.sum_mul]; rw [hP1, one_mul]
  have key : ∑ x, ∑ y, T x y ≤ a * Real.log N + 2 * Real.negMulLog (1 - a) + 2 * Real.negMulLog a := by
    rcases hN.eq_or_lt with h | h
    · subst h
      have h1 := Real.negMulLog_nonneg ha0 ha1
      have h2 := Real.negMulLog_nonneg (x := 1 - a) (by linarith) (by linarith)
      simp at b1 ⊢; linarith
    · have hN2 : (2:ℝ) ≤ N := by exact_mod_cast h
      refine le_trans (le_min b1 ?_) (scalar_bound N a hN2 ha0 ha1)
      have hc0 : 0 ≤ (N:ℝ) / (N - 1) * Real.log N :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.log_nonneg hN')
      calc _ ≤ ∑ x, ∑ y, max (P x y - p x * r y) 0 * ((N:ℝ) / (N - 1) * Real.log N) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rcases (hP x y).eq_or_lt with h | h
            · simp only [hT, ← h, zero_mul]
              exact mul_nonneg (le_max_right _ _) hc0
            · obtain ⟨h1, h2⟩ := hpos x y h
              have h12 : 0 < p x * r y := mul_pos h1 h2
              have hTe : T x y = P x y * Real.log (P x y / (p x * r y)) := by
                rw [Real.log_div h.ne' h12.ne', Real.log_mul h1.ne' h2.ne']; simp only [hT]; ring
              rw [hTe]
              by_cases hc : P x y ≤ p x * r y
              · refine le_trans ?_ (mul_nonneg (le_max_right _ _) hc0)
                exact mul_nonpos_of_nonneg_of_nonpos h.le
                  (Real.log_nonpos (by positivity) ((div_le_one h12).mpr hc))
              · push Not at hc
                have := chord N (P x y / (p x * r y)) (by linarith) ((one_le_div h12).mpr hc.le)
                  ((div_le_iff₀ h12).mpr (hdom x y))
                have h5 := mul_le_mul_of_nonneg_left this h12.le
                have e1 : p x * r y * (P x y / (p x * r y) * Real.log (P x y / (p x * r y))) =
                    P x y * Real.log (P x y / (p x * r y)) := by field_simp
                have e2 : p x * r y * ((P x y / (p x * r y) - 1) * ((N:ℝ) / (N - 1)) * Real.log N) =
                    (P x y - p x * r y) * ((N:ℝ) / (N - 1) * Real.log N) := by field_simp
                rw [e1, e2] at h5
                exact h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc0)
        _ = (∑ x, ∑ y, max (P x y - p x * r y) 0) * ((N:ℝ) / (N - 1) * Real.log N) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ a * ((N:ℝ) / (N - 1) * Real.log N) := mul_le_mul_of_nonneg_right ha hc0
        _ = _ := by ring
  have hf := hI.trans key
  rw [eta_eq, eta_eq, Real.logb]
  rw [← le_div_iff₀ hl2] at hf
  refine hf.trans (le_of_eq (by ring))

end LockAux
end part_A

section part_B
open Matrix
open scoped ComplexOrder Kronecker


namespace LockAux
open DupuisDecoupling.Locking DupuisDecoupling.Decoupling

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma psd_fac {A : Type} [Fintype A] {P : Matrix A A ℂ} (h : P.PosSemidef) :
    ∃ R : Matrix A A ℂ, P = Rᴴ * R := by
  classical
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨y, by rw [hy, Matrix.star_eq_conjTranspose]⟩

section tn
open scoped MatrixOrder
lemma traceNorm_diagonal {n : Type} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    WildeQIT.traceNorm (diagonal d) = ∑ i, ‖d i‖ := by
  have h : CFC.sqrt ((diagonal d)ᴴ * diagonal d) = diagonal (fun i => ((‖d i‖ : ℝ) : ℂ)) := by
    apply CFC.sqrt_unique
    · rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext i
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul']
      ring
    · rw [Matrix.nonneg_iff_posSemidef, posSemidef_diagonal_iff]
      intro i; exact_mod_cast norm_nonneg _
  unfold WildeQIT.traceNorm
  rw [h, trace_diagonal, Complex.re_sum]
  simp

/-- `|tr(M (A ⊗ sBlock Z))|` controlled by the absolute value -/
lemma abs_bounds {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) (hZ : Z.IsHermitian) :
    ∃ B : Matrix n n ℂ, (B - Z).PosSemidef ∧ (B + Z).PosSemidef ∧ B.trace.re = WildeQIT.traceNorm Z := by
  refine ⟨CFC.sqrt (Zᴴ * Z), ?_, ?_, rfl⟩
  · have hs : IsSelfAdjoint Z := hZ
    have h := CFC.abs_sub_self Z hs
    have h2 : (0 : Matrix n n ℂ) ≤ CFC.abs Z - Z := by
      rw [h, two_smul]; exact add_nonneg (CFC.negPart_nonneg Z) (CFC.negPart_nonneg Z)
    exact Matrix.nonneg_iff_posSemidef.mp h2
  · have hs : IsSelfAdjoint Z := hZ
    have h := CFC.abs_add_self Z hs
    have h2 : (0 : Matrix n n ℂ) ≤ CFC.abs Z + Z := by
      rw [h, two_smul]; exact add_nonneg (CFC.posPart_nonneg Z) (CFC.posPart_nonneg Z)
    exact Matrix.nonneg_iff_posSemidef.mp h2
end tn

lemma kronMap_id_cq {μ C X : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [DecidableEq X] (W : X → Matrix C C ℂ) (Z : Matrix (μ × C) (μ × C) ℂ) (p q : μ × X) :
    QFairEx.kronMap id (cqMap W) Z p q =
      if p.2 = q.2 then ∑ a, ∑ b, Z (p.1, a) (q.1, b) * W p.2 b a else 0 := by
  unfold QFairEx.kronMap
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, id, cqMap, diagonal_apply,
    trace_mul_single, smul_eq_mul, single_apply]
  rw [Finset.sum_eq_single p.1 (fun i _ hi => ?_) (by simp)]
  · rw [Finset.sum_eq_single q.1 (fun j _ hj => ?_) (by simp)]
    · rw [if_pos ⟨rfl, rfl⟩]
      by_cases h : p.2 = q.2
      · simp only [if_pos h]; simp
      · simp only [if_neg h]; simp
    · simp [hj]
  · simp [hi]

lemma kronMap_cq_id {A S X : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [DecidableEq X] (W : X → Matrix A A ℂ) (Z : Matrix (A × S) (A × S) ℂ) (p q : X × S) :
    QFairEx.kronMap (cqMap W) id Z p q =
      if p.1 = q.1 then ∑ a, ∑ b, Z (a, p.2) (b, q.2) * W p.1 b a else 0 := by
  unfold QFairEx.kronMap
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, id, cqMap, diagonal_apply,
    trace_mul_single, smul_eq_mul, single_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single p.2 (fun i _ hi => ?_) (by simp)]
    · rw [Finset.sum_eq_single q.2 (fun j _ hj => ?_) (by simp)]
      · simp
      · simp [hj]
    · simp [hi]
  · simp

lemma omegaMC_apply {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype K]
    (ρ : μ → Matrix (C × K) (C × K) ℂ) (p q : μ × C) :
    omegaMC ρ p q = if p.1 = q.1 then ((Fintype.card μ : ℂ))⁻¹ * QFairEx.ptraceRight (ρ p.1) p.2 q.2 else 0 := by
  unfold omegaMC
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, single_apply]
  rw [Finset.sum_eq_single p.1 (fun i _ hi => ?_) (by simp)]
  · split_ifs with h <;> simp_all
  · simp [hi]

lemma trace_ptraceRight {Q E : Type} [Fintype Q] [Fintype E] (X : Matrix (Q × E) (Q × E) ℂ) :
    (QFairEx.ptraceRight X).trace = X.trace := by
  simp [QFairEx.ptraceRight, Matrix.trace, Fintype.sum_prod_type]

/-- the deviation of `ω^{MC}` under a map with classical output -/
lemma dev_omega {μ C K X : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [Fintype X] [DecidableEq X]
    (ρ : μ → Matrix (C × K) (C × K) ℂ) (hρ : ∀ m, (ρ m).trace = 1) (W : X → Matrix C C ℂ) :
    WildeQIT.traceNorm (QFairEx.kronMap id (cqMap W) (omegaMC ρ) -
        QFairEx.ptraceRight (omegaMC ρ) ⊗ₖ cqMap W (maxMixed C)) =
      ∑ m, ∑ x, ((Fintype.card μ : ℝ))⁻¹ *
        ‖(W x * QFairEx.ptraceRight (ρ m)).trace - ((Fintype.card C : ℂ))⁻¹ * (W x).trace‖ := by
  have hd : QFairEx.kronMap id (cqMap W) (omegaMC ρ) -
        QFairEx.ptraceRight (omegaMC ρ) ⊗ₖ cqMap W (maxMixed C) =
      diagonal (fun p : μ × X => ((Fintype.card μ : ℂ))⁻¹ *
        ((W p.2 * QFairEx.ptraceRight (ρ p.1)).trace - ((Fintype.card C : ℂ))⁻¹ * (W p.2).trace)) := by
    ext p q
    rw [Matrix.sub_apply, kronMap_id_cq, kroneckerMap_apply, diagonal_apply]
    simp only [omegaMC_apply, cqMap, diagonal_apply]
    have e1 : QFairEx.ptraceRight (omegaMC ρ) p.1 q.1 =
        if p.1 = q.1 then ((Fintype.card μ : ℂ))⁻¹ else 0 := by
      unfold QFairEx.ptraceRight
      simp only [omegaMC_apply]
      split_ifs with h
      · rw [← Finset.mul_sum]
        have := trace_ptraceRight (ρ p.1)
        rw [hρ] at this
        simp only [Matrix.trace, Matrix.diag] at this
        rw [this, mul_one]
      · simp
    have e2 : (W p.2 * maxMixed C).trace = ((Fintype.card C : ℂ))⁻¹ * (W p.2).trace := by
      unfold maxMixed; rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
    rw [e1, e2]
    have e3 : (W p.2 * QFairEx.ptraceRight (ρ p.1)).trace =
        ∑ a, ∑ b, QFairEx.ptraceRight (ρ p.1) a b * W p.2 b a := by
      rw [Matrix.trace_mul_comm]; simp [Matrix.trace, Matrix.mul_apply]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
    · rw [if_pos (Prod.ext h1 h2), if_pos h2, if_pos h1, if_pos h2, e3]
      simp only [if_pos h1, mul_assoc, ← Finset.mul_sum]
      ring
    · rw [if_neg (fun h => h2 (congrArg Prod.snd h)), if_neg h2, if_neg h2]; simp
    · rw [if_neg (fun h => h1 (congrArg Prod.fst h)), if_neg h1]; simp [h1]
    · rw [if_neg (fun h => h1 (congrArg Prod.fst h)), if_neg h1]; simp [h1]
  rw [hd, traceNorm_diagonal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast]

lemma trace_proj {A : Type} [Fintype A] (ψ : A → ℂ) (h : IsUnitVec ψ) : (proj ψ).trace = 1 := by
  unfold IsUnitVec at h
  simp only [proj, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj]
  exact_mod_cast h

lemma orthonormal_unit {μ A : Type} [Fintype A] [DecidableEq μ] {ψ : μ → A → ℂ}
    (h : IsOrthonormalFamily ψ) (m : μ) : IsUnitVec (ψ m) := by
  have := h m m
  simp only [if_true, Complex.star_def, Complex.conj_mul'] at this
  unfold IsUnitVec
  simp only [← Complex.sq_norm]
  exact_mod_cast this

lemma ptraceKey_conj {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ψ : μ → C × K → ℂ) (U : Matrix (C × K) (C × K) ℂ) :
    ptraceKey (conjCK U (lockingState ψ)) = omegaMC (fun m => U * proj (ψ m) * Uᴴ) := by
  have h : conjCK U (lockingState ψ) =
      ∑ m, ((Fintype.card μ : ℂ))⁻¹ • (Matrix.single m m (1 : ℂ) ⊗ₖ (U * proj (ψ m) * Uᴴ)) := by
    unfold conjCK lockingState
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext p q
  rw [omegaMC_apply, h]
  simp only [ptraceKey, of_apply, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    smul_eq_mul, single_apply, QFairEx.ptraceRight]
  rw [Finset.sum_comm, Finset.sum_eq_single p.1 (fun i _ hi => ?_) (by simp)]
  · by_cases h : p.1 = q.1
    · rw [if_pos h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [if_pos ⟨rfl, h⟩, one_mul]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg (fun hh => h hh.2), zero_mul, mul_zero]
  · simp [hi]

lemma ptraceRight_locking {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C]
    [Fintype K] (ψ : μ → C × K → ℂ) (ρ : μ → Matrix (C × K) (C × K) ℂ)
    (h1 : ∀ m, (proj (ψ m)).trace = (ρ m).trace) :
    QFairEx.ptraceRight (lockingState ψ) = QFairEx.ptraceRight (omegaMC ρ) := by
  ext i j
  have e1 : ∀ e, lockingState ψ (i, e) (j, e) =
      if i = j then ((Fintype.card μ : ℂ))⁻¹ * proj (ψ i) e e else 0 := by
    intro e
    unfold lockingState
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, single_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
    · split_ifs with h <;> simp_all
    · simp [hk]
  unfold QFairEx.ptraceRight
  simp only [e1, omegaMC_apply]
  split_ifs with h
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    have := h1 i
    rw [← trace_ptraceRight (ρ i)] at this
    exact this
  · simp

/-- formula for the locking deviation -/
lemma dev_locking {μ C K X : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] (ψ : μ → C × K → ℂ)
    (hψ : ∀ m, IsUnitVec (ψ m)) (U : Matrix (C × K) (C × K) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (C × K) ℂ) (W : X → Matrix C C ℂ) :
    lockingDeviation ψ U W = ∑ m, ∑ x, ((Fintype.card μ : ℝ))⁻¹ *
        ‖(W x * QFairEx.ptraceRight (U * proj (ψ m) * Uᴴ)).trace -
          ((Fintype.card C : ℂ))⁻¹ * (W x).trace‖ := by
  have ht : ∀ m, (U * proj (ψ m) * Uᴴ).trace = 1 := by
    intro m
    rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU,
      Matrix.one_mul, trace_proj _ (hψ m)]
  unfold lockingDeviation
  rw [ptraceKey_conj, ptraceRight_locking ψ (fun m => U * proj (ψ m) * Uᴴ)
    (fun m => by rw [ht, trace_proj _ (hψ m)]), dev_omega _ ht]

/-- refinement of a POVM into a complete measurement -/
lemma refine_povm {Y C : Type} [Fintype Y] [Fintype C] [DecidableEq C] (E : Y → Matrix C C ℂ)
    (hE : IsPOVM E) : ∃ (α : Y × C → ℝ) (φ : Y × C → C → ℂ), IsCompleteMeasurement α φ ∧
      ∀ y, E y = ∑ j, ((α (y, j) : ℂ)) • proj (φ (y, j)) := by
  have hH : ∀ y, (E y).IsHermitian := fun y => (hE.1 y).isHermitian
  let φ : Y × C → C → ℂ := fun p a => ((hH p.1).eigenvectorUnitary : Matrix C C ℂ) a p.2
  let α : Y × C → ℝ := fun p => (hH p.1).eigenvalues p.2
  have hsum : ∀ y, E y = ∑ j, ((α (y, j) : ℂ)) • proj (φ (y, j)) := by
    intro y
    conv_lhs => rw [(hH y).spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext a b
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.smul_apply, proj, vecMulVec_apply]
    simp only [φ, α, Pi.star_apply, Function.comp_apply, smul_eq_mul, Matrix.star_apply]
    change _ * (((hH y).eigenvalues j : ℝ) : ℂ) * _ = _
    ring
  refine ⟨α, φ, ⟨fun p => (hE.1 p.1).eigenvalues_nonneg p.2, fun p => ?_, ?_⟩, hsum⟩
  · have h := Matrix.mem_unitaryGroup_iff'.mp (hH p.1).eigenvectorUnitary.2
    have h2 := congrFun (congrFun h p.2) p.2
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
    simp only [Matrix.star_apply, Complex.star_def, Complex.conj_mul'] at h2
    unfold IsUnitVec
    simp only [← Complex.sq_norm]
    exact_mod_cast h2
  · rw [Fintype.sum_prod_type, ← hE.2]
    exact Finset.sum_congr rfl fun y _ => (hsum y).symm

/-- a deviation does not increase under coarse graining -/
lemma dev_refine {Y C : Type} [Fintype Y] [Fintype C] (E : Y → Matrix C C ℂ)
    (α : Y × C → ℝ) (φ : Y × C → C → ℂ) (h : ∀ y, E y = ∑ j, ((α (y, j) : ℂ)) • proj (φ (y, j)))
    (Q : Matrix C C ℂ) (c : ℂ) :
    ∑ y, ‖(E y * Q).trace - c * (E y).trace‖ ≤
      ∑ p : Y × C, ‖(completeWeights α φ p * Q).trace - c * (completeWeights α φ p).trace‖ := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun y _ => ?_
  have : (E y * Q).trace - c * (E y).trace =
      ∑ j, ((completeWeights α φ (y, j) * Q).trace - c * (completeWeights α φ (y, j)).trace) := by
    rw [h y, Matrix.sum_mul, trace_sum, trace_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [this]; exact norm_sum_le _ _

lemma trace_mul_nonneg {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨R, rfl⟩ := psd_fac hA
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same R).trace_nonneg

lemma ptraceRight_psd {Q E : Type} [Fintype Q] [Fintype E] {X : Matrix (Q × E) (Q × E) ℂ}
    (h : X.PosSemidef) : (QFairEx.ptraceRight X).PosSemidef := by
  have : QFairEx.ptraceRight X = ∑ e, X.submatrix (fun q => (q, e)) (fun q => (q, e)) := by
    ext i j; simp [QFairEx.ptraceRight, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun e _ => h.submatrix _

lemma mutualInfo_swap {X Y : Type} [Fintype X] [Fintype Y] (P : X → Y → ℝ) :
    mutualInfo (fun y x => P x y) = mutualInfo P := by
  unfold mutualInfo shannon
  rw [add_comm (∑ i, eta (∑ y, P y i)), Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm (f := fun y x => eta (P x y))]

lemma classical_mi {X Y S : Type} [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]
    (w : X → S → ℝ) (hw : ∀ x s, 0 ≤ w x s) (hw1 : ∑ x, ∑ s, w x s = 1)
    (g : Y → S → ℝ) (hg : ∀ y s, 0 ≤ g y s) (hg1 : ∀ s, ∑ y, g y s = 1) (ξ : X → ℝ) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h : ∑ x, ∑ s, |w x s - ((Fintype.card S : ℝ))⁻¹ * ξ x| ≤ a) :
    mutualInfo (fun x y => ∑ s, g y s * w x s) ≤
      a * Real.logb 2 (Fintype.card S) + 2 * eta (1 - a) + 2 * eta a := by
  set N : ℕ := Fintype.card S with hN
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hNr : (0:ℝ) < N := by exact_mod_cast hN1
  set p : X → ℝ := fun x => ∑ s, w x s with hp
  have hmarg : ∀ x, ∑ y, ∑ s, g y s * w x s = p x := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hg1, one_mul]; rfl
  set r : Y → ℝ := fun y => ∑ s, g y s * (N:ℝ)⁻¹ with hr
  have hp0 : ∀ x, 0 ≤ p x := fun x => Finset.sum_nonneg fun s _ => hw x s
  have hsumc : ∀ c : ℝ, ∑ _s : S, (N:ℝ)⁻¹ * c = c := by
    intro c; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]; field_simp
  refine mi_bound _ (fun x y => Finset.sum_nonneg fun s _ => mul_nonneg (hg y s) (hw x s)) ?_ r
    (fun y => Finset.sum_nonneg fun s _ => mul_nonneg (hg y s) (by positivity)) ?_ N hN1 ?_ a ha0 ha1 ?_
  · simp_rw [hmarg]; exact hw1
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hg1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact mul_inv_cancel₀ hNr.ne'
  · intro x y
    rw [hmarg]
    calc _ ≤ ∑ s, g y s * p x := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun s _ => hw x s) (Finset.mem_univ s)) (hg y s)
      _ = _ := by
          simp only [hr]; rw [← Finset.sum_mul, ← Finset.sum_mul]; field_simp
  · simp_rw [hmarg]
    have h1 : ∀ x y, max (∑ s, g y s * w x s - p x * r y) 0 ≤
        ∑ s, g y s * max (w x s - (N:ℝ)⁻¹ * p x) 0 := by
      intro x y
      refine max_le ?_ (Finset.sum_nonneg fun s _ => mul_nonneg (hg y s) (le_max_right _ _))
      have : ∑ s, g y s * w x s - p x * r y = ∑ s, g y s * (w x s - (N:ℝ)⁻¹ * p x) := by
        simp only [hr, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this]
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hg y s)
    calc _ ≤ ∑ x, ∑ y, ∑ s, g y s * max (w x s - (N:ℝ)⁻¹ * p x) 0 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y
      _ = ∑ x, ∑ s, max (w x s - (N:ℝ)⁻¹ * p x) 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, hg1, one_mul]
      _ ≤ a := by
          have e1 : ∀ x, ∑ s, max (w x s - (N:ℝ)⁻¹ * p x) 0 =
              (∑ s, |w x s - (N:ℝ)⁻¹ * p x|) / 2 := by
            intro x
            have z : ∑ s, (w x s - (N:ℝ)⁻¹ * p x) = 0 := by
              rw [Finset.sum_sub_distrib, hsumc]; simp [hp]
            have : ∀ s, max (w x s - (N:ℝ)⁻¹ * p x) 0 =
                (|w x s - (N:ℝ)⁻¹ * p x| + (w x s - (N:ℝ)⁻¹ * p x)) / 2 := by
              intro s
              rcases le_total 0 (w x s - (N:ℝ)⁻¹ * p x) with h | h
              · rw [max_eq_left h, abs_of_nonneg h]; ring
              · rw [max_eq_right h, abs_of_nonpos h]; ring
            simp_rw [this]
            rw [← Finset.sum_div, Finset.sum_add_distrib, z, add_zero]
          have e2 : ∀ x, ∑ s, |w x s - (N:ℝ)⁻¹ * p x| ≤ 2 * ∑ s, |w x s - (N:ℝ)⁻¹ * ξ x| := by
            intro x
            have k1 : |ξ x - p x| ≤ ∑ s, |w x s - (N:ℝ)⁻¹ * ξ x| := by
              have : p x - ξ x = ∑ s, (w x s - (N:ℝ)⁻¹ * ξ x) := by
                rw [Finset.sum_sub_distrib, hsumc]
              rw [abs_sub_comm, this]; exact Finset.abs_sum_le_sum_abs _ _
            calc _ ≤ ∑ s, (|w x s - (N:ℝ)⁻¹ * ξ x| + (N:ℝ)⁻¹ * |ξ x - p x|) := by
                  refine Finset.sum_le_sum fun s _ => ?_
                  have : w x s - (N:ℝ)⁻¹ * p x =
                      (w x s - (N:ℝ)⁻¹ * ξ x) + (N:ℝ)⁻¹ * (ξ x - p x) := by ring
                  rw [this]
                  refine (abs_add_le _ _).trans ?_
                  rw [abs_mul, abs_of_pos (inv_pos.mpr hNr)]
              _ ≤ _ := by rw [Finset.sum_add_distrib, hsumc]; linarith
          simp_rw [e1]
          rw [← Finset.sum_div]
          have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => e2 x
          rw [← Finset.mul_sum] at this
          linarith

end LockAux
end part_B

section part_C1
open Matrix MeasureTheory


namespace HConc
open QAdvFew.PoQOracle.Supplement

/-! ### Hilbert–Schmidt norm -/
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
lemma psd_fac {A : Type} [Fintype A] {P : Matrix A A ℂ} (h : P.PosSemidef) :
    ∃ R : Matrix A A ℂ, P = Rᴴ * R := by
  classical
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨y, by rw [hy, Matrix.star_eq_conjTranspose]⟩

section nfsec
variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]

noncomputable def nf (A : Matrix m n ℂ) : ℝ := Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

lemma nf_nonneg (A : Matrix m n ℂ) : 0 ≤ nf A := Real.sqrt_nonneg _

lemma nf_sq (A : Matrix m n ℂ) : nf A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

section frob
open scoped Matrix.Norms.Frobenius
lemma nf_eq (A : Matrix m n ℂ) : nf A = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, nf, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

lemma nf_add (A B : Matrix m n ℂ) : nf (A + B) ≤ nf A + nf B := by
  simp only [nf_eq]; exact norm_add_le A B

lemma nf_mul (A : Matrix m n ℂ) (B : Matrix n l ℂ) : nf (A * B) ≤ nf A * nf B := by
  simp only [nf_eq]; exact Matrix.frobenius_norm_mul A B
end frob

lemma nf_smul (c : ℂ) (A : Matrix m n ℂ) : nf (c • A) = ‖c‖ * nf A := by
  unfold nf
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma nf_neg (A : Matrix m n ℂ) : nf (-A) = nf A := by simp [nf]

lemma nf_sub (A B : Matrix m n ℂ) : nf (A - B) ≤ nf A + nf B := by
  rw [sub_eq_add_neg, ← nf_neg B]; exact nf_add _ _

lemma nf_ct (A : Matrix m n ℂ) : nf Aᴴ = nf A := by
  unfold nf; rw [Finset.sum_comm]; simp [conjTranspose_apply]

lemma nf_tr (A : Matrix m n ℂ) : (Aᴴ * A).trace = ((nf A ^ 2 : ℝ) : ℂ) := by
  rw [nf_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.conj_mul']
  rw [Finset.sum_comm]; push_cast; rfl

lemma tr_cs (A : Matrix m n ℂ) (B : Matrix n m ℂ) : ‖(A * B).trace‖ ≤ nf A * nf B := by
  have h1 : ‖(A * B).trace‖ ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => (norm_mul _ _).le))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  have h3 : ∑ p : m × n, ‖A p.1 p.2‖ ^ 2 = nf A ^ 2 := by rw [nf_sq, Fintype.sum_prod_type]
  have h4 : ∑ p : m × n, ‖B p.2 p.1‖ ^ 2 = nf B ^ 2 := by
    rw [nf_sq, Fintype.sum_prod_type, Finset.sum_comm]
  rw [h3, h4, ← mul_pow] at h2
  exact h1.trans (abs_le_of_sq_le_sq' h2 (mul_nonneg (nf_nonneg _) (nf_nonneg _))).2

lemma nf_left [DecidableEq m] (U : Matrix m m ℂ) (hU : Uᴴ * U = 1) (A : Matrix m n ℂ) :
    nf (U * A) = nf A := by
  have h : ((nf (U * A) ^ 2 : ℝ) : ℂ) = ((nf A ^ 2 : ℝ) : ℂ) := by
    rw [← nf_tr, ← nf_tr, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul]
  exact (sq_eq_sq₀ (nf_nonneg _) (nf_nonneg _)).mp (by exact_mod_cast h)

lemma nf_right [DecidableEq n] (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) (A : Matrix m n ℂ) :
    nf (A * U) = nf A := by
  rw [← nf_ct, conjTranspose_mul, nf_left _ (by rw [conjTranspose_conjTranspose, hU]), nf_ct]

lemma nf_diag [DecidableEq n] (d : n → ℂ) : nf (diagonal d) ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
  rw [nf_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [diagonal_apply_ne' _ hj]) (by simp)]
  simp

lemma nf_zero_iff (A : Matrix m n ℂ) (h : nf A = 0) : A = 0 := by
  have h2 := nf_sq A
  rw [h, zero_pow two_ne_zero, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  ext i j
  have h3 := h2 i (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h3
  simpa using h3 j (Finset.mem_univ _)
end nfsec

/-! ### Haar measure -/
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev UG (ι : Type) [Fintype ι] [DecidableEq ι] := Matrix.unitaryGroup ι ℂ

instance : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))

instance instSCUG : SecondCountableTopology (UG ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance instHaar : (haarU ι).IsHaarMeasure := by unfold haarU; infer_instance

instance instRight : (haarU ι).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  haveI : IsProbabilityMeasure (Measure.map (fun x => x * g) (haarU ι)) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace
    (Measure.map (fun x => x * g) (haarU ι)) (haarU ι)
  have h2 := congrArg (fun ν : Measure (UG ι) => ν Set.univ) h
  simp only [measure_univ, Measure.smul_apply] at h2
  rw [h]
  have h3 : Measure.haarScalarFactor (Measure.map (fun x => x * g) (haarU ι)) (haarU ι) = 1 := by
    simpa [ENNReal.smul_def] using h2.symm
  rw [h3, one_smul]

lemma ucl (U : UG ι) : (U : Matrix ι ι ℂ)ᴴ * U = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.2
lemma ucr (U : UG ι) : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.2

lemma int_cont {E : Type} [NormedAddCommGroup E] {F : UG ι → E} (h : Continuous F) :
    Integrable F (haarU ι) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

lemma cont_coe : Continuous (fun U : UG ι => (U : Matrix ι ι ℂ)) := continuous_subtype_val

lemma cont_entry (a b : ι) : Continuous (fun U : UG ι => (U : Matrix ι ι ℂ) a b) :=
  cont_coe.matrix_elem a b

lemma int_tr (F : UG ι → Matrix ι ι ℂ) (hF : Continuous F) (W : Matrix ι ι ℂ) :
    ((Matrix.of fun i j => ∫ V, F V i j ∂(haarU ι)) * W).trace = ∫ V, (F V * W).trace ∂(haarU ι) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, of_apply]
  have hi : ∀ i j, Integrable (fun V => F V i j * W j i) (haarU ι) := fun i j =>
    int_cont ((hF.matrix_elem i j).mul continuous_const)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm

/-! ### Moments of a Haar column -/

lemma refl_mem (v : ι → ℂ) (s : ℝ) (hs : star v ⬝ᵥ v = (s : ℂ)) (z : ℂ)
    (hz : 2 * z.re + s * Complex.normSq z = 0) :
    1 + z • vecMulVec v (star v) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h1 : (vecMulVec v (star v))ᴴ = vecMulVec v (star v) := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  have h2 : vecMulVec v (star v) * vecMulVec v (star v) = (s : ℂ) • vecMulVec v (star v) := by
    rw [vecMulVec_mul_vecMulVec, hs]; ext i j; simp [vecMulVec_apply]; ring
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, h1]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, smul_smul]
  have h3 : z + star z + z * (star z * s) = 0 := by
    have e1 : z + star z = ((2 * z.re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
    have e2 : z * star z = ((Complex.normSq z : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    rw [← mul_assoc, e1, e2, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero]
    congr 1; linarith
  have h4 : (star z • vecMulVec v (star v)) + (z • vecMulVec v (star v) + (z * (star z * s)) • vecMulVec v (star v))
      = (z + star z + z * (star z * s)) • vecMulVec v (star v) := by
    rw [add_smul, add_smul]; abel
  calc _ = 1 + ((star z • vecMulVec v (star v)) + (z • vecMulVec v (star v) +
        (z * (star z * s)) • vecMulVec v (star v))) := by rw [mul_assoc]; abel
    _ = 1 := by rw [h4, h3, zero_smul, add_zero]

lemma refl_act (v : ι → ℂ) (z : ℂ) (V : Matrix ι ι ℂ) (a c : ι) :
    ((1 + z • vecMulVec v (star v)) * V) a c = V a c + z * v a * ∑ b, star (v b) * V b c := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul, mul_assoc]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by simp only [vecMulVec_apply, Pi.star_apply]; ring

variable (o : ι)
/-- squared modulus of the entry in row `a` of the fixed column `o` -/
noncomputable def pp (a : ι) (V : UG ι) : ℝ := Complex.normSq ((V : Matrix ι ι ℂ) a o)

@[fun_prop] lemma cont_pp (a : ι) : Continuous (pp o a) := Complex.continuous_normSq.comp (cont_entry a o)

lemma sum_pp (V : UG ι) : ∑ a, pp o a V = 1 := by
  have h := congrFun (congrFun (ucl V) o) o
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.sq_norm] at h
  unfold pp
  simp only [← Complex.ofReal_pow, Complex.sq_norm] at h
  exact_mod_cast h

lemma linv (B : UG ι) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : UG ι → E) :
    ∫ V, F (B * V) ∂(haarU ι) = ∫ V, F V ∂(haarU ι) := integral_mul_left_eq_self F B
lemma rinv (B : UG ι) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : UG ι → E) :
    ∫ V, F (V * B) ∂(haarU ι) = ∫ V, F V ∂(haarU ι) := integral_mul_right_eq_self F B

lemma moment_rel (a b : ι) (hab : a ≠ b) :
    ∫ V, pp o a V ^ 2 ∂(haarU ι) = (∫ V, pp o a V ^ 2 ∂(haarU ι) + ∫ V, pp o b V ^ 2 ∂(haarU ι)) / 4 +
      ∫ V, pp o a V * pp o b V ∂(haarU ι) := by
  classical
  set x : UG ι → ℂ := fun V => (V : Matrix ι ι ℂ) a o with hx
  set y : UG ι → ℂ := fun V => (V : Matrix ι ι ℂ) b o with hy
  have cx : Continuous x := cont_entry a o
  have cy : Continuous y := cont_entry b o
  set J : UG ι → ℝ := fun V => (x V).re * (y V).im - (x V).im * (y V).re with hJ
  set R : UG ι → ℝ := fun V => (x V).re * (y V).re + (x V).im * (y V).im with hR
  have cJ : Continuous J := ((Complex.continuous_re.comp cx).mul (Complex.continuous_im.comp cy)).sub
    ((Complex.continuous_im.comp cx).mul (Complex.continuous_re.comp cy))
  have cR : Continuous R := ((Complex.continuous_re.comp cx).mul (Complex.continuous_re.comp cy)).add
    ((Complex.continuous_im.comp cx).mul (Complex.continuous_im.comp cy))
  have ca := cont_pp o a
  have cb := cont_pp o b
  have hJR : ∀ V, J V ^ 2 + R V ^ 2 = pp o a V * pp o b V := by
    intro V; simp only [hJ, hR, pp, Complex.normSq_apply, hx, hy]; ring
  -- single phases on row b
  let eb : ι → ℂ := Pi.single b 1
  have heb : star eb ⬝ᵥ eb = ((1:ℝ) : ℂ) := by simp [eb, dotProduct, Pi.single_apply]
  have actb : ∀ (z : ℂ) (hz : 2 * z.re + 1 * Complex.normSq z = 0) (V : UG ι),
      x ((⟨_, refl_mem eb 1 heb z hz⟩ : UG ι) * V) = x V ∧
      y ((⟨_, refl_mem eb 1 heb z hz⟩ : UG ι) * V) = (1 + z) * y V := by
    intro z hz V
    constructor
    · change ((1 + z • vecMulVec eb (star eb)) * (V : Matrix ι ι ℂ)) a o = _
      rw [refl_act]; simp [eb, hab, hx]
    · change ((1 + z • vecMulVec eb (star eb)) * (V : Matrix ι ι ℂ)) b o = _
      rw [refl_act]
      have : ∑ c, star (eb c) * (V : Matrix ι ι ℂ) c o = y V := by
        rw [Finset.sum_eq_single b (fun c _ hc => by simp [eb, hc]) (by simp)]; simp [eb, hy]
      rw [this]; simp [eb, hy]; ring
  have ppx : ∀ V, pp o a V = Complex.normSq (x V) := fun _ => rfl
  have ppy : ∀ V, pp o b V = Complex.normSq (y V) := fun _ => rfl
  have hodd : ∫ V, (pp o a V + pp o b V) * J V ∂(haarU ι) = 0 := by
    have hz : 2 * (-2 : ℂ).re + 1 * Complex.normSq (-2) = 0 := by norm_num [Complex.normSq_apply]
    have h := linv (⟨_, refl_mem eb 1 heb (-2) hz⟩ : UG ι) (fun V => (pp o a V + pp o b V) * J V)
    have h2 : ∀ V, (pp o a ((⟨_, refl_mem eb 1 heb (-2) hz⟩ : UG ι) * V) +
        pp o b ((⟨_, refl_mem eb 1 heb (-2) hz⟩ : UG ι) * V)) *
        J ((⟨_, refl_mem eb 1 heb (-2) hz⟩ : UG ι) * V) = -((pp o a V + pp o b V) * J V) := by
      intro V
      obtain ⟨k1, k2⟩ := actb (-2) hz V
      simp only [ppx, ppy, hJ, k1, k2]
      have : (1 + -2 : ℂ) * y V = -(y V) := by ring
      rw [this]; simp only [Complex.normSq_neg, Complex.neg_re, Complex.neg_im]; ring
    simp_rw [h2] at h
    rw [integral_neg] at h
    linarith
  have hJ2 : ∫ V, J V ^ 2 ∂(haarU ι) = ∫ V, R V ^ 2 ∂(haarU ι) := by
    have hz : 2 * (Complex.I - 1).re + 1 * Complex.normSq (Complex.I - 1) = 0 := by
      norm_num [Complex.normSq_apply]
    have h := linv (⟨_, refl_mem eb 1 heb (Complex.I - 1) hz⟩ : UG ι) (fun V => J V ^ 2)
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    obtain ⟨k1, k2⟩ := actb (Complex.I - 1) hz V
    simp only [hJ, hR, k1, k2]
    have : (1 + (Complex.I - 1) : ℂ) * y V = Complex.I * y V := by ring
    rw [this]; simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hJ3 : 2 * ∫ V, J V ^ 2 ∂(haarU ι) = ∫ V, pp o a V * pp o b V ∂(haarU ι) := by
    simp_rw [← hJR]
    rw [integral_add, ← hJ2]
    · ring
    · exact int_cont (cJ.pow 2)
    · exact int_cont (cR.pow 2)
  -- mixing of rows a and b
  let v : ι → ℂ := Pi.single a 1 + Pi.single b 1
  have hva : v a = 1 := by simp [v, hab]
  have hvb : v b = 1 := by simp [v, hab.symm]
  have hvc : ∀ c, c ≠ a → c ≠ b → v c = 0 := by intro c h1 h2; simp [v, h1, h2]
  have hsumv : ∀ F : ι → ℂ, ∑ c, star (v c) * F c = F a + F b := by
    intro F
    rw [Finset.sum_eq_add a b hab (fun c _ hc => by rw [hvc c hc.1 hc.2]; simp) (by simp) (by simp),
      hva, hvb]; simp
  have hv : star v ⬝ᵥ v = ((2:ℝ) : ℂ) := by
    have := hsumv v
    rw [hva, hvb] at this
    simp only [dotProduct, Pi.star_apply]
    rw [this]; push_cast; norm_num
  have hz : 2 * ((Complex.I - 1) / 2).re + 2 * Complex.normSq ((Complex.I - 1) / 2) = 0 := by
    have : (Complex.I - 1) / 2 = ⟨-1/2, 1/2⟩ := by apply Complex.ext <;> simp <;> norm_num
    rw [this]; norm_num [Complex.normSq_apply]
  have h := linv (⟨_, refl_mem v 2 hv _ hz⟩ : UG ι) (fun V => pp o a V ^ 2)
  have h2 : ∀ V, pp o a ((⟨_, refl_mem v 2 hv _ hz⟩ : UG ι) * V) =
      (pp o a V + pp o b V) / 2 - J V := by
    intro V
    have k : ((1 + ((Complex.I - 1) / 2) • vecMulVec v (star v)) * (V : Matrix ι ι ℂ)) a o =
        x V + (Complex.I - 1) / 2 * (x V + y V) := by
      rw [refl_act, hsumv, hva, mul_one]
    change Complex.normSq (((1 + ((Complex.I - 1) / 2) • vecMulVec v (star v)) *
      (V : Matrix ι ι ℂ)) a o) = _
    have e : (Complex.I - 1) / 2 = ⟨-1/2, 1/2⟩ := by apply Complex.ext <;> simp <;> norm_num
    rw [k, e, ppx, ppy]
    simp only [hJ, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [h2] at h
  have h3 : ∀ V, ((pp o a V + pp o b V) / 2 - J V) ^ 2 = pp o a V ^ 2 / 4 + pp o b V ^ 2 / 4 +
      pp o a V * pp o b V / 2 - (pp o a V + pp o b V) * J V + J V ^ 2 := by intro V; ring
  simp_rw [h3] at h
  rw [integral_add, integral_sub, integral_add, integral_add, hodd, integral_div, integral_div,
    integral_div] at h
  · linarith
  all_goals exact int_cont (by fun_prop)

lemma moments (a b : ι) : ∫ V, pp o a V * pp o b V ∂(haarU ι) =
    (if a = b then 2 else 1) / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1)) := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 < d := by have : Nonempty ι := ⟨o⟩; exact Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  set m : ι → ℝ := fun a => ∫ V, pp o a V ^ 2 ∂(haarU ι) with hm
  set c : ι → ι → ℝ := fun a b => ∫ V, pp o a V * pp o b V ∂(haarU ι) with hc
  have hrel : ∀ a b, a ≠ b → m a = (m a + m b) / 4 + c a b := fun a b h => moment_rel o a b h
  have hsymm : ∀ a b, c a b = c b a := by
    intro a b; simp only [hc]; congr 1; funext V; ring
  have hmm : ∀ a, m a = m o := by
    intro a
    by_cases h : a = o
    · rw [h]
    · have h1 := hrel a o h
      have h2 := hrel o a (Ne.symm h)
      rw [hsymm o a] at h2; linarith
  have hcc : ∀ a b, a ≠ b → c a b = m o / 2 := by
    intro a b h; have := hrel a b h; rw [hmm a, hmm b] at this; linarith
  have hdd : ∀ a, c a a = m o := by
    intro a; rw [← hmm a]; simp only [hc, hm]; congr 1; funext V; ring
  have hrow : ∀ a, ∫ V, pp o a V ∂(haarU ι) = m o * (d + 1) / 2 := by
    intro a
    have : ∀ V, pp o a V = ∑ b, pp o a V * pp o b V := by
      intro V; rw [← Finset.mul_sum, sum_pp, mul_one]
    calc _ = ∫ V, ∑ b, pp o a V * pp o b V ∂(haarU ι) := by congr 1; funext V; exact this V
      _ = ∑ b, c a b := integral_finsetSum _ fun b _ => int_cont ((cont_pp o a).mul (cont_pp o b))
      _ = ∑ b, (m o / 2 + if a = b then m o / 2 else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with h
          · rw [← h, hdd]; ring
          · rw [hcc a b h]; ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp; ring
  have htot : d * (m o * (d + 1) / 2) = 1 := by
    have h1 : ∫ V, ∑ a, pp o a V ∂(haarU ι) = 1 := by simp_rw [sum_pp]; simp
    rw [integral_finsetSum _ fun a _ => int_cont (cont_pp o a)] at h1
    simp_rw [hrow] at h1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1
  have hmo : m o = 2 / (d * (d + 1)) := by
    rw [eq_div_iff (by positivity)]; linarith
  change c a b = _
  split_ifs with h
  · rw [← h, hdd, hmo]
  · rw [hcc a b h, hmo]; ring

lemma moment1 (a : ι) : ∫ V, pp o a V ∂(haarU ι) = 1 / (Fintype.card ι : ℝ) := by
  classical
  have hd0 : (0:ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨o⟩; exact_mod_cast Fintype.card_pos
  have : ∀ V, pp o a V = ∑ b, pp o a V * pp o b V := by
    intro V; rw [← Finset.mul_sum, sum_pp, mul_one]
  calc _ = ∫ V, ∑ b, pp o a V * pp o b V ∂(haarU ι) := by congr 1; funext V; exact this V
    _ = ∑ b, ∫ V, pp o a V * pp o b V ∂(haarU ι) :=
      integral_finsetSum _ fun b _ => int_cont ((cont_pp o a).mul (cont_pp o b))
    _ = ∑ b, ((1:ℝ) + if a = b then 1 else 0) / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [moments]; congr 1; split_ifs <;> norm_num
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp; field_simp

/-- expectation value `⟨u|H|u⟩` in the column `u = V e_o` -/
noncomputable def ev (H : Matrix ι ι ℂ) (V : UG ι) : ℂ := ((V : Matrix ι ι ℂ)ᴴ * H * V) o o

@[fun_prop] lemma cont_ev (H : Matrix ι ι ℂ) : Continuous (ev o H) :=
  ((cont_coe.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul cont_coe).matrix_elem o o

lemma ev_diag (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (V : UG ι) :
    ev o H (hH.eigenvectorUnitary * V) = ((∑ a, hH.eigenvalues a * pp o a V : ℝ) : ℂ) := by
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
  have hu := ucl hH.eigenvectorUnitary
  set Q : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hQ
  have e : (((hH.eigenvectorUnitary * V : UG ι) : Matrix ι ι ℂ)ᴴ * H * ((hH.eigenvectorUnitary * V : UG ι) : Matrix ι ι ℂ)) =
      (V : Matrix ι ι ℂ)ᴴ * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (V : Matrix ι ι ℂ) := by
    have hc : ((hH.eigenvectorUnitary * V : UG ι) : Matrix ι ι ℂ) = Q * V := rfl
    rw [hc, conjTranspose_mul]
    conv_lhs => rw [hs]
    calc _ = (V : Matrix ι ι ℂ)ᴴ * (Qᴴ * Q) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Qᴴ * Q) * (V : Matrix ι ι ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one, Matrix.mul_one]
  unfold ev
  rw [e, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply, Function.comp_apply, pp, ← Complex.mul_conj]
  simp only [Complex.star_def, Complex.coe_algebraMap, RCLike.ofReal]
  ring

lemma ev_real (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (V : UG ι) : ev o H V = ((ev o H V).re : ℂ) := by
  have h := ev_diag o H hH (hH.eigenvectorUnitary⁻¹ * V)
  rw [mul_inv_cancel_left] at h
  rw [h, Complex.ofReal_re]

lemma mean_ev (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    ∫ V, (ev o H V).re ∂(haarU ι) = H.trace.re / Fintype.card ι := by
  rw [← linv hH.eigenvectorUnitary]
  simp_rw [ev_diag o H hH, Complex.ofReal_re]
  rw [integral_finsetSum _ fun a _ => int_cont (F := fun V => hH.eigenvalues a * pp o a V) (continuous_const.mul (cont_pp o a))]
  simp_rw [integral_const_mul, moment1]
  rw [← Finset.sum_mul, hH.trace_eq_sum_eigenvalues]
  simp; ring

lemma nf_eig (H : Matrix ι ι ℂ) (hH : H.IsHermitian) : nf H ^ 2 = ∑ a, hH.eigenvalues a ^ 2 := by
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
  conv_lhs => rw [hs]
  rw [nf_right _ (by rw [conjTranspose_conjTranspose]; exact ucl hH.eigenvectorUnitary),
    nf_left _ (ucl hH.eigenvectorUnitary), nf_diag]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply]
  have : ‖(RCLike.ofReal (hH.eigenvalues a) : ℂ)‖ = |hH.eigenvalues a| := by
    simp
  rw [this, sq_abs]

lemma second_ev (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    ∫ V, (ev o H V).re ^ 2 ∂(haarU ι) = (nf H ^ 2 + H.trace.re ^ 2) /
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 1)) := by
  classical
  rw [← linv hH.eigenvectorUnitary]
  simp_rw [ev_diag o H hH, Complex.ofReal_re]
  have h1 : ∀ V, (∑ a, hH.eigenvalues a * pp o a V) ^ 2 =
      ∑ a, ∑ b, hH.eigenvalues a * hH.eigenvalues b * (pp o a V * pp o b V) := by
    intro V; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h1]
  have hi : ∀ a b, Integrable (fun V => hH.eigenvalues a * hH.eigenvalues b * (pp o a V * pp o b V))
      (haarU ι) := fun a b => int_cont (continuous_const.mul ((cont_pp o a).mul (cont_pp o b)))
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_finsetSum _ fun b _ => hi _ b, integral_const_mul, moments]
  have ht : H.trace.re = ∑ a, hH.eigenvalues a := by rw [hH.trace_eq_sum_eigenvalues]; simp
  rw [nf_eig H hH, ht, sq (∑ a, hH.eigenvalues a), Finset.sum_mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∀ b, hH.eigenvalues a * hH.eigenvalues b * ((if a = b then 2 else 1) /
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))) =
      (hH.eigenvalues a * hH.eigenvalues b + if a = b then hH.eigenvalues a ^ 2 else 0) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 1)) := by
    intro b; split_ifs with h
    · rw [← h]; ring
    · ring
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp; ring

end HConc
end part_C1

section part_D1
open Matrix


namespace LockI11

open MeasureTheory Metric
open scoped NNReal ENNReal ComplexOrder
open Set

section
open scoped MatrixOrder
theorem traceNorm_le_rank {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    WildeQIT.traceNorm M ≤ Real.sqrt (M.rank * (Matrix.trace (Mᴴ * M)).re) := by
  have hQ : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH := hQ.isHermitian
  have h0 : 0 ≤ Mᴴ * M := Matrix.nonneg_iff_posSemidef.mpr hQ
  have hs : CFC.sqrt (Mᴴ * M) = hH.cfc Real.sqrt := by
    rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc, Matrix.IsHermitian.cfc_eq]
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hQ.eigenvalues_nonneg
  have htr : (Matrix.trace (CFC.sqrt (Mᴴ * M))).re = ∑ i, Real.sqrt (hH.eigenvalues i) := by
    rw [hs]
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal]
  have htr2 : (Matrix.trace (Mᴴ * M)).re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  have hrank : (Mᴴ * M).rank = M.rank := Matrix.rank_conjTranspose_mul_self M
  have hr := hH.rank_eq_card_non_zero_eigs
  unfold WildeQIT.traceNorm
  rw [htr]
  rw [htr2, ← hrank, hr]
  set s : Finset n := Finset.univ.filter (fun i => hH.eigenvalues i ≠ 0) with hsdef
  have hcard : (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) = s.card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have h1 : ∑ i, Real.sqrt (hH.eigenvalues i) = ∑ i ∈ s, Real.sqrt (hH.eigenvalues i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : hH.eigenvalues i = 0 := by simpa [hsdef] using hi
    simp [this]
  have h2 : ∑ i, hH.eigenvalues i = ∑ i ∈ s, hH.eigenvalues i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : hH.eigenvalues i = 0 := by simpa [hsdef] using hi
    simp [this]
  rw [h1, h2]
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => Real.sqrt (hH.eigenvalues i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  calc _ ≤ _ := this
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.sq_sqrt (hnn i)]

end
lemma sq_diff_rank_one {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    ∑ a, ∑ a', ‖u a * star (u a') - v a * star (v a')‖ ^ 2 =
      (∑ a, ‖u a‖ ^ 2) ^ 2 + (∑ a, ‖v a‖ ^ 2) ^ 2 - 2 * ‖∑ a, star (u a) * v a‖ ^ 2 := by
  have h1 : ∀ a a', ‖u a * star (u a') - v a * star (v a')‖ ^ 2 =
      ‖u a‖ ^ 2 * ‖u a'‖ ^ 2 + ‖v a‖ ^ 2 * ‖v a'‖ ^ 2
        - 2 * ((u a * star (v a)) * (star (u a') * v a')).re := by
    intro a a'
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_sub]
    simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.normSq_mul, Complex.normSq_conj]
    have : u a * (starRingEnd ℂ) (u a') * ((starRingEnd ℂ) (v a) * v a') =
        u a * (starRingEnd ℂ) (v a) * ((starRingEnd ℂ) (u a') * v a') := by ring
    rw [this]
  simp_rw [h1]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ∑ i, ∑ i_1, (u i * star (v i) * (star (u i_1) * v i_1)).re
      = ‖∑ a, star (u a) * v a‖ ^ 2 := by
    have : ∑ i, ∑ i_1, u i * star (v i) * (star (u i_1) * v i_1)
        = (∑ a, u a * star (v a)) * (∑ a, star (u a) * v a) := by
      rw [Finset.sum_mul_sum]
    have h3 : (∑ a, u a * star (v a)) = star (∑ a, star (u a) * v a) := by
      simp [star_sum]
    have h4 : ∑ i, ∑ i_1, (u i * star (v i) * (star (u i_1) * v i_1)).re
        = (∑ i, ∑ i_1, u i * star (v i) * (star (u i_1) * v i_1)).re := by
      simp [Complex.re_sum]
    rw [h4, this, h3, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [h2]
  ring


lemma trace_re_eq {p q : Type} [Fintype p] [Fintype q] [DecidableEq q] (M : Matrix p q ℂ) :
    (Matrix.trace (Mᴴ * M)).re = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast



theorem finset_card_le_of_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ε : ℝ) (hε : 0 < ε) (t : Finset E) (ht : ∀ x ∈ t, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ε < dist x y) :
    (t.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E := by
  set D := Module.finrank ℝ E
  let μ : Measure E := Measure.addHaar
  have hm0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hmtop : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (↑t : Set E).PairwiseDisjoint (fun x => ball x (ε / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 := hsep x hx y hy hxy
    rw [mem_ball] at hzx hzy
    have := dist_triangle x z y
    rw [dist_comm z x] at hzx
    linarith
  have hsub : (⋃ x ∈ t, ball x (ε / 2)) ⊆ ball 0 (1 + ε / 2) := by
    intro z hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hzx
    have := norm_le_norm_add_norm_sub' z x
    have := ht x hx
    have h3 : ‖z - x‖ = ‖x - z‖ := norm_sub_rev z x
    linarith
  have hunion : μ (⋃ x ∈ t, ball x (ε / 2)) =
      (t.card : ℝ≥0∞) * (ENNReal.ofReal ((ε / 2) ^ D) * μ (ball 0 1)) := by
    rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)]
    simp_rw [Measure.addHaar_ball_of_pos μ _ (by positivity : (0:ℝ) < ε / 2)]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hbig : μ (ball 0 (1 + ε / 2)) = ENNReal.ofReal ((1 + ε / 2) ^ D) * μ (ball 0 1) :=
    Measure.addHaar_ball_of_pos μ _ (by positivity)
  have hle : (t.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ D) * μ (ball 0 1) ≤
      ENNReal.ofReal ((1 + ε / 2) ^ D) * μ (ball 0 1) := by
    rw [mul_assoc, ← hunion, ← hbig]
    exact measure_mono hsub
  rw [mul_comm _ (μ (ball 0 1)), mul_comm _ (μ (ball 0 1)),
    ENNReal.mul_le_mul_iff_right hm0 hmtop] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hpos : (0:ℝ) < (ε / 2) ^ D := by positivity
  rw [← le_div_iff₀ hpos] at hle
  calc (t.card : ℝ) ≤ (1 + ε / 2) ^ D / (ε / 2) ^ D := hle
    _ = ((1 + ε / 2) / (ε / 2)) ^ D := by rw [← div_pow]
    _ = (1 + 2 / ε) ^ D := by
        congr 1
        field_simp
        ring


theorem encard_le_of_separated' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ε : ℝ) (hε : 0 < ε) (C : Set E) (hC : ∀ x ∈ C, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ε < dist x y) :
    C.encard ≤ (Nat.floor ((1 + 2 / ε) ^ Module.finrank ℝ E) : ℕ∞) := by
  set D := Module.finrank ℝ E
  have key : ∀ t : Finset E, ↑t ⊆ C → (t.card : ℝ) ≤ (1 + 2 / ε) ^ D := fun t hts =>
    finset_card_le_of_separated ε hε t (fun x hx => hC x (hts hx))
      (fun x hx y hy hxy => hsep x (hts hx) y (hts hy) hxy)
  have hfin : C.Finite := by
    by_contra hinf
    obtain ⟨t, hts, htc⟩ := (Set.Infinite.exists_subset_card_eq hinf
      (Nat.floor ((1 + 2 / ε) ^ D) + 1))
    have h1 := key t hts
    rw [htc] at h1
    have h2 := Nat.lt_floor_add_one ((1 + 2 / ε) ^ D)
    push_cast at h1
    linarith
  rw [hfin.encard_eq_coe_toFinset_card]
  have := key hfin.toFinset (by simp)
  exact_mod_cast Nat.le_floor this


open DupuisDecoupling.Decoupling DupuisDecoupling.Locking

lemma proj_sub_rank {A : Type} [Fintype A] [DecidableEq A] (ψ φ : A → ℂ) :
    (proj ψ - proj φ).rank ≤ 2 := by
  set X : Matrix A (Fin 2) ℂ := Matrix.of fun a i => ![ψ a, φ a] i
  set Y : Matrix (Fin 2) A ℂ := Matrix.of fun i b => ![star (ψ b), -star (φ b)] i
  have hD : proj ψ - proj φ = X * Y := by
    ext a b
    simp [X, Y, proj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [hD]
  calc (X * Y).rank ≤ X.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width _
    _ = 2 := by simp

lemma vecNorm_sq {A : Type} [Fintype A] (ψ : A → ℂ) :
    vecNorm ψ ^ 2 = ∑ i, Complex.normSq (ψ i) := by
  unfold vecNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))]

lemma key {A : Type} [Fintype A] [DecidableEq A] (ψ φ : A → ℂ) (hψ : IsUnitVec ψ)
    (hφ : IsUnitVec φ) (t : ℝ) (ht : vecNorm (ψ - φ) ≤ t) :
    WildeQIT.traceNorm (proj ψ - proj φ) ≤ 2 * t := by
  have hb := traceNorm_le_rank (proj ψ - proj φ)
  have hr := proj_sub_rank ψ φ
  set c : ℂ := ∑ a, star (ψ a) * φ a with hc
  have htr : (Matrix.trace ((proj ψ - proj φ)ᴴ * (proj ψ - proj φ))).re = 2 - 2 * ‖c‖ ^ 2 := by
    rw [trace_re_eq]
    have : ∀ a b, (proj ψ - proj φ) a b = ψ a * star (ψ b) - φ a * star (φ b) := by
      intro a b; simp [proj, Matrix.vecMulVec_apply]
    simp_rw [this]
    rw [sq_diff_rank_one]
    have e1 : ∑ a, ‖ψ a‖ ^ 2 = 1 := by simp_rw [Complex.sq_norm]; exact hψ
    have e2 : ∑ a, ‖φ a‖ ^ 2 = 1 := by simp_rw [Complex.sq_norm]; exact hφ
    rw [e1, e2]; ring
  have hn : vecNorm (ψ - φ) ^ 2 = 2 - 2 * c.re := by
    rw [vecNorm_sq]
    simp only [Pi.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i, Complex.normSq (ψ i) = 1 := hψ
    have h2 : ∑ i, Complex.normSq (φ i) = 1 := hφ
    rw [h1, h2, ← Finset.mul_sum]
    have : ∑ i, (ψ i * (starRingEnd ℂ) (φ i)).re = c.re := by
      rw [hc, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Complex.conj_re]
      simp [Complex.star_def, mul_comm]
    rw [this]; ring
  have hnn : 0 ≤ vecNorm (ψ - φ) := Real.sqrt_nonneg _
  have hre1 : c.re ≤ 1 := by nlinarith
  have hcs : c.re ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, sq]; exact Complex.re_sq_le_normSq c
  have hrk : ((proj ψ - proj φ).rank : ℝ) ≤ 2 := by exact_mod_cast hr
  have hT : 0 ≤ 2 - 2 * ‖c‖ ^ 2 := by
    rw [← htr, trace_re_eq]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [htr] at hb
  refine hb.trans ?_
  have ht0 : 0 ≤ t := hnn.trans ht
  rw [show 2 * t = Real.sqrt ((2 * t) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have hsq : vecNorm (ψ - φ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hnn ht 2
  have hrk0 : (0:ℝ) ≤ (proj ψ - proj φ).rank := by positivity
  calc ((proj ψ - proj φ).rank : ℝ) * (2 - 2 * ‖c‖ ^ 2) ≤ 2 * (2 - 2 * ‖c‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hrk hT
    _ ≤ (2 * t) ^ 2 := by nlinarith

end LockI11

section netsec
open LockI11 DupuisDecoupling.Locking DupuisDecoupling.Decoupling Metric
open scoped NNReal ENNReal

lemma euc_norm_eq {A : Type} [Fintype A] (x : EuclideanSpace ℂ A) :
    ‖x‖ = vecNorm (fun i => x i) := by
  rw [EuclideanSpace.norm_eq]; unfold vecNorm; simp_rw [Complex.sq_norm]

theorem net_exists {A : Type} [Fintype A] [DecidableEq A] (ε : ℝ)
    (hε : (0 < ε ∧ ε ≤ 1) ∨ (4 ≤ ε ∧ ε ≤ 5)) :
    ∃ 𝔑 : Finset (A → ℂ), IsEpsNet ε (𝔑 : Set (A → ℂ)) ∧
      (𝔑.card : ℝ) ≤ (5 / ε) ^ (2 * Fintype.card A) := by
  rcases hε with ⟨hε0, hε1⟩ | ⟨hε4, hε5⟩
  · -- small ε: maximal separated set on the unit sphere
    let E := EuclideanSpace ℂ A
    let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
    have hδ : (δ : ℝ) = ε / 2 := rfl
    let S : Set E := sphere 0 1
    have hD : Module.finrank ℝ E = 2 * Fintype.card A := by
      rw [finrank_real_of_complex, finrank_euclideanSpace]
    have hsepd : ∀ C : Set E, IsSeparated (δ : ℝ≥0∞) C → ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ε / 2 < dist x y := by
      intro C hC x hx y hy hxy
      have : (δ : ℝ≥0∞) < edist x y := hC hx hy hxy
      rw [edist_dist] at this
      rw [← hδ]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg δ.2).mp (by simpa using this)
    have hpack : packingNumber δ S ≤ (Nat.floor ((1 + 2 / (ε / 2)) ^ Module.finrank ℝ E) : ℕ∞) := by
      simp only [Metric.packingNumber, iSup_le_iff]
      intro C hCS hC
      apply encard_le_of_separated' (ε / 2) (by positivity) C
      · intro x hx
        have := hCS hx
        simp [S] at this
        exact this.le
      · exact hsepd C hC
    have htop : packingNumber δ S ≠ ⊤ := by
      intro h; rw [h] at hpack; simp at hpack
    set Cs := maximalSeparatedSet δ S with hCs
    have hfin : Cs.Finite := by
      rw [← Set.encard_ne_top_iff, hCs, encard_maximalSeparatedSet htop]; exact htop
    have hcov := isCover_maximalSeparatedSet htop
    have hsub : Cs ⊆ S := maximalSeparatedSet_subset
    have hsep : IsSeparated (δ : ℝ≥0∞) Cs := isSeparated_maximalSeparatedSet
    refine ⟨hfin.toFinset.image (fun x : E => fun i => x i), ⟨?_, ?_⟩, ?_⟩
    · intro φ hφ
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset] at hφ
      obtain ⟨x, hx, rfl⟩ := hφ
      have h1 : ‖x‖ = 1 := by simpa [S] using hsub hx
      rw [euc_norm_eq] at h1
      have h2 := vecNorm_sq (fun i => x i)
      rw [h1] at h2
      unfold IsUnitVec; linarith
    · intro ψ hψ
      let x : E := WithLp.toLp 2 ψ
      have hxS : x ∈ S := by
        have : ‖x‖ = 1 := by
          rw [euc_norm_eq]; unfold vecNorm
          have : (∑ i, Complex.normSq (x i)) = 1 := hψ
          rw [this, Real.sqrt_one]
        simpa [S] using this
      obtain ⟨y, hy, hxy⟩ := hcov hxS
      have hd : dist x y ≤ ε / 2 := by
        have : edist x y ≤ (δ : ℝ≥0∞) := hxy
        rw [edist_dist] at this
        rw [← hδ]
        exact (ENNReal.ofReal_le_ofReal_iff δ.2).mp (by simpa using this)
      have hv : vecNorm (ψ - fun i => y i) ≤ ε / 2 := by
        rw [dist_eq_norm, euc_norm_eq] at hd
        exact hd
      have hyu : IsUnitVec (fun i => y i) := by
        have h1 : ‖y‖ = 1 := by simpa [S] using hsub hy
        rw [euc_norm_eq] at h1
        have h2 := vecNorm_sq (fun i => y i)
        rw [h1] at h2
        unfold IsUnitVec; linarith
      refine ⟨fun i => y i, ?_, hv, ?_⟩
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact ⟨y, hy, rfl⟩
      · have := key ψ (fun i => y i) hψ hyu (ε / 2) hv
        linarith
    · calc ((hfin.toFinset.image (fun x : E => fun i => x i)).card : ℝ)
          ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ ≤ (1 + 2 / (ε / 2)) ^ Module.finrank ℝ E := by
          apply finset_card_le_of_separated (ε / 2) (by positivity)
          · intro x hx
            have := hsub (by simpa using hx)
            simp [S] at this
            exact this.le
          · intro x hx y hy hxy
            exact hsepd Cs hsep x (by simpa using hx) y (by simpa using hy) hxy
        _ ≤ (5 / ε) ^ (2 * Fintype.card A) := by
          rw [hD]
          apply pow_le_pow_left₀ (by positivity)
          have : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
          have e1 : (2:ℝ) / (ε / 2) = 4 * (1 / ε) := by field_simp; ring
          have e2 : (5:ℝ) / ε = 5 * (1 / ε) := by ring
          rw [e1, e2]; linarith
  · have hε0 : 0 < ε := by linarith
    have hpow : (1:ℝ) ≤ (5 / ε) ^ (2 * Fintype.card A) := by
      apply one_le_pow₀
      rw [le_div_iff₀ hε0]; linarith
    by_cases hA : Nonempty A
    · obtain ⟨a⟩ := hA
      let e : A → ℂ := Pi.single a 1
      have heu : IsUnitVec e := by
        unfold IsUnitVec
        rw [Finset.sum_eq_single a]
        · simp [e]
        · intro b _ hb; simp [e, hb]
        · simp
      refine ⟨{e}, ⟨?_, ?_⟩, ?_⟩
      · intro φ hφ
        simp at hφ; rw [hφ]; exact heu
      · intro ψ hψ
        have hv : vecNorm (ψ - e) ≤ 2 := by
          have h := norm_sub_le (WithLp.toLp 2 ψ : EuclideanSpace ℂ A) (WithLp.toLp 2 e)
          rw [euc_norm_eq, euc_norm_eq, euc_norm_eq] at h
          have hu : ∀ f : A → ℂ, IsUnitVec f → vecNorm f = 1 := by
            intro f hf; unfold vecNorm; rw [hf, Real.sqrt_one]
          have h1 := hu ψ hψ
          have h2 := hu e heu
          simp only [PiLp.sub_apply, PiLp.toLp_apply] at h
          have h3 : vecNorm (ψ - e) = vecNorm (fun i => ψ i - e i) := rfl
          rw [h3]
          have h1' : vecNorm (fun i => ψ i) = 1 := h1
          have h2' : vecNorm (fun i => e i) = 1 := h2
          linarith
        refine ⟨e, by simp, by linarith, ?_⟩
        have := key ψ e hψ heu 2 hv
        linarith
      · simpa using hpow
    · refine ⟨∅, ⟨by simp, ?_⟩, by simp; linarith⟩
      intro ψ hψ
      exfalso
      haveI : IsEmpty A := not_nonempty_iff.mp hA
      unfold IsUnitVec at hψ
      simp at hψ

lemma single_net {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    IsUnitVec (Pi.single a 1 : A → ℂ) ∧ IsEpsNet 5 (({(Pi.single a 1 : A → ℂ)} : Finset (A → ℂ)) : Set (A → ℂ)) ∧
      ∀ ψ : A → ℂ, IsUnitVec ψ → WildeQIT.traceNorm (proj ψ - proj (Pi.single a 1)) ≤ 5 := by
  let e : A → ℂ := Pi.single a 1
  have heu : IsUnitVec e := by
    unfold IsUnitVec
    rw [Finset.sum_eq_single a]
    · simp [e]
    · intro b _ hb; simp [e, hb]
    · simp
  have hv : ∀ ψ : A → ℂ, IsUnitVec ψ → vecNorm (ψ - e) ≤ 2 := by
    intro ψ hψ
    have h := norm_sub_le (WithLp.toLp 2 ψ : EuclideanSpace ℂ A) (WithLp.toLp 2 e)
    rw [euc_norm_eq, euc_norm_eq, euc_norm_eq] at h
    have hu : ∀ f : A → ℂ, IsUnitVec f → vecNorm f = 1 := by
      intro f hf; unfold vecNorm; rw [hf, Real.sqrt_one]
    have h1 := hu ψ hψ
    have h2 := hu e heu
    simp only [PiLp.sub_apply, PiLp.toLp_apply] at h
    have h3 : vecNorm (ψ - e) = vecNorm (fun i => ψ i - e i) := rfl
    rw [h3]
    have h1' : vecNorm (fun i => ψ i) = 1 := h1
    have h2' : vecNorm (fun i => e i) = 1 := h2
    linarith
  have ht : ∀ ψ : A → ℂ, IsUnitVec ψ → WildeQIT.traceNorm (proj ψ - proj e) ≤ 5 := by
    intro ψ hψ
    have := key ψ e hψ heu 2 (hv ψ hψ)
    linarith
  refine ⟨heu, ⟨?_, ?_⟩, ht⟩
  · intro φ hφ
    simp at hφ; rw [hφ]; exact heu
  · intro ψ hψ
    exact ⟨e, by simp [e], by linarith [hv ψ hψ], ht ψ hψ⟩
end netsec
end part_D1

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker ENNReal


section S64
open DupuisDecoupling.Locking DupuisDecoupling.Decoupling HConc QAdvFew.PoQOracle.Supplement LockAux

lemma s64_iso {ι : Type} [Fintype ι] [DecidableEq ι] (B : UG ι) (v : ι → ℂ) :
    ∑ a, Complex.normSq (((B : Matrix ι ι ℂ) *ᵥ v) a) = ∑ a, Complex.normSq (v a) := by
  have e : ∀ w : ι → ℂ, star w ⬝ᵥ w = ((∑ a, Complex.normSq (w a) : ℝ) : ℂ) := by
    intro w; simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  have h : ((∑ a, Complex.normSq (((B : Matrix ι ι ℂ) *ᵥ v) a) : ℝ) : ℂ) =
      ((∑ a, Complex.normSq (v a) : ℝ) : ℂ) := by
    rw [← e, ← e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ucl, one_mulVec]
  exact_mod_cast h

lemma s64_trans {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι) (v : ι → ℂ) (hv : IsUnitVec v) :
    ∃ B : UG ι, ∀ a, (B : Matrix ι ι ℂ) a o = v a := by
  have hn : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ = 1 := by
    rw [euc_norm_eq]
    change Real.sqrt _ = 1
    rw [Real.sqrt_eq_one]; exact hv
  let w : ι → EuclideanSpace ℂ ι := fun _ => WithLp.toLp 2 v
  have ho : Orthonormal ℂ (Set.restrict ({o} : Set ι) w) := by
    constructor
    · intro i; exact hn
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hu : (Matrix.of fun a i => (b i) a) ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have := b.inner_eq_ite i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← this, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.star_apply, mul_comm]
  refine ⟨⟨_, hu⟩, fun a => ?_⟩
  change (b o) a = v a
  rw [hb o rfl]

/-- a spherical cap of radius `1/2` has probability at least `5^{-2d}` -/
lemma cap_prob {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι) :
    1 ≤ (5:ℝ) ^ (2 * Fintype.card ι) * (haarU ι).real
      {U | ∑ a, Complex.normSq ((U : Matrix ι ι ℂ) a o - (1 : Matrix ι ι ℂ) a o) ≤ 1 / 4} := by
  obtain ⟨𝔑, h𝔑, hcard⟩ := net_exists (A := ι) 1 (Or.inl ⟨one_pos, le_rfl⟩)
  rw [div_one] at hcard
  set S : (ι → ℂ) → Set (UG ι) := fun φ =>
    {U | ∑ a, Complex.normSq ((U : Matrix ι ι ℂ) a o - φ a) ≤ 1 / 4} with hS
  set p0 := (haarU ι).real (S fun a => (1 : Matrix ι ι ℂ) a o) with hp0
  have hcov : (Set.univ : Set (UG ι)) ⊆ ⋃ φ ∈ 𝔑, S φ := by
    intro U _
    have hu : IsUnitVec fun a => (U : Matrix ι ι ℂ) a o := sum_pp o U
    obtain ⟨φ, hφ, hv, -⟩ := h𝔑.2 _ hu
    refine Set.mem_iUnion₂.mpr ⟨φ, hφ, ?_⟩
    have h1 := LockI11.vecNorm_sq ((fun a => (U : Matrix ι ι ℂ) a o) - φ)
    have h2 : vecNorm ((fun a => (U : Matrix ι ι ℂ) a o) - φ) ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
    rw [h1] at h2
    change ∑ a, Complex.normSq ((U : Matrix ι ι ℂ) a o - φ a) ≤ 1 / 4
    refine le_trans (le_of_eq rfl) (h2.trans (by norm_num))
  have heq : ∀ φ ∈ 𝔑, (haarU ι).real (S φ) = p0 := by
    intro φ hφ
    obtain ⟨B, hB⟩ := s64_trans o φ (h𝔑.1 φ hφ)
    have h1 : (fun V : UG ι => B * V) ⁻¹' S φ = S fun a => (1 : Matrix ι ι ℂ) a o := by
      ext V
      have h2 : ∀ a, ((B * V : UG ι) : Matrix ι ι ℂ) a o - φ a =
          ((B : Matrix ι ι ℂ) *ᵥ fun b => (V : Matrix ι ι ℂ) b o - (1 : Matrix ι ι ℂ) b o) a := by
        intro a
        rw [← hB a]
        have h3 : (B : Matrix ι ι ℂ) a o = ((B : Matrix ι ι ℂ) * (1 : Matrix ι ι ℂ)) a o := by rw [Matrix.mul_one]
        rw [h3]
        change ((B : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)) a o - _ = _
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
        simp only [mulVec, dotProduct, mul_sub]
      change ∑ a, Complex.normSq (((B * V : UG ι) : Matrix ι ι ℂ) a o - φ a) ≤ 1 / 4 ↔ _
      simp_rw [h2]
      rw [s64_iso]; rfl
    have h4 := measure_preimage_mul (haarU ι) B (S φ)
    rw [h1] at h4
    rw [hp0, measureReal_def, measureReal_def, h4]
  have h1 : (1:ℝ) ≤ ∑ φ ∈ 𝔑, (haarU ι).real (S φ) := by
    have h2 : (haarU ι).real Set.univ ≤ (haarU ι).real (⋃ φ ∈ 𝔑, S φ) :=
      measureReal_mono hcov (measure_ne_top _ _)
    rw [probReal_univ] at h2
    exact h2.trans (measureReal_biUnion_finset_le _ _)
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)
end S64

section S64b
open DupuisDecoupling.Locking DupuisDecoupling.Decoupling HConc QAdvFew.PoQOracle.Supplement LockAux

lemma s64_proj {A : Type} [Fintype A] [DecidableEq A] (i : A) :
    proj (Pi.single i 1 : A → ℂ) = Matrix.single i i 1 := by
  ext a b
  simp only [proj, vecMulVec_apply, Pi.star_apply, Pi.single_apply, single_apply]
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

lemma s64_dev {c : ℕ} (hc : 0 < c) (i : Fin c) (U : UG (Fin c × Fin 1)) :
    (c:ℝ) * Complex.normSq ((U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) (i, 0) (i, 0)) - 1 ≤
      lockingDeviation (fun _ : Fin 1 => (Pi.single (i, 0) 1 : Fin c × Fin 1 → ℂ))
        (U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ)
        (quasiWeights (fun _ : Fin c => (Pi.single i 1 : Fin c → ℂ))) := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hcc : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hu := (single_net (A := Fin c × Fin 1) (i, 0)).1
  rw [dev_locking _ (fun _ => hu) _ U.2]
  set Y := (U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) * proj (Pi.single (i, 0) 1) *
    (U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ)ᴴ with hY
  set p := Complex.normSq ((U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) (i, 0) (i, 0)) with hp
  have h1 : proj (Pi.single i 1 : Fin c → ℂ) = Matrix.single i i 1 := s64_proj i
  have h2 : ∀ x : Fin c, quasiWeights (fun _ : Fin c => (Pi.single i 1 : Fin c → ℂ)) x =
      Matrix.single i i 1 := by
    intro x
    unfold quasiWeights
    rw [Fintype.card_fin, div_self hcc, one_smul, h1]
  have h3 : (Matrix.single i i (1:ℂ) * QFairEx.ptraceRight Y).trace = (p : ℂ) := by
    rw [trace_single_mul]
    simp only [QFairEx.ptraceRight, of_apply, Finset.univ_unique, Finset.sum_singleton, one_mul, one_smul]
    have h4 : proj (Pi.single (i, 0) 1 : Fin c × Fin 1 → ℂ) = Matrix.single (i, 0) (i, 0) 1 := s64_proj (i, 0)
    rw [hY, h4, hp, ← Complex.mul_conj]
    change ((U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) *
      (Matrix.single (i, 0) (i, 0) (1:ℂ) : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) *
      (U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ)ᴴ) (i, 0) (i, 0) = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (i, 0)]
    · rw [mul_single_apply_same, conjTranspose_apply]; simp
    · intro b _ hb
      rw [mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
    · simp
  simp_rw [h2, h3]
  rw [trace_single_eq_same]
  simp only [Fintype.card_fin, Finset.univ_unique, Finset.sum_singleton, Finset.sum_const,
    Finset.card_univ, Finset.card_singleton, nsmul_eq_mul, Nat.cast_one, inv_one, one_mul, mul_one]
  have h5 : p - (c:ℝ)⁻¹ ≤ ‖(p : ℂ) - (c:ℂ)⁻¹‖ := by
    have : (p : ℂ) - (c:ℂ)⁻¹ = ((p - (c:ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real]; exact le_abs_self _
  calc _ = (c:ℝ) * (p - (c:ℝ)⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hc0.le

theorem s64_false (c : ℕ) (hc : c = 1600)
    (h : haarU (Fin c × Fin 1)
        {U | ∃ q : Fin c → Fin c → ℂ, (∀ x, q x ∈ ({(Pi.single ⟨0, by omega⟩ 1 : Fin c → ℂ)} : Finset (Fin c → ℂ))) ∧
          IsEpsCloseToQuasi 5 1 q ∧
          (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 1 - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card (Fin 1)))
              + 2 * 5 + 388 ≤ lockingDeviation (fun _ : Fin 1 => (Pi.single (⟨0, by omega⟩, 0) 1 : Fin c × Fin 1 → ℂ))
                (U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) (quasiWeights q)}
      ≤ ENNReal.ofReal (2 * Real.exp (2 * c * Real.log (5 / 5) * Fintype.card (Fin c) -
          (Fintype.card (Fin 1) : ℝ) ^ 2 * 388 ^ 2 / (16 * 1 ^ 2)))) : False := by
  have hc0 : 0 < c := by omega
  have hcr : (c:ℝ) = 1600 := by exact_mod_cast hc
  have hcc : (c:ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  set i : Fin c := ⟨0, by omega⟩ with hi
  have hquasi : IsEpsCloseToQuasi 5 1 (fun _ : Fin c => (Pi.single i 1 : Fin c → ℂ)) := by
    refine ⟨fun x => Pi.single x 1, ⟨fun x => (single_net x).1, ?_⟩, fun x =>
      (single_net i).2.2 _ (single_net x).1⟩
    have h1 : ∑ x : Fin c, proj (Pi.single x 1 : Fin c → ℂ) = 1 := by
      ext a b
      simp only [Matrix.sum_apply, proj, vecMulVec_apply, Pi.star_apply, Pi.single_apply, one_apply]
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, Ne.symm hab]
    rw [h1, Fintype.card_fin, div_self hcc]
    simp only [Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  have hcap := cap_prob (ι := Fin c × Fin 1) (i, 0)
  have hsub : {U : UG (Fin c × Fin 1) | ∑ a, Complex.normSq ((U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) a (i, 0) -
      (1 : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) a (i, 0)) ≤ 1 / 4} ⊆
      {U | ∃ q : Fin c → Fin c → ℂ, (∀ x, q x ∈ ({(Pi.single i 1 : Fin c → ℂ)} : Finset (Fin c → ℂ))) ∧
          IsEpsCloseToQuasi 5 1 q ∧
          (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 1 - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card (Fin 1)))
              + 2 * 5 + 388 ≤ lockingDeviation (fun _ : Fin 1 => (Pi.single (i, 0) 1 : Fin c × Fin 1 → ℂ))
                (U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) (quasiWeights q)} := by
    intro U hU
    refine ⟨fun _ => Pi.single i 1, fun x => by simp, hquasi, ?_⟩
    have h0 : (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 1 - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card (Fin 1)))
        + 2 * 5 + 388 = 399 := by
      simp only [Fintype.card_fin, Nat.cast_one, Real.logb_one, mul_zero, sub_zero, Real.rpow_zero]
      norm_num
    rw [h0]
    refine le_trans ?_ (s64_dev hc0 i U)
    set u := (U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) (i, 0) (i, 0) with hu
    have h1 : Complex.normSq (u - 1) ≤ 1 / 4 := by
      have h2 := Finset.single_le_sum (f := fun a => Complex.normSq ((U : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) a (i, 0) -
        (1 : Matrix (Fin c × Fin 1) (Fin c × Fin 1) ℂ) a (i, 0)))
        (fun a _ => Complex.normSq_nonneg _) (Finset.mem_univ (i, 0))
      simp only [one_apply_eq] at h2
      exact h2.trans hU
    have h3 : 1 / 4 ≤ Complex.normSq u := by
      rw [← Complex.sq_norm] at h1 ⊢
      have h4 : ‖u - 1‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (u - 1)]
      have h5 : ‖(1:ℂ)‖ ≤ ‖u‖ + ‖u - 1‖ := by
        have : (1:ℂ) = u - (u - 1) := by ring
        calc ‖(1:ℂ)‖ = ‖u - (u - 1)‖ := by rw [← this]
          _ ≤ _ := norm_sub_le _ _
      rw [norm_one] at h5
      nlinarith [norm_nonneg u]
    rw [hcr]; linarith
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans h)
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  have h3 : 2 * Real.exp (2 * c * Real.log (5 / 5) * Fintype.card (Fin c) -
          (Fintype.card (Fin 1) : ℝ) ^ 2 * 388 ^ 2 / (16 * 1 ^ 2)) ≤ Real.exp (-9400) := by
    have e1 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
    have e2 : 2 * c * Real.log (5 / 5) * Fintype.card (Fin c) -
          (Fintype.card (Fin 1) : ℝ) ^ 2 * 388 ^ 2 / (16 * 1 ^ 2) = -9409 := by
      rw [div_self (by norm_num), Real.log_one, Fintype.card_fin, Fintype.card_fin]; norm_num
    rw [e2]
    calc _ ≤ Real.exp 1 * Real.exp (-9409) := mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
      _ = Real.exp (1 + -9409) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)
  have h4 : (5:ℝ) ^ (2 * Fintype.card (Fin c × Fin 1)) ≤ Real.exp 6400 := by
    have e1 : (5:ℝ) ≤ Real.exp 2 := by
      have h := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)
      linarith
    have e2 : 2 * Fintype.card (Fin c × Fin 1) = 3200 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hc]
    rw [e2]
    calc _ ≤ Real.exp 2 ^ 3200 := pow_le_pow_left₀ (by norm_num) e1 _
      _ = Real.exp ((3200:ℕ) * 2) := (Real.exp_nat_mul _ _).symm
      _ = _ := by congr 1; norm_num
  have h5 : (1:ℝ) ≤ Real.exp 6400 * Real.exp (-9400) :=
    hcap.trans (mul_le_mul h4 (h2.trans h3) measureReal_nonneg (Real.exp_pos _).le)
  rw [← Real.exp_add] at h5
  have h6 : Real.exp (6400 + -9400) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  linarith
end S64b

open DupuisDecoupling.Locking in
theorem solution : ¬ (∀ {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ψ : μ → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    (n : ℕ) (k ε r : ℝ) (hε : 0 < ε) (hr : 0 ≤ r)
    (𝔑 : Finset (C → ℂ)) (h𝔑 : IsEpsNet ε (𝔑 : Set (C → ℂ)))
    (h𝔑card : (𝔑.card : ℝ) ≤ (5 / ε) ^ (2 * Fintype.card C)),
    QAdvFew.PoQOracle.Supplement.haarU (C × K)
        {U | ∃ q : Fin n → C → ℂ, (∀ x, q x ∈ 𝔑) ∧ IsEpsCloseToQuasi ε k q ∧
          (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 k - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card K))
              + 2 * ε + r ≤ lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights q)}
      ≤ ENNReal.ofReal (2 * Real.exp (2 * n * Real.log (5 / ε) * Fintype.card C -
          (Fintype.card μ : ℝ) ^ 2 * r ^ 2 / (16 * k ^ 2))) ∧
    (2 * n * Real.log (5 / ε) * Fintype.card C - (Fintype.card μ : ℝ) ^ 2 * r ^ 2 / (16 * k ^ 2)
        < -Real.log 2 →
      ∃ U : Matrix.unitaryGroup (C × K) ℂ, ∀ q : Fin n → C → ℂ, (∀ x, q x ∈ 𝔑) →
        IsEpsCloseToQuasi ε k q →
          lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights q) <
            (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 k - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card K))
              + 2 * ε + r)) := by
  intro H
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 1600 := ⟨_, rfl⟩
  have hi : 0 < c := by omega
  have h := (H (μ := Fin 1) (C := Fin c) (K := Fin 1)
    (fun _ => (Pi.single (⟨0, hi⟩, 0) 1 : Fin c × Fin 1 → ℂ)) (fun i j => by
      rw [if_pos (Subsingleton.elim i j), Finset.sum_eq_single (⟨0, hi⟩, 0)
        (fun b _ hb => by
          change star ((Pi.single (⟨0, hi⟩, 0) 1 : Fin c × Fin 1 → ℂ) b) *
            (Pi.single (⟨0, hi⟩, 0) 1 : Fin c × Fin 1 → ℂ) b = 0
          rw [Pi.single_eq_of_ne hb]; simp) (by simp)]
      simp)
    c 1 5 388 (by norm_num) (by norm_num) {(Pi.single ⟨0, hi⟩ 1 : Fin c → ℂ)}
    (single_net _).2.1 (by simp)).1
  exact s64_false c hc h
