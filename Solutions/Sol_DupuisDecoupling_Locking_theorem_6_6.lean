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

section part_C2
open Matrix MeasureTheory


namespace HConc
open QAdvFew.PoQOracle.Supplement

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### One-parameter unitary groups `e^{itK}` -/
section EU
variable (K : Matrix ι ι ℂ) (hK : K.IsHermitian)

lemma phase_mem (f : ι → ℂ) (hf : ∀ i, f i * star (f i) = 1) :
    diagonal f ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact hf i

lemma exp_phase (x : ℝ) : Complex.exp (Complex.I * x) * star (Complex.exp (Complex.I * x)) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
    Complex.norm_exp_ofReal_mul_I]; norm_num

noncomputable def EU (t : ℝ) : UG ι :=
  hK.eigenvectorUnitary * ⟨diagonal fun a => Complex.exp (Complex.I * ((t * hK.eigenvalues a : ℝ) : ℂ)),
    phase_mem _ fun _ => exp_phase _⟩ * hK.eigenvectorUnitary⁻¹

lemma conj_diag_nf (Q : UG ι) (f : ι → ℂ) :
    nf ((Q : Matrix ι ι ℂ) * diagonal f * (Q : Matrix ι ι ℂ)ᴴ) ^ 2 = ∑ a, ‖f a‖ ^ 2 := by
  rw [nf_right _ (by rw [conjTranspose_conjTranspose]; exact ucl Q), nf_left _ (ucl Q), nf_diag]

lemma K_diag : K = (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
    diagonal (fun a => (hK.eigenvalues a : ℂ)) * (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have hs := hK.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
  exact hs

lemma EU_coe (t : ℝ) : ((EU K hK t : UG ι) : Matrix ι ι ℂ) = (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
    diagonal (fun a => Complex.exp (Complex.I * ((t * hK.eigenvalues a : ℝ) : ℂ))) *
      (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := rfl

lemma one_diag (Q : UG ι) : (1 : Matrix ι ι ℂ) =
    (Q : Matrix ι ι ℂ) * diagonal (fun _ => (1:ℂ)) * (Q : Matrix ι ι ℂ)ᴴ := by
  rw [show diagonal (fun _ : ι => (1:ℂ)) = 1 from diagonal_one, Matrix.mul_one, ucr]

lemma EU_sub_one (t : ℝ) : nf ((EU K hK t : Matrix ι ι ℂ) - 1) ≤ |t| * nf K := by
  set Q := hK.eigenvectorUnitary
  have h : (EU K hK t : Matrix ι ι ℂ) - 1 = (Q : Matrix ι ι ℂ) *
      diagonal (fun a => Complex.exp (Complex.I * ((t * hK.eigenvalues a : ℝ) : ℂ)) - 1) *
        (Q : Matrix ι ι ℂ)ᴴ := by
    conv_lhs => rw [one_diag Q, EU_coe]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (abs_nonneg _) (nf_nonneg _)) |>.2
  rw [h, conj_diag_nf, mul_pow, nf_eig K hK, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * hK.eigenvalues a)
  rw [Real.norm_eq_abs, abs_mul] at this
  calc _ ≤ (|t| * |hK.eigenvalues a|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := by rw [mul_pow, sq_abs (hK.eigenvalues a)]

lemma exp_rem (x : ℝ) : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ 2 * x ^ 2 := by
  by_cases h : |x| ≤ 1
  · have h1 : ‖Complex.I * (x:ℂ)‖ = |x| := by simp
    have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * x) (by rw [h1]; exact h)
    rw [h1, sq_abs] at this
    nlinarith [sq_nonneg x]
  · push Not at h
    have h1 : ‖Complex.I * (x:ℂ)‖ = |x| := by simp
    have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    rw [Real.norm_eq_abs] at h2
    have := norm_sub_le (Complex.exp (Complex.I * x) - 1) (Complex.I * x)
    have h3 : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    linarith

lemma EU_rem (t : ℝ) : nf ((EU K hK t : Matrix ι ι ℂ) - 1 - (Complex.I * t) • K) ≤
    2 * t ^ 2 * nf K ^ 2 := by
  set Q := hK.eigenvectorUnitary
  have h : (EU K hK t : Matrix ι ι ℂ) - 1 - (Complex.I * t) • K = (Q : Matrix ι ι ℂ) *
      diagonal (fun a => Complex.exp (Complex.I * ((t * hK.eigenvalues a : ℝ) : ℂ)) - 1 -
        Complex.I * ((t * hK.eigenvalues a : ℝ) : ℂ)) * (Q : Matrix ι ι ℂ)ᴴ := by
    have h2 : (Complex.I * t) • K = (Q : Matrix ι ι ℂ) *
        diagonal (fun a => Complex.I * ((t * hK.eigenvalues a : ℝ) : ℂ)) * (Q : Matrix ι ι ℂ)ᴴ := by
      have : diagonal (fun a => Complex.I * ((t * hK.eigenvalues a : ℝ) : ℂ)) =
          (Complex.I * t) • diagonal (fun a => (hK.eigenvalues a : ℂ)) := by
        rw [← diagonal_smul]; congr 1; funext a; simp; ring
      rw [this, Matrix.mul_smul, Matrix.smul_mul]
      conv_lhs => rw [K_diag K hK]
    rw [h2, EU_coe]
    conv_lhs => rw [one_diag Q]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h, conj_diag_nf]
  have h3 : ∑ a, (hK.eigenvalues a ^ 2) ^ 2 ≤ (∑ a, hK.eigenvalues a ^ 2) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => sq_nonneg _
  calc _ ≤ ∑ a, (2 * t ^ 2) ^ 2 * (hK.eigenvalues a ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have := exp_rem (t * hK.eigenvalues a)
        calc _ ≤ (2 * (t * hK.eigenvalues a) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
          _ = _ := by ring
    _ ≤ _ := by
        rw [← Finset.mul_sum, mul_pow (2 * t ^ 2) (nf K ^ 2) 2, nf_eig K hK]
        exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
end EU

/-! ### The random rotation `ξ = V D V⁻¹` -/
section xi
variable (o : ι) (w : ℂ) (hw : w * star w = 1)

noncomputable def D0 : UG ι := ⟨diagonal fun i => if i = o then w else 1, phase_mem _ fun i => by
  split_ifs
  · exact hw
  · simp⟩

noncomputable def xi (V : UG ι) : UG ι := V * D0 o w hw * V⁻¹

noncomputable def PP (V : UG ι) : Matrix ι ι ℂ :=
  (V : Matrix ι ι ℂ) * Matrix.single o o 1 * (V : Matrix ι ι ℂ)ᴴ

lemma xi_coe (V : UG ι) : ((xi o w hw V : UG ι) : Matrix ι ι ℂ) = 1 + (w - 1) • PP o V := by
  have h : (xi o w hw V : Matrix ι ι ℂ) = (V : Matrix ι ι ℂ) *
      (diagonal fun i => if i = o then w else 1) * (V : Matrix ι ι ℂ)ᴴ := rfl
  have h2 : (diagonal fun i => if i = o then w else 1) = (1 : Matrix ι ι ℂ) + (w - 1) • Matrix.single o o 1 := by
    ext i j
    simp only [diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
    by_cases h1 : i = j
    · subst h1
      by_cases h3 : i = o
      · simp [h3]
      · simp [h3, Ne.symm h3]
    · by_cases h3 : o = i
      · subst h3; simp [h1]
      · simp [h1, h3]
  rw [h, h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ucr, Matrix.mul_smul, Matrix.smul_mul]
  rfl

lemma cont_xi : Continuous (xi o w hw : UG ι → UG ι) :=
  (continuous_id.mul continuous_const).mul continuous_inv

lemma xi_conj (A V : UG ι) : xi o w hw (A * V) = A * xi o w hw V * A⁻¹ := by
  unfold xi; group

lemma tr_PP (H : Matrix ι ι ℂ) (V : UG ι) : (PP o V * H).trace = ev o H V := by
  unfold PP ev
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, trace_single_mul]
  simp [Matrix.mul_assoc]

lemma PP_idem (V : UG ι) : PP o V * PP o V = PP o V := by
  unfold PP
  calc _ = (V : Matrix ι ι ℂ) * Matrix.single o o 1 * ((V : Matrix ι ι ℂ)ᴴ * (V : Matrix ι ι ℂ)) * Matrix.single o o 1 *
        (V : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [ucl, Matrix.mul_one, Matrix.mul_assoc (V : Matrix ι ι ℂ), single_mul_single_same, mul_one]

lemma PP_herm (V : UG ι) : (PP o V)ᴴ = PP o V := by
  unfold PP
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_single,
    star_one, Matrix.mul_assoc]

lemma PP_mid (H : Matrix ι ι ℂ) (V : UG ι) : PP o V * H * PP o V = ev o H V • PP o V := by
  have h : ∀ X : Matrix ι ι ℂ, Matrix.single o o (1:ℂ) * X * Matrix.single o o 1 =
      X o o • Matrix.single o o 1 := by
    intro X
    ext i j
    rw [Matrix.smul_apply, single_mul_mul_single]
    simp only [single_apply, smul_eq_mul]
    split_ifs <;> simp
  unfold PP ev
  calc _ = (V : Matrix ι ι ℂ) * (Matrix.single o o 1 * ((V : Matrix ι ι ℂ)ᴴ * H * (V : Matrix ι ι ℂ)) * Matrix.single o o 1) *
        (V : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul]

lemma comm_nf (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (V : UG ι) :
    nf (H * PP o V - PP o V * H) ^ 2 = 2 * (ev o (H * H) V).re - 2 * (ev o H V).re ^ 2 := by
  have h := nf_tr (H * PP o V - PP o V * H)
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, PP_herm, hH.eq] at h
  set P := PP o V with hP
  have t1 : (P * H * (H * P)).trace = ev o (H * H) V := by
    rw [← tr_PP, ← hP, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hP, PP_idem, Matrix.mul_assoc]
  have t2 : (P * H * (P * H)).trace = ev o H V * ev o H V := by
    rw [← Matrix.mul_assoc, hP, PP_mid, Matrix.smul_mul, trace_smul, tr_PP, smul_eq_mul]
  have t3 : (H * P * (H * P)).trace = ev o H V * ev o H V := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [show P * (H * P) * H = P * H * (P * H) by simp only [Matrix.mul_assoc], t2]
  have t4 : (H * P * (P * H)).trace = ev o (H * H) V := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc H, hP, PP_idem, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, tr_PP]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, t1, t2, t3, t4] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, ev_real o H hH V] at h2
  simp only [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h2
  linarith

lemma parallelogram (A B : Matrix ι ι ℂ) : nf (A + B) ^ 2 + nf (A - B) ^ 2 = 2 * nf A ^ 2 + 2 * nf B ^ 2 := by
  simp only [nf_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := parallelogram_law_with_norm ℝ (A i j) (B i j)
  simp only [Matrix.add_apply, Matrix.sub_apply]
  nlinarith

lemma anti_nf (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (V : UG ι) :
    nf (H * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * H) ^ 2 =
      4 * nf H ^ 2 - ‖w - 1‖ ^ 2 * (2 * (ev o (H * H) V).re - 2 * (ev o H V).re ^ 2) := by
  have h := parallelogram (H * (xi o w hw V : Matrix ι ι ℂ)) ((xi o w hw V : Matrix ι ι ℂ) * H)
  rw [nf_right _ (ucr _), nf_left _ (ucl _)] at h
  have h2 : H * (xi o w hw V : Matrix ι ι ℂ) - (xi o w hw V : Matrix ι ι ℂ) * H =
      (w - 1) • (H * PP o V - PP o V * H) := by
    rw [xi_coe, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub]; abel
  rw [h2, nf_smul, mul_pow, comm_nf o H hH] at h
  linarith

lemma mean_anti (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h0 : H.trace = 0) :
    ∫ V, nf (H * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * H) ^ 2 ∂(haarU ι) =
      4 * nf H ^ 2 * (1 - ‖w - 1‖ ^ 2 / (2 * (Fintype.card ι + 1))) := by
  have hd0 : (0:ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨o⟩; exact_mod_cast Fintype.card_pos
  have hHH : (H * H).IsHermitian := by rw [Matrix.IsHermitian, conjTranspose_mul, hH.eq]
  have c1 : Continuous fun V => (ev o (H * H) V).re := Complex.continuous_re.comp (cont_ev o _)
  have c2 : Continuous fun V => (ev o H V).re ^ 2 := (Complex.continuous_re.comp (cont_ev o _)).pow 2
  simp_rw [anti_nf o w hw H hH]
  rw [integral_sub (integrable_const _) (int_cont (F := fun V => ‖w - 1‖ ^ 2 *
      (2 * (ev o (H * H) V).re - 2 * (ev o H V).re ^ 2)) (continuous_const.mul
      ((continuous_const.mul c1).sub (continuous_const.mul c2)))), integral_const_mul (‖w - 1‖ ^ 2),
    integral_sub (int_cont (F := fun V => 2 * (ev o (H * H) V).re) (continuous_const.mul c1))
      (int_cont (F := fun V => 2 * (ev o H V).re ^ 2) (continuous_const.mul c2)),
    integral_const_mul (2:ℝ), integral_const_mul (2:ℝ), mean_ev o _ hHH, second_ev o _ hH, h0]
  have : (H * H).trace.re = nf H ^ 2 := by
    have := nf_tr H
    rw [hH.eq] at this; rw [this, Complex.ofReal_re]
  rw [this]
  simp only [integral_const, probReal_univ, one_smul, Complex.zero_re]
  field_simp
  ring

lemma tr_xi (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h0 : H.trace = 0) (V : UG ι) :
    (H * xi o w hw V).trace.im = w.im * (ev o H V).re := by
  rw [xi_coe, Matrix.mul_add, Matrix.mul_one, trace_add, h0, zero_add, Matrix.mul_smul, trace_smul,
    Matrix.trace_mul_comm, tr_PP, ev_real o H hH V, smul_eq_mul, Complex.im_mul_ofReal]
  simp

end xi

/-! ### Functions with a uniform first-order expansion -/

structure Good (g : UG ι → ℝ) (Γ : UG ι → Matrix ι ι ℂ) (ℓ M : ℝ) : Prop where
  cg : Continuous g
  cG : Continuous Γ
  herm : ∀ U, (Γ U).IsHermitian
  tr0 : ∀ U, (Γ U).trace = 0
  bd : ∀ U, nf (Γ U) ≤ ℓ
  M0 : 0 ≤ M
  T : ∀ U W : UG ι, |g (U * W) - g U - (Γ U * W).trace.im| ≤ M * nf ((W : Matrix ι ι ℂ) - 1) ^ 2

section step
variable (o : ι) (w : ℂ) (hw : w * star w = 1)

noncomputable def Pg (g : UG ι → ℝ) (U : UG ι) : ℝ := ∫ V, g (U * xi o w hw V) ∂(haarU ι)

noncomputable def PG (Γ : UG ι → Matrix ι ι ℂ) (U : UG ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ V, ((xi o w hw V : Matrix ι ι ℂ) * Γ (U * xi o w hw V) *
    (xi o w hw V : Matrix ι ι ℂ)ᴴ) i j ∂(haarU ι)

lemma cont_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : UG ι → UG ι → E)
    (hf : Continuous f.uncurry) : Continuous fun U => ∫ V, f U V ∂(haarU ι) := by
  have h := continuous_parametric_integral_of_continuous (μ := haarU ι) hf (s := Set.univ) isCompact_univ
  simpa using h

lemma cont_PGint (Γ : UG ι → Matrix ι ι ℂ) (hΓ : Continuous Γ) :
    Continuous (Function.uncurry fun U V : UG ι => ((xi o w hw V : Matrix ι ι ℂ) * Γ (U * xi o w hw V) *
      (xi o w hw V : Matrix ι ι ℂ)ᴴ)) := by
  have c1 : Continuous fun p : UG ι × UG ι => (xi o w hw p.2 : Matrix ι ι ℂ) :=
    cont_coe.comp ((cont_xi o w hw).comp continuous_snd)
  have c2 : Continuous fun p : UG ι × UG ι => Γ (p.1 * xi o w hw p.2) :=
    hΓ.comp (continuous_fst.mul ((cont_xi o w hw).comp continuous_snd))
  exact (c1.matrix_mul c2).matrix_mul c1.matrix_conjTranspose

lemma im_int {F : UG ι → ℂ} (hF : Continuous F) : (∫ V, F V ∂(haarU ι)).im = ∫ V, (F V).im ∂(haarU ι) := by
  have := integral_im (int_cont hF)
  exact this.symm

lemma step_pre {g : UG ι → ℝ} {Γ : UG ι → Matrix ι ι ℂ} {ℓ M : ℝ} (h : Good g Γ ℓ M) :
    Continuous (Pg o w hw g) ∧ Continuous (PG o w hw Γ) ∧ (∀ U, (PG o w hw Γ U).IsHermitian) ∧
    (∀ U, (PG o w hw Γ U).trace = 0) ∧
    ∀ U W : UG ι, |Pg o w hw g (U * W) - Pg o w hw g U - (PG o w hw Γ U * W).trace.im| ≤
      M * nf ((W : Matrix ι ι ℂ) - 1) ^ 2 := by
  have cgu : Continuous (Function.uncurry fun U V : UG ι => g (U * xi o w hw V)) :=
    h.cg.comp (continuous_fst.mul ((cont_xi o w hw).comp continuous_snd))
  have cGu := cont_PGint o w hw Γ h.cG
  have cGU : ∀ U, Continuous fun V => ((xi o w hw V : Matrix ι ι ℂ) * Γ (U * xi o w hw V) *
      (xi o w hw V : Matrix ι ι ℂ)ᴴ) := fun U => by
    have cx : Continuous fun V => (xi o w hw V : Matrix ι ι ℂ) := cont_coe.comp (cont_xi o w hw)
    have cy : Continuous fun V => Γ (U * xi o w hw V) := h.cG.comp (continuous_const.mul (cont_xi o w hw))
    exact (cx.matrix_mul cy).matrix_mul cx.matrix_conjTranspose
  refine ⟨cont_param _ cgu, ?_, ?_, ?_, ?_⟩
  · exact continuous_matrix fun i j => cont_param
      (fun U V => ((xi o w hw V : Matrix ι ι ℂ) * Γ (U * xi o w hw V) *
        (xi o w hw V : Matrix ι ι ℂ)ᴴ) i j) (cGu.matrix_elem i j)
  · intro U
    ext i j
    rw [conjTranspose_apply]
    simp only [PG, of_apply]
    rw [Complex.star_def, ← integral_conj]
    congr 1; funext V
    have : ((xi o w hw V : Matrix ι ι ℂ) * Γ (U * xi o w hw V) * (xi o w hw V : Matrix ι ι ℂ)ᴴ)ᴴ =
        (xi o w hw V : Matrix ι ι ℂ) * Γ (U * xi o w hw V) * (xi o w hw V : Matrix ι ι ℂ)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (h.herm _).eq, Matrix.mul_assoc]
    have h2 := congrFun (congrFun this i) j
    rwa [conjTranspose_apply] at h2
  · intro U
    have := int_tr _ (cGU U) 1
    rw [Matrix.mul_one] at this
    refine this.trans ?_
    have : ∀ V, ((xi o w hw V : Matrix ι ι ℂ) * Γ (U * xi o w hw V) *
      (xi o w hw V : Matrix ι ι ℂ)ᴴ * 1).trace = 0 := by
      intro V
      rw [Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ucl, Matrix.one_mul, h.tr0]
    simp_rw [this]; simp
  · intro U W
    have e1 : (PG o w hw Γ U * W).trace.im = ∫ V, ((xi o w hw V : Matrix ι ι ℂ) * Γ (U * xi o w hw V) *
      (xi o w hw V : Matrix ι ι ℂ)ᴴ * W).trace.im ∂(haarU ι) := by
      rw [← im_int (((cGU U).matrix_mul continuous_const).matrix_trace)]
      exact congrArg Complex.im (int_tr _ (cGU U) W)
    have c1 : Continuous fun V => g (U * W * xi o w hw V) :=
      cgu.comp (Continuous.prodMk continuous_const continuous_id)
    have c2 : Continuous fun V => g (U * xi o w hw V) :=
      cgu.comp (Continuous.prodMk continuous_const continuous_id)
    have c3 : Continuous fun V => ((xi o w hw V : Matrix ι ι ℂ) * Γ (U * xi o w hw V) *
      (xi o w hw V : Matrix ι ι ℂ)ᴴ * W).trace.im :=
      Complex.continuous_im.comp ((cGU U).matrix_mul continuous_const).matrix_trace
    unfold Pg
    rw [e1, ← integral_sub (int_cont c1) (int_cont c2),
      ← integral_sub (int_cont (F := fun V => g (U * W * xi o w hw V) - g (U * xi o w hw V)) (c1.sub c2)) (int_cont c3),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M * nf ((W : Matrix ι ι ℂ) - 1) ^ 2)
      (Filter.Eventually.of_forall fun V => ?_)).trans (by simp)
    set x := xi o w hw V with hx
    have k := h.T (U * x) (x⁻¹ * W * x)
    have k1 : U * x * (x⁻¹ * W * x) = U * W * x := by group
    have k2 : ((x⁻¹ * W * x : UG ι) : Matrix ι ι ℂ) = (x : Matrix ι ι ℂ)ᴴ * W * x := rfl
    have k3 : nf (((x⁻¹ * W * x : UG ι) : Matrix ι ι ℂ) - 1) = nf ((W : Matrix ι ι ℂ) - 1) := by
      have : (x : Matrix ι ι ℂ)ᴴ * W * x - 1 = (x : Matrix ι ι ℂ)ᴴ * ((W : Matrix ι ι ℂ) - 1) * x := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ucl]
      rw [k2, this, nf_right _ (ucr x), nf_left _ (by rw [conjTranspose_conjTranspose]; exact ucr x)]
    have k4 : (Γ (U * x) * ((x⁻¹ * W * x : UG ι) : Matrix ι ι ℂ)).trace =
        ((x : Matrix ι ι ℂ) * Γ (U * x) * (x : Matrix ι ι ℂ)ᴴ * W).trace := by
      rw [k2, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [k1, k3, k4] at k
    exact k

set_option maxHeartbeats 3000000 in
lemma PG_bd {g : UG ι → ℝ} {Γ : UG ι → Matrix ι ι ℂ} {ℓ M : ℝ} (h : Good g Γ ℓ M)
    (hs : ‖w - 1‖ ≤ 1) (U : UG ι) :
    nf (PG o w hw Γ U) ≤ Real.sqrt (1 - ‖w - 1‖ ^ 2 / (2 * (Fintype.card ι + 1))) * ℓ := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := step_pre o w hw h
  set κ2 : ℝ := 1 - ‖w - 1‖ ^ 2 / (2 * (Fintype.card ι + 1)) with hκ2
  set κ := Real.sqrt κ2 with hκ
  have hκ20 : 0 < κ2 := by
    have h1 : ‖w - 1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    have h2 : ‖w - 1‖ ^ 2 / (2 * ((Fintype.card ι : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0:ℝ) ≤ Fintype.card ι := by positivity
      nlinarith
    rw [hκ2]; linarith
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr hκ20
  have hκs : κ ^ 2 = κ2 := Real.sq_sqrt hκ20.le
  have hℓ : 0 ≤ ℓ := (nf_nonneg _).trans (h.bd U)
  set K := PG o w hw Γ U with hKd
  have hK : K.IsHermitian := p3 U
  have hK0 : K.trace = 0 := p4 U
  set k := nf K with hk
  rcases (nf_nonneg K).eq_or_lt with hz | hkp
  · rw [hk, ← hz]; positivity
  have hM := h.M0
  have hkp : 0 < k := hkp
  have hkne : k ≠ 0 := hkp.ne'
  have hκne : κ ≠ 0 := hκ0.ne'
  -- first moment of the anticommutator
  have canti : Continuous fun V => nf (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K) := by
    have c1 : Continuous fun V => (xi o w hw V : Matrix ι ι ℂ) := cont_coe.comp (cont_xi o w hw)
    have c2 : Continuous fun V => (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K : Matrix ι ι ℂ) :=
      (continuous_const.matrix_mul c1).add (c1.matrix_mul continuous_const)
    unfold nf
    exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (c2.matrix_elem i j).norm.pow 2)
  have hmean : ∫ V, nf (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K) ∂(haarU ι) ≤ 2 * κ * k := by
    have hc : 0 < 2 * κ * k := by positivity
    calc _ ≤ ∫ V, (nf (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K) ^ 2 * (1 / (2 * (2 * κ * k))) + κ * k) ∂(haarU ι) := by
          refine integral_mono (int_cont canti) (int_cont (((canti.pow 2).mul continuous_const).add
            continuous_const)) fun V => ?_
          set y := nf (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K)
          have : y ^ 2 * (1 / (2 * (2 * κ * k))) + κ * k - y = (y - 2 * κ * k) ^ 2 / (2 * (2 * κ * k)) := by
            field_simp; ring
          have h2 : 0 ≤ (y - 2 * κ * k) ^ 2 / (2 * (2 * κ * k)) := by positivity
          change y ≤ _
          linarith
      _ = 2 * κ * k := by
          rw [integral_add (int_cont (F := fun V => nf (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K) ^ 2 *
              (1 / (2 * (2 * κ * k)))) ((canti.pow 2).mul continuous_const)) (integrable_const _),
            integral_mul_const, mean_anti o w hw K hK hK0, ← hκ2, ← hκs, ← hk]
          simp only [integral_const, probReal_univ, one_smul]
          field_simp; ring
  -- key inequality
  set C : ℝ := 5 * ℓ * k ^ 2 + 5 * k ^ 3 + 2 * M * k ^ 2 * (2 + k) ^ 2 with hC
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * k ^ 2 ≤ 2 * ℓ * κ * k + t * C := by
    intro t ht0 ht1
    set A := EU K hK t with hA
    set a : Matrix ι ι ℂ := (A : Matrix ι ι ℂ) - 1 with ha
    set R : Matrix ι ι ℂ := a - (Complex.I * t) • K with hR
    have hq : nf a ≤ t * k := by
      have := EU_sub_one K hK t
      rwa [abs_of_pos ht0] at this
    have hr : nf R ≤ 2 * t ^ 2 * k ^ 2 := EU_rem K hK t
    have hAa : (A : Matrix ι ι ℂ) = 1 + a := by rw [ha]; abel
    have haR : a = (Complex.I * t) • K + R := by rw [hR]; abel
    have hq0 := nf_nonneg a
    have hqq : nf a ^ 2 ≤ t ^ 2 * k ^ 2 := by
      calc _ ≤ (t * k) ^ 2 := pow_le_pow_left₀ hq0 hq 2
        _ = _ := by ring
    have hquad : (2 * nf a + nf a ^ 2) ^ 2 ≤ t ^ 2 * (k ^ 2 * (2 + k) ^ 2) := by
      have h1 : 2 * nf a + nf a ^ 2 ≤ t * (k * (2 + k)) := by
        have : t ^ 2 * k ^ 2 ≤ t * k ^ 2 := by
          exact mul_le_mul_of_nonneg_right (pow_le_of_le_one ht0.le ht1 two_ne_zero) (sq_nonneg _)
        have e : t * (k * (2 + k)) = 2 * (t * k) + t * k ^ 2 := by ring
        rw [e]; linarith
      calc _ ≤ (t * (k * (2 + k))) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = _ := by ring
    -- upper bound
    have up : ∀ V, g (U * A * xi o w hw V * A) ≤ g (U * xi o w hw V) +
        t * ℓ * nf (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K) +
          t ^ 2 * (5 * ℓ * k ^ 2 + M * (k ^ 2 * (2 + k) ^ 2)) := by
      intro V
      set x := xi o w hw V with hx
      have k0 := h.T (U * x) (x⁻¹ * A * x * A)
      have k1 : U * x * (x⁻¹ * A * x * A) = U * A * x * A := by group
      set y : Matrix ι ι ℂ := (x : Matrix ι ι ℂ) with hy
      have k2 : ((x⁻¹ * A * x * A : UG ι) : Matrix ι ι ℂ) = yᴴ * A * y * A := rfl
      have hyl : yᴴ * y = 1 := ucl x
      have hyr : y * yᴴ = 1 := ucr x
      set Rm : Matrix ι ι ℂ := yᴴ * R * y + R + yᴴ * a * y * a with hRm
      have k3 : yᴴ * A * y * A - 1 = (Complex.I * t) • (yᴴ * K * y + K) + Rm := by
        have e1 : yᴴ * A * y * A - 1 = yᴴ * a * y * a + yᴴ * a * y + a := by
          rw [hAa]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hyl]
          abel
        rw [e1, hRm]
        have e2 : yᴴ * a * y = (Complex.I * t) • (yᴴ * K * y) + yᴴ * R * y := by
          conv_lhs => rw [haR]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        have e3 : yᴴ * a * y + a = (Complex.I * t) • (yᴴ * K * y + K) + (yᴴ * R * y + R) := by
          rw [e2, smul_add]; conv_lhs => rw [haR]
          abel
        rw [add_assoc, e3]; abel
      have nconj : ∀ Z : Matrix ι ι ℂ, nf (yᴴ * Z * y) = nf Z := fun Z => by
        rw [nf_right _ hyr, nf_left _ (by rw [conjTranspose_conjTranspose]; exact hyr)]
      have hRmn : nf Rm ≤ 5 * t ^ 2 * k ^ 2 := by
        have e1 := nf_add (yᴴ * R * y + R) (yᴴ * a * y * a)
        have e2 := nf_add (yᴴ * R * y) R
        have e3 := nf_mul (yᴴ * a * y) a
        rw [nconj] at e2 e3
        have e4 : nf a * nf a ≤ t ^ 2 * k ^ 2 := by rw [← sq]; exact hqq
        rw [hRm]; linarith
      have hW1 : nf (((x⁻¹ * A * x * A : UG ι) : Matrix ι ι ℂ) - 1) ≤ 2 * nf a + nf a ^ 2 := by
        have e1 : yᴴ * A * y * A - 1 = (yᴴ * a * y * a + yᴴ * a * y) + a := by
          rw [hAa]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hyl]
          abel
        rw [k2, e1]
        have e2 := nf_add (yᴴ * a * y * a + yᴴ * a * y) a
        have e3 := nf_add (yᴴ * a * y * a) (yᴴ * a * y)
        have e4 := nf_mul (yᴴ * a * y) a
        rw [nconj] at e3 e4
        have e5 : nf a * nf a = nf a ^ 2 := (sq _).symm
        linarith
      have hG := h.bd (U * x)
      have htr : (Γ (U * x) * ((x⁻¹ * A * x * A : UG ι) : Matrix ι ι ℂ)).trace.im ≤
          t * ℓ * nf (K * y + y * K) + ℓ * (5 * t ^ 2 * k ^ 2) := by
        have e1 : (Γ (U * x) * ((x⁻¹ * A * x * A : UG ι) : Matrix ι ι ℂ)).trace =
            Complex.I * t * (Γ (U * x) * (yᴴ * K * y + K)).trace + (Γ (U * x) * Rm).trace := by
          have : ((x⁻¹ * A * x * A : UG ι) : Matrix ι ι ℂ) =
              1 + ((Complex.I * t) • (yᴴ * K * y + K) + Rm) := by rw [← k3, k2]; abel
          rw [this, Matrix.mul_add, Matrix.mul_one, trace_add, h.tr0, zero_add, Matrix.mul_add, trace_add,
            Matrix.mul_smul, trace_smul, smul_eq_mul]
        have e2 : nf (yᴴ * K * y + K) = nf (K * y + y * K) := by
          rw [← nf_left y hyl (yᴴ * K * y + K), Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            hyr, Matrix.one_mul]
        have e3 := tr_cs (Γ (U * x)) (yᴴ * K * y + K)
        have e4 := tr_cs (Γ (U * x)) Rm
        rw [e1, Complex.add_im]
        have e5 : (Complex.I * t * (Γ (U * x) * (yᴴ * K * y + K)).trace).im ≤
            t * ‖(Γ (U * x) * (yᴴ * K * y + K)).trace‖ := by
          refine (Complex.im_le_norm _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        have e6 : (Γ (U * x) * Rm).trace.im ≤ ℓ * (5 * t ^ 2 * k ^ 2) :=
          (Complex.im_le_norm _).trans (e4.trans (mul_le_mul hG hRmn (nf_nonneg _) hℓ))
        have e7 : t * ‖(Γ (U * x) * (yᴴ * K * y + K)).trace‖ ≤ t * (ℓ * nf (K * y + y * K)) := by
          refine mul_le_mul_of_nonneg_left (e3.trans ?_) ht0.le
          rw [e2]; exact mul_le_mul_of_nonneg_right hG (nf_nonneg _)
        linarith
      rw [k1] at k0
      have k5 := (abs_le.mp k0).2
      have k6 : M * nf (((x⁻¹ * A * x * A : UG ι) : Matrix ι ι ℂ) - 1) ^ 2 ≤
          M * (t ^ 2 * (k ^ 2 * (2 + k) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hquad) hM
        exact pow_le_pow_left₀ (nf_nonneg _) hW1 2
      have e : t ^ 2 * (5 * ℓ * k ^ 2 + M * (k ^ 2 * (2 + k) ^ 2)) =
          ℓ * (5 * t ^ 2 * k ^ 2) + M * (t ^ 2 * (k ^ 2 * (2 + k) ^ 2)) := by ring
      rw [e]; linarith
    have hinv : Pg o w hw g (U * (A * A)) = ∫ V, g (U * A * xi o w hw V * A) ∂(haarU ι) := by
      unfold Pg
      rw [← linv A⁻¹]
      congr 1; funext V
      rw [xi_conj]; congr 1; group
    have cU : Continuous fun V => g (U * xi o w hw V) :=
      h.cg.comp (continuous_const.mul (cont_xi o w hw))
    have cL : Continuous fun V => g (U * A * xi o w hw V * A) :=
      h.cg.comp ((continuous_const.mul (cont_xi o w hw)).mul continuous_const)
    have hup : Pg o w hw g (U * (A * A)) ≤ Pg o w hw g U + t * ℓ * (2 * κ * k) +
        t ^ 2 * (5 * ℓ * k ^ 2 + M * (k ^ 2 * (2 + k) ^ 2)) := by
      rw [hinv]
      calc _ ≤ ∫ V, (g (U * xi o w hw V) + t * ℓ * nf (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K) +
            t ^ 2 * (5 * ℓ * k ^ 2 + M * (k ^ 2 * (2 + k) ^ 2))) ∂(haarU ι) :=
            integral_mono (int_cont cL) (int_cont ((cU.add (continuous_const.mul canti)).add
              continuous_const)) up
        _ ≤ _ := by
            rw [integral_add (int_cont (F := fun V => g (U * xi o w hw V) +
                t * ℓ * nf (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K)) (cU.add (continuous_const.mul canti)))
                (integrable_const _),
              integral_add (int_cont cU) (int_cont (F := fun V => t * ℓ * nf (K * (xi o w hw V : Matrix ι ι ℂ) + (xi o w hw V : Matrix ι ι ℂ) * K))
                (continuous_const.mul canti)), integral_const_mul]
            simp only [integral_const, probReal_univ, one_smul]
            have := mul_le_mul_of_nonneg_left hmean (mul_nonneg ht0.le hℓ)
            unfold Pg; linarith
    -- lower bound
    have low := (abs_le.mp (p5 U (A * A))).1
    have hAA : ((A * A : UG ι) : Matrix ι ι ℂ) = (A : Matrix ι ι ℂ) * A := rfl
    set S : Matrix ι ι ℂ := R + R + a * a with hS
    have hAA2 : (A : Matrix ι ι ℂ) * A = 1 + ((2 * (Complex.I * t)) • K + S) := by
      have : (A : Matrix ι ι ℂ) * A = 1 + (a + a + a * a) := by
        rw [hAa]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]; abel
      rw [this, hS]
      congr 1
      have e : a + a = (2 * (Complex.I * t)) • K + (R + R) := by
        conv_lhs => rw [haR]
        rw [two_mul, add_smul]; abel
      rw [e]; abel
    have hSn : nf S ≤ 5 * t ^ 2 * k ^ 2 := by
      have e1 := nf_add (R + R) (a * a)
      have e2 := nf_add R R
      have e3 := nf_mul a a
      have e4 : nf a * nf a ≤ t ^ 2 * k ^ 2 := by rw [← sq]; exact hqq
      rw [hS]; linarith
    have hA1 : nf ((A : Matrix ι ι ℂ) * (A : Matrix ι ι ℂ) - 1) ≤ 2 * nf a + nf a ^ 2 := by
      have : (A : Matrix ι ι ℂ) * (A : Matrix ι ι ℂ) - 1 = a + a + a * a := by
        rw [hAa]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]; abel
      rw [this]
      have e1 := nf_add (a + a) (a * a)
      have e2 := nf_add a a
      have e3 := nf_mul a a
      have e5 : nf a * nf a = nf a ^ 2 := (sq _).symm
      linarith
    have hT1 : 2 * t * k ^ 2 - k * (5 * t ^ 2 * k ^ 2) ≤ (K * ((A * A : UG ι) : Matrix ι ι ℂ)).trace.im := by
      rw [hAA, hAA2, Matrix.mul_add, Matrix.mul_one, trace_add, hK0, zero_add, Matrix.mul_add, trace_add,
        Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.add_im]
      have e1 : (K * K).trace = ((k ^ 2 : ℝ) : ℂ) := by
        have := nf_tr K; rwa [hK.eq] at this
      have e2 : (2 * (Complex.I * t) * (K * K).trace).im = 2 * t * k ^ 2 := by
        rw [e1, Complex.im_mul_ofReal]; simp
      have e3 := (tr_cs K S).trans (mul_le_mul_of_nonneg_left hSn (nf_nonneg K))
      have e4 := (abs_le.mp ((Complex.abs_im_le_norm (K * S).trace).trans e3)).1
      rw [e2]; linarith
    have hM1 : M * nf (((A * A : UG ι) : Matrix ι ι ℂ) - 1) ^ 2 ≤ M * (t ^ 2 * (k ^ 2 * (2 + k) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hquad) hM
      exact pow_le_pow_left₀ (nf_nonneg _) hA1 2
    have fin : t * (2 * k ^ 2) ≤ t * (2 * ℓ * κ * k + t * C) := by
      have : t * (2 * ℓ * κ * k + t * C) = t * ℓ * (2 * κ * k) +
        t ^ 2 * (5 * ℓ * k ^ 2 + M * (k ^ 2 * (2 + k) ^ 2)) + k * (5 * t ^ 2 * k ^ 2) +
          M * (t ^ 2 * (k ^ 2 * (2 + k) ^ 2)) := by rw [hC]; ring
      have e6 : t * (2 * k ^ 2) = 2 * t * k ^ 2 := by ring
      rw [this, e6]
      linarith
    exact le_of_mul_le_mul_left fin ht0
  have hC0 : 0 ≤ C := by positivity
  have hfin : 2 * k ^ 2 ≤ 2 * ℓ * κ * k := by
    by_contra hcon
    push Not at hcon
    set δ := 2 * k ^ 2 - 2 * ℓ * κ * k with hδ
    have hδ0 : 0 < δ := by linarith
    have h1 := key (min 1 (δ / (2 * (C + 1)))) (lt_min one_pos (by positivity)) (min_le_left _ _)
    have h2 : min 1 (δ / (2 * (C + 1))) * C ≤ δ / (2 * (C + 1)) * C :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
    have h3 : δ / (2 * (C + 1)) * C ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have e : δ * (2 * (C + 1)) = δ * C * 2 + 2 * δ := by ring
      rw [e]; linarith
    linarith
  have : k * k ≤ (κ * ℓ) * k := by
    have e1 : (κ * ℓ) * k = ℓ * κ * k := by ring
    rw [e1, ← sq]; linarith
  exact le_of_mul_le_mul_right this hkp

lemma Good.step {g : UG ι → ℝ} {Γ : UG ι → Matrix ι ι ℂ} {ℓ M : ℝ} (h : Good g Γ ℓ M)
    (hs : ‖w - 1‖ ≤ 1) : Good (Pg o w hw g) (PG o w hw Γ)
      (Real.sqrt (1 - ‖w - 1‖ ^ 2 / (2 * (Fintype.card ι + 1))) * ℓ) M := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := step_pre o w hw h
  exact ⟨p1, p2, p3, p4, PG_bd o w hw h hs, h.M0, p5⟩

end step
end HConc
end part_C2

section part_C3
open Matrix MeasureTheory


namespace HConc
open QAdvFew.PoQOracle.Supplement

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section roots
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

lemma nf_le_op (B : Matrix ι ι ℂ) (c : ℝ) (hc : ‖B‖ ≤ c) : nf B ^ 2 ≤ Fintype.card ι * c ^ 2 := by
  have h : star B * B ≤ algebraMap ℝ (Matrix ι ι ℂ) (‖B‖ ^ 2) := CStarAlgebra.star_mul_le_algebraMap_norm_sq
  rw [Matrix.le_iff] at h
  rw [nf_sq, Finset.sum_comm]
  have hj : ∀ j, ∑ i, ‖B i j‖ ^ 2 ≤ c ^ 2 := by
    intro j
    have h2 := (Complex.nonneg_iff.mp (h.diag_nonneg (i := j))).1
    rw [Matrix.sub_apply, Matrix.algebraMap_matrix_apply, if_pos rfl, Matrix.mul_apply] at h2
    simp only [Matrix.star_apply, Complex.star_def, Complex.conj_mul'] at h2
    have e : ∑ i, ((‖B i j‖ : ℂ)) ^ 2 = ((∑ i, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e] at h2
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_sub, Complex.ofReal_re] at h2
    have := pow_le_pow_left₀ (norm_nonneg B) hc 2
    linarith
  calc _ ≤ ∑ _j : ι, c ^ 2 := Finset.sum_le_sum fun j _ => hj j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma root_exists (W : UG ι) (m : ℕ) (hm : 0 < m) :
    ∃ A : UG ι, A ^ m = W ∧ nf ((A : Matrix ι ι ℂ) - 1) ≤ Real.sqrt (Fintype.card ι) * Real.pi / m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hWu : (W : Matrix ι ι ℂ) ∈ unitary (Matrix ι ι ℂ) := W.2
  have hn : IsStarNormal (W : Matrix ι ι ℂ) := by
    refine ⟨?_⟩
    change star (W : Matrix ι ι ℂ) * W = W * star (W : Matrix ι ι ℂ)
    rw [(Unitary.mem_iff.mp hWu).1, (Unitary.mem_iff.mp hWu).2]
  set f : ℂ → ℂ := fun z => Complex.exp (Complex.I * ((Complex.arg z / m : ℝ) : ℂ)) with hf
  have hfin : (spectrum ℂ (W : Matrix ι ι ℂ)).Finite := Matrix.finite_spectrum _
  have hcont : ∀ h : ℂ → ℂ, ContinuousOn h (spectrum ℂ (W : Matrix ι ι ℂ)) := fun h => hfin.continuousOn h
  have hu : cfc f (W : Matrix ι ι ℂ) ∈ unitary (Matrix ι ι ℂ) := by
    rw [cfc_unitary_iff f _ hn (hcont f)]
    intro x _
    rw [mul_comm]; exact exp_phase _
  refine ⟨⟨cfc f (W : Matrix ι ι ℂ), hu⟩, ?_, ?_⟩
  · apply Subtype.ext
    change (cfc f (W : Matrix ι ι ℂ)) ^ m = W
    rw [← cfc_pow f m _ (hcont f) hn]
    conv_rhs => rw [← cfc_id' ℂ (W : Matrix ι ι ℂ) hn]
    refine cfc_congr fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by
      have := spectrum.subset_circle_of_unitary hWu hz
      simpa using this
    simp only [hf]
    rw [← Complex.exp_nat_mul]
    have e : (m:ℂ) * (Complex.I * ((Complex.arg z / m : ℝ) : ℂ)) = Complex.arg z * Complex.I := by
      push_cast; field_simp
    rw [e]
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz1, Complex.ofReal_one, one_mul] at this
  · change nf (cfc f (W : Matrix ι ι ℂ) - 1) ≤ _
    have h1 : cfc f (W : Matrix ι ι ℂ) - 1 = cfc (fun z => f z - 1) (W : Matrix ι ι ℂ) := by
      rw [cfc_sub (a := (W : Matrix ι ι ℂ)) f (fun _ => 1) (hcont _) (hcont _), cfc_const_one ℂ _ hn]
    have h2 : ‖cfc f (W : Matrix ι ι ℂ) - 1‖ ≤ Real.pi / m := by
      rw [h1]
      refine norm_cfc_le (by positivity) fun z _ => ?_
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := Complex.arg z / m)).trans ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hm0]
      exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi z) hm0.le
    have h3 := nf_le_op _ _ h2
    have h4 : (Fintype.card ι : ℝ) * (Real.pi / m) ^ 2 = (Real.sqrt (Fintype.card ι) * Real.pi / m) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [h4] at h3
    exact (abs_le_of_sq_le_sq' h3 (by positivity)).2
end roots

/-- oscillation bound -/
lemma Good.osc {g : UG ι → ℝ} {Γ : UG ι → Matrix ι ι ℂ} {ℓ M : ℝ} (h : Good g Γ ℓ M) (U V : UG ι) :
    g U ≤ g V + ℓ * (Real.sqrt (Fintype.card ι) * Real.pi) := by
  set c := Real.sqrt (Fintype.card ι) * Real.pi with hc
  have hc0 : 0 ≤ c := by positivity
  have hℓ : 0 ≤ ℓ := (nf_nonneg _).trans (h.bd U)
  have hM := h.M0
  have key : ∀ m : ℕ, 0 < m → g U ≤ g V + ℓ * c + M * c ^ 2 / m := by
    intro m hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    obtain ⟨A, hA, hq⟩ := root_exists (V⁻¹ * U) m hm
    set q := nf ((A : Matrix ι ι ℂ) - 1) with hqd
    have hq0 : 0 ≤ q := nf_nonneg _
    have st : ∀ X : UG ι, g (X * A) ≤ g X + (ℓ * q + M * q ^ 2) := by
      intro X
      have k1 := (abs_le.mp (h.T X A)).2
      have k2 : (Γ X * A).trace = (Γ X * ((A : Matrix ι ι ℂ) - 1)).trace := by
        rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, h.tr0, sub_zero]
      have k3 : (Γ X * A).trace.im ≤ ℓ * q := by
        rw [k2]
        exact (Complex.im_le_norm _).trans ((tr_cs _ _).trans (mul_le_mul_of_nonneg_right (h.bd X) hq0))
      linarith
    have ind : ∀ j : ℕ, g (V * A ^ j) ≤ g V + j * (ℓ * q + M * q ^ 2) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := st (V * A ^ j)
        rw [pow_succ, ← mul_assoc]; push_cast; linarith
    have := ind m
    rw [hA, mul_inv_cancel_left] at this
    have e1 : m * q ≤ c := by rw [le_div_iff₀ hm0] at hq; linarith
    have e2 : m * q ^ 2 ≤ c ^ 2 / m := by
      rw [le_div_iff₀ hm0]
      calc _ = (m * q) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) e1 2
    have e3 := mul_le_mul_of_nonneg_left e1 hℓ
    have e4 := mul_le_mul_of_nonneg_left e2 hM
    have e5 : M * (c ^ 2 / m) = M * c ^ 2 / m := by ring
    have e6 : (m:ℝ) * (ℓ * q + M * q ^ 2) = ℓ * (m * q) + M * (m * q ^ 2) := by ring
    rw [e6] at this; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (M * c ^ 2 / ε)
  have h0 : 0 ≤ M * c ^ 2 / ε := by positivity
  have hm0 : (0:ℝ) < m := lt_of_le_of_lt h0 hm
  have := key m (by exact_mod_cast hm0)
  have h2 : M * c ^ 2 / m ≤ ε := by
    rw [div_lt_iff₀ hε] at hm
    rw [div_le_iff₀ hm0]; linarith
  linarith

lemma exp_cubic (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have h2 := (abs_le.mp h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  have : 0 ≤ |x| ^ 3 := by positivity
  linarith

section mgf
variable (o : ι) (w : ℂ) (hw : w * star w = 1)

lemma nf_PP (V : UG ι) : nf (PP o V) = 1 := by
  have h := nf_tr (PP o V)
  rw [PP_herm, PP_idem] at h
  have h2 : (PP o V).trace = 1 := by
    have := tr_PP o 1 V
    rw [Matrix.mul_one] at this
    rw [this, ev, Matrix.mul_one, ucl, Matrix.one_apply_eq]
  rw [h2] at h
  have h3 : nf (PP o V) ^ 2 = 1 := by exact_mod_cast h.symm
  nlinarith [nf_nonneg (PP o V)]

lemma mgf_step {g : UG ι → ℝ} {Γ : UG ι → Matrix ι ι ℂ} {ℓ M L lam : ℝ} (h : Good g Γ ℓ M)
    (hs : ‖w - 1‖ ≤ 1) (hL : ℓ ≤ L) (hlam : 0 ≤ lam) (hsm : lam * (‖w - 1‖ * (L + M)) ≤ 1) (U : UG ι) :
    ∫ V, Real.exp (lam * g (U * xi o w hw V)) ∂(haarU ι) ≤
      Real.exp (lam * Pg o w hw g U + lam ^ 2 / 2 * (‖w - 1‖ ^ 2 * ℓ ^ 2 /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))) +
        (lam ^ 2 / 2 * (2 * L * M + M ^ 2) + (lam * (L + M)) ^ 3) * ‖w - 1‖ ^ 3) := by
  set s := ‖w - 1‖ with hsd
  have hs0 : 0 ≤ s := norm_nonneg _
  have hd0 : (0:ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨o⟩; exact_mod_cast Fintype.card_pos
  have hℓ : 0 ≤ ℓ := (nf_nonneg _).trans (h.bd U)
  have hL0 : 0 ≤ L := hℓ.trans hL
  have hM := h.M0
  set Y : UG ι → ℝ := fun V => g (U * xi o w hw V) - g U with hY
  set e : UG ι → ℝ := fun V => (ev o (Γ U) V).re with he
  have cY : Continuous Y := (h.cg.comp (continuous_const.mul (cont_xi o w hw))).sub continuous_const
  have ce : Continuous e := Complex.continuous_re.comp (cont_ev o _)
  have hwim : |w.im| ≤ s := by
    have : (w - 1).im = w.im := by simp
    rw [← this]; exact Complex.abs_im_le_norm _
  have heb : ∀ V, |e V| ≤ ℓ := by
    intro V
    have h1 := tr_cs (PP o V) (Γ U)
    rw [nf_PP, one_mul, tr_PP] at h1
    exact (Complex.abs_re_le_norm _).trans (h1.trans (h.bd U))
  have hr : ∀ V, |Y V - w.im * e V| ≤ M * s ^ 2 := by
    intro V
    have h1 := h.T U (xi o w hw V)
    rw [tr_xi o w hw _ (h.herm U) (h.tr0 U)] at h1
    have h2 : nf ((xi o w hw V : Matrix ι ι ℂ) - 1) = s := by
      rw [xi_coe, add_sub_cancel_left, nf_smul, nf_PP, mul_one]
    rwa [h2] at h1
  have hwe : ∀ V, |w.im * e V| ≤ s * ℓ := by
    intro V; rw [abs_mul]; exact mul_le_mul hwim (heb V) (abs_nonneg _) hs0
  have hs3 : s ^ 2 ≤ s := by nlinarith
  have hYb : ∀ V, |Y V| ≤ s * (L + M) := by
    intro V
    have h1 : Y V = w.im * e V + (Y V - w.im * e V) := by ring
    have h2 := abs_add_le (w.im * e V) (Y V - w.im * e V)
    rw [← h1] at h2
    have h3 := hwe V; have h4 := hr V
    have h5 := mul_le_mul_of_nonneg_left hs3 hM
    have h6 := mul_le_mul_of_nonneg_left hL hs0
    linarith
  have hY2 : ∀ V, Y V ^ 2 ≤ s ^ 2 * e V ^ 2 + (2 * L * M + M ^ 2) * s ^ 3 := by
    intro V
    set r := Y V - w.im * e V with hrd
    have h1 : Y V = w.im * e V + r := by rw [hrd]; ring
    have h2 : (w.im * e V) ^ 2 ≤ s ^ 2 * e V ^ 2 := by
      rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwim 2
    have h3 : (w.im * e V) * r ≤ (s * L) * (M * s ^ 2) := by
      calc _ ≤ |(w.im * e V) * r| := le_abs_self _
        _ = |w.im * e V| * |r| := abs_mul _ _
        _ ≤ _ := mul_le_mul ((hwe V).trans (mul_le_mul_of_nonneg_left hL hs0)) (hr V) (abs_nonneg _) (by positivity)
    have h4 : r ^ 2 ≤ (M * s ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr V) 2
    have h5 : (M * s ^ 2) ^ 2 ≤ M ^ 2 * s ^ 3 := by
      have : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs0 hs (by norm_num)
      calc _ = M ^ 2 * s ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have h6 : (w.im * e V + r) ^ 2 = (w.im * e V) ^ 2 + 2 * ((w.im * e V) * r) + r ^ 2 := by ring
    have h7 : (2 * L * M + M ^ 2) * s ^ 3 = 2 * ((s * L) * (M * s ^ 2)) + M ^ 2 * s ^ 3 := by ring
    rw [h1, h6, h7]; linarith
  have hpt : ∀ V, Real.exp (lam * Y V) ≤ 1 + lam * Y V + lam ^ 2 / 2 * (s ^ 2 * e V ^ 2) +
      (lam ^ 2 / 2 * (2 * L * M + M ^ 2) + (lam * (L + M)) ^ 3) * s ^ 3 := by
    intro V
    have h1 : |lam * Y V| ≤ lam * (s * (L + M)) := by
      rw [abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left (hYb V) hlam
    have h2 := exp_cubic (lam * Y V) (h1.trans hsm)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    have h4 := mul_le_mul_of_nonneg_left (hY2 V) (show 0 ≤ lam ^ 2 / 2 by positivity)
    have h5 : (lam * Y V) ^ 2 / 2 = lam ^ 2 / 2 * Y V ^ 2 := by ring
    have h6 : (lam * (s * (L + M))) ^ 3 = (lam * (L + M)) ^ 3 * s ^ 3 := by ring
    rw [h5] at h2; rw [h6] at h3
    linarith
  set B := (lam ^ 2 / 2 * (2 * L * M + M ^ 2) + (lam * (L + M)) ^ 3) * s ^ 3 with hB
  have hint : ∫ V, Real.exp (lam * Y V) ∂(haarU ι) ≤ 1 + lam * (Pg o w hw g U - g U) +
      lam ^ 2 / 2 * (s ^ 2 * ℓ ^ 2 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))) + B := by
    calc _ ≤ ∫ V, (1 + lam * Y V + lam ^ 2 / 2 * (s ^ 2 * e V ^ 2) + B) ∂(haarU ι) :=
          integral_mono (int_cont (Real.continuous_exp.comp (continuous_const.mul cY)))
            (int_cont (((continuous_const.add (continuous_const.mul cY)).add
              (continuous_const.mul (continuous_const.mul (ce.pow 2)))).add continuous_const)) hpt
      _ = 1 + lam * (Pg o w hw g U - g U) + lam ^ 2 / 2 * (s ^ 2 * (nf (Γ U) ^ 2 /
            ((Fintype.card ι : ℝ) * (Fintype.card ι + 1)))) + B := by
          rw [integral_add (int_cont (F := fun V => 1 + lam * Y V + lam ^ 2 / 2 * (s ^ 2 * e V ^ 2)) (by fun_prop))
              (integrable_const _),
            integral_add (int_cont (F := fun V => 1 + lam * Y V) (by fun_prop))
              (int_cont (F := fun V => lam ^ 2 / 2 * (s ^ 2 * e V ^ 2)) (by fun_prop)),
            integral_add (integrable_const _) (int_cont (F := fun V => lam * Y V) (by fun_prop)),
            integral_const_mul, integral_const_mul, integral_const_mul, second_ev o _ (h.herm U), h.tr0]
          have : ∫ V, Y V ∂(haarU ι) = Pg o w hw g U - g U := by
            simp only [hY]
            rw [integral_sub (int_cont (F := fun V => g (U * xi o w hw V)) (h.cg.comp (continuous_const.mul (cont_xi o w hw))))
              (integrable_const _)]
            simp [Pg]
          rw [this]; simp
      _ ≤ _ := by
          have h1 : nf (Γ U) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (nf_nonneg _) (h.bd U) 2
          have h2 : s ^ 2 * (nf (Γ U) ^ 2 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))) ≤
              s ^ 2 * ℓ ^ 2 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1)) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (sq_nonneg _)
          have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ lam ^ 2 / 2 by positivity)
          linarith
  have hfac : ∀ V, Real.exp (lam * g (U * xi o w hw V)) = Real.exp (lam * g U) * Real.exp (lam * Y V) := by
    intro V; rw [← Real.exp_add]; congr 1; simp only [hY]; ring
  simp_rw [hfac]
  rw [integral_const_mul]
  set v := lam ^ 2 / 2 * (s ^ 2 * ℓ ^ 2 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))) with hv
  calc _ ≤ Real.exp (lam * g U) * Real.exp (lam * (Pg o w hw g U - g U) + v + B) := by
        refine mul_le_mul_of_nonneg_left (hint.trans ?_) (Real.exp_pos _).le
        have := Real.add_one_le_exp (lam * (Pg o w hw g U - g U) + v + B)
        linarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma mean_Pg {g : UG ι → ℝ} (hg : Continuous g) : ∫ U, Pg o w hw g U ∂(haarU ι) = ∫ U, g U ∂(haarU ι) := by
  unfold Pg
  have hc : Continuous (Function.uncurry fun U V : UG ι => g (U * xi o w hw V)) :=
    hg.comp (continuous_fst.mul ((cont_xi o w hw).comp continuous_snd))
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have : ∀ V, ∫ U, g (U * xi o w hw V) ∂(haarU ι) = ∫ U, g U ∂(haarU ι) := fun V => rinv (xi o w hw V) g
  simp_rw [this]; simp

include o hw in
lemma mgf_iter (hs : ‖w - 1‖ ≤ 1) (M L lam : ℝ) (hlam : 0 ≤ lam)
    (hsm : lam * (‖w - 1‖ * (L + M)) ≤ 1) (n : ℕ) :
    ∀ (g : UG ι → ℝ) (Γ : UG ι → Matrix ι ι ℂ) (ℓ : ℝ), Good g Γ ℓ M → ℓ ≤ L →
    ∫ U, Real.exp (lam * g U) ∂(haarU ι) ≤ Real.exp (lam * ∫ U, g U ∂(haarU ι) +
      lam ^ 2 * ℓ ^ 2 / Fintype.card ι +
      n * ((lam ^ 2 / 2 * (2 * L * M + M ^ 2) + (lam * (L + M)) ^ 3) * ‖w - 1‖ ^ 3) +
      lam * ((Real.sqrt (1 - ‖w - 1‖ ^ 2 / (2 * (Fintype.card ι + 1)))) ^ n * ℓ *
        (Real.sqrt (Fintype.card ι) * Real.pi))) := by
  have hd0 : (0:ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨o⟩; exact_mod_cast Fintype.card_pos
  set B := (lam ^ 2 / 2 * (2 * L * M + M ^ 2) + (lam * (L + M)) ^ 3) * ‖w - 1‖ ^ 3 with hB
  set C0 := Real.sqrt (Fintype.card ι) * Real.pi with hC0
  set κ := Real.sqrt (1 - ‖w - 1‖ ^ 2 / (2 * (Fintype.card ι + 1))) with hκ
  have hx : ‖w - 1‖ ^ 2 / (2 * ((Fintype.card ι : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : ‖w - 1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    linarith
  have hκ2 : κ ^ 2 = 1 - ‖w - 1‖ ^ 2 / (2 * (Fintype.card ι + 1)) := Real.sq_sqrt (by linarith)
  have hκ1 : κ ≤ 1 := by
    rw [hκ]; refine Real.sqrt_le_one.mpr ?_
    have : 0 ≤ ‖w - 1‖ ^ 2 / (2 * ((Fintype.card ι : ℝ) + 1)) := by positivity
    linarith
  induction n with
  | zero =>
    intro g Γ ℓ h hL
    have hb : ∀ U, g U ≤ ∫ V, g V ∂(haarU ι) + ℓ * C0 := by
      intro U
      have h1 : ∫ _V, g U ∂(haarU ι) ≤ ∫ V, (g V + ℓ * C0) ∂(haarU ι) :=
        integral_mono (integrable_const _) (int_cont (h.cg.add continuous_const)) fun V => h.osc U V
      rw [integral_add (int_cont h.cg) (integrable_const _)] at h1
      simpa using h1
    calc _ ≤ ∫ _U, Real.exp (lam * (∫ V, g V ∂(haarU ι) + ℓ * C0)) ∂(haarU ι) :=
          integral_mono (int_cont (Real.continuous_exp.comp (continuous_const.mul h.cg)))
            (integrable_const _) fun U => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb U) hlam)
      _ = Real.exp (lam * (∫ V, g V ∂(haarU ι) + ℓ * C0)) := by simp
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ lam ^ 2 * ℓ ^ 2 / (Fintype.card ι : ℝ) := by positivity
          simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul]
          linarith
  | succ n ih =>
    intro g Γ ℓ h hL
    have hℓ : 0 ≤ ℓ := (nf_nonneg _).trans (h.bd 1)
    have h' := h.step o w hw hs
    rw [← hκ] at h'
    have hℓ' : κ * ℓ ≤ L := (mul_le_of_le_one_left hℓ hκ1).trans hL
    have h2 := ih _ _ _ h' hℓ'
    rw [mean_Pg o w hw h.cg] at h2
    set v := lam ^ 2 / 2 * (‖w - 1‖ ^ 2 * ℓ ^ 2 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))) with hv
    have hexpc : Continuous fun U => Real.exp (lam * g U) :=
      Real.continuous_exp.comp (continuous_const.mul h.cg)
    have hfub : ∫ U, Real.exp (lam * g U) ∂(haarU ι) =
        ∫ U, ∫ V, Real.exp (lam * g (U * xi o w hw V)) ∂(haarU ι) ∂(haarU ι) :=
      (mean_Pg o w hw hexpc).symm
    have hc2 : Continuous fun U => ∫ V, Real.exp (lam * g (U * xi o w hw V)) ∂(haarU ι) :=
      cont_param (fun U V => Real.exp (lam * g (U * xi o w hw V)))
        (hexpc.comp (continuous_fst.mul ((cont_xi o w hw).comp continuous_snd)))
    rw [hfub]
    calc _ ≤ ∫ U, Real.exp (v + B) * Real.exp (lam * Pg o w hw g U) ∂(haarU ι) := by
          refine integral_mono (int_cont hc2) (int_cont (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul h'.cg)))) fun U => ?_
          refine (mgf_step o w hw h hs hL hlam hsm U).trans (le_of_eq ?_)
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (v + B) * ∫ U, Real.exp (lam * Pg o w hw g U) ∂(haarU ι) := integral_const_mul _ _
      _ ≤ Real.exp (v + B) * _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by
          rw [← Real.exp_add]; congr 1
          have e1 : v + lam ^ 2 * (κ * ℓ) ^ 2 / Fintype.card ι = lam ^ 2 * ℓ ^ 2 / Fintype.card ι := by
            rw [mul_pow, hκ2, hv]; field_simp; ring
          have e2 : κ ^ n * (κ * ℓ) * C0 = κ ^ (n + 1) * ℓ * C0 := by ring
          rw [e2]; push_cast; linarith
end mgf

set_option maxHeartbeats 1000000 in
/-- exponential moment bound for functions with a uniform expansion -/
theorem Good.mgf [Nonempty ι] {g : UG ι → ℝ} {Γ : UG ι → Matrix ι ι ℂ} {ℓ M : ℝ} (h : Good g Γ ℓ M)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∫ U, Real.exp (lam * g U) ∂(haarU ι) ≤ Real.exp (lam * ∫ U, g U ∂(haarU ι) +
      lam ^ 2 * ℓ ^ 2 / Fintype.card ι) := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  have hd0 : (0:ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨o⟩; exact_mod_cast Fintype.card_pos
  have hℓ : 0 ≤ ℓ := (nf_nonneg _).trans (h.bd 1)
  have hM := h.M0
  set A0 := lam * ∫ U, g U ∂(haarU ι) + lam ^ 2 * ℓ ^ 2 / Fintype.card ι with hA0
  suffices H : ∀ ε : ℝ, 0 < ε → ∫ U, Real.exp (lam * g U) ∂(haarU ι) ≤ Real.exp (A0 + ε) by
    have hc : ContinuousWithinAt (fun ε : ℝ => Real.exp (A0 + ε)) (Set.Ioi 0) 0 :=
      (Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousWithinAt
    have hlim : Filter.Tendsto (fun ε : ℝ => Real.exp (A0 + ε)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.exp A0)) := by simpa using hc.tendsto
    exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => H ε hε)
  intro ε hε
  set C0 := Real.sqrt (Fintype.card ι) * Real.pi with hC0
  have hC00 : 0 ≤ C0 := by positivity
  set c := lam ^ 2 / 2 * (2 * ℓ * M + M ^ 2) + (lam * (ℓ + M)) ^ 3 with hc
  have hc0 : 0 ≤ c := by positivity
  set B := 2 * (lam * (ℓ * C0)) / ε with hB
  have hB0 : 0 ≤ B := by positivity
  set T := 4 * ((Fintype.card ι : ℝ) + 1) * B with hT
  have hT0 : 0 ≤ T := by positivity
  set s := min 1 (min (1 / (lam * (ℓ + M) + 1)) (ε / (2 * (c * (T + 1) + 1)))) with hs
  have hs0 : 0 < s := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ 1 / (lam * (ℓ + M) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ ε / (2 * (c * (T + 1) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  -- the phase
  set y := Real.sqrt (1 - s ^ 2 / 4) with hy
  have hy2 : y ^ 2 = 1 - s ^ 2 / 4 := Real.sq_sqrt (by
    have : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
    linarith)
  set w : ℂ := ⟨1 - s ^ 2 / 2, s * y⟩ with hwd
  have hw : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
    have : (1 - s ^ 2 / 2) * (1 - s ^ 2 / 2) + s * y * (s * y) = 1 := by
      have : s * y * (s * y) = s ^ 2 * y ^ 2 := by ring
      rw [this, hy2]; ring
    exact_mod_cast this
  have hws : ‖w - 1‖ = s := by
    have : ‖w - 1‖ ^ 2 = s ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [hwd, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      have : s * y * (s * y) = s ^ 2 * y ^ 2 := by ring
      rw [this, hy2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hs0.le).mp this
  set n := Nat.ceil (T / s ^ 2) with hn
  have hn1 : T / s ^ 2 ≤ n := Nat.le_ceil _
  have hn2 : (n:ℝ) < T / s ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsm : lam * (‖w - 1‖ * (ℓ + M)) ≤ 1 := by
    rw [hws]
    have h1 : s * (lam * (ℓ + M) + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hs2
    have h2 : s * (lam * (ℓ + M) + 1) = lam * (s * (ℓ + M)) + s := by ring
    rw [h2] at h1; linarith
  refine (mgf_iter o w hw (by rw [hws]; exact hs1) M ℓ lam hlam hsm n g Γ ℓ h le_rfl).trans ?_
  apply Real.exp_le_exp.mpr
  rw [hws, ← hc]
  have t1 : (n:ℝ) * (c * s ^ 3) ≤ ε / 2 := by
    have h1 : (n:ℝ) * s ^ 2 ≤ T + 1 := by
      have : (T / s ^ 2 + 1) * s ^ 2 = T + s ^ 2 := by field_simp
      have h2 := mul_le_mul_of_nonneg_right hn2.le (sq_nonneg s)
      have h3 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
      linarith
    have h2 : (n:ℝ) * (c * s ^ 3) ≤ c * (T + 1) * s := by
      calc _ = c * ((n:ℝ) * s ^ 2) * s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc0) hs0.le
    have h3 : s * (2 * (c * (T + 1) + 1)) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at hs3
    have h4 : s * (2 * (c * (T + 1) + 1)) = 2 * (c * (T + 1) * s) + 2 * s := by ring
    rw [h4] at h3; linarith
  have t2 : lam * (Real.sqrt (1 - s ^ 2 / (2 * (Fintype.card ι + 1))) ^ n * ℓ * C0) ≤ ε / 2 := by
    have h1 : Real.sqrt (1 - s ^ 2 / (2 * ((Fintype.card ι : ℝ) + 1))) ≤
        Real.exp (-(s ^ 2 / (4 * ((Fintype.card ι : ℝ) + 1)))) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
      have := Real.add_one_le_exp (-(s ^ 2 / (2 * ((Fintype.card ι : ℝ) + 1))))
      have e : ((2:ℕ):ℝ) * -(s ^ 2 / (4 * ((Fintype.card ι : ℝ) + 1))) =
          -(s ^ 2 / (2 * ((Fintype.card ι : ℝ) + 1))) := by push_cast; field_simp; ring
      rw [e]; linarith
    have h2 : Real.sqrt (1 - s ^ 2 / (2 * ((Fintype.card ι : ℝ) + 1))) ^ n ≤ Real.exp (-B) := by
      refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 n).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h3 : T ≤ n * s ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hn1
      have h4 : (n:ℝ) * -(s ^ 2 / (4 * ((Fintype.card ι : ℝ) + 1))) =
          -((n * s ^ 2) / (4 * ((Fintype.card ι : ℝ) + 1))) := by ring
      rw [h4, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    have h5 : Real.exp (-B) * (1 + B) ≤ 1 := by
      have := Real.add_one_le_exp B
      calc _ ≤ Real.exp (-B) * Real.exp B := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hP : 0 ≤ lam * (ℓ * C0) := by positivity
    have h6 : lam * (ℓ * C0) = B * ε / 2 := by rw [hB]; field_simp
    calc _ = Real.sqrt (1 - s ^ 2 / (2 * ((Fintype.card ι : ℝ) + 1))) ^ n * (lam * (ℓ * C0)) := by ring
      _ ≤ Real.exp (-B) * (lam * (ℓ * C0)) := mul_le_mul_of_nonneg_right h2 hP
      _ ≤ _ := by
          rw [h6]
          have h7 := Real.exp_pos (-B)
          have h8 : Real.exp (-B) * B ≤ 1 := by rw [mul_add, mul_one] at h5; linarith
          calc _ = Real.exp (-B) * B * (ε / 2) := by ring
            _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right h8 (by linarith)
            _ = _ := one_mul _
  linarith

/-- sharp Gaussian tail for limits of functions with a uniform expansion -/
theorem tail [Nonempty ι] (f : UG ι → ℝ) (hf : Continuous f) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (happ : ∀ δ : ℝ, 0 < δ → ∃ g Γ M, Good g Γ ℓ M ∧ ∀ U, |f U - g U| ≤ δ) (r : ℝ) (hr : 0 ≤ r) :
    (haarU ι).real {U | ∫ V, f V ∂(haarU ι) + r ≤ f U} ≤
      Real.exp (-((Fintype.card ι : ℝ) * r ^ 2) / (4 * ℓ ^ 2)) := by
  have hd0 : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hmgf : ∀ lam : ℝ, 0 ≤ lam → ∫ U, Real.exp (lam * f U) ∂(haarU ι) ≤
      Real.exp (lam * ∫ U, f U ∂(haarU ι) + lam ^ 2 * ℓ ^ 2 / Fintype.card ι) := by
    intro lam hlam
    set A0 := lam * ∫ U, f U ∂(haarU ι) + lam ^ 2 * ℓ ^ 2 / Fintype.card ι with hA0
    have H : ∀ δ : ℝ, 0 < δ → ∫ U, Real.exp (lam * f U) ∂(haarU ι) ≤ Real.exp (A0 + 2 * lam * δ) := by
      intro δ hδ
      obtain ⟨g, Γ, M, hg, hfg⟩ := happ δ hδ
      have h1 := hg.mgf lam hlam
      have h2 : ∫ U, g U ∂(haarU ι) ≤ ∫ U, f U ∂(haarU ι) + δ := by
        have : ∫ U, g U ∂(haarU ι) ≤ ∫ U, (f U + δ) ∂(haarU ι) :=
          integral_mono (int_cont hg.cg) (int_cont (hf.add continuous_const)) fun U => by
            have := (abs_le.mp (hfg U)).1; linarith
        rw [integral_add (int_cont hf) (integrable_const _)] at this
        simpa using this
      calc _ ≤ ∫ U, Real.exp (lam * δ) * Real.exp (lam * g U) ∂(haarU ι) := by
            refine integral_mono (int_cont (Real.continuous_exp.comp (continuous_const.mul hf)))
              (int_cont (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hg.cg))))
              fun U => ?_
            change _ ≤ Real.exp (lam * δ) * Real.exp (lam * g U)
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_left (abs_le.mp (hfg U)).2 hlam
            rw [mul_sub] at this; linarith
        _ = Real.exp (lam * δ) * ∫ U, Real.exp (lam * g U) ∂(haarU ι) := integral_const_mul _ _
        _ ≤ Real.exp (lam * δ) * _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ ≤ _ := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_left h2 hlam
            rw [hA0]; linarith
    have hlim : Filter.Tendsto (fun δ : ℝ => Real.exp (A0 + 2 * lam * δ)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.exp A0)) := by
      have hc : ContinuousWithinAt (fun δ : ℝ => Real.exp (A0 + 2 * lam * δ)) (Set.Ioi 0) 0 :=
        (Real.continuous_exp.comp (continuous_const.add
          (continuous_const.mul continuous_id))).continuousWithinAt
      simpa using hc.tendsto
    exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => H δ hδ)
  set lam := (Fintype.card ι : ℝ) * r / (2 * ℓ ^ 2) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have h1 := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := haarU ι) (X := f)
    (∫ V, f V ∂(haarU ι) + r) hlam0 (int_cont (Real.continuous_exp.comp (continuous_const.mul hf)))
  refine h1.trans ?_
  unfold ProbabilityTheory.mgf
  refine (mul_le_mul_of_nonneg_left (hmgf lam hlam0) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1
  rw [hlam]; field_simp; ring

end HConc
end part_C3

section part_C4
open Matrix MeasureTheory


namespace HConc
open QAdvFew.PoQOracle.Supplement

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- first-order expansion without a bound on the gradient -/
structure Pre (g : UG ι → ℝ) (Γ : UG ι → Matrix ι ι ℂ) (M : ℝ) : Prop where
  cg : Continuous g
  cG : Continuous Γ
  herm : ∀ U, (Γ U).IsHermitian
  tr0 : ∀ U, (Γ U).trace = 0
  M0 : 0 ≤ M
  T : ∀ U W : UG ι, |g (U * W) - g U - (Γ U * W).trace.im| ≤ M * nf ((W : Matrix ι ι ℂ) - 1) ^ 2

lemma Pre.sum {J : Type} (S : Finset J) {g : J → UG ι → ℝ} {Γ : J → UG ι → Matrix ι ι ℂ} {M : J → ℝ}
    (h : ∀ j, Pre (g j) (Γ j) (M j)) :
    Pre (fun U => ∑ j ∈ S, g j U) (fun U => ∑ j ∈ S, Γ j U) (∑ j ∈ S, M j) := by
  refine ⟨continuous_finset_sum _ fun j _ => (h j).cg, continuous_finset_sum _ fun j _ => (h j).cG,
    fun U => ?_, fun U => ?_, Finset.sum_nonneg fun j _ => (h j).M0, fun U W => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (h j).herm U
  · rw [trace_sum]; exact Finset.sum_eq_zero fun j _ => (h j).tr0 U
  · have : ∑ j ∈ S, g j (U * W) - ∑ j ∈ S, g j U - ((∑ j ∈ S, Γ j U) * (W : Matrix ι ι ℂ)).trace.im =
        ∑ j ∈ S, (g j (U * W) - g j U - (Γ j U * (W : Matrix ι ι ℂ)).trace.im) := by
      rw [Matrix.sum_mul, trace_sum, Complex.im_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [this, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (h j).T U W)

lemma Pre.smul {g : UG ι → ℝ} {Γ : UG ι → Matrix ι ι ℂ} {M : ℝ} (h : Pre g Γ M) (c : ℝ) (hc : 0 ≤ c) :
    Pre (fun U => c * g U) (fun U => (c : ℂ) • Γ U) (c * M) := by
  refine ⟨continuous_const.mul h.cg, Continuous.smul (f := fun _ : UG ι => (c : ℂ)) (g := Γ) continuous_const h.cG, fun U => ?_, fun U => ?_,
    mul_nonneg hc h.M0, fun U W => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, (h.herm U).eq, Complex.star_def, Complex.conj_ofReal]
  · rw [trace_smul, h.tr0, smul_zero]
  · have : c * g (U * W) - c * g U - (((c : ℂ) • Γ U) * (W : Matrix ι ι ℂ)).trace.im =
        c * (g (U * W) - g U - (Γ U * (W : Matrix ι ι ℂ)).trace.im) := by
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.im_ofReal_mul]; ring
    rw [this, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.T U W) hc

lemma nf_sub_one_le (W : UG ι) : nf ((W : Matrix ι ι ℂ) - 1) ≤ 2 * nf (1 : Matrix ι ι ℂ) := by
  have h := nf_sub (W : Matrix ι ι ℂ) 1
  have h2 : nf (W : Matrix ι ι ℂ) = nf (1 : Matrix ι ι ℂ) := by
    have := nf_left (W : Matrix ι ι ℂ) (ucl W) (1 : Matrix ι ι ℂ)
    rwa [Matrix.mul_one] at this
  linarith

/-- the quadratic function `U ↦ Re tr(Q U P U†)` -/
lemma Pre.quad (Q P : Matrix ι ι ℂ) (hQ : Q.IsHermitian) (hP : P.IsHermitian) (c : ℝ) :
    ∃ Γ : UG ι → Matrix ι ι ℂ, (∀ U, nf (Γ U) ≤ 2 * (nf Q * nf P)) ∧
      Pre (fun U : UG ι => (Q * ((U : Matrix ι ι ℂ) * P * (U : Matrix ι ι ℂ)ᴴ)).trace.re - c) Γ
        (2 * (nf Q * nf P)) := by
  set H : UG ι → Matrix ι ι ℂ := fun U => (U : Matrix ι ι ℂ)ᴴ * Q * U with hH
  have hHh : ∀ U, (H U)ᴴ = H U := fun U => by
    simp only [hH]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hQ.eq, Matrix.mul_assoc]
  have cH : Continuous H :=
    (cont_coe.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul cont_coe
  have nH : ∀ U, nf (H U) = nf Q := fun U => by
    simp only [hH]
    rw [nf_right _ (ucr U), nf_left _ (by rw [conjTranspose_conjTranspose]; exact ucr U)]
  have hPQ0 : 0 ≤ nf Q * nf P := mul_nonneg (nf_nonneg _) (nf_nonneg _)
  refine ⟨fun U => Complex.I • (P * H U - H U * P), fun U => ?_, ?_, ?_, fun U => ?_, fun U => ?_, ?_, ?_⟩
  · rw [nf_smul, Complex.norm_I, one_mul]
    have h1 := nf_sub (P * H U) (H U * P)
    have h2 := nf_mul P (H U)
    have h3 := nf_mul (H U) P
    rw [nH] at h2 h3; linarith
  · exact (Complex.continuous_re.comp ((continuous_const.matrix_mul ((cont_coe.matrix_mul
      continuous_const).matrix_mul cont_coe.matrix_conjTranspose)).matrix_trace)).sub continuous_const
  · exact Continuous.smul (f := fun _ : UG ι => Complex.I) (g := fun U => P * H U - H U * P)
      continuous_const ((continuous_const.matrix_mul cH).sub (cH.matrix_mul continuous_const))
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul P (H U),
      conjTranspose_mul (H U) P, hHh, hP.eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  · rw [trace_smul, trace_sub, Matrix.trace_mul_comm P, sub_self, smul_zero]
  · linarith
  · intro U W
    set D : Matrix ι ι ℂ := (W : Matrix ι ι ℂ) - 1 with hD
    have hW : (W : Matrix ι ι ℂ) = 1 + D := by rw [hD]; abel
    have e0 : ∀ V : UG ι, (Q * ((V : Matrix ι ι ℂ) * P * (V : Matrix ι ι ℂ)ᴴ)).trace = (H V * P).trace := by
      intro V
      calc _ = ((V : Matrix ι ι ℂ) * (P * (V : Matrix ι ι ℂ)ᴴ * Q)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (P * H V).trace := by
            rw [Matrix.trace_mul_comm]; simp only [hH, Matrix.mul_assoc]
        _ = _ := Matrix.trace_mul_comm _ _
    set h := H U with hh
    have hD0 : Dᴴ = -D - Dᴴ * D := by
      have h1 := ucl W
      rw [hW, conjTranspose_add, conjTranspose_one] at h1
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul] at h1
      have h2 : (1 : Matrix ι ι ℂ) + (D + (Dᴴ + Dᴴ * D)) = 1 + 0 := by
        refine Eq.trans ?_ (h1.trans (add_zero 1).symm); abel
      have h3 := add_left_cancel h2
      have h4 : Dᴴ - (-D - Dᴴ * D) = 0 := by rw [← h3]; abel
      exact sub_eq_zero.mp h4
    have e1 : (H (U * W) * P).trace = (h * P).trace + ((P * h - h * P) * D).trace +
        ((Dᴴ * h * (D * P)).trace - (Dᴴ * D * (h * P)).trace) := by
      have k1 : H (U * W) = (1 + D)ᴴ * h * (1 + D) := by
        have : ((U * W : UG ι) : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * W := rfl
        simp only [hh, hH]
        rw [this, ← hW, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      have k2 : (1 + D)ᴴ * h * (1 + D) * P = h * P + h * (D * P) + Dᴴ * (h * P) + Dᴴ * h * (D * P) := by
        rw [conjTranspose_add, conjTranspose_one]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        abel
      have k3 : (Dᴴ * (h * P)).trace = -(h * P * D).trace - (Dᴴ * D * (h * P)).trace := by
        conv_lhs => rw [hD0]
        rw [Matrix.sub_mul, Matrix.neg_mul, trace_sub, trace_neg, Matrix.trace_mul_comm D]
      have k4 : (h * (D * P)).trace = (P * h * D).trace := by
        rw [← Matrix.mul_assoc h D P, Matrix.trace_mul_comm (h * D) P, ← Matrix.mul_assoc P h D]
      rw [k1, k2, trace_add, trace_add, trace_add, k3, k4, Matrix.sub_mul (P * h) (h * P) D,
        trace_sub (P * h * D) (h * P * D)]; ring
    have e2 : (Complex.I • (P * h - h * P) * (W : Matrix ι ι ℂ)).trace.im =
        ((P * h - h * P) * D).trace.re := by
      rw [hW, Matrix.mul_add, Matrix.mul_one, trace_add, trace_smul, trace_sub, Matrix.trace_mul_comm P,
        sub_self, smul_zero, zero_add, Matrix.smul_mul, trace_smul, smul_eq_mul]
      simp
    change |(Q * (((U * W : UG ι) : Matrix ι ι ℂ) * P * ((U * W : UG ι) : Matrix ι ι ℂ)ᴴ)).trace.re - c -
      ((Q * ((U : Matrix ι ι ℂ) * P * (U : Matrix ι ι ℂ)ᴴ)).trace.re - c) -
      (Complex.I • (P * h - h * P) * (W : Matrix ι ι ℂ)).trace.im| ≤ _
    rw [e0, e0, e1, e2]
    have e3 : ((h * P).trace + ((P * h - h * P) * D).trace +
        ((Dᴴ * h * (D * P)).trace - (Dᴴ * D * (h * P)).trace)).re - c - ((H U * P).trace.re - c) -
        ((P * h - h * P) * D).trace.re =
        ((Dᴴ * h * (D * P)).trace - (Dᴴ * D * (h * P)).trace).re := by
      simp only [Complex.add_re]; ring
    rw [e3]
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have a1 := tr_cs (Dᴴ * h) (D * P)
    have a2 := tr_cs (Dᴴ * D) (h * P)
    have b1 := nf_mul Dᴴ h
    have b2 := nf_mul D P
    have b3 := nf_mul Dᴴ D
    have b4 := nf_mul h P
    rw [nf_ct] at b1 b3
    rw [hh, nH] at b1 b4
    have c1 := a1.trans (mul_le_mul b1 b2 (nf_nonneg _) (mul_nonneg (nf_nonneg _) (nf_nonneg _)))
    have c2 := a2.trans (mul_le_mul b3 b4 (nf_nonneg _) (mul_nonneg (nf_nonneg _) (nf_nonneg _)))
    nlinarith

/-! ### smoothing the absolute value -/
noncomputable def sm (δ t : ℝ) : ℝ := Real.sqrt (t ^ 2 + δ ^ 2)

lemma sm_pos (δ t : ℝ) (hδ : 0 < δ) : 0 < sm δ t := Real.sqrt_pos.mpr (by positivity)
lemma sm_sq (δ t : ℝ) : sm δ t ^ 2 = t ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
lemma sm_ge (δ t : ℝ) (hδ : 0 < δ) : δ ≤ sm δ t := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
lemma abs_le_sm (δ t : ℝ) : |t| ≤ sm δ t := Real.abs_le_sqrt (by nlinarith [sq_nonneg δ])
lemma sm_le (δ t : ℝ) (hδ : 0 < δ) : sm δ t ≤ |t| + δ := by
  have h1 := sm_sq δ t
  have h2 := sm_pos δ t hδ
  have h3 := sq_abs t
  have h4 := abs_nonneg t
  nlinarith

lemma sm_taylor (δ s t : ℝ) (hδ : 0 < δ) :
    |sm δ t - sm δ s - s / sm δ s * (t - s)| ≤ (t - s) ^ 2 / (2 * δ) := by
  have hs := sm_pos δ s hδ
  have ht := sm_pos δ t hδ
  have hs2 := sm_sq δ s
  have ht2 := sm_sq δ t
  set a := sm δ s with ha
  set b := sm δ t with hb
  have key : a * b ≥ s * t + δ ^ 2 := by
    have : (s * t + δ ^ 2) ^ 2 ≤ (a * b) ^ 2 := by
      rw [mul_pow, hs2, ht2]; nlinarith [sq_nonneg (δ * (s - t))]
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  have e : b - a - s / a * (t - s) = (a * b - (s * t + δ ^ 2)) / a := by
    field_simp; nlinarith
  rw [e, abs_of_nonneg (div_nonneg (by linarith) hs.le), div_le_div_iff₀ hs (by positivity)]
  have h1 : 2 * (a * b - (s * t + δ ^ 2)) ≤ (t - s) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 := sm_ge δ s hδ
  have h3 : 0 ≤ a * b - (s * t + δ ^ 2) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 h3, sq_nonneg (t - s)]

lemma sm_lip (δ s t : ℝ) (hδ : 0 < δ) : |sm δ t - sm δ s| ≤ |t - s| := by
  have hs := sm_pos δ s hδ
  have ht := sm_pos δ t hδ
  have hs2 := sm_sq δ s
  have ht2 := sm_sq δ t
  have h1 := abs_le_sm δ s
  have h2 := abs_le_sm δ t
  have e : (sm δ t - sm δ s) * (sm δ t + sm δ s) = (t - s) * (t + s) := by nlinarith
  have e2 : |sm δ t - sm δ s| * (sm δ t + sm δ s) = |t - s| * |t + s| := by
    rw [← abs_of_pos (add_pos ht hs), ← abs_mul, e, abs_mul]
  have e3 : |t + s| ≤ sm δ t + sm δ s := (abs_add_le _ _).trans (add_le_add h2 h1)
  have e4 := mul_le_mul_of_nonneg_left e3 (abs_nonneg (t - s))
  rw [← e2] at e4
  exact le_of_mul_le_mul_right e4 (add_pos ht hs)

lemma cont_sm (δ : ℝ) : Continuous (sm δ) :=
  Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)

lemma Pre.smooth {q : UG ι → ℝ} {Γ : UG ι → Matrix ι ι ℂ} {M G δ : ℝ} (h : Pre q Γ M)
    (hG : ∀ U, nf (Γ U) ≤ G) (hG0 : 0 ≤ G) (hδ : 0 < δ) :
    Pre (fun U => sm δ (q U)) (fun U => ((q U / sm δ (q U) : ℝ) : ℂ) • Γ U)
      (M + (G + M * (2 * nf (1 : Matrix ι ι ℂ))) ^ 2 / (2 * δ)) := by
  have hM := h.M0
  have hd : ∀ U, |q U / sm δ (q U)| ≤ 1 := by
    intro U
    rw [abs_div, abs_of_pos (sm_pos δ _ hδ), div_le_one (sm_pos δ _ hδ)]
    exact abs_le_sm _ _
  refine ⟨(cont_sm δ).comp h.cg, ?_, fun U => ?_, fun U => ?_, by positivity, fun U W => ?_⟩
  · exact (Complex.continuous_ofReal.comp (h.cg.div ((cont_sm δ).comp h.cg)
      fun U => (sm_pos δ _ hδ).ne')).smul h.cG
  · rw [Matrix.IsHermitian, conjTranspose_smul, (h.herm U).eq, Complex.star_def, Complex.conj_ofReal]
  · rw [trace_smul, h.tr0, smul_zero]
  · set D := nf ((W : Matrix ι ι ℂ) - 1) with hD
    have hD0 : 0 ≤ D := nf_nonneg _
    have hD1 : D ≤ 2 * nf (1 : Matrix ι ι ℂ) := nf_sub_one_le W
    have hT := h.T U W
    set τ := (Γ U * (W : Matrix ι ι ℂ)).trace.im with hτ
    have hτb : |τ| ≤ G * D := by
      have k2 : (Γ U * (W : Matrix ι ι ℂ)).trace = (Γ U * ((W : Matrix ι ι ℂ) - 1)).trace := by
        rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, h.tr0, sub_zero]
      rw [hτ, k2]
      exact (Complex.abs_im_le_norm _).trans ((tr_cs _ _).trans (mul_le_mul_of_nonneg_right (hG U) hD0))
    have hqd : |q (U * W) - q U| ≤ (G + M * (2 * nf (1 : Matrix ι ι ℂ))) * D := by
      have e : q (U * W) - q U = (q (U * W) - q U - τ) + τ := by ring
      have h1 := abs_add_le (q (U * W) - q U - τ) τ
      rw [← e] at h1
      have h2 : M * D ^ 2 ≤ M * (2 * nf (1 : Matrix ι ι ℂ)) * D := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD1 hD0) hM
        nlinarith
      nlinarith
    have hqd2 : (q (U * W) - q U) ^ 2 ≤ (G + M * (2 * nf (1 : Matrix ι ι ℂ))) ^ 2 * D ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hqd 2
    have hst := sm_taylor δ (q U) (q (U * W)) hδ
    have e1 : ((((q U / sm δ (q U) : ℝ) : ℂ) • Γ U) * (W : Matrix ι ι ℂ)).trace.im =
        q U / sm δ (q U) * τ := by
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.im_ofReal_mul]
    change |sm δ (q (U * W)) - sm δ (q U) - _| ≤ _
    rw [e1]
    have e2 : sm δ (q (U * W)) - sm δ (q U) - q U / sm δ (q U) * τ =
        (sm δ (q (U * W)) - sm δ (q U) - q U / sm δ (q U) * (q (U * W) - q U)) +
          q U / sm δ (q U) * (q (U * W) - q U - τ) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    have e3 : |q U / sm δ (q U) * (q (U * W) - q U - τ)| ≤ M * D ^ 2 := by
      rw [abs_mul]
      calc _ ≤ 1 * (M * D ^ 2) := mul_le_mul (hd U) hT (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have e4 : (q (U * W) - q U) ^ 2 / (2 * δ) ≤
        (G + M * (2 * nf (1 : Matrix ι ι ℂ))) ^ 2 / (2 * δ) * D ^ 2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hqd2 (by positivity)
    linarith

/-- a Lipschitz bound controls the gradient -/
lemma Pre.good {g : UG ι → ℝ} {Γ : UG ι → Matrix ι ι ℂ} {M L : ℝ} (h : Pre g Γ M) (hL : 0 ≤ L)
    (hlip : ∀ U W : UG ι, g (U * W) - g U ≤ L * nf ((W : Matrix ι ι ℂ) - 1)) : Good g Γ L M := by
  refine ⟨h.cg, h.cG, h.herm, h.tr0, fun U => ?_, h.M0, h.T⟩
  have hM := h.M0
  set K := Γ U with hKd
  have hK : K.IsHermitian := h.herm U
  set k := nf K with hk
  have hk0 : 0 ≤ k := nf_nonneg _
  have key : ∀ t : ℝ, 0 < t → k ^ 2 ≤ L * k + t * (2 * k ^ 3 + M * k ^ 2) := by
    intro t ht
    set A := EU K hK t with hA
    have hq := EU_sub_one K hK t
    rw [abs_of_pos ht] at hq
    set R : Matrix ι ι ℂ := (A : Matrix ι ι ℂ) - 1 - (Complex.I * t) • K with hR
    have hr : nf R ≤ 2 * t ^ 2 * k ^ 2 := EU_rem K hK t
    have hAe : (A : Matrix ι ι ℂ) = 1 + ((Complex.I * t) • K + R) := by rw [hR]; abel
    have h1 := (abs_le.mp (h.T U A)).1
    have h2 := hlip U A
    have h3 : t * k ^ 2 - k * (2 * t ^ 2 * k ^ 2) ≤ (K * (A : Matrix ι ι ℂ)).trace.im := by
      rw [hAe, Matrix.mul_add, Matrix.mul_one, trace_add, hKd, h.tr0, ← hKd, zero_add, Matrix.mul_add,
        trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.add_im]
      have e1 : (K * K).trace = ((k ^ 2 : ℝ) : ℂ) := by
        have := nf_tr K; rwa [hK.eq] at this
      have e2 : (Complex.I * t * (K * K).trace).im = t * k ^ 2 := by
        rw [e1, Complex.im_mul_ofReal]; simp
      have e3 := (tr_cs K R).trans (mul_le_mul_of_nonneg_left hr (nf_nonneg K))
      have e4 := (abs_le.mp ((Complex.abs_im_le_norm (K * R).trace).trans e3)).1
      rw [e2]; linarith
    have h4 : nf ((A : Matrix ι ι ℂ) - 1) ^ 2 ≤ (t * k) ^ 2 := pow_le_pow_left₀ (nf_nonneg _) hq 2
    have h5 := mul_le_mul_of_nonneg_left h4 hM
    have h6 := mul_le_mul_of_nonneg_left hq hL
    have fin : t * k ^ 2 ≤ t * (L * k + t * (2 * k ^ 3 + M * k ^ 2)) := by nlinarith
    exact le_of_mul_le_mul_left fin ht
  have hfin : k ^ 2 ≤ L * k := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set C := 2 * k ^ 3 + M * k ^ 2 with hC
    have hC0 : 0 ≤ C := by positivity
    have h1 := key (ε / (C + 1)) (by positivity)
    have h2 : ε / (C + 1) * C ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rcases hk0.eq_or_lt with h0 | h0
  · rw [← h0]; exact hL
  · have : k * k ≤ L * k := by nlinarith
    exact le_of_mul_le_mul_right this h0

end HConc
end part_C4

section part_C5
open Matrix MeasureTheory


namespace HConc
open QAdvFew.PoQOracle.Supplement
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Quadratic forms -/

/-- `⟨u|Q|v⟩` -/
noncomputable def bf (Q : Matrix ι ι ℂ) (u v : ι → ℂ) : ℂ := star u ⬝ᵥ (Q *ᵥ v)

noncomputable def n2 (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma n2_nonneg (v : ι → ℂ) : 0 ≤ n2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma n2_eq (v : ι → ℂ) : star v ⬝ᵥ v = ((n2 v : ℝ) : ℂ) := by
  simp [dotProduct, n2, Complex.conj_mul']

lemma trace_quad (Q U : Matrix ι ι ℂ) (v : ι → ℂ) :
    (Q * (U * vecMulVec v (star v) * Uᴴ)).trace = bf Q (U *ᵥ v) (U *ᵥ v) := by
  have : U * vecMulVec v (star v) * Uᴴ = vecMulVec (U *ᵥ v) (star (U *ᵥ v)) := by
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]
  rw [this, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]; rfl

lemma bf_cs (Q : Matrix ι ι ℂ) (hQ : Q.PosSemidef) (u v : ι → ℂ) :
    ‖bf Q u v‖ ≤ Real.sqrt (bf Q u u).re * Real.sqrt (bf Q v v).re := by
  obtain ⟨R, rfl⟩ := psd_fac hQ
  have e : ∀ a b : ι → ℂ, bf (Rᴴ * R) a b = star (R *ᵥ a) ⬝ᵥ (R *ᵥ b) := by
    intro a b
    unfold bf
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  have e2 : ∀ a : ι → ℂ, (bf (Rᴴ * R) a a).re = n2 (R *ᵥ a) := by
    intro a; rw [e, n2_eq, Complex.ofReal_re]
  rw [e2, e2, e]
  unfold dotProduct n2
  refine (norm_sum_le _ _).trans ?_
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖(R *ᵥ u) i‖) (fun i => ‖(R *ᵥ v) i‖)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) this
  rw [norm_mul, Pi.star_apply, norm_star]

lemma bf_sum {X : Type} [Fintype X] (Q : X → Matrix ι ι ℂ) (hQ : ∀ x, (Q x).PosSemidef) (k : ℝ)
    (hk : 0 ≤ k) (hs : ((k : ℂ) • (1 : Matrix ι ι ℂ) - ∑ x, Q x).PosSemidef) (u v : ι → ℂ) :
    ∑ x, ‖bf (Q x) u v‖ ≤ k * (Real.sqrt (n2 u) * Real.sqrt (n2 v)) := by
  have h1 : ∀ w : ι → ℂ, ∑ x, (bf (Q x) w w).re ≤ k * n2 w := by
    intro w
    have h := (Complex.nonneg_iff.mp (hs.dotProduct_mulVec_nonneg w)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      n2_eq, Matrix.sum_mulVec, dotProduct_sum] at h
    rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.re_sum] at h
    unfold bf; linarith
  have h0 : ∀ x w, 0 ≤ (bf (Q x) w w).re := fun x w =>
    (Complex.nonneg_iff.mp ((hQ x).dotProduct_mulVec_nonneg w)).1
  calc _ ≤ ∑ x, Real.sqrt (bf (Q x) u u).re * Real.sqrt (bf (Q x) v v).re :=
        Finset.sum_le_sum fun x _ => bf_cs _ (hQ x) u v
    _ ≤ Real.sqrt (∑ x, Real.sqrt (bf (Q x) u u).re ^ 2) * Real.sqrt (∑ x, Real.sqrt (bf (Q x) v v).re ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (k * n2 u) * Real.sqrt (k * n2 v) := by
        simp_rw [Real.sq_sqrt (h0 _ _)]
        exact mul_le_mul (Real.sqrt_le_sqrt (h1 u)) (Real.sqrt_le_sqrt (h1 v)) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul hk, Real.sqrt_mul hk]
        have := Real.mul_self_sqrt hk
        calc _ = (Real.sqrt k * Real.sqrt k) * (Real.sqrt (n2 u) * Real.sqrt (n2 v)) := by ring
          _ = _ := by rw [this]

lemma bf_diff (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian) (a b : ι → ℂ) :
    (bf Q b b).re - (bf Q a a).re = (bf Q (b - a) (b + a)).re := by
  have h : (bf Q b a).re = (bf Q a b).re := by
    have : bf Q b a = star (bf Q a b) := by
      unfold bf
      rw [star_dotProduct, star_mulVec, hQ.eq, ← dotProduct_mulVec]
    rw [this, Complex.star_def, Complex.conj_re]
  unfold bf at *
  rw [star_sub, sub_dotProduct, Matrix.mulVec_add, dotProduct_add, dotProduct_add]
  simp only [Complex.sub_re, Complex.add_re]; linarith

lemma n2_mulVec (U : UG ι) (v : ι → ℂ) : n2 ((U : Matrix ι ι ℂ) *ᵥ v) = n2 v := by
  have h : ((n2 ((U : Matrix ι ι ℂ) *ᵥ v) : ℝ) : ℂ) = ((n2 v : ℝ) : ℂ) := by
    rw [← n2_eq, ← n2_eq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ucl, one_mulVec]
  exact_mod_cast h

lemma sqrt_n2_add (u v : ι → ℂ) : Real.sqrt (n2 (u + v)) ≤ Real.sqrt (n2 u) + Real.sqrt (n2 v) := by
  have e : ∀ w : ι → ℂ, Real.sqrt (n2 w) = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ := by
    intro w; rw [EuclideanSpace.norm_eq]; rfl
  rw [e, e, e]; exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v)

section bessel
variable {μ : Type} [Fintype μ] [DecidableEq μ]

lemma bessel (Ψ : Matrix ι μ ℂ) (hΨ : Ψᴴ * Ψ = 1) (Δ : Matrix ι ι ℂ) : nf (Δ * Ψ) ≤ nf Δ := by
  set R : Matrix ι ι ℂ := 1 - Ψ * Ψᴴ with hR
  have hRh : Rᴴ = R := by
    rw [hR, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPP : (Ψ * Ψᴴ) * (Ψ * Ψᴴ) = Ψ * Ψᴴ := by
    calc _ = Ψ * (Ψᴴ * Ψ) * Ψᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΨ, Matrix.mul_one]
  have hRR : R * R = R := by
    rw [hR, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]; simp
  have h1 : ((nf (Δ * R) ^ 2 : ℝ) : ℂ) = (Δᴴ * Δ * R).trace := by
    rw [← nf_tr, conjTranspose_mul, hRh]
    calc _ = (R * (Δᴴ * Δ * R)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc _ R R, hRR]
  have h2 : ((nf (Δ * Ψ) ^ 2 : ℝ) : ℂ) = (Δᴴ * Δ * (Ψ * Ψᴴ)).trace := by
    rw [← nf_tr, conjTranspose_mul]
    calc _ = (Ψᴴ * (Δᴴ * Δ * Ψ)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h3 : ((nf Δ ^ 2 : ℝ) : ℂ) = ((nf (Δ * Ψ) ^ 2 : ℝ) : ℂ) + ((nf (Δ * R) ^ 2 : ℝ) : ℂ) := by
    rw [h1, h2, ← nf_tr, ← trace_add, ← Matrix.mul_add, hR, add_sub_cancel, Matrix.mul_one]
  have h4 : nf Δ ^ 2 = nf (Δ * Ψ) ^ 2 + nf (Δ * R) ^ 2 := by exact_mod_cast h3
  refine (abs_le_of_sq_le_sq' ?_ (nf_nonneg _)).2
  nlinarith [sq_nonneg (nf (Δ * R))]

lemma nf_one_sq (κ : Type) [Fintype κ] [DecidableEq κ] : nf (1 : Matrix κ κ ℂ) ^ 2 = Fintype.card κ := by
  rw [← diagonal_one, nf_diag]; simp

variable (ψ : μ → ι → ℂ) (hψ : ∀ i j, ∑ a, star (ψ i a) * ψ j a = if i = j then 1 else 0)
include hψ

lemma psi_iso : (Matrix.of fun a m => ψ m a)ᴴ * (Matrix.of fun a m => ψ m a) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← hψ i j]
  rfl

lemma card_le_dim : (Fintype.card μ : ℝ) ≤ Fintype.card ι := by
  have h := bessel _ (psi_iso ψ hψ) 1
  rw [Matrix.one_mul] at h
  have h2 := pow_le_pow_left₀ (nf_nonneg _) h 2
  rw [nf_one_sq] at h2
  have h3 := nf_tr (Matrix.of fun a m => ψ m a)
  rw [psi_iso ψ hψ, trace_one] at h3
  have h4 : (Fintype.card μ : ℝ) = nf (Matrix.of fun a m => ψ m a) ^ 2 := by exact_mod_cast h3
  rw [h4]; exact h2

lemma n2_unit (m : μ) : n2 (ψ m) = 1 := by
  have h := hψ m m
  rw [if_pos rfl] at h
  have h2 := n2_eq (ψ m)
  simp only [dotProduct, Pi.star_apply] at h2
  rw [h] at h2; exact_mod_cast h2.symm

lemma sum_delta (Δ : Matrix ι ι ℂ) :
    ∑ m, Real.sqrt (n2 (Δ *ᵥ ψ m)) ≤ Real.sqrt (Fintype.card μ) * nf Δ := by
  have h := bessel _ (psi_iso ψ hψ) Δ
  have e : nf (Δ * Matrix.of fun a m => ψ m a) = Real.sqrt (∑ m, Real.sqrt (n2 (Δ *ᵥ ψ m)) ^ 2) := by
    unfold nf; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.sq_sqrt (n2_nonneg _)]; rfl
  rw [e] at h
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : μ => (1:ℝ)) (fun m => Real.sqrt (n2 (Δ *ᵥ ψ m)))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
end bessel

/-! ### Transitivity on unit vectors -/
lemma exists_unitary (o : ι) (v : ι → ℂ) (hv : n2 v = 1) :
    ∃ B : UG ι, ∀ a, (B : Matrix ι ι ℂ) a o = v a := by
  have hn : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (n2 v) = 1
    rw [hv, Real.sqrt_one]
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

lemma bf_col (o : ι) (Q : Matrix ι ι ℂ) (v : ι → ℂ) (B U : UG ι) (hB : ∀ a, (B : Matrix ι ι ℂ) a o = v a) :
    bf Q ((U : Matrix ι ι ℂ) *ᵥ v) ((U : Matrix ι ι ℂ) *ᵥ v) = ev o Q (U * B) := by
  have h : ∀ a, ((U * B : UG ι) : Matrix ι ι ℂ) a o = ((U : Matrix ι ι ℂ) *ᵥ v) a := by
    intro a
    change ((U : Matrix ι ι ℂ) * (B : Matrix ι ι ℂ)) a o = _
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [hB]
  unfold ev bf
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_apply, h, Pi.star_apply, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [h]

lemma cont_bf (Q : Matrix ι ι ℂ) (v : ι → ℂ) :
    Continuous fun U : UG ι => bf Q ((U : Matrix ι ι ℂ) *ᵥ v) ((U : Matrix ι ι ℂ) *ᵥ v) := by
  simp_rw [← trace_quad]
  exact (continuous_const.matrix_mul ((cont_coe.matrix_mul
      continuous_const).matrix_mul cont_coe.matrix_conjTranspose)).matrix_trace

lemma mean_dev (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian) (v : ι → ℂ) (hv : n2 v = 1) (s : ℝ) (hs : 0 < s)
    (hsq : nf Q ≤ s * Fintype.card ι) :
    ∫ U : UG ι, |(bf Q ((U : Matrix ι ι ℂ) *ᵥ v) ((U : Matrix ι ι ℂ) *ᵥ v)).re - Q.trace.re / Fintype.card ι|
      ∂(haarU ι) ≤ s := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [n2] at hv
  obtain ⟨o⟩ := hne
  have hd0 : (0:ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨o⟩; exact_mod_cast Fintype.card_pos
  obtain ⟨B, hB⟩ := exists_unitary o v hv
  simp_rw [fun U : UG ι => bf_col o Q v B U hB]
  rw [rinv B fun U => |(ev o Q U).re - Q.trace.re / Fintype.card ι|]
  set τ := Q.trace.re with hτ
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have ce : Continuous fun U => (ev o Q U).re := Complex.continuous_re.comp (cont_ev o Q)
  calc _ ≤ ∫ U, ((1 / (2 * s)) * (ev o Q U).re ^ 2 - (1 / s * (τ / d)) * (ev o Q U).re +
        ((1 / (2 * s)) * (τ / d) ^ 2 + s / 2)) ∂(haarU ι) := by
        refine integral_mono (int_cont (ce.sub continuous_const).abs)
          (int_cont (((continuous_const.mul (ce.pow 2)).sub (continuous_const.mul ce)).add
            continuous_const)) fun U => ?_
        set y := (ev o Q U).re - τ / d with hy
        have e : (1 / (2 * s)) * (ev o Q U).re ^ 2 - (1 / s * (τ / d)) * (ev o Q U).re +
            ((1 / (2 * s)) * (τ / d) ^ 2 + s / 2) - |y| = (|y| - s) ^ 2 / (2 * s) := by
          have h1 : (|y| - s) ^ 2 = y ^ 2 - 2 * s * |y| + s ^ 2 := by rw [sub_sq, sq_abs]; ring
          rw [h1, hy]; field_simp; ring
        have h2 : 0 ≤ (|y| - s) ^ 2 / (2 * s) := by positivity
        change |y| ≤ _
        linarith
    _ = (1 / (2 * s)) * ((nf Q ^ 2 + τ ^ 2) / (d * (d + 1)) - τ ^ 2 / d ^ 2) + s / 2 := by
        rw [integral_add (int_cont (F := fun U => (1 / (2 * s)) * (ev o Q U).re ^ 2 -
            (1 / s * (τ / d)) * (ev o Q U).re) ((continuous_const.mul (ce.pow 2)).sub (continuous_const.mul ce)))
          (integrable_const _), integral_sub (int_cont (F := fun U => (1 / (2 * s)) * (ev o Q U).re ^ 2)
            (continuous_const.mul (ce.pow 2)))
          (int_cont (F := fun U => (1 / s * (τ / d)) * (ev o Q U).re) (continuous_const.mul ce)), integral_const_mul, integral_const_mul,
          second_ev o Q hQ, mean_ev o Q hQ, ← hτ, ← hd]
        simp only [integral_const, probReal_univ, one_smul]
        field_simp; ring
    _ ≤ _ := by
        have h1 : (nf Q ^ 2 + τ ^ 2) / (d * (d + 1)) ≤ (nf Q ^ 2 + τ ^ 2) / d ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        have h2 : nf Q ^ 2 / d ^ 2 ≤ s ^ 2 := by
          rw [div_le_iff₀ (by positivity), ← mul_pow]
          exact pow_le_pow_left₀ (nf_nonneg _) hsq 2
        have h1' : (nf Q ^ 2 + τ ^ 2) / d ^ 2 = nf Q ^ 2 / d ^ 2 + τ ^ 2 / d ^ 2 := add_div _ _ _
        have h3 : (nf Q ^ 2 + τ ^ 2) / (d * (d + 1)) - τ ^ 2 / d ^ 2 ≤ s ^ 2 := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / (2 * s) by positivity)
        have h5 : 1 / (2 * s) * s ^ 2 = s / 2 := by field_simp
        linarith

/-! ### Deviation functions -/
section devsec
variable {μ X : Type} [Fintype μ] [DecidableEq μ] [Fintype X]

noncomputable def dv (ψ : μ → ι → ℂ) (Q : X → Matrix ι ι ℂ) (c : X → ℝ) (U : UG ι) : ℝ :=
  ∑ m, ∑ x, ((Fintype.card μ : ℝ))⁻¹ *
    |(bf (Q x) ((U : Matrix ι ι ℂ) *ᵥ ψ m) ((U : Matrix ι ι ℂ) *ᵥ ψ m)).re - c x|

lemma cont_dv (ψ : μ → ι → ℂ) (Q : X → Matrix ι ι ℂ) (c : X → ℝ) : Continuous (dv ψ Q c) :=
  continuous_finset_sum _ fun m _ => continuous_finset_sum _ fun x _ =>
    continuous_const.mul ((Complex.continuous_re.comp (cont_bf (Q x) (ψ m))).sub continuous_const).abs

variable (ψ : μ → ι → ℂ) (hψ : ∀ i j, ∑ a, star (ψ i a) * ψ j a = if i = j then 1 else 0)
  (Q : X → Matrix ι ι ℂ) (hQ : ∀ x, (Q x).PosSemidef) (k : ℝ) (hk : 0 ≤ k)
  (hs : ((k : ℂ) • (1 : Matrix ι ι ℂ) - ∑ x, Q x).PosSemidef) (c : X → ℝ)
include hψ hQ hk hs

lemma lip_dv (U W : UG ι) :
    ∑ m, ∑ x, ((Fintype.card μ : ℝ))⁻¹ *
      |(bf (Q x) (((U * W : UG ι) : Matrix ι ι ℂ) *ᵥ ψ m) (((U * W : UG ι) : Matrix ι ι ℂ) *ᵥ ψ m)).re -
        (bf (Q x) ((U : Matrix ι ι ℂ) *ᵥ ψ m) ((U : Matrix ι ι ℂ) *ᵥ ψ m)).re| ≤
      2 * k / Real.sqrt (Fintype.card μ) * nf ((W : Matrix ι ι ℂ) - 1) := by
  set N : ℝ := (Fintype.card μ : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hm : ∀ m, ∑ x, |(bf (Q x) (((U * W : UG ι) : Matrix ι ι ℂ) *ᵥ ψ m)
      (((U * W : UG ι) : Matrix ι ι ℂ) *ᵥ ψ m)).re -
        (bf (Q x) ((U : Matrix ι ι ℂ) *ᵥ ψ m) ((U : Matrix ι ι ℂ) *ᵥ ψ m)).re| ≤
      2 * k * Real.sqrt (n2 ((((U * W : UG ι) : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ)) *ᵥ ψ m)) := by
    intro m
    set b := ((U * W : UG ι) : Matrix ι ι ℂ) *ᵥ ψ m with hb
    set a := (U : Matrix ι ι ℂ) *ᵥ ψ m with ha
    have h1 : (((U * W : UG ι) : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ)) *ᵥ ψ m = b - a := Matrix.sub_mulVec _ _ _
    have h2 : Real.sqrt (n2 (b + a)) ≤ 2 := by
      refine (sqrt_n2_add b a).trans ?_
      rw [hb, ha, n2_mulVec, n2_mulVec, n2_unit ψ hψ, Real.sqrt_one]; norm_num
    rw [h1]
    calc _ ≤ ∑ x, ‖bf (Q x) (b - a) (b + a)‖ := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [bf_diff _ (hQ x).isHermitian]; exact Complex.abs_re_le_norm _
      _ ≤ k * (Real.sqrt (n2 (b - a)) * Real.sqrt (n2 (b + a))) := bf_sum Q hQ k hk hs _ _
      _ ≤ k * (Real.sqrt (n2 (b - a)) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) hk
      _ = _ := by ring
  have hΔ : nf (((U * W : UG ι) : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ)) = nf ((W : Matrix ι ι ℂ) - 1) := by
    have : ((U * W : UG ι) : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * ((W : Matrix ι ι ℂ) - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one]; rfl
    rw [this, nf_left _ (ucl U)]
  simp_rw [← Finset.mul_sum]
  calc _ ≤ N⁻¹ * ∑ m, 2 * k * Real.sqrt (n2 ((((U * W : UG ι) : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ)) *ᵥ ψ m)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hm m) (inv_nonneg.mpr hN0)
    _ ≤ N⁻¹ * (2 * k * (Real.sqrt N * nf ((W : Matrix ι ι ℂ) - 1))) := by
        rw [← Finset.mul_sum, ← hΔ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_delta ψ hψ _) (by linarith))
          (inv_nonneg.mpr hN0)
    _ = _ := by
        rcases hN0.eq_or_lt with h | h
        · rw [← h]; simp
        · have h3 : N⁻¹ * Real.sqrt N = (Real.sqrt N)⁻¹ := by
            rw [inv_mul_eq_div, Real.sqrt_div_self', one_div]
          calc _ = (N⁻¹ * Real.sqrt N) * (2 * k * nf ((W : Matrix ι ι ℂ) - 1)) := by ring
            _ = _ := by rw [h3]; ring

theorem tail_dv [Nonempty ι] [Nonempty μ] (hkp : 0 < k) (E : ℝ) (hE : ∫ U, dv ψ Q c U ∂(haarU ι) ≤ E)
    (r : ℝ) (hr : 0 ≤ r) :
    (haarU ι).real {U | E + r ≤ dv ψ Q c U} ≤
      Real.exp (-((Fintype.card μ : ℝ) ^ 2 * r ^ 2) / (16 * k ^ 2)) := by
  set N : ℝ := (Fintype.card μ : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hsN := Real.sqrt_pos.mpr hN0
  set L := 2 * k / Real.sqrt N with hL
  have hL0 : 0 < L := by positivity
  have h := tail (dv ψ Q c) (cont_dv ψ Q c) L hL0 ?_ r hr
  · refine (measureReal_mono fun U hU => ?_).trans (h.trans ?_)
    · simp only [Set.mem_setOf_eq] at hU ⊢; linarith
    · apply Real.exp_le_exp.mpr
      have hd := card_le_dim ψ hψ
      have hL2 : L ^ 2 = 4 * k ^ 2 / N := by
        rw [hL, div_pow, Real.sq_sqrt hN0.le]; ring
      rw [hL2]
      have e : -((Fintype.card ι : ℝ) * r ^ 2) / (4 * (4 * k ^ 2 / N)) =
          -((Fintype.card ι : ℝ) * N * r ^ 2) / (16 * k ^ 2) := by field_simp; ring
      rw [e]
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      rw [sq N]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hN0.le) (sq_nonneg _)
  · intro δ hδ
    set nx : ℝ := (Fintype.card X : ℝ) with hnx
    set δ' := δ / (nx + 1) with hδ'
    have hnx0 : 0 ≤ nx := by positivity
    have hδ0 : 0 < δ' := by positivity
    have hP : ∀ m, (vecMulVec (ψ m) (star (ψ m))).IsHermitian := by
      intro m; ext i j; simp [vecMulVec_apply, mul_comm]
    choose Γ hΓ1 hΓ2 using fun (m : μ) (x : X) => Pre.quad (Q x) (vecMulVec (ψ m) (star (ψ m)))
      (hQ x).isHermitian (hP m) (c x)
    have p1 := fun m x => (hΓ2 m x).smooth (hΓ1 m x)
      (mul_nonneg zero_le_two (mul_nonneg (nf_nonneg _) (nf_nonneg _))) hδ0
    have p2 := Pre.sum (Finset.univ : Finset μ) fun m => Pre.sum (Finset.univ : Finset X) fun x =>
      (p1 m x).smul N⁻¹ (inv_nonneg.mpr hN0.le)
    refine ⟨_, _, _, p2.good hL0.le ?_, ?_⟩
    · intro U W
      refine le_trans ?_ (lip_dv ψ hψ Q hQ k hk hs U W)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((sm_lip _ _ _ hδ0).trans ?_))
        (inv_nonneg.mpr hN0.le)
      rw [trace_quad, trace_quad, sub_sub_sub_cancel_right]
    · intro U
      unfold dv
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ m : μ, |∑ x, N⁻¹ * |(bf (Q x) ((U : Matrix ι ι ℂ) *ᵥ ψ m) ((U : Matrix ι ι ℂ) *ᵥ ψ m)).re - c x| -
          ∑ x, N⁻¹ * sm δ' ((Q x * ((U : Matrix ι ι ℂ) * vecMulVec (ψ m) (star (ψ m)) *
            (U : Matrix ι ι ℂ)ᴴ)).trace.re - c x)| ≤ N⁻¹ * δ := by
        intro m
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _x : X, N⁻¹ * δ' := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [trace_quad, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN0.le)]
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN0.le)
              have h1 := abs_le_sm δ' ((bf (Q x) ((U : Matrix ι ι ℂ) *ᵥ ψ m) ((U : Matrix ι ι ℂ) *ᵥ ψ m)).re - c x)
              have h2 := sm_le δ' ((bf (Q x) ((U : Matrix ι ι ℂ) *ᵥ ψ m) ((U : Matrix ι ι ℂ) *ᵥ ψ m)).re - c x) hδ0
              rw [abs_le]; constructor <;> linarith
          _ = N⁻¹ * (nx * δ') := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN0.le)
              rw [hδ', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      refine (Finset.sum_le_sum fun m _ => this m).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
      field_simp
end devsec
end HConc
end part_C5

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

section part_D3
open Matrix MeasureTheory
open scoped ComplexOrder Kronecker ENNReal


section D3
open DupuisDecoupling.Locking DupuisDecoupling.Decoupling HConc QAdvFew.PoQOracle.Supplement LockAux

lemma trace_kron_part {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
    (W : Matrix C C ℂ) (X : Matrix (C × K) (C × K) ℂ) :
    (W * QFairEx.ptraceRight X).trace = ((W ⊗ₖ (1 : Matrix K K ℂ)) * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, QFairEx.ptraceRight, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _

lemma dev_dv {μ C K X : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] (ψ : μ → C × K → ℂ)
    (hψ : ∀ m, IsUnitVec (ψ m)) (W : X → Matrix C C ℂ) (hW : ∀ x, (W x).IsHermitian) (U : UG (C × K)) :
    lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) W =
      dv ψ (fun x => W x ⊗ₖ (1 : Matrix K K ℂ)) (fun x => ((Fintype.card C : ℝ))⁻¹ * (W x).trace.re) U := by
  rw [dev_locking ψ hψ _ U.2]
  unfold dv
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hQ : (W x ⊗ₖ (1 : Matrix K K ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_kronecker, (hW x).eq, conjTranspose_one]
  have h1 : (W x * QFairEx.ptraceRight ((U : Matrix (C × K) (C × K) ℂ) * proj (ψ m) *
      (U : Matrix (C × K) (C × K) ℂ)ᴴ)).trace = bf (W x ⊗ₖ (1 : Matrix K K ℂ))
        ((U : Matrix (C × K) (C × K) ℂ) *ᵥ ψ m) ((U : Matrix (C × K) (C × K) ℂ) *ᵥ ψ m) := by
    rw [trace_kron_part]; exact trace_quad _ _ _
  rw [h1]
  set v := (U : Matrix (C × K) (C × K) ℂ) *ᵥ ψ m
  have h2 : bf (W x ⊗ₖ (1 : Matrix K K ℂ)) v v = ((bf (W x ⊗ₖ (1 : Matrix K K ℂ)) v v).re : ℂ) := by
    refine (Complex.conj_eq_iff_re.mp ?_).symm
    unfold bf
    rw [← Complex.star_def]
    conv_lhs => rw [star_dotProduct, star_star, star_mulVec, hQ.eq, ← dotProduct_mulVec]
  have h3 : (W x).trace = ((W x).trace.re : ℂ) := by
    refine (Complex.conj_eq_iff_re.mp ?_).symm
    rw [← Complex.star_def, ← trace_conjTranspose, (hW x).eq]
  have h4 : bf (W x ⊗ₖ (1 : Matrix K K ℂ)) v v - ((Fintype.card C : ℂ))⁻¹ * (W x).trace =
      (((bf (W x ⊗ₖ (1 : Matrix K K ℂ)) v v).re - ((Fintype.card C : ℝ))⁻¹ * (W x).trace.re : ℝ) : ℂ) := by
    rw [h2, h3]; push_cast; simp
  rw [h4, Complex.norm_real, Real.norm_eq_abs]

lemma qw_psd {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} (φ : Fin n → C → ℂ) (x : Fin n) :
    (quasiWeights φ x).PosSemidef := by
  unfold quasiWeights
  refine (Matrix.posSemidef_vecMulVec_self_star (φ x)).smul ?_
  have : ((Fintype.card C : ℂ) / (n : ℂ)) = (((Fintype.card C : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
  rw [this]; exact_mod_cast (by positivity : (0:ℝ) ≤ (Fintype.card C : ℝ) / n)

lemma qw_trace {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} (φ : Fin n → C → ℂ) (x : Fin n)
    (h : IsUnitVec (φ x)) : (quasiWeights φ x).trace = (((Fintype.card C : ℝ) / n : ℝ) : ℂ) := by
  unfold quasiWeights
  rw [trace_smul, trace_proj _ h, smul_eq_mul, mul_one]; push_cast; rfl

lemma quasi_k {C : Type} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} (hn : 0 < n) (k : ℝ)
    (φ : Fin n → C → ℂ) (hφ : IsQuasiMeasurement k φ) : 1 ≤ k := by
  have hc : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := (Complex.nonneg_iff.mp hφ.2.trace_nonneg).1
  have h1 : (∑ x, proj (φ x)).trace = (n : ℂ) := by
    rw [trace_sum]; simp_rw [fun x => trace_proj _ (hφ.1 x)]; simp
  have h2 : ((k : ℂ) • (1 : Matrix C C ℂ) - ((Fintype.card C : ℂ) / (n : ℂ)) • ∑ x, proj (φ x)).trace =
      ((k * Fintype.card C - Fintype.card C : ℝ) : ℂ) := by
    rw [trace_sub, trace_smul, trace_smul, h1, trace_one, smul_eq_mul, smul_eq_mul]
    have : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    push_cast; field_simp
  rw [h2, Complex.ofReal_re] at h
  nlinarith

lemma nf_kron {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K] (W : Matrix C C ℂ) :
    nf (W ⊗ₖ (1 : Matrix K K ℂ)) = nf W * Real.sqrt (Fintype.card K) := by
  have h : nf (W ⊗ₖ (1 : Matrix K K ℂ)) ^ 2 = (nf W * Real.sqrt (Fintype.card K)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← nf_one_sq K, nf_sq, nf_sq, nf_sq]
    simp only [kroneckerMap_apply, norm_mul, mul_pow, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  exact (sq_eq_sq₀ (nf_nonneg _) (mul_nonneg (nf_nonneg _) (Real.sqrt_nonneg _))).mp h

lemma nf_proj {A : Type} [Fintype A] [DecidableEq A] (v : A → ℂ) (h : IsUnitVec v) : nf (proj v) = 1 := by
  have h1 : nf (proj v) ^ 2 = 1 := by
    rw [nf_sq]
    have h2 : ∑ a, ‖v a‖ ^ 2 = 1 := by simp_rw [Complex.sq_norm]; exact h
    simp only [proj, vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow, ← Finset.mul_sum,
      h2, mul_one]
  nlinarith [nf_nonneg (proj v)]

/-- concentration of the locking deviation of a quasi-measurement -/
theorem core63 {μ C K : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ψ : μ → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    {n : ℕ} (hn : 0 < n) (k : ℝ) (φ : Fin n → C → ℂ) (hφ : IsQuasiMeasurement k φ) (r : ℝ) (hr : 0 ≤ r) :
    0 < Fintype.card C ∧ 0 < Fintype.card K ∧ 1 ≤ k ∧
    (haarU (C × K)).real {U | (Real.sqrt (Fintype.card K))⁻¹ + r ≤
        lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights φ)} ≤
      Real.exp (-((Fintype.card μ : ℝ) ^ 2 * r ^ 2) / (16 * k ^ 2)) := by
  obtain ⟨m0⟩ := ‹Nonempty μ›
  have hu : ∀ m, IsUnitVec (ψ m) := orthonormal_unit hψ
  haveI hne : Nonempty (C × K) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hu m0
    unfold IsUnitVec at this
    simp at this
  haveI : Nonempty C := ⟨hne.some.1⟩
  haveI : Nonempty K := ⟨hne.some.2⟩
  haveI : Nonempty μ := ⟨m0⟩
  have hC : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hK : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hN : (0:ℝ) < Fintype.card μ := by exact_mod_cast Fintype.card_pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hk := quasi_k hn k φ hφ
  refine ⟨Fintype.card_pos, Fintype.card_pos, hk, ?_⟩
  have hsK := Real.sqrt_pos.mpr hK
  have hW := qw_psd φ
  have hQ : ∀ x, (quasiWeights φ x ⊗ₖ (1 : Matrix K K ℂ)).PosSemidef := fun x =>
    (hW x).kronecker Matrix.PosSemidef.one
  have hs : ((k : ℂ) • (1 : Matrix (C × K) (C × K) ℂ) -
      ∑ x, quasiWeights φ x ⊗ₖ (1 : Matrix K K ℂ)).PosSemidef := by
    have h := hφ.2.kronecker (Matrix.PosSemidef.one (n := K) (R := ℂ))
    have e : ((k : ℂ) • (1 : Matrix (C × K) (C × K) ℂ) -
        ∑ x, quasiWeights φ x ⊗ₖ (1 : Matrix K K ℂ)) =
        ((k : ℂ) • (1 : Matrix C C ℂ) -
          ((Fintype.card C : ℂ) / (n : ℂ)) • ∑ x, proj (φ x)) ⊗ₖ (1 : Matrix K K ℂ) := ?_
    · rw [e]; exact h
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, quasiWeights,
      smul_eq_mul, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2, Finset.mul_sum]
  simp_rw [dev_dv ψ hu _ (fun x => (hW x).isHermitian)]
  refine tail_dv ψ hψ _ hQ k (by linarith) hs _ (by linarith) _ ?_ r hr
  unfold dv
  have hi : ∀ (m : μ) (x : Fin n), Integrable (fun U : UG (C × K) => ((Fintype.card μ : ℝ))⁻¹ *
    |(bf (quasiWeights φ x ⊗ₖ (1 : Matrix K K ℂ)) ((U : Matrix (C × K) (C × K) ℂ) *ᵥ ψ m)
      ((U : Matrix (C × K) (C × K) ℂ) *ᵥ ψ m)).re -
        ((Fintype.card C : ℝ))⁻¹ * (quasiWeights φ x).trace.re|) (haarU (C × K)) := fun m x =>
    int_cont (continuous_const.mul ((Complex.continuous_re.comp (cont_bf _ (ψ m))).sub
      continuous_const).abs)
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun x _ => hi m x]
  have h1 : ∀ (m : μ) (x : Fin n), ∫ U : UG (C × K), ((Fintype.card μ : ℝ))⁻¹ *
    |(bf (quasiWeights φ x ⊗ₖ (1 : Matrix K K ℂ)) ((U : Matrix (C × K) (C × K) ℂ) *ᵥ ψ m)
      ((U : Matrix (C × K) (C × K) ℂ) *ᵥ ψ m)).re -
        ((Fintype.card C : ℝ))⁻¹ * (quasiWeights φ x).trace.re| ∂(haarU (C × K)) ≤
      ((Fintype.card μ : ℝ))⁻¹ * ((n:ℝ)⁻¹ * (Real.sqrt (Fintype.card K))⁻¹) := by
    intro m x
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht : (quasiWeights φ x ⊗ₖ (1 : Matrix K K ℂ)).trace.re / Fintype.card (C × K) =
        ((Fintype.card C : ℝ))⁻¹ * (quasiWeights φ x).trace.re := by
      rw [trace_kronecker, trace_one, Fintype.card_prod, qw_trace φ x (hφ.1 x)]
      have : ((((Fintype.card C : ℝ) / n : ℝ) : ℂ) * (Fintype.card K : ℂ)).re =
          (Fintype.card C : ℝ) / n * Fintype.card K := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [this, Complex.ofReal_re]; push_cast; field_simp
    rw [← ht]
    refine mean_dev _ (hQ x).isHermitian (ψ m) (n2_unit ψ hψ m) _ (by positivity) ?_
    rw [nf_kron]
    have h2 : nf (quasiWeights φ x) = (Fintype.card C : ℝ) / n := by
      unfold quasiWeights
      rw [nf_smul, nf_proj _ (hφ.1 x), mul_one, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    rw [h2, Fintype.card_prod]
    push_cast
    have h3 := Real.mul_self_sqrt hK.le
    apply le_of_eq
    field_simp
    nlinarith
  calc _ ≤ ∑ _m : μ, ∑ _x : Fin n, ((Fintype.card μ : ℝ))⁻¹ * ((n:ℝ)⁻¹ * (Real.sqrt (Fintype.card K))⁻¹) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [integral_finsetSum _ fun x _ => hi m x]
        exact Finset.sum_le_sum fun x _ => h1 m x
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
end D3
end part_D3

section part_I8
open Matrix MeasureTheory
open scoped ComplexOrder


section I8lib
open scoped MatrixOrder

namespace CovAux
open scoped Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

lemma cfc_exp_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) : cfc Real.exp A = NormedSpace.exp A :=
  CFC.real_exp_eq_normedSpace_exp (a := A) (ha := hA)

lemma continuous_expM : Continuous (fun A : Matrix n n ℂ => NormedSpace.exp A) :=
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  NormedSpace.exp_continuous

/-- Hilbert-Schmidt square -/
noncomputable def hs (M : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

omit [DecidableEq n] in
lemma hs_eq (M : Matrix n n ℂ) : (Mᴴ * M).trace = (hs M : ℂ) := by
  rw [Matrix.trace_mul_comm, hs, Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  norm_cast

omit [DecidableEq n] in
lemma hs_ct (M : Matrix n n ℂ) : hs Mᴴ = hs M := by
  unfold hs
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

omit [DecidableEq n] in
lemma cs_hs (M N : Matrix n n ℂ) : 2 * ‖(M * N).trace‖ ≤ hs M + hs N := by
  have h1 : ‖(M * N).trace‖ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖N j i‖ := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul_le _ _))
  have h2 : ∑ i, ∑ j, ‖M i j‖ * ‖N j i‖ ≤ ∑ i, ∑ j, (‖M i j‖ ^ 2 + ‖N j i‖ ^ 2) / 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (‖M i j‖ - ‖N j i‖)]
  have h3 : ∑ i, ∑ j, (‖M i j‖ ^ 2 + ‖N j i‖ ^ 2) / 2 = (hs M + hs N) / 2 := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    unfold hs
    rw [Finset.sum_comm (f := fun i j => ‖N j i‖ ^ 2)]
  linarith

lemma trace_pow_comm (M N : Matrix n n ℂ) (k : ℕ) :
    ((M * N) ^ k).trace = ((N * M) ^ k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have h : ∀ k : ℕ, (M * N) ^ k * M = M * (N * M) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (M * N) ^ (k+1) * M = (M * N) * ((M * N) ^ k * M) := by rw [pow_succ', Matrix.mul_assoc]
          _ = M * (N * M) ^ (k+1) := by rw [ih, pow_succ']; simp only [Matrix.mul_assoc]
    rw [pow_succ, ← Matrix.mul_assoc, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

/-- joint induction -/
lemma pow_two_trace (k : ℕ) :
    (∀ M : Matrix n n ℂ, ‖(M ^ 2 ^ (k+1)).trace‖ ≤ ‖((Mᴴ * M) ^ 2 ^ k).trace‖) ∧
    (∀ X Y : Matrix n n ℂ, X.IsHermitian → Y.IsHermitian →
      ‖((X * Y) ^ 2 ^ k).trace‖ ≤ ‖(X ^ 2 ^ k * Y ^ 2 ^ k).trace‖) := by
  induction k with
  | zero =>
    refine ⟨fun M => ?_, fun X Y _ _ => by simp⟩
    have h := cs_hs M M
    have h2 : ‖(Mᴴ * M).trace‖ = hs M := by
      rw [hs_eq, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    simp only [zero_add, pow_one, pow_zero, h2, pow_two]
    linarith
  | succ k ih =>
    obtain ⟨P, Q⟩ := ih
    refine ⟨fun M => ?_, fun X Y hX hY => ?_⟩
    · have hX : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
      have hY : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
      have e1 : M ^ 2 ^ (k+1+1) = (M * M) ^ 2 ^ (k+1) := by
        rw [← pow_two, ← pow_mul]; congr 1; ring
      have e2 : ((M * M)ᴴ * (M * M)) = Mᴴ * ((Mᴴ * M) * M) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      have e3 : (((M * M)ᴴ * (M * M)) ^ 2 ^ k).trace = (((Mᴴ * M) * (M * Mᴴ)) ^ 2 ^ k).trace := by
        rw [e2, trace_pow_comm]; simp only [Matrix.mul_assoc]
      rw [e1]
      refine (P (M * M)).trans ?_
      rw [e3]
      refine (Q _ _ hX hY).trans ?_
      have hc := cs_hs ((Mᴴ * M) ^ 2 ^ k) ((M * Mᴴ) ^ 2 ^ k)
      have g1 : ∀ Z : Matrix n n ℂ, Z.IsHermitian → (Z ^ 2 ^ (k+1)).trace = (hs (Z ^ 2 ^ k) : ℂ) := by
        intro Z hZ
        rw [← hs_eq, (hZ.pow _).eq, ← pow_add]; congr 2; ring
      have g2 : hs ((M * Mᴴ) ^ 2 ^ k) = hs ((Mᴴ * M) ^ 2 ^ k) := by
        have := g1 _ hX
        rw [trace_pow_comm, g1 _ hY] at this
        exact_mod_cast this
      have hn : 0 ≤ hs ((Mᴴ * M) ^ 2 ^ k) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [g1 _ hX, Complex.norm_real, Real.norm_of_nonneg hn]
      rw [g2] at hc
      linarith
    · refine (P (X * Y)).trans ?_
      have e1 : (X * Y)ᴴ * (X * Y) = Y * (X ^ 2 * Y) := by
        rw [Matrix.conjTranspose_mul, hX.eq, hY.eq, pow_two]; simp only [Matrix.mul_assoc]
      have e2 : (((X * Y)ᴴ * (X * Y)) ^ 2 ^ k).trace = ((X ^ 2 * Y ^ 2) ^ 2 ^ k).trace := by
        rw [e1, trace_pow_comm, pow_two Y, Matrix.mul_assoc]
      rw [e2]
      refine (Q _ _ (hX.pow 2) (hY.pow 2)).trans (le_of_eq ?_)
      rw [← pow_mul, ← pow_mul]
      congr 4 <;> ring

lemma norm_exp_le' (C : Matrix n n ℂ) : ‖NormedSpace.exp C‖ ≤ Real.exp ‖C‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have : NormedSpace.exp C = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; exact (Real.exp_pos _).le
  have h1 : NormedSpace.exp C = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • C ^ k :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) C
  have h2 : HasSum (fun k : ℕ => ‖C‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖C‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖C‖
  rw [h1]
  refine tsum_of_norm_bounded h2 fun k => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le C k) (by positivity)

lemma pow_sub_pow_le {R : Type} [NormedRing R] [NormOneClass R] (S T : R) (c : ℝ) (hc : 1 ≤ c)
    (hS : ‖S‖ ≤ c) (hT : ‖T‖ ≤ c) (m : ℕ) : ‖S ^ m - T ^ m‖ ≤ m * ‖S - T‖ * c ^ m := by
  have hc0 : 0 ≤ c := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have e : S ^ (m+1) - T ^ (m+1) = S ^ m * (S - T) + (S ^ m - T ^ m) * T := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have a1 : ‖S ^ m * (S - T)‖ ≤ c ^ m * ‖S - T‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le S m).trans (pow_le_pow_left₀ (norm_nonneg _) hS m)) (norm_nonneg _))
    have a2 : ‖(S ^ m - T ^ m) * T‖ ≤ (m * ‖S - T‖ * c ^ m) * c :=
      (norm_mul_le _ _).trans (mul_le_mul ih hT (norm_nonneg _) (by positivity))
    have a3 : c ^ m * ‖S - T‖ ≤ c ^ m * c * ‖S - T‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hc) (norm_nonneg _)
    rw [e, pow_succ]
    push_cast
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ c ^ m * c * ‖S - T‖ + (m * ‖S - T‖ * c ^ m) * c := by linarith
      _ = _ := by ring

open Filter Topology Asymptotics in
lemma lie_trotter [Nonempty n] (A B : Matrix n n ℂ) :
    Tendsto (fun m : ℕ => (NormedSpace.exp ((1 / (m:ℝ)) • A) * NormedSpace.exp ((1 / (m:ℝ)) • B)) ^ m)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hd : ∀ C : Matrix n n ℂ, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • C)) C 0 := fun C => by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) C (0:ℝ)
    simpa using h
  let f : ℝ → Matrix n n ℂ := fun t =>
    NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B))
  have hf : HasDerivAt f 0 0 := by
    have h := ((hd A).mul (hd B)).sub (hd (A + B))
    have h2 : A * NormedSpace.exp ((0:ℝ) • B) + NormedSpace.exp ((0:ℝ) • A) * B - (A + B) = 0 := by simp
    rw [h2] at h
    exact h
  have hf0 : f 0 = 0 := by simp [f]
  have hlo : f =o[𝓝 0] (fun t : ℝ => t) := by
    have h := hf.isLittleO
    simpa [hf0] using h
  have hinv : Tendsto (fun m : ℕ => 1 / (m:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo2 := hlo.comp_tendsto hinv
  let a := ‖A‖ + ‖B‖
  have ha : 0 ≤ a := by positivity
  have hnexp : ∀ C : Matrix n n ℂ, ‖NormedSpace.exp C‖ ≤ Real.exp ‖C‖ := norm_exp_le'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ m : ℕ in atTop,
      ‖(NormedSpace.exp ((1 / (m:ℝ)) • A) * NormedSpace.exp ((1 / (m:ℝ)) • B)) ^ m
        - NormedSpace.exp (A + B)‖ ≤ (‖f (1 / (m:ℝ))‖ / ‖1 / (m:ℝ)‖) * Real.exp a := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hT : NormedSpace.exp (A + B) = (NormedSpace.exp ((1 / (m:ℝ)) • (A + B))) ^ m := by
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [mul_one_div_cancel hm'.ne', one_smul]
    have hc : 1 ≤ Real.exp (1 / (m:ℝ) * a) := Real.one_le_exp (by positivity)
    have hns : ∀ C : Matrix n n ℂ, ‖(1 / (m:ℝ)) • C‖ = 1 / (m:ℝ) * ‖C‖ := fun C => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hS1 : ‖NormedSpace.exp ((1 / (m:ℝ)) • A) * NormedSpace.exp ((1 / (m:ℝ)) • B)‖ ≤
        Real.exp (1 / (m:ℝ) * a) := by
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul (hnexp _) (hnexp _) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, hns, hns, ← mul_add]
    have hT1 : ‖NormedSpace.exp ((1 / (m:ℝ)) • (A + B))‖ ≤ Real.exp (1 / (m:ℝ) * a) := by
      refine (hnexp _).trans (Real.exp_le_exp.mpr ?_)
      rw [hns]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    have h := pow_sub_pow_le _ _ _ hc hS1 hT1 m
    rw [← hT, ← Real.exp_nat_mul] at h
    refine h.trans (le_of_eq ?_)
    have e1 : (m:ℝ) * (1 / m * a) = a := by field_simp
    rw [e1, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / m)]
    simp only [f]
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
  have h := (hlo2.norm_norm.tendsto_div_nhds_zero).mul_const (Real.exp a)
  simpa using h

lemma golden_thompson {A H : Matrix n n ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian) :
    (NormedSpace.exp (A + H)).trace.re ≤ (NormedSpace.exp A * NormedSpace.exp H).trace.re := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hct : Continuous (fun M : Matrix n n ℂ => ‖M.trace‖) := (continuous_id.matrix_trace).norm
  have hsub : Filter.Tendsto (fun k : ℕ => 2 ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlim := (hct.tendsto _).comp ((lie_trotter A H).comp hsub)
  have hhs : ∀ (t : ℝ) {C : Matrix n n ℂ}, C.IsHermitian → (NormedSpace.exp (t • C)).IsHermitian :=
    fun t C hC => (hC.smul (IsSelfAdjoint.all t)).exp
  have hb : ‖(NormedSpace.exp (A + H)).trace‖ ≤ ‖(NormedSpace.exp A * NormedSpace.exp H).trace‖ := by
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
    simp only [Function.comp]
    refine ((pow_two_trace k).2 _ _ (hhs _ hA) (hhs _ hH)).trans (le_of_eq ?_)
    have e : ∀ C : Matrix n n ℂ, NormedSpace.exp ((1 / ((2 ^ k : ℕ) : ℝ)) • C) ^ 2 ^ k = NormedSpace.exp C := by
      intro C
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel, one_smul]
      positivity
    rw [e, e]
  have hexp2 : ∀ {C : Matrix n n ℂ}, C.IsHermitian →
      ∃ R : Matrix n n ℂ, R.IsHermitian ∧ R * R = NormedSpace.exp C := fun {C} hC => by
    refine ⟨NormedSpace.exp ((1/2 : ℝ) • C), hhs _ hC, ?_⟩
    rw [← pow_two, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨R, hR, hRR⟩ := hexp2 hA
  obtain ⟨S, hS, hSS⟩ := hexp2 hH
  have hpos : (NormedSpace.exp A * NormedSpace.exp H).trace = (hs (S * R) : ℂ) := by
    rw [← hs_eq, Matrix.conjTranspose_mul, hR.eq, hS.eq, ← hRR, ← hSS]
    rw [Matrix.trace_mul_comm (R * S), Matrix.trace_mul_comm (R * R)]
    calc (S * S * (R * R)).trace = (S * (S * R * R)).trace := by simp only [Matrix.mul_assoc]
      _ = (S * R * R * S).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  refine (Complex.re_le_norm _).trans (hb.trans (le_of_eq ?_))
  rw [hpos, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma exp_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) : (NormedSpace.exp A).IsHermitian :=
  hA.exp

lemma exp_nonneg {A : Matrix n n ℂ} (hA : A.IsHermitian) : 0 ≤ NormedSpace.exp A := by
  rw [← cfc_exp_eq hA]
  exact cfc_nonneg fun x _ => (Real.exp_pos x).le

lemma trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal]

lemma one_le_trace_exp {S : Matrix n n ℂ} (hS : S.IsHermitian) (h : ¬ (-S).PosSemidef) :
    1 ≤ (NormedSpace.exp S).trace.re := by
  rw [← cfc_exp_eq hS, trace_cfc hS]
  by_contra hlt
  push Not at hlt
  apply h
  have hev : ∀ i, hS.eigenvalues i ≤ 0 := by
    intro i
    by_contra hi
    push Not at hi
    have h1 := Finset.single_le_sum (f := fun i => Real.exp (hS.eigenvalues i))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have h2 := Real.one_le_exp hi.le
    linarith
  rw [← Matrix.nonneg_iff_posSemidef]
  have hneg : -S = cfc (fun x : ℝ => -x) S := by
    exact (cfc_neg_id (R := ℝ) (a := S) (ha := hS)).symm
  rw [hneg]
  refine cfc_nonneg fun x hx => ?_
  rw [hS.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  linarith [hev i]

lemma re_nonneg_of_psd {A : Matrix n n ℂ} (h : 0 ≤ A) : 0 ≤ A.trace.re := by
  have := (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

lemma trace_mono {A B σ : Matrix n n ℂ} (hAB : A ≤ B) (hσ : 0 ≤ σ) :
    (A * σ).trace.re ≤ (B * σ).trace.re := by
  set r := CFC.sqrt σ
  have hr : IsSelfAdjoint r := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg σ)
  have hrr : r * r = σ := CFC.sqrt_mul_sqrt_self σ hσ
  have h := star_left_conjugate_nonneg (sub_nonneg.mpr hAB) r
  rw [hr.star_eq] at h
  have h2 := re_nonneg_of_psd h
  have e : (r * (B - A) * r).trace = (B * σ).trace - (A * σ).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hrr, Matrix.sub_mul, trace_sub]
  rw [e, Complex.sub_re] at h2
  linarith

lemma trace_nonneg_mul {A σ : Matrix n n ℂ} (hA : 0 ≤ A) (hσ : 0 ≤ σ) : 0 ≤ (A * σ).trace.re := by
  have := trace_mono hA hσ
  simpa using this

lemma proj_nonneg {Q : Matrix n n ℂ} (hQ : IsStarProjection Q) : 0 ≤ Q := by
  have h := star_mul_self_nonneg Q
  rwa [hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq] at h

lemma proj_le_one {Q : Matrix n n ℂ} (hQ : IsStarProjection Q) : Q ≤ 1 := by
  have h := star_mul_self_nonneg (1 - Q)
  have hs : star (1 - Q) = 1 - Q := (IsSelfAdjoint.one _).sub hQ.isSelfAdjoint
  have hi : Q * Q = Q := hQ.isIdempotentElem.eq
  rw [hs] at h
  have e : (1 - Q) * (1 - Q) = 1 - Q := by
    calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = 1 - Q := by rw [hi]; abel
  rw [e] at h
  exact sub_nonneg.mp h


lemma smul_nn {A : Matrix n n ℂ} (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t • A := by
  rw [Matrix.nonneg_iff_posSemidef] at hA ⊢
  exact hA.smul ht

lemma smul_mono {A B : Matrix n n ℂ} (h : A ≤ B) {t : ℝ} (ht : 0 ≤ t) : t • A ≤ t • B := by
  have := smul_nn (sub_nonneg.mpr h) ht
  rw [smul_sub] at this
  exact sub_nonneg.mp this

lemma tr_smul (t : ℝ) (A : Matrix n n ℂ) : (t • A).trace.re = t * A.trace.re := by
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

lemma tr_mono {A B : Matrix n n ℂ} (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  have := re_nonneg_of_psd (sub_nonneg.mpr h)
  rw [trace_sub, Complex.sub_re] at this
  linarith


lemma exp_affine_le {Z : Matrix n n ℂ} (h0 : 0 ≤ Z) (h1 : Z ≤ 1) (t s : ℝ) :
    NormedSpace.exp (t • Z - s • (1 : Matrix n n ℂ)) ≤
      Real.exp (-s) • (1 : Matrix n n ℂ) + (Real.exp (-s) * (Real.exp t - 1)) • Z := by
  have hZ : IsSelfAdjoint Z := IsSelfAdjoint.of_nonneg h0
  have hsp : ∀ x ∈ spectrum ℝ Z, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    refine ⟨spectrum_nonneg_of_nonneg h0 hx, ?_⟩
    have h1' : Z ≤ algebraMap ℝ _ (1:ℝ) := by rwa [map_one]
    exact (le_algebraMap_iff_spectrum_le (R := ℝ) (a := Z) (ha := hZ)).mp h1' x hx
  have e0 : cfc (fun x : ℝ => x) Z = Z := cfc_id' ℝ Z
  have e1 : t • Z - s • (1 : Matrix n n ℂ) = cfc (fun x : ℝ => t * x - s) Z := by
    rw [cfc_sub (fun x : ℝ => t * x) (fun _ => s) Z, cfc_const_mul t (fun x : ℝ => x) Z, e0,
      cfc_const s Z, Algebra.algebraMap_eq_smul_one]
  have e2 : Real.exp (-s) • (1 : Matrix n n ℂ) + (Real.exp (-s) * (Real.exp t - 1)) • Z =
      cfc (fun x : ℝ => Real.exp (-s) + (Real.exp (-s) * (Real.exp t - 1)) * x) Z := by
    rw [cfc_add (a := Z) (fun _ => Real.exp (-s)) (fun x : ℝ => (Real.exp (-s) * (Real.exp t - 1)) * x),
      cfc_const_mul _ (fun x : ℝ => x) Z, e0, cfc_const _ Z, Algebra.algebraMap_eq_smul_one]
  have hH : (t • Z - s • (1 : Matrix n n ℂ)).IsHermitian := by
    rw [e1]; exact cfc_predicate _ Z
  rw [← cfc_exp_eq hH, e2, e1, ← cfc_comp' Real.exp (fun x : ℝ => t * x - s) Z]
  refine cfc_mono fun x hx => ?_
  obtain ⟨hx0, hx1⟩ := hsp x hx
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ t) (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have e3 : Real.exp (t * x - s) = Real.exp (-s) * Real.exp (x * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e3]
  nlinarith [Real.exp_pos (-s)]

lemma smul_mono_left {A : Matrix n n ℂ} (hA : 0 ≤ A) {s t : ℝ} (h : s ≤ t) : s • A ≤ t • A := by
  have := smul_nn hA (sub_nonneg.mpr h)
  rw [sub_smul] at this
  exact sub_nonneg.mp this

lemma one_nn : (0 : Matrix n n ℂ) ≤ 1 := Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one


lemma psd_fac {A : Type} [Fintype A] {P : Matrix A A ℂ} (h : P.PosSemidef) :
    ∃ R : Matrix A A ℂ, P = Rᴴ * R := by
  classical
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨y, by rw [hy, Matrix.star_eq_conjTranspose]⟩

lemma entry_le_one {f : Matrix n n ℂ} (h0 : f.PosSemidef) (h1 : (1 - f).PosSemidef) (i j : n) :
    ‖f i j‖ ≤ 1 := by
  obtain ⟨G, rfl⟩ := psd_fac h0
  have hd : ∀ i, ∑ k, ‖G k i‖ ^ 2 ≤ 1 := by
    intro i
    have h2 := h1.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply] at h2
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_mul'] at h2
    have h3 := (Complex.nonneg_iff.mp h2).1
    rw [← Complex.ofReal_one] at h3
    have : ∑ k, ((‖G k i‖ : ℂ)) ^ 2 = ((∑ k, ‖G k i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_sub, Complex.ofReal_re] at h3
    linarith
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖G k i‖ * ‖G k j‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        rw [norm_mul, conjTranspose_apply, norm_star]
    _ ≤ ∑ k, (‖G k i‖ ^ 2 + ‖G k j‖ ^ 2) / 2 := Finset.sum_le_sum fun k _ => by
        nlinarith [sq_nonneg (‖G k i‖ - ‖G k j‖)]
    _ ≤ 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]; linarith [hd i, hd j]

/-- Ahlswede–Winter iteration for a general probability measure -/
lemma aw {T : Type} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    (Y : T → Matrix n n ℂ) (hY : ∀ t, (Y t).IsHermitian) (β : ENNReal) (hβ : β ≠ ⊤)
    (h : ∀ H : Matrix n n ℂ, H.IsHermitian →
      ∫⁻ t, ENNReal.ofReal (NormedSpace.exp (Y t + H)).trace.re ∂ν ≤
        β * ENNReal.ofReal (NormedSpace.exp H).trace.re) (M : ℕ) :
    ∀ H : Matrix n n ℂ, H.IsHermitian →
      ∫⁻ ω, ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + H)).trace.re
        ∂(Measure.pi fun _ : Fin M => ν) ≤ β ^ M * ENNReal.ofReal (NormedSpace.exp H).trace.re := by
  induction M with
  | zero => intro H hH; simp
  | succ M ih =>
    intro H hH
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (M+1) => ν) 0).symm
    rw [mp.lintegral_map_equiv]
    refine (lintegral_prod_le _).trans ?_
    have e : ∀ (t : T) (ω : Fin M → T), ∑ j, Y ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M+1) => T) 0).symm
        (t, ω) j) + H = ∑ j, Y (ω j) + (Y t + H) := by
      intro t ω
      rw [Fin.sum_univ_succ]
      have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M+1) => T) 0).symm (t, ω) 0 = t := by
        simp [MeasurableEquiv.piFinSuccAbove]
      have h1 : ∀ j : Fin M, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M+1) => T) 0).symm (t, ω) j.succ = ω j := by
        intro j; simp [MeasurableEquiv.piFinSuccAbove]
      rw [h0]; simp_rw [h1]; abel
    simp_rw [e]
    calc _ ≤ ∫⁻ t, β ^ M * ENNReal.ofReal (NormedSpace.exp (Y t + H)).trace.re ∂ν :=
          lintegral_mono fun t => ih (Y t + H) ((hY t).add hH)
      _ ≤ β ^ M * ∫⁻ t, ENNReal.ofReal (NormedSpace.exp (Y t + H)).trace.re ∂ν := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hβ)]
      _ ≤ β ^ M * (β * ENNReal.ofReal (NormedSpace.exp H).trace.re) := by gcongr; exact h H hH
      _ = _ := by ring

lemma chernoff_general {T : Type} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (f : T → Matrix n n ℂ)
    (hf : ∀ i j, Measurable fun t => f t i j)
    (hpos : ∀ t, (f t).PosSemidef) (hle : ∀ t, (1 - f t).PosSemidef)
    (EX : Matrix n n ℂ) (hEX : ∀ i j, EX i j = ∫ t, f t i j ∂ν)
    (α : ℝ) (hα0 : 0 < α) (hα : (EX - (α : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (η : ℝ) (hη : 0 < η) (M : ℕ) (hM : 0 < M) :
    (Measure.pi fun _ : Fin M => ν)
        {ω | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef}
      ≤ ENNReal.ofReal ((Fintype.card n : ℝ) *
          Real.exp (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η)))) := by
  -- factor the mean
  have hα1 : ((α : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast hα0)
  have hEXd : EX.PosDef := by
    have := hα1.add_posSemidef hα
    rwa [add_sub_cancel] at this
  obtain ⟨R, hR⟩ := psd_fac hEXd.posSemidef
  have hdet : IsUnit R.det := by
    have h1 := hEXd.det_pos.ne'
    rw [hR, det_mul] at h1
    exact (right_ne_zero_of_mul h1).isUnit
  set S := R⁻¹ with hS
  have hRS : R * S = 1 := Matrix.mul_nonsing_inv R hdet
  have hSR : S * R = 1 := Matrix.nonsing_inv_mul R hdet
  have hSR' : Rᴴ * Sᴴ = 1 := by rw [← conjTranspose_mul, hSR, conjTranspose_one]
  have hSR2 : Sᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul, hRS, conjTranspose_one]
  have hSES : Sᴴ * EX * S = 1 := by
    rw [hR, Matrix.mul_assoc, Matrix.mul_assoc, hRS, Matrix.mul_one, hSR2]
  set Z : T → Matrix n n ℂ := fun t => (α : ℂ) • (Sᴴ * f t * S) with hZ
  have hα' : (0:ℂ) ≤ (α : ℂ) := by exact_mod_cast hα0.le
  have hZ0 : ∀ t, 0 ≤ Z t := fun t => Matrix.nonneg_iff_posSemidef.mpr
    (((hpos t).conjTranspose_mul_mul_same S).smul hα')
  have hZ1 : ∀ t, Z t ≤ 1 := by
    intro t
    rw [Matrix.le_iff]
    have h1 := ((hle t).conjTranspose_mul_mul_same S).smul hα'
    have h2 := hα.conjTranspose_mul_mul_same S
    have h3 := h1.add h2
    have : (α : ℂ) • (Sᴴ * (1 - f t) * S) + Sᴴ * (EX - (α : ℂ) • (1 : Matrix n n ℂ)) * S = 1 - Z t := by
      simp only [hZ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, hSES,
        Matrix.mul_one]
      abel
    rwa [this] at h3
  set θ := Real.log (1 + η) with hθ
  have hθ0 : 0 < θ := Real.log_pos (by linarith)
  have hexpθ : Real.exp θ = 1 + η := Real.exp_log (by linarith)
  set s := θ * ((1 + η) * α) with hs
  set Y : T → Matrix n n ℂ := fun t => θ • Z t - s • (1 : Matrix n n ℂ) with hYd
  have hY : ∀ t, (Y t).IsHermitian := fun t =>
    ((IsSelfAdjoint.all θ).smul (IsSelfAdjoint.of_nonneg (hZ0 t))).sub
      ((IsSelfAdjoint.all s).smul (IsSelfAdjoint.one _))
  set b := Real.exp (-(α * ((1 + η) * θ - η))) with hb
  -- one step
  have hstep : ∀ H : Matrix n n ℂ, H.IsHermitian →
      ∫⁻ t, ENNReal.ofReal (NormedSpace.exp (Y t + H)).trace.re ∂ν ≤
        ENNReal.ofReal b * ENNReal.ofReal (NormedSpace.exp H).trace.re := by
    intro H hH
    set P := NormedSpace.exp H with hP
    have hP0 : 0 ≤ P := exp_nonneg hH
    have hPt : 0 ≤ P.trace.re := re_nonneg_of_psd hP0
    set c0 := Real.exp (-s) with hc0
    have hc0p : 0 < c0 := Real.exp_pos _
    set B := S * P * Sᴴ with hB
    have hfB : ∀ t, (Z t * P).trace = (α : ℂ) * ∑ i, ∑ j, f t i j * B j i := by
      intro t
      have : (Z t * P).trace = (α : ℂ) * (f t * B).trace := by
        simp only [hZ, Matrix.smul_mul, trace_smul, smul_eq_mul, hB]
        congr 1
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [this]; simp [Matrix.trace, Matrix.mul_apply]
    have hint : ∀ i j, Integrable (fun t => f t i j) ν := fun i j =>
      Integrable.of_bound (hf i j).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => entry_le_one (hpos t) (hle t) i j)
    have hintT : Integrable (fun t => (Z t * P).trace) ν := by
      simp_rw [hfB]
      exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hint i j).mul_const _).const_mul _
    have hTval : ∫ t, (Z t * P).trace ∂ν = (α : ℂ) * P.trace := by
      simp_rw [hfB]
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
        (hint i j).mul_const _)]
      simp_rw [integral_finsetSum _ (fun j _ => (hint _ j).mul_const _), integral_mul_const, ← hEX]
      congr 1
      have : (EX * B).trace = P.trace := by
        rw [hB, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hSES, Matrix.one_mul]
      rw [← this]; simp [Matrix.trace, Matrix.mul_apply]
    have hptw : ∀ t, (NormedSpace.exp (Y t + H)).trace.re ≤
        c0 * P.trace.re + c0 * η * (Z t * P).trace.re := by
      intro t
      refine (golden_thompson (hY t) hH).trans ?_
      refine (trace_mono (exp_affine_le (hZ0 t) (hZ1 t) θ s) hP0).trans (le_of_eq ?_)
      rw [Matrix.add_mul, trace_add, Complex.add_re, Matrix.smul_mul, Matrix.smul_mul, tr_smul, tr_smul,
        Matrix.one_mul, hexpθ, add_sub_cancel_left]
    have hZre : ∀ t, 0 ≤ (Z t * P).trace.re := fun t => trace_nonneg_mul (hZ0 t) hP0
    have hintre : Integrable (fun t => c0 * P.trace.re + c0 * η * (Z t * P).trace.re) ν :=
      (integrable_const _).add (hintT.re.const_mul _)
    calc _ ≤ ∫⁻ t, ENNReal.ofReal (c0 * P.trace.re + c0 * η * (Z t * P).trace.re) ∂ν :=
          lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hptw t)
      _ = ENNReal.ofReal (∫ t, (c0 * P.trace.re + c0 * η * (Z t * P).trace.re) ∂ν) := by
          rw [ofReal_integral_eq_lintegral_ofReal hintre]
          exact Filter.Eventually.of_forall fun t => by
            have := hZre t; positivity
      _ ≤ ENNReal.ofReal (b * P.trace.re) := by
          apply ENNReal.ofReal_le_ofReal
          have hi2 : Integrable (fun t => c0 * η * (Z t * P).trace.re) ν := hintT.re.const_mul _
          rw [integral_add (f := fun _ => c0 * P.trace.re)
            (g := fun t => c0 * η * (Z t * P).trace.re) (integrable_const _) hi2, integral_const,
            integral_const_mul]
          have hre : ∫ t, (Z t * P).trace.re ∂ν = α * P.trace.re := by
            have h1 : ∫ t, (Z t * P).trace.re ∂ν = (∫ t, (Z t * P).trace ∂ν).re :=
              integral_re hintT
            rw [h1, hTval, Complex.re_ofReal_mul]
          rw [hre]
          simp only [probReal_univ, one_smul]
          have h1 : c0 * (1 + η * α) ≤ b := by
            have h2 := Real.add_one_le_exp (η * α)
            calc c0 * (1 + η * α) ≤ c0 * Real.exp (η * α) :=
                  mul_le_mul_of_nonneg_left (by linarith) hc0p.le
              _ = b := by rw [hc0, hb, ← Real.exp_add]; congr 1; rw [hs]; ring
          calc _ = c0 * (1 + η * α) * P.trace.re := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 hPt
      _ = _ := ENNReal.ofReal_mul (Real.exp_pos _).le
  have haw := aw ν Y hY (ENNReal.ofReal b) ENNReal.ofReal_ne_top hstep M 0 Matrix.isHermitian_zero
  -- measurability
  have hYm : ∀ i j, Measurable fun t => Y t i j := by
    intro i j
    have : (fun t => Y t i j) = fun t => (θ : ℂ) * ((α : ℂ) * ∑ k, (∑ l, star (S l i) * f t l k) * S k j)
        - s • (1 : Matrix n n ℂ) i j := by
      funext t
      simp only [hYd, hZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply,
        smul_eq_mul, Complex.real_smul]
    rw [this]
    refine Measurable.sub ?_ measurable_const
    refine Measurable.const_mul (Measurable.const_mul ?_ _) _
    refine Finset.measurable_sum _ fun k _ => Measurable.mul_const ?_ _
    exact Finset.measurable_sum _ fun l _ => (hf l k).const_mul _
  have hmeas : Measurable fun ω : Fin M → T =>
      ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + 0)).trace.re := by
    have hc : Continuous fun y : Fin M → n → n → ℂ =>
        ENNReal.ofReal (NormedSpace.exp (∑ j, (Matrix.of (y j) : Matrix n n ℂ) + 0)).trace.re := by
      refine ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp ?_)
      refine Continuous.matrix_trace (continuous_expM.comp ?_)
      exact (continuous_finset_sum _ fun j _ => continuous_apply j).add continuous_const
    refine hc.measurable.comp (g := fun y : Fin M → n → n → ℂ => _)
      (f := fun ω : Fin M → T => fun j a b => Y (ω j) a b) ?_
    exact measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b =>
      (hYm a b).comp (measurable_pi_apply j)
  -- the event
  have hsub : {ω : Fin M → T | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef} ⊆
      {ω | 1 ≤ ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + 0)).trace.re} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [← ENNReal.ofReal_one, add_zero]
    apply ENNReal.ofReal_le_ofReal
    refine one_le_trace_exp ?_ fun hn => hω ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => hY (ω k)
    · have hM0 : (0:ℝ) < M := by exact_mod_cast hM
      have h1 := hn.conjTranspose_mul_mul_same R
      have hc : (0:ℂ) ≤ (((θ * M * α)⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast (inv_pos.mpr (by positivity)).le
      have h2 := h1.smul hc
      have hRZ : ∀ t, Rᴴ * Z t * R = (α : ℂ) • f t := by
        intro t
        simp only [hZ, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc Rᴴ * (Sᴴ * f t * S) * R = (Rᴴ * Sᴴ) * f t * (S * R) := by simp only [Matrix.mul_assoc]
          _ = f t := by rw [hSR', hSR, Matrix.one_mul, Matrix.mul_one]
      have hRY : ∀ t, Rᴴ * Y t * R = (θ * α : ℂ) • f t - (s : ℂ) • EX := by
        intro t
        have e1 : Y t = (θ : ℂ) • Z t - (s : ℂ) • (1 : Matrix n n ℂ) := by
          ext i j; simp [hYd]
        rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hRZ, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, ← hR, smul_smul]
      have h3 : (((θ * M * α)⁻¹ : ℝ) : ℂ) • (Rᴴ * -(∑ j, Y (ω j)) * R) =
          (((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul]
        simp_rw [hRY]
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ]
        have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
        have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ0.ne'
        have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
        ext i j
        simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul, nsmul_eq_mul, hs]
        push_cast
        field_simp
        ring
      rwa [h3] at h2
  calc _ ≤ (Measure.pi fun _ : Fin M => ν)
        {ω | 1 ≤ ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + 0)).trace.re} := measure_mono hsub
    _ ≤ ∫⁻ ω, ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + 0)).trace.re
          ∂(Measure.pi fun _ : Fin M => ν) := by
        have := meas_ge_le_lintegral_div (μ := Measure.pi fun _ : Fin M => ν) hmeas.aemeasurable
          one_ne_zero ENNReal.one_ne_top
        rwa [div_one] at this
    _ ≤ _ := haw
    _ = _ := by
        have e0 : (NormedSpace.exp (0 : Matrix n n ℂ)).trace.re = Fintype.card n := by
          rw [NormedSpace.exp_zero, trace_one]; simp
        rw [e0, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), mul_comm]
        congr 2
        rw [← Real.exp_nat_mul]; congr 1; ring

end CovAux
end I8lib

theorem I8_full {A T : Type} [Fintype A] [DecidableEq A] [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (f : T → Matrix A A ℂ)
    (hf : ∀ i j, Measurable fun t => f t i j)
    (hpos : ∀ t, (f t).PosSemidef) (hle : ∀ t, (1 - f t).PosSemidef)
    (EX : Matrix A A ℂ) (hEX : ∀ i j, EX i j = ∫ t, f t i j ∂ν)
    (α : ℝ) (hα : (EX - (α : ℂ) • (1 : Matrix A A ℂ)).PosSemidef)
    (η : ℝ) (hη : 0 < η) (M : ℕ) :
    (Measure.pi fun _ : Fin M => ν).real
        {ω | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef}
      ≤ 2 * (Fintype.card A : ℝ) *
          Real.exp (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η))) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have : {ω : Fin M → T | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [Subsingleton.elim ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)) 0]
      exact Matrix.PosSemidef.zero
    rw [this]; simp
  have hcard : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hrate : 0 ≤ (1 + η) * Real.log (1 + η) - η := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + η by linarith)
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + η by linarith)
    have h3 : (1 + η) * (1 - (1 + η)⁻¹) = η := by field_simp; ring
    linarith
  by_cases hc : 0 < α ∧ 0 < M
  · have h := CovAux.chernoff_general ν f hf hpos hle EX hEX α hc.1 hα η hη M hc.2
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    refine h2.trans ?_
    have := Real.exp_pos (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η)))
    nlinarith [mul_pos (lt_of_lt_of_le one_pos hcard) this]
  · have hle1 : (M : ℝ) * α ≤ 0 := by
      rcases not_and_or.mp hc with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
      · have : M = 0 := by omega
        simp [this]
    refine measureReal_le_one.trans ?_
    have : 1 ≤ Real.exp (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η))) := by
      apply Real.one_le_exp
      have := mul_nonpos_of_nonpos_of_nonneg hle1 hrate
      linarith
    nlinarith
end part_I8

section part_D6
open Matrix
open scoped ComplexOrder


section L65
open DupuisDecoupling.Locking DupuisDecoupling.Decoupling MeasureTheory

lemma l65_trace {A : Type} [Fintype A] (ψ : A → ℂ) (h : IsUnitVec ψ) : (proj ψ).trace = 1 := by
  unfold IsUnitVec at h
  simp only [proj, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj]
  exact_mod_cast h

lemma l65_le {A : Type} [Fintype A] [DecidableEq A] (ψ : A → ℂ) (h : IsUnitVec ψ) :
    (1 - proj ψ).PosSemidef := by
  have h1 : (proj ψ)ᴴ = proj ψ := by ext i j; simp [proj, vecMulVec_apply, mul_comm]
  have h2 : proj ψ * proj ψ = proj ψ := by
    have h3 : star ψ ⬝ᵥ ψ = 1 := by
      have := l65_trace ψ h
      rw [proj, trace_vecMulVec] at this
      rw [dotProduct_comm]; exact this
    rw [proj, vecMulVec_mul_vecMulVec, h3]; ext i j; simp [vecMulVec_apply]
  have h4 : (1 - proj ψ)ᴴ * (1 - proj ψ) = 1 - proj ψ := by
    rw [conjTranspose_sub, conjTranspose_one, h1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2]
    simp
  rw [← h4]; exact posSemidef_conjTranspose_mul_self _

lemma l65_pos {A : Type} [Fintype A] (ψ : A → ℂ) : (proj ψ).PosSemidef := by
  classical
  exact Matrix.posSemidef_vecMulVec_self_star ψ

/-- probability that an i.i.d. sequence fails to be a quasi-measurement -/
theorem l65_main {C X : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
    (α : X → ℝ) (ψ : X → C → ℂ) (hM : IsCompleteMeasurement α ψ) (n : ℕ) (k : ℝ)
    (hk : 1 ≤ k) (S : Finset (Fin n → X)) (hS : ∀ xs ∈ S, ¬ IsQuasiMeasurement k (fun j => ψ (xs j))) :
    ∑ xs ∈ S, ∏ j, α (xs j) / (Fintype.card C : ℝ)
      ≤ 2 * (Fintype.card C : ℝ) *
          Real.exp (-((n : ℝ) * (k * Real.log k - k + 1)) / (Fintype.card C : ℝ)) := by
  obtain ⟨hα, hu, hsum⟩ := hM
  rcases isEmpty_or_nonempty C with hC | hC
  · have : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro xs hxs
      refine hS xs hxs ⟨fun j => hu _, ?_⟩
      rw [Subsingleton.elim ((k : ℂ) • (1 : Matrix C C ℂ) -
        ((Fintype.card C : ℂ) / (n : ℂ)) • ∑ x, proj (ψ (xs x))) 0]
      exact Matrix.PosSemidef.zero
    rw [this]; simp
  have hc0 : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hc1 : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hcc : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have htot : ∑ x, α x = Fintype.card C := by
    have h := congrArg Matrix.trace hsum
    rw [trace_sum, trace_one] at h
    have h2 : ∀ x, ((α x : ℂ) • proj (ψ x)).trace = (α x : ℂ) := by
      intro x; rw [trace_smul, l65_trace _ (hu x), smul_eq_mul, mul_one]
    simp_rw [h2] at h
    exact_mod_cast h
  letI : MeasurableSpace X := ⊤
  haveI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let ν : Measure X := ∑ x, ENNReal.ofReal (α x / Fintype.card C) • Measure.dirac x
  have hq : ∀ x, 0 ≤ α x / Fintype.card C := fun x => div_nonneg (hα x) hc0.le
  have hνx : ∀ x, ν {x} = ENNReal.ofReal (α x / Fintype.card C) := by
    intro x
    simp only [ν, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x (fun y _ hy => by
      rw [Measure.dirac_apply]; simp [hy]) (by simp)]
    rw [Measure.dirac_apply]; simp
  haveI : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hq x, ← Finset.sum_div, htot, div_self hc0.ne',
      ENNReal.ofReal_one]
  have hLHS : ∑ xs ∈ S, ∏ j, α (xs j) / (Fintype.card C : ℝ) =
      (Measure.pi fun _ : Fin n => ν).real (S : Set (Fin n → X)) := by
    rw [← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hνx, ENNReal.toReal_ofReal (hq _)]
  rw [hLHS]
  rcases hk.eq_or_lt with h1 | h1
  · rw [← h1]
    refine measureReal_le_one.trans ?_
    simp; linarith
  have key := I8_full ν (fun x => proj (ψ x)) (fun i j => measurable_from_top)
    (fun x => l65_pos _) (fun x => l65_le _ (hu x)) (((Fintype.card C : ℂ))⁻¹ • 1) ?_
    ((Fintype.card C : ℝ))⁻¹ ?_ (k - 1) (by linarith) n
  · refine (measureReal_mono ?_).trans (key.trans (le_of_eq ?_))
    · intro xs hxs
      simp only [Set.mem_setOf_eq]
      intro hp
      refine hS xs (by exact_mod_cast hxs) ⟨fun j => hu _, ?_⟩
      have h2 := hp.smul (show (0:ℂ) ≤ (Fintype.card C : ℂ) by exact_mod_cast hc0.le)
      convert h2 using 1
      rw [smul_sub, smul_smul, smul_smul, smul_smul]
      congr 1
      congr 1
      push_cast; field_simp; ring
    · congr 2
      have : 1 + (k - 1) = k := by ring
      rw [this]; field_simp; ring
  · intro i j
    rw [integral_fintype Integrable.of_finite]
    have h2 := congrFun (congrFun hsum i) j
    rw [Matrix.smul_apply, ← h2, Matrix.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [measureReal_def, hνx, ENNReal.toReal_ofReal (hq _), Matrix.smul_apply]
    simp only [smul_eq_mul, Complex.real_smul]
    push_cast; field_simp
  · have : ((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ) -
        (((((Fintype.card C : ℝ))⁻¹ : ℝ)) : ℂ) • (1 : Matrix C C ℂ) = 0 := by push_cast; simp
    rw [this]; exact Matrix.PosSemidef.zero
end L65
end part_D6

section part_D9
open Matrix MeasureTheory
open scoped ComplexOrder Kronecker ENNReal


section D9
open DupuisDecoupling.Locking DupuisDecoupling.Decoupling HConc QAdvFew.PoQOracle.Supplement LockAux

/-- reduced state `σ_m = Tr_K (U ψ_m U†)` -/
noncomputable def sg {μ C K : Type} [Fintype C] [Fintype K] (ψ : μ → C × K → ℂ)
    (U : Matrix (C × K) (C × K) ℂ) (m : μ) : Matrix C C ℂ :=
  QFairEx.ptraceRight (U * proj (ψ m) * Uᴴ)

/-- averaged deviation of the pure state `v` -/
noncomputable def HH {μ C K : Type} [Fintype μ] [Fintype C] [Fintype K] (ψ : μ → C × K → ℂ)
    (U : Matrix (C × K) (C × K) ℂ) (v : C → ℂ) : ℝ :=
  ∑ m, ((Fintype.card μ : ℝ))⁻¹ * ‖(proj v * sg ψ U m).trace - ((Fintype.card C : ℂ))⁻¹‖

variable {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ψ : μ → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    (hdim : Fintype.card C * Fintype.card K = Fintype.card μ)

include hψ in
lemma dev_weights {X : Type} [Fintype X] [DecidableEq X] (U : UG (C × K)) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (v : X → C → ℂ) (hv : ∀ x, IsUnitVec (v x)) :
    lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (completeWeights w v) =
      ∑ x, w x * HH ψ (U : Matrix (C × K) (C × K) ℂ) (v x) := by
  rw [dev_locking ψ (orthonormal_unit hψ) _ U.2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold HH
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : (completeWeights w v x * QFairEx.ptraceRight ((U : Matrix (C × K) (C × K) ℂ) * proj (ψ m) *
      (U : Matrix (C × K) (C × K) ℂ)ᴴ)).trace - ((Fintype.card C : ℂ))⁻¹ * (completeWeights w v x).trace =
      (w x : ℂ) * ((proj (v x) * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace - ((Fintype.card C : ℂ))⁻¹) := by
    unfold completeWeights sg
    rw [Matrix.smul_mul, trace_smul, trace_smul, trace_proj _ (hv x), smul_eq_mul, smul_eq_mul]; ring
  rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x)]; ring

include hψ in
lemma dev_quasi {n : ℕ} (U : UG (C × K)) (v : Fin n → C → ℂ) (hv : ∀ x, IsUnitVec (v x)) :
    lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights v) =
      ∑ x, (Fintype.card C : ℝ) / n * HH ψ (U : Matrix (C × K) (C × K) ℂ) (v x) := by
  have : quasiWeights v = completeWeights (fun _ => (Fintype.card C : ℝ) / n) v := by
    funext x; unfold quasiWeights completeWeights; push_cast; rfl
  rw [this, dev_weights ψ hψ U _ (fun _ => by positivity) v hv]

omit [DecidableEq μ] in
lemma sg_psd (U : Matrix (C × K) (C × K) ℂ) (m : μ) : (sg ψ U m).PosSemidef :=
  ptraceRight_psd ((Matrix.posSemidef_vecMulVec_self_star (ψ m)).mul_mul_conjTranspose_same U)

include hψ hdim in
lemma sum_sg (U : UG (C × K)) : ∑ m, sg ψ (U : Matrix (C × K) (C × K) ℂ) m =
    (Fintype.card K : ℂ) • (1 : Matrix C C ℂ) := by
  have h1 : ∑ m, proj (ψ m) = 1 := by
    have h := (Matrix.mul_eq_one_comm_of_card_eq μ (C × K) ℂ
      (by rw [Fintype.card_prod, hdim])).mp (psi_iso ψ hψ)
    rw [← h]
    ext a b
    rw [Matrix.mul_apply, Matrix.sum_apply]; rfl
  have h2 : ∑ m, (U : Matrix (C × K) (C × K) ℂ) * proj (ψ m) * (U : Matrix (C × K) (C × K) ℂ)ᴴ = 1 := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h1, Matrix.mul_one, ucr]
  ext a b
  have h3 : (∑ m, sg ψ (U : Matrix (C × K) (C × K) ℂ) m) a b =
      QFairEx.ptraceRight (∑ m, (U : Matrix (C × K) (C × K) ℂ) * proj (ψ m) *
        (U : Matrix (C × K) (C × K) ℂ)ᴴ) a b := by
    simp only [sg, QFairEx.ptraceRight, Matrix.sum_apply, of_apply]
    exact Finset.sum_comm
  rw [h3, h2]
  simp only [QFairEx.ptraceRight, of_apply, Matrix.one_apply, Prod.ext_iff, and_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]

include hψ hdim in
/-- replacing a pure state by a close one -/
lemma HH_close (hμ : 0 < Fintype.card μ) (U : UG (C × K)) (v w : C → ℂ) (ε : ℝ)
    (h : WildeQIT.traceNorm (proj v - proj w) ≤ ε) :
    HH ψ (U : Matrix (C × K) (C × K) ℂ) v ≤ HH ψ (U : Matrix (C × K) (C × K) ℂ) w +
      ((Fintype.card C : ℝ))⁻¹ * ε := by
  have hP : ∀ u : C → ℂ, (proj u).IsHermitian := fun u => (Matrix.posSemidef_vecMulVec_self_star u).isHermitian
  obtain ⟨B, hB1, hB2, hB3⟩ := abs_bounds (proj v - proj w) ((hP v).sub (hP w))
  have hN : (0:ℝ) < Fintype.card μ := by exact_mod_cast hμ
  have hCK : (0:ℝ) < (Fintype.card C : ℝ) * Fintype.card K := by
    have : (Fintype.card C : ℝ) * Fintype.card K = Fintype.card μ := by exact_mod_cast hdim
    rw [this]; exact hN
  have hC : (0:ℝ) < Fintype.card C := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card C)).eq_or_lt with h0 | h0
    · rw [← h0] at hCK; simp at hCK
    · exact h0
  have hK : (0:ℝ) < Fintype.card K := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card K)).eq_or_lt with h0 | h0
    · rw [← h0] at hCK; simp at hCK
    · exact h0
  have hm : ∀ m, ‖(proj v * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace - ((Fintype.card C : ℂ))⁻¹‖ ≤
      ‖(proj w * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace - ((Fintype.card C : ℂ))⁻¹‖ +
        (B * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace.re := by
    intro m
    set S := sg ψ (U : Matrix (C × K) (C × K) ℂ) m
    have hS : S.PosSemidef := sg_psd ψ _ m
    have p1 := Complex.nonneg_iff.mp (trace_mul_nonneg hB1 hS)
    have p2 := Complex.nonneg_iff.mp (trace_mul_nonneg hB2 hS)
    rw [Matrix.sub_mul, trace_sub] at p1
    rw [Matrix.add_mul, trace_add] at p2
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at p1 p2
    have e : (proj v * S).trace - ((Fintype.card C : ℂ))⁻¹ =
        ((proj w * S).trace - ((Fintype.card C : ℂ))⁻¹) + ((proj v - proj w) * S).trace := by
      rw [Matrix.sub_mul, trace_sub]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    have him : ((proj v - proj w) * S).trace.im = 0 := by linarith [p1.2, p2.2]
    have : ((proj v - proj w) * S).trace = ((((proj v - proj w) * S).trace.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [p1.1, p2.1]
  unfold HH
  calc _ ≤ ∑ m, (((Fintype.card μ : ℝ))⁻¹ * ‖(proj w * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace - ((Fintype.card C : ℂ))⁻¹‖ +
        ((Fintype.card μ : ℝ))⁻¹ * (B * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace.re) :=
        Finset.sum_le_sum fun m _ => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hm m) (inv_nonneg.mpr hN.le)
    _ = ∑ m, ((Fintype.card μ : ℝ))⁻¹ * ‖(proj w * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace - ((Fintype.card C : ℂ))⁻¹‖ +
        ((Fintype.card μ : ℝ))⁻¹ * (Fintype.card K * B.trace.re) := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum,
          sum_sg ψ hψ hdim, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
        congr 1
        rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    _ ≤ _ := by
        rw [hB3]
        have e1 : (Fintype.card μ : ℝ) = (Fintype.card C : ℝ) * Fintype.card K := by exact_mod_cast hdim.symm
        refine add_le_add_right ?_ _
        rw [e1]
        have e2 : ((Fintype.card C : ℝ) * Fintype.card K)⁻¹ * (Fintype.card K *
            WildeQIT.traceNorm (proj v - proj w)) =
            ((Fintype.card C : ℝ))⁻¹ * WildeQIT.traceNorm (proj v - proj w) := by field_simp
        rw [e2]
        exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)

include hψ hdim in
lemma HH_le_two (hμ : 0 < Fintype.card μ) (U : UG (C × K)) (v : C → ℂ) (hv : IsUnitVec v) :
    HH ψ (U : Matrix (C × K) (C × K) ℂ) v ≤ 2 * ((Fintype.card C : ℝ))⁻¹ := by
  have hN : (0:ℝ) < Fintype.card μ := by exact_mod_cast hμ
  have e1 : (Fintype.card C : ℝ) * Fintype.card K = Fintype.card μ := by exact_mod_cast hdim
  have hC : (0:ℝ) < Fintype.card C := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card C)).eq_or_lt with h0 | h0
    · rw [← h0] at e1; simp at e1; rw [← e1] at hN; exact absurd hN (lt_irrefl _)
    · exact h0
  have hK : (0:ℝ) < Fintype.card K := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card K)).eq_or_lt with h0 | h0
    · rw [← h0] at e1; simp at e1; rw [← e1] at hN; exact absurd hN (lt_irrefl _)
    · exact h0
  have hm : ∀ m, ‖(proj v * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace - ((Fintype.card C : ℂ))⁻¹‖ ≤
      (proj v * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace.re + ((Fintype.card C : ℝ))⁻¹ := by
    intro m
    have p1 := trace_mul_nonneg (Matrix.posSemidef_vecMulVec_self_star v) (sg_psd ψ (U : Matrix (C × K) (C × K) ℂ) m)
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_inv, Complex.norm_natCast]
    congr 1
    have h := congrArg Complex.re (Complex.norm_of_nonneg' p1)
    rw [Complex.ofReal_re] at h; exact h
  unfold HH
  calc _ ≤ ∑ m, (((Fintype.card μ : ℝ))⁻¹ * (proj v * sg ψ (U : Matrix (C × K) (C × K) ℂ) m).trace.re +
        ((Fintype.card μ : ℝ))⁻¹ * ((Fintype.card C : ℝ))⁻¹) :=
        Finset.sum_le_sum fun m _ => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hm m) (inv_nonneg.mpr hN.le)
    _ = ((Fintype.card μ : ℝ))⁻¹ * Fintype.card K + ((Fintype.card C : ℝ))⁻¹ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum,
          sum_sg ψ hψ hdim, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, trace_proj v hv,
          mul_one, Complex.natCast_re, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        field_simp
    _ = _ := by rw [← e1]; field_simp; ring

/-- expectation of a function of one coordinate -/
lemma prod_exp {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (p : X → ℝ) (hp : ∑ x, p x = 1)
    (F : X → ℝ) (j : Fin n) :
    ∑ xs : Fin n → X, (∏ i, p (xs i)) * F (xs j) = ∑ x, p x * F x := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset X))
    (fun i x => p x * (if i = j then F x else 1))
  rw [Fintype.piFinset_univ] at h
  have h1 : ∀ xs : Fin n → X, ∏ i, (p (xs i) * (if i = j then F (xs i) else 1)) =
      (∏ i, p (xs i)) * F (xs j) := by
    intro xs
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j fun i => F (xs i)]
    simp
  simp_rw [h1] at h
  rw [← h, Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi, hp]
  · simp

include hψ hdim in
/-- a complete measurement is an average of quasi-measurements -/
theorem complete_le (hμ : 0 < Fintype.card μ) (U : UG (C × K)) {X : Type} [Fintype X] [DecidableEq X]
    (α : X → ℝ) (v : X → C → ℂ) (hM : IsCompleteMeasurement α v) (n : ℕ) (hn : 0 < n) (k δ : ℝ)
    (hk : 1 ≤ k) (hδ : 0 ≤ δ)
    (hquasi : ∀ φ : Fin n → C → ℂ, IsQuasiMeasurement k φ →
      lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights φ) ≤ δ) :
    lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (completeWeights α v) ≤
      δ + 2 * (2 * (Fintype.card C : ℝ) *
          Real.exp (-((n : ℝ) * (k * Real.log k - k + 1)) / (Fintype.card C : ℝ))) := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hC : (0:ℝ) < Fintype.card C := by
    have : Fintype.card C ≠ 0 := by
      intro h; rw [h, zero_mul] at hdim; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  set c : ℝ := (Fintype.card C : ℝ) with hc
  obtain ⟨hα, hu, hsum⟩ := id hM
  have htot : ∑ x, α x = c := by
    have h := congrArg Matrix.trace hsum
    rw [trace_sum, trace_one] at h
    have h2 : ∀ x, ((α x : ℂ) • proj (v x)).trace = (α x : ℂ) := by
      intro x; rw [trace_smul, trace_proj _ (hu x), smul_eq_mul, mul_one]
    simp_rw [h2] at h
    exact_mod_cast h
  set p : X → ℝ := fun x => α x / c with hp
  have hp0 : ∀ x, 0 ≤ p x := fun x => div_nonneg (hα x) hC.le
  have hp1 : ∑ x, p x = 1 := by
    simp only [hp]; rw [← Finset.sum_div, htot, div_self hC.ne']
  set F : X → ℝ := fun x => HH ψ (U : Matrix (C × K) (C × K) ℂ) (v x) with hF
  have hdevq : ∀ xs : Fin n → X, lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ)
      (quasiWeights fun j => v (xs j)) = ∑ j, c / n * F (xs j) := fun xs =>
    dev_quasi ψ hψ U _ fun j => hu _
  have havg : lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (completeWeights α v) =
      ∑ xs : Fin n → X, (∏ i, p (xs i)) * ∑ j, c / n * F (xs j) := by
    rw [dev_weights ψ hψ U α hα v hu]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin n, ∑ xs : Fin n → X, (∏ i, p (xs i)) * (c / n * F (xs j)) =
        c / n * ∑ x, p x * F x := by
      intro j
      rw [← prod_exp p hp1 F j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun xs _ => by ring
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hp]; field_simp; rfl
  have hP0 : ∀ xs : Fin n → X, 0 ≤ ∏ i, p (xs i) := fun xs => Finset.prod_nonneg fun i _ => hp0 _
  have hP1 : ∑ xs : Fin n → X, ∏ i, p (xs i) = 1 := by
    have h := prod_exp (n := n) p hp1 (fun _ => 1) ⟨0, hn⟩
    simpa [hp1] using h
  have htwo : ∀ xs : Fin n → X, ∑ j, c / n * F (xs j) ≤ 2 := by
    intro xs
    calc _ ≤ ∑ _j : Fin n, c / n * (2 * c⁻¹) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (HH_le_two ψ hψ hdim hμ U _ (hu _)) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hbad := l65_main α v hM n k hk
    (Finset.univ.filter fun xs : Fin n → X => ¬ IsQuasiMeasurement k (fun j => v (xs j)))
    (fun xs hxs => (Finset.mem_filter.mp hxs).2)
  rw [havg]
  calc _ ≤ ∑ xs : Fin n → X, ((∏ i, p (xs i)) * δ +
        (if ¬ IsQuasiMeasurement k (fun j => v (xs j)) then 2 * ∏ i, p (xs i) else 0)) := by
        refine Finset.sum_le_sum fun xs _ => ?_
        by_cases h : ¬ IsQuasiMeasurement k (fun j => v (xs j))
        · rw [if_pos h]
          have := mul_le_mul_of_nonneg_left (htwo xs) (hP0 xs)
          have := mul_nonneg (hP0 xs) hδ
          linarith
        · rw [if_neg h]
          push Not at h
          have h2 := hquasi _ h
          rw [hdevq] at h2
          rw [add_zero]; exact mul_le_mul_of_nonneg_left h2 (hP0 xs)
    _ = δ + 2 * ∑ xs ∈ Finset.univ.filter fun xs : Fin n → X => ¬ IsQuasiMeasurement k (fun j => v (xs j)),
          ∏ i, p (xs i) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul, ← Finset.sum_filter, Finset.mul_sum]
    _ ≤ _ := by
        refine add_le_add_right (mul_le_mul_of_nonneg_left hbad zero_le_two) _

include hψ hdim in
/-- union bound over the net -/
theorem good_unitary [Nonempty μ] (n : ℕ) (hn : 0 < n) (k ε r : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 ≤ r)
    (hnum : (5 / ε) ^ (2 * Fintype.card C * n) *
      Real.exp (-((Fintype.card μ : ℝ) ^ 2 * r ^ 2) / (16 * k ^ 2)) < 1) :
    ∃ U : UG (C × K), ∀ φ : Fin n → C → ℂ, IsQuasiMeasurement k φ →
      lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights φ) ≤
        (Real.sqrt (Fintype.card K))⁻¹ + r + 2 * ε := by
  classical
  have hμ : 0 < Fintype.card μ := Fintype.card_pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨𝔑, h𝔑, hcard⟩ := net_exists (A := C) ε (Or.inl ⟨hε0, hε1⟩)
  set Qs : Finset (Fin n → C → ℂ) := (Fintype.piFinset fun _ : Fin n => 𝔑).filter
    fun q => IsEpsCloseToQuasi ε k q with hQs
  have hex : ∀ q : Fin n → C → ℂ, ∃ φ : Fin n → C → ℂ, q ∈ Qs → (IsQuasiMeasurement k φ ∧
      ∀ x, WildeQIT.traceNorm (proj (φ x) - proj (q x)) ≤ ε) := by
    intro q
    by_cases hq : q ∈ Qs
    · obtain ⟨φ, h1, h2⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨φ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨q, fun h => absurd h hq⟩
  choose Φ hΦ using hex
  set Bad : (Fin n → C → ℂ) → Set (UG (C × K)) := fun q =>
    {U | (Real.sqrt (Fintype.card K))⁻¹ + r ≤
        lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights (Φ q))} with hBad
  have hU : ∃ U : UG (C × K), ∀ q ∈ Qs, U ∉ Bad q := by
    by_contra hcon
    push Not at hcon
    have hcov : (Set.univ : Set (UG (C × K))) ⊆ ⋃ q ∈ Qs, Bad q := by
      intro U _
      obtain ⟨q, h1, h2⟩ := hcon U
      exact Set.mem_iUnion₂.mpr ⟨q, h1, h2⟩
    have h1 : (haarU (C × K)).real Set.univ ≤ (haarU (C × K)).real (⋃ q ∈ Qs, Bad q) :=
      measureReal_mono hcov (measure_ne_top _ _)
    rw [probReal_univ] at h1
    have h2 := h1.trans (measureReal_biUnion_finset_le _ _)
    set e := Real.exp (-((Fintype.card μ : ℝ) ^ 2 * r ^ 2) / (16 * k ^ 2)) with he
    have h3 : ∑ q ∈ Qs, (haarU (C × K)).real (Bad q) ≤ ∑ _q ∈ Qs, e :=
      Finset.sum_le_sum fun q hq => (core63 ψ hψ hn k (Φ q) (hΦ q hq).1 r hr).2.2.2
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : (Qs.card : ℝ) ≤ (5 / ε) ^ (2 * Fintype.card C * n) := by
      calc (Qs.card : ℝ) ≤ ((Fintype.piFinset fun _ : Fin n => 𝔑).card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
        _ = (𝔑.card : ℝ) ^ n := by rw [Fintype.card_piFinset]; simp
        _ ≤ ((5 / ε) ^ (2 * Fintype.card C)) ^ n := pow_le_pow_left₀ (by positivity) hcard n
        _ = _ := by rw [← pow_mul]
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-((Fintype.card μ : ℝ) ^ 2 * r ^ 2) / (16 * k ^ 2))).le
    linarith
  obtain ⟨U, hU⟩ := hU
  refine ⟨U, fun φ hφ => ?_⟩
  have h1 : ∀ x, ∃ q ∈ 𝔑, WildeQIT.traceNorm (proj (φ x) - proj q) ≤ ε := by
    intro x
    obtain ⟨q, h1, -, h2⟩ := h𝔑.2 (φ x) (hφ.1 x)
    exact ⟨q, h1, h2⟩
  choose q hq1 hq2 using h1
  have hqQ : q ∈ Qs := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hq1, φ, hφ, hq2⟩
  have hgood := hU q hqQ
  simp only [hBad, Set.mem_setOf_eq, not_le] at hgood
  obtain ⟨hΦ1, hΦ2⟩ := hΦ q hqQ
  have hqu : ∀ x, IsUnitVec (q x) := fun x => h𝔑.1 _ (hq1 x)
  have tn_symm : ∀ a b : C → ℂ, WildeQIT.traceNorm (proj a - proj b) = WildeQIT.traceNorm (proj b - proj a) := by
    intro a b
    unfold WildeQIT.traceNorm
    rw [← neg_sub (proj b) (proj a), conjTranspose_neg, neg_mul_neg]
  have hC : (0:ℝ) < Fintype.card C := by
    have : Fintype.card C ≠ 0 := by
      intro h; rw [h, zero_mul] at hdim; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have step : ∀ a b : Fin n → C → ℂ, (∀ x, IsUnitVec (a x)) → (∀ x, IsUnitVec (b x)) →
      (∀ x, WildeQIT.traceNorm (proj (a x) - proj (b x)) ≤ ε) →
      lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights a) ≤
        lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights b) + ε := by
    intro a b ha hb hab
    rw [dev_quasi ψ hψ U a ha, dev_quasi ψ hψ U b hb]
    calc _ ≤ ∑ x, ((Fintype.card C : ℝ) / n * HH ψ (U : Matrix (C × K) (C × K) ℂ) (b x) +
          (Fintype.card C : ℝ) / n * (((Fintype.card C : ℝ))⁻¹ * ε)) := Finset.sum_le_sum fun x _ => by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (HH_close ψ hψ hdim hμ U _ _ ε (hab x)) (by positivity)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1; field_simp
  have s1 := step φ q hφ.1 hqu hq2
  have s2 := step q (Φ q) hqu hΦ1.1 fun x => by rw [tn_symm]; exact hΦ2 x
  linarith
end D9
end part_D9

open Matrix
open scoped ComplexOrder Kronecker


lemma num66 (c κ N ε n : ℝ) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hN : c * κ = N) (hε0 : 0 < ε)
    (hε : ε ≤ Real.exp (-2))
    (hK : 32 / ε * Real.sqrt (Real.logb 2 (4 * N ^ 2 / ε) * Real.log (1 / ε)) ≤ κ)
    (hn0 : 0 ≤ n) (hn : n ≤ c * Real.log (2 * c / ε) / (2 * Real.log 2 - 1) + 1) :
    2 * c * n * Real.log (5 / ε) < N ^ 2 * ε ^ 2 / 64 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hl : 0 < Real.log 2 := by linarith
  set L := Real.log (1 / ε) with hL
  set M := Real.log (4 * N ^ 2 / ε) with hM
  have hL2 : 2 ≤ L := by
    rw [hL, one_div, Real.log_inv]
    have := Real.log_le_log hε0 hε
    rw [Real.log_exp] at this; linarith
  have hNc : c ≤ N := by rw [← hN]; nlinarith
  have hN1 : 1 ≤ N := hc.trans hNc
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hML : L ≤ M := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have hMl : Real.log (2 * c / ε) ≤ M := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have h5 : Real.log (5 / ε) ≤ 1.82 * L := by
    have e1 : (5:ℝ) / ε = (2 * 2 * (5 / 4)) * (1 / ε) := by ring
    rw [e1, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), ← hL]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 4 by norm_num)
    linarith
  have h50 : 0 ≤ Real.log (5 / ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε0]
    have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hn2 : n ≤ 2.6 * c * M + 1 := by
    refine hn.trans (add_le_add_left ?_ 1)
    rw [div_le_iff₀ (by linarith)]
    have k1 : c * Real.log (2 * c / ε) ≤ c * M := mul_le_mul_of_nonneg_left hMl (by linarith)
    have k2 : 0 ≤ c * M := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hML0 : 0 ≤ M * L := mul_nonneg (by linarith) (by linarith)
  have hsq : 1024 * (1.44 * (M * L)) ≤ κ ^ 2 * ε ^ 2 := by
    have e0 : 0 ≤ Real.logb 2 (4 * N ^ 2 / ε) * L := by
      unfold Real.logb
      rw [← hM, div_mul_eq_mul_div]; positivity
    have e1 := pow_le_pow_left₀ (by positivity) hK 2
    rw [mul_pow, Real.sq_sqrt e0] at e1
    have e2 : 1.44 * (M * L) ≤ Real.logb 2 (4 * N ^ 2 / ε) * L := by
      unfold Real.logb
      rw [← hM, div_mul_eq_mul_div, le_div_iff₀ hl]
      nlinarith
    have e3 : (32 / ε) ^ 2 * (Real.logb 2 (4 * N ^ 2 / ε) * L) * ε ^ 2 =
        1024 * (Real.logb 2 (4 * N ^ 2 / ε) * L) := by field_simp; ring
    have e4 := mul_le_mul_of_nonneg_right e1 (sq_nonneg ε)
    rw [e3] at e4
    linarith
  have hR : 23.04 * (c ^ 2 * (M * L)) ≤ N ^ 2 * ε ^ 2 / 64 := by
    rw [← hN]
    have := mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
    nlinarith
  have hLH : 2 * c * n * Real.log (5 / ε) ≤ 13.2 * (c ^ 2 * (M * L)) := by
    have k1 : 2 * c * n * Real.log (5 / ε) ≤ 2 * c * n * (1.82 * L) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have k2 : 2 * c * n * (1.82 * L) ≤ 2 * c * (2.6 * c * M + 1) * (1.82 * L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn2 (by linarith)) (by linarith)
    have k3 : c * L ≤ c ^ 2 * (M * L) := by
      have a1 : c ≤ c ^ 2 := by nlinarith
      have a2 : L ≤ M * L := by nlinarith
      exact mul_le_mul a1 a2 (by linarith) (by positivity)
    have k4 : 2 * c * (2.6 * c * M + 1) * (1.82 * L) = 9.464 * (c ^ 2 * (M * L)) + 3.64 * (c * L) := by ring
    have k5 : 0 ≤ c ^ 2 * (M * L) := mul_nonneg (sq_nonneg _) hML0
    linarith
  have hpos : 0 < c ^ 2 * (M * L) := by
    have : 0 < M := by linarith
    have : 0 < L := by linarith
    have : 0 < c := by linarith
    positivity
  linarith

open DupuisDecoupling.Locking in
theorem solution {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
    (N : ℕ) (ψ : Fin N → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    (hdim : Fintype.card C * Fintype.card K = N)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-2))
    (hN : 8 * Real.sqrt 2 / ε ≤ (N : ℝ))
    (hK : 32 / ε * Real.sqrt (Real.logb 2 (4 * (N : ℝ) ^ 2 / ε) * Real.log (1 / ε))
      ≤ (Fintype.card K : ℝ))
    (hK2 : 2 / ε ^ 2 ≤ (Fintype.card K : ℝ)) :
    ∃ U ∈ Matrix.unitaryGroup (C × K) ℂ,
      ∀ (X : Type) [Fintype X] [DecidableEq X] (E : X → Matrix C C ℂ), IsPOVM E →
        lockingDeviation ψ U E ≤ 7 * ε := by
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hNn : 0 < N := by exact_mod_cast hN0
  haveI : Nonempty (Fin N) := ⟨⟨0, hNn⟩⟩
  have hdim' : Fintype.card C * Fintype.card K = Fintype.card (Fin N) := by rw [Fintype.card_fin, hdim]
  have hCn : 0 < Fintype.card C := by
    rcases Nat.eq_zero_or_pos (Fintype.card C) with h | h
    · rw [h, zero_mul] at hdim; omega
    · exact h
  have hKn : 0 < Fintype.card K := by
    rcases Nat.eq_zero_or_pos (Fintype.card K) with h | h
    · rw [h, mul_zero] at hdim; omega
    · exact h
  set c : ℝ := (Fintype.card C : ℝ) with hc
  set κ : ℝ := (Fintype.card K : ℝ) with hκ
  have hc1 : 1 ≤ c := by rw [hc]; exact_mod_cast hCn
  have hκ1 : 1 ≤ κ := by rw [hκ]; exact_mod_cast hKn
  have hcκ : c * κ = N := by rw [hc, hκ]; exact_mod_cast hdim
  have hε1 : ε ≤ 1 := hε.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have l1 := Real.log_two_gt_d9
  have hγ : 0 < 2 * Real.log 2 - 1 := by linarith
  set ℓ := Real.log (2 * c / ε) with hℓ
  have hℓ0 : 0 < ℓ := by
    apply Real.log_pos
    rw [lt_div_iff₀ hε0]; linarith
  set n := Nat.ceil (c * ℓ / (2 * Real.log 2 - 1)) with hn
  have hnpos : 0 < c * ℓ / (2 * Real.log 2 - 1) := by positivity
  have hn1 : 0 < n := Nat.ceil_pos.mpr hnpos
  have hnl : c * ℓ / (2 * Real.log 2 - 1) ≤ n := Nat.le_ceil _
  have hnu : (n:ℝ) ≤ c * ℓ / (2 * Real.log 2 - 1) + 1 := (Nat.ceil_lt_add_one hnpos.le).le
  have hnum := num66 c κ N ε n hc1 hκ1 hcκ hε0 hε hK (by positivity) hnu
  have h5 : (0:ℝ) < 5 / ε := by positivity
  obtain ⟨U, hU⟩ := good_unitary ψ hψ hdim' n hn1 2 ε ε hε0 hε1 hε0.le (by
    rw [Fintype.card_fin, ← Real.exp_log h5, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
    push_cast
    rw [← hc]
    have e : -((N:ℝ) ^ 2 * ε ^ 2) / (16 * 2 ^ 2) = -(N ^ 2 * ε ^ 2 / 64) := by ring
    rw [e]; linarith)
  have hsK : (Real.sqrt κ)⁻¹ ≤ ε := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) hε0]
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hK2
    rw [inv_pow, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  refine ⟨U, U.2, fun X _ _ E hE => ?_⟩
  obtain ⟨α, φ, hM, hEα⟩ := LockAux.refine_povm E hE
  have h1 : lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) E ≤
      lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (completeWeights α φ) := by
    rw [LockAux.dev_locking ψ (LockAux.orthonormal_unit hψ) _ U.2,
      LockAux.dev_locking ψ (LockAux.orthonormal_unit hψ) _ U.2]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (LockAux.dev_refine E α φ hEα _ _) (by positivity)
  have h2 := complete_le ψ hψ hdim' (by rw [Fintype.card_fin]; exact hNn) U α φ hM n hn1 2 (4 * ε)
    one_le_two (by positivity) fun φ' hφ' => (hU φ' hφ').trans (by linarith)
  have h3 : 2 * c * Real.exp (-((n : ℝ) * (2 * Real.log 2 - 2 + 1)) / c) ≤ ε := by
    have k1 : ℓ ≤ (n : ℝ) * (2 * Real.log 2 - 2 + 1) / c := by
      rw [le_div_iff₀ (by linarith)]
      rw [div_le_iff₀ hγ] at hnl
      linarith
    have k2 : Real.exp (-((n : ℝ) * (2 * Real.log 2 - 2 + 1)) / c) ≤ Real.exp (-ℓ) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]; linarith
    have k3 : Real.exp (-ℓ) = ε / (2 * c) := by
      rw [Real.exp_neg, hℓ, Real.exp_log (by positivity), inv_div]
    calc _ ≤ 2 * c * (ε / (2 * c)) := by
          rw [← k3]; exact mul_le_mul_of_nonneg_left k2 (by linarith)
      _ = ε := by field_simp
  have h4 := h1.trans h2
  linarith
