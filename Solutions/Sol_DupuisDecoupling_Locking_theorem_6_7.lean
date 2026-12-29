import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic
import Definitions.Def_DupuisDecoupling_Locking_QKD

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

open Matrix
open scoped ComplexOrder Kronecker


namespace LockAux
open DupuisDecoupling.Locking DupuisDecoupling.Decoupling

lemma proj_psd {A : Type} [Fintype A] (ψ : A → ℂ) : (proj ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ψ

lemma basisVec_unit {A : Type} [Fintype A] [DecidableEq A] (j : A) : IsUnitVec (basisVec j) := by
  unfold IsUnitVec basisVec
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma norm_le_of_pm {y z : ℂ} (h1 : 0 ≤ y - z) (h2 : 0 ≤ y + z) : ‖z‖ ≤ y.re := by
  obtain ⟨a1, b1⟩ := Complex.nonneg_iff.mp h1
  obtain ⟨a2, b2⟩ := Complex.nonneg_iff.mp h2
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at a1 b1 a2 b2
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp; linarith)
  rw [hz, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- partial contraction of a measurement operator with a state on `E` -/
def contr {C E : Type} [Fintype E] (M : Matrix (C × E) (C × E) ℂ) (τ : Matrix E E ℂ) :
    Matrix C C ℂ := Matrix.of fun b a => ∑ e, ∑ e', M (b, e) (a, e') * τ e' e

lemma trace_contr {C E : Type} [Fintype C] [Fintype E] (M : Matrix (C × E) (C × E) ℂ)
    (τ : Matrix E E ℂ) (A : Matrix C C ℂ) :
    (contr M τ * A).trace = (M * (A ⊗ₖ τ)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, contr, of_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun e' _ => ?_
  ring

lemma contr_psd {C E : Type} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    {M : Matrix (C × E) (C × E) ℂ} (hM : M.PosSemidef) {τ : Matrix E E ℂ} (hτ : τ.PosSemidef) :
    (contr M τ).PosSemidef := by
  obtain ⟨R, rfl⟩ := psd_fac hτ
  have : contr M (Rᴴ * R) = ∑ f, (Matrix.of fun (p : C × E) (c : C) =>
      if p.1 = c then star (R f p.2) else 0)ᴴ * M *
        (Matrix.of fun (p : C × E) (c : C) => if p.1 = c then star (R f p.2) else 0) := by
    ext b a
    simp only [contr, of_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, apply_ite star, star_star, star_zero,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    calc _ = ∑ e, ∑ f, ∑ e', M (b, e) (a, e') * (star (R f e') * R f e) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ f, ∑ e, ∑ e', M (b, e) (a, e') * (star (R f e') * R f e) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
          ring
  rw [this]
  exact Matrix.posSemidef_sum _ fun f _ => hM.conjTranspose_mul_mul_same _

section main
variable {n : ℕ} {C K E : Type} [Fintype C] [DecidableEq C] [Fintype K]
    [DecidableEq K] [Fintype E] [DecidableEq E]

lemma sBlock_psd {S : Type} {σ : Matrix (S × E) (S × E) ℂ} (h : σ.PosSemidef) (s : S) :
    (sBlock σ s).PosSemidef := h.submatrix (fun a => (s, a))

lemma sBlock_trace {S : Type} [Fintype S] (σ : Matrix (S × E) (S × E) ℂ) :
    ∑ s, (sBlock σ s).trace = σ.trace := by
  simp [sBlock, Matrix.trace, Fintype.sum_prod_type]

lemma locked_psd {S : Type} (U : Matrix (C × K) (C × K) ℂ) (e : S ≃ C × K) (s : S) :
    (lockedState U e s).PosSemidef :=
  ptraceRight_psd ((proj_psd _).mul_mul_conjTranspose_same U)

lemma locked_trace {S : Type} (U : Matrix (C × K) (C × K) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (C × K) ℂ) (e : S ≃ C × K) (s : S) :
    (lockedState U e s).trace = 1 := by
  unfold lockedState
  rw [trace_ptraceRight, Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, trace_proj _ (basisVec_unit _)]

lemma main67 (e : BitString n ≃ C × K) (U : Matrix (C × K) (C × K) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (C × K) ℂ) (ε : ℝ)
    (hlock : ∀ (X : Type) [Fintype X] [DecidableEq X] (F : X → Matrix C C ℂ), IsPOVM F →
      lockingDeviation (fun s => basisVec (e s)) U F ≤ ε)
    (σ : Matrix (BitString n × E) (BitString n × E) ℂ) (hσ : IsTrulySecure ε σ)
    (X : Type) [Fintype X] [DecidableEq X] (M : X → Matrix (C × E) (C × E) ℂ) (hM : IsPOVM M) :
    ∑ x, ∑ s, ‖(M x * (lockedState U e s ⊗ₖ sBlock σ s)).trace -
      ((Fintype.card (BitString n) : ℂ))⁻¹ *
        (M x * (maxMixed C ⊗ₖ QFairEx.ptraceLeft σ)).trace‖ ≤ 2 * ε := by
  set N : ℕ := Fintype.card (BitString n) with hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  set τ := QFairEx.ptraceLeft σ with hτ
  have hτs : τ = ∑ s, sBlock σ s := by
    ext a b; simp [hτ, QFairEx.ptraceLeft, sBlock, Matrix.sum_apply]
  have hτp : τ.PosSemidef := by
    rw [hτs]; exact Matrix.posSemidef_sum _ fun s _ => sBlock_psd hσ.1.1 s
  have hτt : τ.trace = 1 := by rw [hτs, trace_sum, sBlock_trace, hσ.1.2]
  set Z := σ - maxMixed (BitString n) ⊗ₖ τ with hZ
  have hZH : Z.IsHermitian := by
    refine hσ.1.1.isHermitian.sub ?_
    rw [Matrix.IsHermitian, conjTranspose_kronecker, hτp.isHermitian.eq]
    congr 1
    unfold maxMixed
    rw [conjTranspose_smul, conjTranspose_one]; simp
  have hZb : ∀ s, sBlock Z s = sBlock σ s - ((N:ℂ))⁻¹ • τ := by
    intro s; ext a b
    simp [hZ, sBlock, maxMixed, kroneckerMap_apply, hN]
  obtain ⟨B, hB1, hB2, hB3⟩ := abs_bounds Z hZH
  -- first error term
  have t1 : ∑ x, ∑ s, ‖(M x * (lockedState U e s ⊗ₖ sBlock Z s)).trace‖ ≤ ε := by
    have k : ∀ x s, ‖(M x * (lockedState U e s ⊗ₖ sBlock Z s)).trace‖ ≤
        (M x * (lockedState U e s ⊗ₖ sBlock B s)).trace.re := by
      intro x s
      have a1 := trace_mul_nonneg (hM.1 x) ((locked_psd U e s).kronecker (sBlock_psd hB1 s))
      have a2 := trace_mul_nonneg (hM.1 x) ((locked_psd U e s).kronecker (sBlock_psd hB2 s))
      have b1 : sBlock (B - Z) s = sBlock B s - sBlock Z s := rfl
      have b2 : sBlock (B + Z) s = sBlock B s + sBlock Z s := rfl
      apply norm_le_of_pm
      · have : lockedState U e s ⊗ₖ sBlock (B - Z) s =
            lockedState U e s ⊗ₖ sBlock B s - lockedState U e s ⊗ₖ sBlock Z s := by
          rw [b1]; ext p q; simp [kroneckerMap_apply, mul_sub]
        rwa [this, Matrix.mul_sub, trace_sub] at a1
      · rwa [b2, kronecker_add, Matrix.mul_add, trace_add] at a2
    calc _ ≤ ∑ x, ∑ s, (M x * (lockedState U e s ⊗ₖ sBlock B s)).trace.re :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => k x s
      _ = ∑ s, (sBlock B s).trace.re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hM.2, Matrix.one_mul,
            trace_kronecker, locked_trace U hU, one_mul]
      _ = B.trace.re := by rw [← Complex.re_sum, sBlock_trace]
      _ ≤ ε := by rw [hB3]; exact hσ.2
  -- second error term
  have hF : IsPOVM (fun x => contr (M x) τ) := by
    refine ⟨fun x => contr_psd (hM.1 x) hτp, ?_⟩
    ext b a
    simp only [Matrix.sum_apply, contr, of_apply]
    rw [Finset.sum_comm]
    have : ∀ e', ∑ x, ∑ e'', M x (b, e') (a, e'') * τ e'' e' = if b = a then τ e' e' else 0 := by
      intro e'
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← Matrix.sum_apply, hM.2, Matrix.one_apply, Prod.mk.injEq]
      by_cases h : b = a <;> simp [h]
    simp_rw [this, Matrix.one_apply]
    split_ifs with h
    · exact hτt
    · simp
  have t2 := hlock X (fun x => contr (M x) τ) hF
  rw [dev_locking _ (fun s => basisVec_unit _) U hU] at t2
  have hsplit : ∀ x s, (M x * (lockedState U e s ⊗ₖ sBlock σ s)).trace -
      ((N : ℂ))⁻¹ * (M x * (maxMixed C ⊗ₖ τ)).trace =
      (M x * (lockedState U e s ⊗ₖ sBlock Z s)).trace + ((N : ℂ))⁻¹ *
        ((contr (M x) τ * lockedState U e s).trace - ((Fintype.card C : ℂ))⁻¹ * (contr (M x) τ).trace) := by
    intro x s
    have e1 : ((Fintype.card C : ℂ))⁻¹ * (contr (M x) τ).trace = (contr (M x) τ * maxMixed C).trace := by
      unfold maxMixed; rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
    have e2 : lockedState U e s ⊗ₖ sBlock Z s =
        lockedState U e s ⊗ₖ sBlock σ s - ((N:ℂ))⁻¹ • (lockedState U e s ⊗ₖ τ) := by
      rw [hZb]; ext p q; simp [kroneckerMap_apply, mul_sub]; ring
    rw [e1, trace_contr, trace_contr, e2, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
      smul_eq_mul]
    ring
  calc _ ≤ ∑ x, ∑ s, (‖(M x * (lockedState U e s ⊗ₖ sBlock Z s)).trace‖ + ((N : ℝ))⁻¹ *
        ‖(contr (M x) τ * lockedState U e s).trace - ((Fintype.card C : ℂ))⁻¹ * (contr (M x) τ).trace‖) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => ?_
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ ε + ε := by
        simp_rw [Finset.sum_add_distrib]
        refine add_le_add t1 ?_
        rw [Finset.sum_comm]; exact t2
    _ = _ := by ring

end main
end LockAux

open DupuisDecoupling.Locking DupuisDecoupling.Decoupling LockAux

theorem solution {n : ℕ} {C K E : Type} [Fintype C] [DecidableEq C] [Fintype K]
    [DecidableEq K] [Fintype E] [DecidableEq E]
    (e : BitString n ≃ C × K) (U : Matrix (C × K) (C × K) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (C × K) ℂ) (ε : ℝ)
    (hlock : ∀ (X : Type) [Fintype X] [DecidableEq X] (F : X → Matrix C C ℂ), IsPOVM F →
      lockingDeviation (fun s => basisVec (e s)) U F ≤ ε)
    (σ : Matrix (BitString n × E) (BitString n × E) ℂ) (hσ : IsTrulySecure ε σ) :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (M : X → Matrix (C × E) (C × E) ℂ), IsPOVM M →
      ∃ ξ : Matrix X X ℂ, IsDensity ξ ∧
        WildeQIT.traceNorm (QFairEx.kronMap (cqMap M) id (endStateP' U e σ) -
          ξ ⊗ₖ DupuisDecoupling.Decoupling.maxMixed (BitString n)) ≤ 2 * ε) ∧
    (0 ≤ ε → ε ≤ 1 / 2 →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] (A : X → Matrix (BitString n) (BitString n) ℂ)
        (B : Y → Matrix (C × E) (C × E) ℂ), IsPOVM A → IsPOVM B →
          mutualInfo (measJoint B A (endStateP' U e σ)) ≤
            2 * ε * n + 2 * eta (1 - 2 * ε) + 2 * eta (2 * ε)) := by
  have hCne : Nonempty C := ⟨(e (fun _ => false)).1⟩
  have hC0 : ((Fintype.card C : ℂ)) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hτp : (QFairEx.ptraceLeft σ).PosSemidef := by
    have : QFairEx.ptraceLeft σ = ∑ s, sBlock σ s := by
      ext a b; simp [QFairEx.ptraceLeft, sBlock, Matrix.sum_apply]
    rw [this]; exact Matrix.posSemidef_sum _ fun s _ => sBlock_psd hσ.1.1 s
  have hτt : (QFairEx.ptraceLeft σ).trace = 1 := by
    have : QFairEx.ptraceLeft σ = ∑ s, sBlock σ s := by
      ext a b; simp [QFairEx.ptraceLeft, sBlock, Matrix.sum_apply]
    rw [this, trace_sum, sBlock_trace, hσ.1.2]
  have hmm : (maxMixed C).PosSemidef := by
    unfold maxMixed
    refine Matrix.PosSemidef.one.smul ?_
    rw [Complex.nonneg_iff]
    constructor
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]; positivity
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  have hmt : (maxMixed C).trace = 1 := by
    unfold maxMixed; rw [trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hC0]
  constructor
  · intro X _ _ M hM
    refine ⟨diagonal fun x => (M x * (maxMixed C ⊗ₖ QFairEx.ptraceLeft σ)).trace, ⟨?_, ?_⟩, ?_⟩
    · rw [posSemidef_diagonal_iff]
      exact fun x => trace_mul_nonneg (hM.1 x) (hmm.kronecker hτp)
    · rw [trace_diagonal, ← trace_sum, ← Finset.sum_mul, hM.2, Matrix.one_mul, trace_kronecker,
        hmt, hτt, one_mul]
    · have hd : QFairEx.kronMap (cqMap M) id (endStateP' U e σ) -
          (diagonal fun x => (M x * (maxMixed C ⊗ₖ QFairEx.ptraceLeft σ)).trace) ⊗ₖ
            DupuisDecoupling.Decoupling.maxMixed (BitString n) =
          diagonal fun p : X × BitString n => (M p.1 * (lockedState U e p.2 ⊗ₖ sBlock σ p.2)).trace -
            ((Fintype.card (BitString n) : ℂ))⁻¹ *
              (M p.1 * (maxMixed C ⊗ₖ QFairEx.ptraceLeft σ)).trace := by
        ext p q
        have he : ∀ a b, endStateP' U e σ (a, p.2) (b, q.2) =
            if p.2 = q.2 then (lockedState U e p.2 ⊗ₖ sBlock σ p.2) a b else 0 := by
          intro a b
          unfold endStateP'
          rw [Matrix.sum_apply, Finset.sum_eq_single p.2 (fun s _ hs => ?_) (by simp)]
          · simp only [kroneckerMap_apply, single_apply]; split_ifs <;> simp_all
          · rw [kroneckerMap_apply, single_apply, if_neg (fun h => hs h.1), mul_zero]
        have e3 : (M p.1 * (lockedState U e p.2 ⊗ₖ sBlock σ p.2)).trace =
            ∑ a, ∑ b, (lockedState U e p.2 ⊗ₖ sBlock σ p.2) a b * M p.1 b a := by
          rw [Matrix.trace_mul_comm]; simp [Matrix.trace, Matrix.mul_apply]
        have e4 : DupuisDecoupling.Decoupling.maxMixed (BitString n) p.2 q.2 =
            if p.2 = q.2 then ((Fintype.card (BitString n) : ℂ))⁻¹ else 0 := by
          unfold DupuisDecoupling.Decoupling.maxMixed
          rw [Matrix.smul_apply, Matrix.one_apply]
          split_ifs <;> simp
        rw [Matrix.sub_apply, kronMap_cq_id, kroneckerMap_apply, diagonal_apply, diagonal_apply, e4]
        simp only [he]
        by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
        · rw [if_pos (Prod.ext h1 h2), if_pos h1, if_pos h1, if_pos h2, e3]
          simp only [if_pos h2, smul_eq_mul, mul_one]
          ring
        · rw [if_neg (fun h => h2 (congrArg Prod.snd h)), if_neg h2]; simp [h2]
        · rw [if_neg (fun h => h1 (congrArg Prod.fst h)), if_neg h1, if_neg h1]; simp
        · rw [if_neg (fun h => h1 (congrArg Prod.fst h)), if_neg h1, if_neg h1]; simp
      rw [hd, traceNorm_diagonal, Fintype.sum_prod_type]
      exact main67 e U hU ε hlock σ hσ X M hM
  · intro hε0 hε2 X Y _ _ A B hA hB
    classical
    set w : Y → BitString n → ℂ := fun y s => (B y * (lockedState U e s ⊗ₖ sBlock σ s)).trace with hw
    have hw0 : ∀ y s, 0 ≤ w y s := fun y s =>
      trace_mul_nonneg (hB.1 y) ((locked_psd U e s).kronecker (sBlock_psd hσ.1.1 s))
    have hg0 : ∀ x s, 0 ≤ A x s s := fun x s => (hA.1 x).diag_nonneg
    have hjoint : measJoint B A (endStateP' U e σ) =
        fun y x => ∑ s, (A x s s).re * (w y s).re := by
      funext y x
      unfold measJoint endStateP'
      rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_kronecker_mul, trace_kronecker, trace_mul_single, MulOpposite.op_one, one_smul, Complex.mul_re,
        ← (Complex.nonneg_iff.mp (hg0 x s)).2]
      simp only [hw]; ring
    rw [hjoint]
    have hcard : Real.logb 2 (Fintype.card (BitString n)) = n := by
      have : (Fintype.card (BitString n) : ℝ) = (2:ℝ) ^ (n:ℝ) := by simp
      rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
    have h := classical_mi (fun y s => (w y s).re) (fun y s => (Complex.nonneg_iff.mp (hw0 y s)).1) ?_
      (fun x s => (A x s s).re) (fun x s => (Complex.nonneg_iff.mp (hg0 x s)).1) ?_
      (fun y => (B y * (maxMixed C ⊗ₖ QFairEx.ptraceLeft σ)).trace.re) (2 * ε) (by linarith)
      (by linarith) ?_
    · rw [hcard] at h; exact h
    · rw [Finset.sum_comm]
      have : ∀ s, ∑ y, (w y s).re = (sBlock σ s).trace.re := by
        intro s
        rw [← Complex.re_sum]
        simp only [hw]
        rw [← trace_sum, ← Finset.sum_mul, hB.2, Matrix.one_mul, trace_kronecker,
          locked_trace U hU, one_mul]
      simp_rw [this]
      rw [← Complex.re_sum, sBlock_trace, hσ.1.2]; simp
    · intro s
      rw [← Complex.re_sum, ← Matrix.sum_apply, hA.2]; simp
    · refine le_trans (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun s _ => ?_)
        (main67 e U hU ε hlock σ hσ Y B hB)
      have : (w y s).re - ((Fintype.card (BitString n) : ℝ))⁻¹ *
          (B y * (maxMixed C ⊗ₖ QFairEx.ptraceLeft σ)).trace.re =
          ((B y * (lockedState U e s ⊗ₖ sBlock σ s)).trace -
            ((Fintype.card (BitString n) : ℂ))⁻¹ *
              (B y * (maxMixed C ⊗ₖ QFairEx.ptraceLeft σ)).trace).re := by
        have e1 : ((Fintype.card (BitString n) : ℂ))⁻¹ =
          (((Fintype.card (BitString n) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [Complex.sub_re, e1, Complex.re_ofReal_mul]
      rw [this]; exact Complex.abs_re_le_norm _
