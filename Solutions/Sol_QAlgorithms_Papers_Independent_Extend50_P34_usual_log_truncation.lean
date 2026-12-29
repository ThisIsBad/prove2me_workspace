import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P34

noncomputable section

open scoped Matrix BigOperators

open MeasureTheory

open QAlgorithms.Papers.Independent.Extend50.P34

attribute [local instance] Classical.propDecidable

open QAlgorithms.Papers.Independent.Support50.P38 (tv wordMass)

open QAlgorithms.Papers.Independent.Advance50.P28 (counts)

namespace Ha2ULT

lemma card_eq_sum_rowLen (μ : YoungDiagram) :
    μ.card = ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i := by
  have H : (μ.cells : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.range (μ.colLen 0)) := by
    intro x hx
    rw [Finset.mem_coe] at hx
    rw [Finset.mem_coe, Finset.mem_range]
    have hx' : (x.1, x.2) ∈ μ := (YoungDiagram.mem_cells _).mp hx
    have h0 : (x.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) hx'
    exact YoungDiagram.mem_iff_lt_colLen.mp h0
  show μ.cells.card = _
  rw [Finset.card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro i _
  rw [YoungDiagram.rowLen_eq_card]
  rfl

lemma starPower_bound (μ : YoungDiagram) (W : ℝ) (hrow : (μ.rowLen 0 : ℝ) ≤ W)
    (hcol : (μ.colLen 0 : ℝ) ≤ W) (k : ℕ) :
    |starPower k μ| ≤ (μ.card : ℝ) * k * W ^ (k - 1) := by
  unfold starPower starShift
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ) * k * W ^ (k - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        have hi' : ((i : ℝ) + 1) ≤ μ.colLen 0 := by exact_mod_cast hi
        have hl : (μ.rowLen i : ℝ) ≤ μ.rowLen 0 := by
          exact_mod_cast μ.rowLen_anti 0 i (Nat.zero_le _)
        have hl0 : (0 : ℝ) ≤ μ.rowLen i := Nat.cast_nonneg _
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        have e : ∀ (a b : ℝ), a - b = (μ.rowLen i : ℝ) → |a| ≤ W → |b| ≤ W →
            |a - b| * k * max |a| |b| ^ (k - 1) ≤ (μ.rowLen i : ℝ) * k * W ^ (k - 1) := by
          intro a b hab ha hb
          rw [hab, abs_of_nonneg hl0]
          have hm : max |a| |b| ≤ W := max_le ha hb
          have := pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg a)) hm (k - 1)
          have hk0 : (0 : ℝ) ≤ (μ.rowLen i : ℝ) * k := by positivity
          exact mul_le_mul_of_nonneg_left this hk0
        refine le_trans (abs_pow_sub_pow_le _ _ k) ?_
        apply e
        · ring
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
    _ = (μ.card : ℝ) * k * W ^ (k - 1) := by
        rw [card_eq_sum_rowLen μ, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]

lemma inv_pow_diff (R : ℝ) (hR : 0 < R) (k : ℕ) :
    0 ≤ 1 / R ^ k - 1 / (R + 1/2) ^ k ∧ 1 / R ^ k - 1 / (R + 1/2) ^ k ≤ k / (2 * R ^ (k + 1)) := by
  have hR2 : 0 < R + 1/2 := by linarith
  constructor
  · have : R ^ k ≤ (R + 1/2) ^ k := pow_le_pow_left₀ hR.le (by linarith) k
    have h1 : 1 / (R + 1/2) ^ k ≤ 1 / R ^ k := one_div_le_one_div_of_le (pow_pos hR k) this
    linarith
  · set q := R / (R + 1/2) with hq
    have hq0 : 0 ≤ q := by positivity
    have e1 : 1 / R ^ k - 1 / (R + 1/2) ^ k = (1 - q ^ k) / R ^ k := by
      rw [hq, div_pow]; field_simp
    have h1 : 1 + k * (q - 1) ≤ q ^ k := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ q - 1 by linarith) k
      simpa using this
    have h2 : 1 - q ≤ 1 / (2 * R) := by
      rw [hq, one_sub_div hR2.ne', div_le_div_iff₀ hR2 (by positivity)]
      nlinarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have e2 : 1 - q ^ k ≤ k * (1 / (2 * R)) := by
      have := mul_le_mul_of_nonneg_left h2 hk0
      nlinarith
    rw [e1]
    calc (1 - q ^ k) / R ^ k ≤ k * (1 / (2 * R)) / R ^ k :=
          div_le_div_of_nonneg_right e2 (pow_pos hR k).le
      _ = k / (2 * R ^ (k + 1)) := by rw [pow_succ]; field_simp

lemma le_two_pow_pred (k : ℕ) (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · have := ih h
      rw [Nat.add_sub_cancel]
      have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega

lemma term_bound (R ω p N : ℝ) (k : ℕ) (hR : 0 < R) (hω : 0 < ω) (hk : 2 ≤ k)
    (hN : N = R ^ 2 / ω ^ 2) (hp : |p| ≤ N * k * (R * (10 / ω)) ^ (k - 1)) :
    |(-1 : ℝ) ^ k * p / ((k : ℝ) * (R + 1/2) ^ k)| ≤ R / (10 * ω) * (10 / ω) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hR2 : 0 < R + 1/2 := by linarith
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) * (R + 1/2) ^ k)]
  have hRk : R ^ k ≤ (R + 1/2) ^ k := pow_le_pow_left₀ hR.le (by linarith) k
  calc |p| / ((k : ℝ) * (R + 1/2) ^ k) ≤ N * k * (R * (10 / ω)) ^ (k - 1) / ((k : ℝ) * R ^ k) := by
        apply div_le_div₀ (le_trans (abs_nonneg p) hp) hp (by positivity)
        exact mul_le_mul_of_nonneg_left hRk hk0.le
    _ = R / (10 * ω) * (10 / ω) ^ k := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [hN, Nat.add_sub_cancel]
        push_cast
        simp only [div_pow, mul_pow]
        field_simp
        ring

lemma term_diff_bound (R ω p N : ℝ) (k : ℕ) (hR : 0 < R) (hω : 0 < ω) (hk : 2 ≤ k)
    (hN : N = R ^ 2 / ω ^ 2) (hp : |p| ≤ N * k * (R * (10 / ω)) ^ (k - 1)) :
    |(-1 : ℝ) ^ k * p / ((k : ℝ) * (R + 1/2) ^ k) - (-1 : ℝ) ^ k * p / ((k : ℝ) * R ^ k)| ≤
      1 / (4 * (10 / ω) * ω ^ 2) * (2 * (10 / ω)) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hR2 : 0 < R + 1/2 := by linarith
  obtain ⟨h0, h1⟩ := inv_pow_diff R hR k
  have heq : (-1 : ℝ) ^ k * p / ((k : ℝ) * (R + 1/2) ^ k) - (-1 : ℝ) ^ k * p / ((k : ℝ) * R ^ k)
      = -((-1 : ℝ) ^ k * p / k) * (1 / R ^ k - 1 / (R + 1/2) ^ k) := by
    field_simp
    ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg h0, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos hk0]
  have hpk : |p| / k ≤ N * (R * (10 / ω)) ^ (k - 1) := by
    rw [div_le_iff₀ hk0]
    calc |p| ≤ N * k * (R * (10 / ω)) ^ (k - 1) := hp
      _ = N * (R * (10 / ω)) ^ (k - 1) * k := by ring
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hkk : (k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    exact_mod_cast le_two_pow_pred k (by omega)
  calc |p| / k * (1 / R ^ k - 1 / (R + 1/2) ^ k)
        ≤ N * (R * (10 / ω)) ^ (k - 1) * (k / (2 * R ^ (k + 1))) :=
          mul_le_mul hpk h1 h0 (by positivity)
    _ = k * (10 / ω) ^ (k - 1) / (2 * ω ^ 2) := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [hN, Nat.add_sub_cancel]
        push_cast
        simp only [div_pow, mul_pow]
        field_simp
        ring
    _ ≤ (2 : ℝ) ^ (k - 1) * (10 / ω) ^ (k - 1) / (2 * ω ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hkk (by positivity)
    _ = 1 / (4 * (10 / ω) * ω ^ 2) * (2 * (10 / ω)) ^ k := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        simp only [div_pow, mul_pow]
        field_simp
        ring

lemma fin_numeric (omega : ℝ) (hω : 0 < omega) (hω1 : 200 ≤ omega) :
    10 / omega / (omega ^ 2 * (1 - 2 * (10 / omega))) ≤ 12 / omega ^ 3 := by
  have ht1 : 10 / omega ≤ 1 / 20 := by rw [div_le_iff₀ hω]; linarith
  have h12 : 0 < 1 - 2 * (10 / omega) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : 10 / omega * omega ^ 3 = 10 * omega ^ 2 := by field_simp
  have e2 : 12 * (omega ^ 2 * (1 - 2 * (10 / omega))) = 12 * omega ^ 2 - 240 * omega := by
    field_simp; ring
  rw [e1, e2]
  have : 240 * omega ≤ 2 * omega ^ 2 := by
    rw [sq]; nlinarith
  linarith

lemma tail_numeric (r C : ℕ) (omega : ℝ) (hr : 0 < r) (hω : 0 < omega) (hω1 : 200 ≤ omega)
    (hrω : omega ^ 2 ≤ (r : ℝ)) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 20)
    (htC : t ^ C ≤ 1 / ((10 : ℝ) * r) ^ 3) (ht : t = 10 / omega) :
    (r : ℝ) / (10 * omega) * t ^ (C + 1) * (1 - t)⁻¹ ≤ 1 / omega ^ 3 := by
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  have h1t : (1 - t)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 ≤ (1 - t)⁻¹ := by
    have : 0 < 1 - t := by linarith
    positivity
  calc (r : ℝ) / (10 * omega) * t ^ (C + 1) * (1 - t)⁻¹
      ≤ (r : ℝ) / (10 * omega) * (1 / ((10 : ℝ) * r) ^ 3 * t) * 2 := by
        rw [pow_succ]
        apply mul_le_mul _ h1t hinv0 (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right htC ht0.le
    _ = 2 / (1000 * omega ^ 2 * (r : ℝ) ^ 2) := by rw [ht]; field_simp; ring
    _ ≤ 1 / omega ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hωω : omega ≤ omega ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right hω.le (by linarith)
        have hrr1 : omega ≤ (r : ℝ) := le_trans hωω hrω
        have hrr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right hR.le hr1
        have hrr : omega ≤ (r : ℝ) ^ 2 := le_trans hrr1 hrr2
        have h4 : omega ^ 2 * omega ≤ omega ^ 2 * (r : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hrr (by positivity)
        have h3 : 0 ≤ omega ^ 2 * (r : ℝ) ^ 2 := by positivity
        calc 2 * omega ^ 3 = 2 * (omega ^ 2 * omega) := by ring
          _ ≤ 2 * (omega ^ 2 * (r : ℝ) ^ 2) := by linarith
          _ ≤ 1 * (1000 * omega ^ 2 * (r : ℝ) ^ 2) := by linarith

end Ha2ULT

theorem solution
    (r n C : ℕ) (omega : ℝ) (hregime : RankRegime r n omega)
    (lambda : YoungDiagram) (hsize : lambda.card = n) (husual : Usual r omega lambda)
    (hC : 3*Real.log (10*r)/Real.log (omega/10) ≤ (C : ℝ)) :
    Summable (fun k : ℕ => if 2 ≤ k then
      (-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*((r : ℝ)+1/2)^k) else 0) ∧
    |logInfinite r lambda - logObservable r C lambda| ≤ 201/omega^3 := by
  obtain ⟨hr, hn, hω1, hω2, hnr⟩ := hregime
  obtain ⟨hrow, hcol⟩ := husual
  have hω : (0 : ℝ) < omega := by linarith
  have hR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrω : omega ^ 2 ≤ (r : ℝ) := by
    have := pow_le_pow_left₀ hω.le hω2 2
    rwa [Real.sq_sqrt hR.le] at this
  set t : ℝ := 10 / omega with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 20 := by
    rw [ht, div_le_iff₀ hω]; linarith
  have hWe : (10 : ℝ) * r / omega = (r : ℝ) * t := by rw [ht]; ring
  have hW1 : (lambda.rowLen 0 : ℝ) ≤ (r : ℝ) * t := by rw [← hWe]; exact hrow
  have hW2 : (lambda.colLen 0 : ℝ) ≤ (r : ℝ) * t := by rw [← hWe]; exact hcol
  have hpk : ∀ k, |starPower k lambda| ≤ (n : ℝ) * k * ((r : ℝ) * t) ^ (k - 1) := by
    intro k
    have := Ha2ULT.starPower_bound lambda ((r : ℝ) * t) hW1 hW2 k
    rwa [hsize] at this
  set f : ℕ → ℝ := fun k => if 2 ≤ k then
      (-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*((r : ℝ)+1/2)^k) else 0 with hf
  have hfb : ∀ k, |f k| ≤ (r : ℝ) / (10 * omega) * t ^ k := by
    intro k
    by_cases hk : 2 ≤ k
    · simp only [hf, if_pos hk]
      exact Ha2ULT.term_bound _ _ _ _ k hR hω hk hnr (hpk k)
    · simp only [hf, if_neg hk, abs_zero]; positivity
  have hsum : Summable f := by
    apply Summable.of_norm_bounded (g := fun k => (r : ℝ) / (10 * omega) * t ^ k)
    · exact (summable_geometric_of_lt_one ht0.le (by linarith)).mul_left _
    · intro k; rw [Real.norm_eq_abs]; exact hfb k
  refine ⟨hsum, ?_⟩
  have hinf : logInfinite r lambda = ∑' k, f k := rfl
  rw [hinf, ← hsum.sum_add_tsum_nat_add (C + 1)]
  have hfin : ∑ k ∈ Finset.range (C + 1), f k = ∑ k ∈ Finset.Icc 2 C,
      (-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*((r : ℝ)+1/2)^k) := by
    simp only [hf]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    · intros; rfl
  have hobs : logObservable (r : ℝ) C lambda = ∑ k ∈ Finset.Icc 2 C,
      (-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*(r : ℝ)^k) := rfl
  rw [hfin, hobs]
  have hsplit : ∑ k ∈ Finset.Icc 2 C,
      (-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*((r : ℝ)+1/2)^k) + ∑' j, f (j + (C + 1)) -
      ∑ k ∈ Finset.Icc 2 C, (-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*(r : ℝ)^k) =
      ∑ k ∈ Finset.Icc 2 C, ((-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*((r : ℝ)+1/2)^k) -
        (-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*(r : ℝ)^k)) + ∑' j, f (j + (C + 1)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  -- finite part
  have hA : |∑ k ∈ Finset.Icc 2 C, ((-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*((r : ℝ)+1/2)^k) -
        (-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*(r : ℝ)^k))| ≤ t / (omega ^ 2 * (1 - 2 * t)) := by
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 C, 1 / (4 * t * omega ^ 2) * (2 * t) ^ k := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          exact Ha2ULT.term_diff_bound _ _ _ _ k hR hω hk.1 hnr (hpk k)
      _ = 1 / (4 * t * omega ^ 2) * ∑ k ∈ Finset.Ico 2 (C + 1), (2 * t) ^ k := by
          rw [← Finset.mul_sum]
          congr 1
      _ ≤ 1 / (4 * t * omega ^ 2) * ((2 * t) ^ 2 / (1 - 2 * t)) := by
          apply mul_le_mul_of_nonneg_left
            (geom_sum_Ico_le_of_lt_one (by positivity) (by linarith)) (by positivity)
      _ = t / (omega ^ 2 * (1 - 2 * t)) := by
          have : (1 - 2 * t) ≠ 0 := by linarith
          field_simp
          ring
  -- tail part
  have htail : |∑' j, f (j + (C + 1))| ≤ (r : ℝ) / (10 * omega) * t ^ (C + 1) * (1 - t)⁻¹ := by
    have hg : HasSum (fun j : ℕ => (r : ℝ) / (10 * omega) * t ^ (C + 1) * t ^ j)
        ((r : ℝ) / (10 * omega) * t ^ (C + 1) * (1 - t)⁻¹) :=
      (hasSum_geometric_of_lt_one ht0.le (by linarith)).mul_left _
    have := tsum_of_norm_bounded hg (fun j => by
      rw [Real.norm_eq_abs]
      calc |f (j + (C + 1))| ≤ (r : ℝ) / (10 * omega) * t ^ (j + (C + 1)) := hfb _
        _ = (r : ℝ) / (10 * omega) * t ^ (C + 1) * t ^ j := by rw [pow_add]; ring)
    rwa [Real.norm_eq_abs] at this
  -- numeric bounds
  have hA' : t / (omega ^ 2 * (1 - 2 * t)) ≤ 12 / omega ^ 3 := Ha2ULT.fin_numeric omega hω hω1
  have hlog_pos : 0 < Real.log (omega / 10) := Real.log_pos (by linarith)
  have hCl : 3 * Real.log (10 * r) ≤ C * Real.log (omega / 10) := by
    rw [div_le_iff₀ hlog_pos] at hC; linarith
  have hpowC : ((10 : ℝ) * r) ^ 3 ≤ (omega / 10) ^ C := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; linarith
  have htC : t ^ C ≤ 1 / ((10 : ℝ) * r) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : t ^ C * (omega / 10) ^ C = 1 := by
      rw [← mul_pow, ht, show 10 / omega * (omega / 10) = 1 by field_simp, one_pow]
    calc t ^ C * ((10 : ℝ) * r) ^ 3 ≤ t ^ C * (omega / 10) ^ C :=
          mul_le_mul_of_nonneg_left hpowC (by positivity)
      _ = 1 := h1
  have hT := Ha2ULT.tail_numeric r C omega hr hω hω1 hrω ht0 ht1 htC ht
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 12 / omega ^ 3 + 1 / omega ^ 3 := by linarith
    _ ≤ 201 / omega ^ 3 := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        norm_num
