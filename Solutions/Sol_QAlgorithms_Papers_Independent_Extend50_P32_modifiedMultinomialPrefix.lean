import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P32

noncomputable section

open MeasureTheory Filter

open scoped BigOperators ENNReal Matrix ComplexOrder Topology

open QAlgorithms.Papers.Independent.Extend50.P32
open QAlgorithms.Papers.Independent.Support50.P38 (wordMass tv)
open QAlgorithms
open QAlgorithms.Papers.Independent.Gap20.P17 (HasSpectrum)

namespace MMPHelper

variable {d : ℕ}

def E (alpha : Fin d → ℝ) (n : ℕ) (f : (Fin n → Fin d) → ℝ) : ℝ :=
  ∑ w : Fin n → Fin d, wordMass alpha w * f w

def lin (b : Fin d → ℝ) {n : ℕ} (w : Fin n → Fin d) : ℝ :=
  ∑ m, b m * histogram (List.ofFn w) m

lemma sum_cons {n : ℕ} (f : (Fin (n+1) → Fin d) → ℝ) :
    ∑ w : Fin (n+1) → Fin d, f w = ∑ x : Fin d, ∑ w : Fin n → Fin d, f (Fin.cons x w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin d)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma wordMass_cons (alpha : Fin d → ℝ) {n : ℕ} (x : Fin d) (w : Fin n → Fin d) :
    wordMass alpha (Fin.cons x w : Fin (n+1) → Fin d) = alpha x * wordMass alpha w := by
  simp [wordMass, Fin.prod_univ_succ]

lemma hist_cons {n : ℕ} (x : Fin d) (w : Fin n → Fin d) (m : Fin d) :
    histogram (List.ofFn (Fin.cons x w : Fin (n+1) → Fin d)) m =
      histogram (List.ofFn w) m + if x = m then 1 else 0 := by
  simp only [histogram, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.count_cons]
  by_cases h : x = m
  · subst h; simp
  · simp [h]

lemma lin_cons (b : Fin d → ℝ) {n : ℕ} (x : Fin d) (w : Fin n → Fin d) :
    lin b (Fin.cons x w : Fin (n+1) → Fin d) = b x + lin b w := by
  simp only [lin, hist_cons, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma E_cons (alpha : Fin d → ℝ) {n : ℕ} (f : (Fin (n+1) → Fin d) → ℝ) :
    E alpha (n+1) f = ∑ x, alpha x * E alpha n (fun w => f (Fin.cons x w)) := by
  simp only [E, sum_cons, wordMass_cons, Finset.mul_sum, mul_assoc]

lemma E_add (alpha : Fin d → ℝ) {n : ℕ} (f g : (Fin n → Fin d) → ℝ) :
    E alpha n (fun w => f w + g w) = E alpha n f + E alpha n g := by
  simp only [E, mul_add, Finset.sum_add_distrib]

lemma E_sub (alpha : Fin d → ℝ) {n : ℕ} (f g : (Fin n → Fin d) → ℝ) :
    E alpha n (fun w => f w - g w) = E alpha n f - E alpha n g := by
  simp only [E, mul_sub, Finset.sum_sub_distrib]

lemma E_const_mul (alpha : Fin d → ℝ) {n : ℕ} (c : ℝ) (f : (Fin n → Fin d) → ℝ) :
    E alpha n (fun w => c * f w) = c * E alpha n f := by
  simp only [E, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => by ring)

lemma E_div_const (alpha : Fin d → ℝ) {n : ℕ} (c : ℝ) (f : (Fin n → Fin d) → ℝ) :
    E alpha n (fun w => f w / c) = E alpha n f / c := by
  simp only [E, Finset.sum_div]
  refine Finset.sum_congr rfl (fun w _ => by ring)

lemma E_sum (alpha : Fin d → ℝ) {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → Fin d) → ℝ) :
    E alpha n (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, E alpha n (f i) := by
  simp only [E, Finset.mul_sum]
  exact Finset.sum_comm

lemma E_zero (alpha : Fin d → ℝ) {n : ℕ} : E alpha n (fun _ => 0) = 0 := by
  simp [E]

lemma E_one (alpha : Fin d → ℝ) (hA : Learning.IsDistribution alpha) :
    ∀ n, E alpha n (fun _ => 1) = 1
  | 0 => by simp [E, wordMass]
  | n+1 => by
      rw [E_cons]
      simp only [E_one alpha hA n, mul_one]
      exact hA.2

lemma E_const (alpha : Fin d → ℝ) (hA : Learning.IsDistribution alpha) (n : ℕ) (c : ℝ) :
    E alpha n (fun _ => c) = c := by
  have := E_const_mul alpha c (fun _ : Fin n → Fin d => (1:ℝ))
  simp only [mul_one] at this
  rw [this, E_one alpha hA n, mul_one]

lemma E_lin (alpha : Fin d → ℝ) (hA : Learning.IsDistribution alpha) (b : Fin d → ℝ) :
    ∀ n : ℕ, E alpha n (fun w => lin b w) = n * ∑ m, b m * alpha m
  | 0 => by simp [E, lin, histogram, wordMass]
  | n+1 => by
      rw [E_cons]
      simp only [lin_cons]
      have h1 : ∀ x, alpha x * E alpha n (fun w => b x + lin b w) =
          b x * alpha x + (n * ∑ m, b m * alpha m) * alpha x := by
        intro x
        rw [E_add, E_const alpha hA, E_lin alpha hA b n]
        ring
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, ← Finset.mul_sum, hA.2]
      push_cast
      ring

lemma E_lin2 (alpha : Fin d → ℝ) (hA : Learning.IsDistribution alpha) (a b : Fin d → ℝ) :
    ∀ n : ℕ, E alpha n (fun w => lin b w * lin a w) =
      n * ∑ m, b m * a m * alpha m +
        n * (n - 1) * (∑ m, b m * alpha m) * (∑ m, a m * alpha m)
  | 0 => by simp [E, lin, histogram, wordMass]
  | n+1 => by
      rw [E_cons]
      simp only [lin_cons]
      have h1 : ∀ x, alpha x * E alpha n (fun w => (b x + lin b w) * (a x + lin a w)) =
          b x * a x * alpha x + (n * ∑ m, a m * alpha m) * (b x * alpha x) +
          (n * ∑ m, b m * alpha m) * (a x * alpha x) +
          (n * ∑ m, b m * a m * alpha m +
            n * (n - 1) * (∑ m, b m * alpha m) * (∑ m, a m * alpha m)) * alpha x := by
        intro x
        have e : (fun w : Fin n → Fin d => (b x + lin b w) * (a x + lin a w)) =
            fun w => (b x * a x + b x * lin a w) + (a x * lin b w + lin b w * lin a w) := by
          funext w; ring
        rw [e, E_add alpha (fun w => b x * a x + b x * lin a w)
            (fun w => a x * lin b w + lin b w * lin a w),
          E_add alpha (fun _ => b x * a x) (fun w => b x * lin a w),
          E_add alpha (fun w => a x * lin b w) (fun w => lin b w * lin a w),
          E_const alpha hA, E_const_mul alpha (b x) (fun w => lin a w),
          E_const_mul alpha (a x) (fun w => lin b w),
          E_lin alpha hA a n, E_lin alpha hA b n, E_lin2 alpha hA a b n]
        ring
      rw [Finset.sum_congr rfl (fun x _ => h1 x)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hA.2]
      push_cast
      ring

def pa (k : ℕ) : Fin d → ℝ := fun l => if l.val < k then 1 else 0

def bb (alpha : Fin d → ℝ) (i j : Fin d) : Fin d → ℝ := fun m =>
  (if m = i then alpha j / alpha i else 0) - (if m = j then 1 else 0)

end MMPHelper

open MMPHelper in
theorem solution {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (alpha : Fin d → ℝ) (hAlpha : Learning.IsDistribution alpha)
    (hSorted : Antitone alpha) (hDistinct : Function.Injective alpha)
    (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) :
    modifiedMean alpha n (fun h => prefixMass h k - prefixMass alpha k * n) = (spectralPrefixExcessLimit alpha k).toReal := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpre : ∀ w : Fin n → Fin d, prefixMass (histogram (List.ofFn w)) k = lin (pa k) w := by
    intro w
    simp only [prefixMass, lin, pa, ite_mul, one_mul, zero_mul]
  have hPa : ∑ m, pa k m * alpha m = prefixMass alpha k := by
    simp only [pa, prefixMass, ite_mul, one_mul, zero_mul]
  have hlinb : ∀ (i j : Fin d) (w : Fin n → Fin d),
      (alpha j * histogram (List.ofFn w) i / alpha i - histogram (List.ofFn w) j) =
        lin (bb alpha i j) w := by
    intro i j w
    simp only [lin, bb, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hpt : ∀ w : Fin n → Fin d,
      modifiedDensity alpha n (histogram (List.ofFn w)) *
        (prefixMass (histogram (List.ofFn w)) k - prefixMass alpha k * n) =
      (lin (pa k) w - prefixMass alpha k * n) + ∑ i, ∑ j, (if i < j then
        (lin (bb alpha i j) w * (lin (pa k) w - prefixMass alpha k * n)) /
          ((alpha i - alpha j) * n) else 0) := by
    intro w
    rw [hpre w]
    simp only [modifiedDensity, hlinb]
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> ring
  have hmain : modifiedMean alpha n (fun h => prefixMass h k - prefixMass alpha k * n) =
      E alpha n (fun w => (lin (pa k) w - prefixMass alpha k * n) + ∑ i, ∑ j, (if i < j then
        (lin (bb alpha i j) w * (lin (pa k) w - prefixMass alpha k * n)) /
          ((alpha i - alpha j) * n) else 0)) := by
    unfold modifiedMean wordMean E
    dsimp only
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [hpt w]
  have hterm : ∀ i j : Fin d, E alpha n (fun w => if i < j then
        (lin (bb alpha i j) w * (lin (pa k) w - prefixMass alpha k * n)) /
          ((alpha i - alpha j) * n) else 0) =
      if (i.val < k ∧ k ≤ j.val) then alpha j / (alpha i - alpha j) else 0 := by
    intro i j
    by_cases hij : i < j
    · simp only [if_pos hij]
      have hij' : i.val < j.val := Fin.lt_def.mp hij
      have hle : alpha j ≤ alpha i := hSorted (le_of_lt hij)
      have hne : alpha i ≠ alpha j := fun e => (ne_of_lt hij) (hDistinct e)
      have hsub : alpha i - alpha j ≠ 0 := sub_ne_zero.mpr hne
      have hai : alpha i ≠ 0 := by
        have := hAlpha.1 j
        intro h0
        apply hne
        linarith
      have hb0 : ∑ m, bb alpha i j m * alpha m = 0 := by
        simp only [bb, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [show alpha j / alpha i * alpha i = alpha j * (alpha i / alpha i) by ring, div_self hai]
        ring
      have hba : ∑ m, bb alpha i j m * pa k m * alpha m = alpha j * (pa k i - pa k j) := by
        simp only [bb, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [show alpha j / alpha i * pa k i * alpha i = alpha j * pa k i * (alpha i / alpha i) by ring,
          div_self hai]
        ring
      have hexp : E alpha n (fun w => lin (bb alpha i j) w * (lin (pa k) w - prefixMass alpha k * n)) =
          n * (alpha j * (pa k i - pa k j)) := by
        have e : (fun w : Fin n → Fin d => lin (bb alpha i j) w * (lin (pa k) w - prefixMass alpha k * n)) =
            fun w => lin (bb alpha i j) w * lin (pa k) w - (prefixMass alpha k * n) * lin (bb alpha i j) w := by
          funext w; ring
        rw [e, E_sub alpha (fun w => lin (bb alpha i j) w * lin (pa k) w)
            (fun w => (prefixMass alpha k * n) * lin (bb alpha i j) w),
          E_const_mul alpha (prefixMass alpha k * n) (fun w => lin (bb alpha i j) w),
          E_lin2 alpha hAlpha, E_lin alpha hAlpha, hb0, hba]
        ring
      rw [E_div_const alpha ((alpha i - alpha j) * n)
        (fun w => lin (bb alpha i j) w * (lin (pa k) w - prefixMass alpha k * n)), hexp]
      by_cases hi : i.val < k
      · have hpi : pa k i = 1 := if_pos hi
        by_cases hj : j.val < k
        · have hpj : pa k j = 1 := if_pos hj
          have hc : ¬ (i.val < k ∧ k ≤ j.val) := by omega
          rw [hpi, hpj, if_neg hc, sub_self, mul_zero, mul_zero, zero_div]
        · have hpj : pa k j = 0 := if_neg hj
          have hc : (i.val < k ∧ k ≤ j.val) := by omega
          rw [hpi, hpj, if_pos hc, sub_zero, mul_one, mul_comm (alpha i - alpha j) (n : ℝ),
            mul_div_mul_left _ _ hn0]
      · have hj : ¬ j.val < k := by omega
        have hpi : pa k i = 0 := if_neg hi
        have hpj : pa k j = 0 := if_neg hj
        have hc : ¬ (i.val < k ∧ k ≤ j.val) := by omega
        rw [hpi, hpj, if_neg hc, sub_self, mul_zero, mul_zero, zero_div]
    · simp only [if_neg hij, E_zero]
      have hc : ¬ (i.val < k ∧ k ≤ j.val) := by
        intro h
        exact hij (Fin.lt_def.mpr (by omega))
      rw [if_neg hc]
  have hlim : (spectralPrefixExcessLimit alpha k).toReal =
      ∑ i, ∑ j, (if (i.val < k ∧ k ≤ j.val) then alpha j / (alpha i - alpha j) else 0) := by
    have hterm2 : ∀ i j : Fin d, (if i.val < k ∧ k ≤ j.val then
        (if alpha i = alpha j then (⊤ : ℝ≥0∞) else ENNReal.ofReal (alpha j / (alpha i - alpha j)))
          else 0) =
        ENNReal.ofReal (if (i.val < k ∧ k ≤ j.val) then alpha j / (alpha i - alpha j) else 0) := by
      intro i j
      by_cases h : i.val < k ∧ k ≤ j.val
      · have hne : alpha i ≠ alpha j := fun e => by
          have := congrArg Fin.val (hDistinct e)
          omega
        rw [if_pos h, if_neg hne, if_pos h]
      · rw [if_neg h, if_neg h, ENNReal.ofReal_zero]
    have hnn : ∀ i j : Fin d,
        0 ≤ (if (i.val < k ∧ k ≤ j.val) then alpha j / (alpha i - alpha j) else 0) := by
      intro i j
      split_ifs with h
      · apply div_nonneg (hAlpha.1 j)
        have : alpha j ≤ alpha i := hSorted (Fin.le_iff_val_le_val.mpr (by omega))
        linarith
      · exact le_refl 0
    unfold spectralPrefixExcessLimit
    simp only [hterm2]
    rw [Finset.sum_congr rfl (fun i _ => (ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn i j)).symm)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))]
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j)))]
  have hF : E alpha n (fun w => lin (pa k) w - prefixMass alpha k * n) = 0 := by
    rw [E_sub alpha (fun w => lin (pa k) w) (fun _ => prefixMass alpha k * n), E_lin alpha hAlpha,
      E_const alpha hAlpha, hPa]
    ring
  rw [hmain, E_add, E_sum, hF, zero_add, hlim]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [E_sum]
  exact Finset.sum_congr rfl (fun j _ => hterm i j)
