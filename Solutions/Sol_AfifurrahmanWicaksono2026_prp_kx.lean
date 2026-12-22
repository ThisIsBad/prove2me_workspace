import Definitions.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

open Finset

lemma harm_est (n : ℕ) (hn : 1 ≤ n) :
    |∑ x ∈ Icc 1 n, (1 / (x:ℝ)) - Real.log n - Real.eulerMascheroniConstant| ≤ 1 / n := by
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hn0 : n ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', hn0, if_false] at h1 h2
  have hs : (harmonic n : ℝ) = ∑ x ∈ Icc 1 n, (1 / (x:ℝ)) := by
    simp [harmonic_eq_sum_Icc, Rat.cast_sum]
  rw [hs] at h1 h2
  have hnpos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hl : Real.log ((n:ℝ) + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hnpos.ne']
    have := Real.log_le_sub_one_of_pos (x := ((n:ℝ)+1)/n) (by positivity)
    have e : ((n:ℝ)+1)/n - 1 = 1/n := by field_simp; ring
    linarith
  rw [abs_le]; constructor <;> linarith

lemma sum_inv_sqrt (K : ℕ) : ∑ k ∈ Icc 1 K, 1 / Real.sqrt k ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hK1 : (0:ℝ) < (K:ℝ) + 1 := by positivity
    have hs1 : 0 < Real.sqrt ((K:ℝ)+1) := Real.sqrt_pos.mpr hK1
    have hs0 : 0 ≤ Real.sqrt (K:ℝ) := Real.sqrt_nonneg _
    have hle : Real.sqrt (K:ℝ) ≤ Real.sqrt ((K:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hsq1 := Real.sq_sqrt hK1.le
    have hsq0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) K)
    push_cast
    have key : 1 / Real.sqrt ((K:ℝ)+1) ≤ 2 * Real.sqrt ((K:ℝ)+1) - 2 * Real.sqrt K := by
      rw [div_le_iff₀ hs1]
      nlinarith
    linarith

lemma sum_Ioc_id_two (Y m : ℕ) (h : Y ≤ m) :
    2 * (∑ x ∈ Ioc Y m, x) + Y * (Y + 1) = m * (m + 1) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    nlinarith

lemma swap_id (X Y : ℕ) :
    ∑ x ∈ Ioc Y X, x * (X / x ^ 2) =
      ∑ k ∈ Icc 1 (X / (Y + 1) ^ 2), ∑ x ∈ Ioc Y (Nat.sqrt (X / k)), x := by
  have e1 : ∀ x ∈ Ioc Y X, x * (X / x ^ 2) = ∑ k ∈ Icc 1 (X / x ^ 2), x := by
    intro x _
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp [mul_comm]
  rw [Finset.sum_congr rfl e1]
  apply Finset.sum_comm'
  intro x k
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hx0 : 0 < x ^ 2 := pow_pos (by omega) 2
    have hk : k * x ^ 2 ≤ X := (Nat.le_div_iff_mul_le hx0).mp h4
    refine ⟨⟨h1, ?_⟩, h3, ?_⟩
    · rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)]; nlinarith
    · rw [Nat.le_div_iff_mul_le (show 0 < (Y + 1) ^ 2 by positivity)]
      calc k * (Y + 1) ^ 2 ≤ k * x ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
        _ ≤ X := hk
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)] at h2
    refine ⟨⟨h1, ?_⟩, h3, ?_⟩
    · nlinarith
    · rw [Nat.le_div_iff_mul_le (show 0 < x ^ 2 from pow_pos (by omega) 2)]; nlinarith

lemma ident (X Y : ℕ) (hY : Y ≤ X) :
    2 * AfifurrahmanWicaksono2026.sumKX X + (X / (Y + 1) ^ 2) * (Y * (Y + 1)) =
      2 * (∑ x ∈ Icc 1 Y, x * (X / x ^ 2)) +
        ∑ k ∈ Icc 1 (X / (Y + 1) ^ 2), Nat.sqrt (X / k) * (Nat.sqrt (X / k) + 1) := by
  unfold AfifurrahmanWicaksono2026.sumKX
  have hs : ∑ x ∈ Icc 1 X, x * (X / x ^ 2) =
      ∑ x ∈ Icc 1 Y, x * (X / x ^ 2) + ∑ x ∈ Ioc Y X, x * (X / x ^ 2) := by
    have := Finset.sum_Ioc_consecutive (fun x => x * (X / x ^ 2)) (Nat.zero_le Y) hY
    rw [show Icc 1 X = Ioc 0 X by ext; simp; omega, show Icc 1 Y = Ioc 0 Y by ext; simp; omega]
    exact this.symm
  rw [hs, swap_id]
  have e2 : ∀ k ∈ Icc 1 (X / (Y + 1) ^ 2), Nat.sqrt (X / k) * (Nat.sqrt (X / k) + 1) =
      2 * (∑ x ∈ Ioc Y (Nat.sqrt (X / k)), x) + Y * (Y + 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hYm : Y ≤ Nat.sqrt (X / k) := by
      have h1 : k * (Y + 1) ^ 2 ≤ X := by
        calc k * (Y + 1) ^ 2 ≤ X / (Y + 1) ^ 2 * (Y + 1) ^ 2 := Nat.mul_le_mul_right _ hk.2
          _ ≤ X := Nat.div_mul_le_self _ _
      have : Y + 1 ≤ Nat.sqrt (X / k) := by
        rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)]; nlinarith
      omega
    rw [sum_Ioc_id_two Y _ hYm]
  rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, smul_eq_mul]
  simp only [Nat.add_sub_cancel]
  ring

lemma term_est (X x : ℕ) (hx : 1 ≤ x) :
    |((x * (X / x ^ 2) : ℕ) : ℝ) - X * (1 / (x:ℝ))| ≤ x := by
  have hxp : (0:ℝ) < x := by exact_mod_cast hx
  set q := X / x ^ 2 with hq
  have h1 : q * x ^ 2 ≤ X := Nat.div_mul_le_self _ _
  have h2 : X < (q + 1) * x ^ 2 := by
    have := Nat.lt_mul_div_succ X (show 0 < x ^ 2 by positivity)
    rw [← hq] at this; linarith
  have r1 : (q:ℝ) * x ^ 2 ≤ X := by exact_mod_cast h1
  have r2 : (X:ℝ) < (q + 1) * x ^ 2 := by exact_mod_cast h2
  push_cast
  have e : (X:ℝ) * (1 / x) = X / x := by ring
  rw [e]
  have hw1 : (x:ℝ) * q ≤ X / x := by rw [le_div_iff₀ hxp]; nlinarith
  have hw2 : (X:ℝ) / x ≤ x * q + x := by rw [div_le_iff₀ hxp]; nlinarith
  rw [abs_le]; constructor <;> linarith

lemma F_est (X Y : ℕ) :
    |((∑ x ∈ Icc 1 Y, x * (X / x ^ 2) : ℕ) : ℝ) - X * ∑ x ∈ Icc 1 Y, (1 / (x:ℝ))| ≤ Y * Y := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ x ∈ Icc 1 Y, (((x:ℕ):ℝ) * (((X / x ^ 2 : ℕ)) : ℝ) - X * (1 / (x:ℝ)))|
      ≤ ∑ x ∈ Icc 1 Y, |(((x:ℕ):ℝ) * (((X / x ^ 2 : ℕ)) : ℝ) - X * (1 / (x:ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Icc 1 Y, (Y:ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_Icc] at hx
        have := term_est X x hx.1
        push_cast at this
        have : (x:ℝ) ≤ Y := by exact_mod_cast hx.2
        linarith
    _ = Y * Y := by simp

lemma m_est (X k : ℕ) (hk : 1 ≤ k) :
    |((Nat.sqrt (X / k) * (Nat.sqrt (X / k) + 1) : ℕ) : ℝ) - X * (1 / (k:ℝ))|
      ≤ Real.sqrt X * (1 / Real.sqrt k) + 1 := by
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  set q := X / k with hq
  set m := Nat.sqrt q with hm
  have h1 : q * k ≤ X := Nat.div_mul_le_self _ _
  have h2 : X < (q + 1) * k := by
    have := Nat.lt_mul_div_succ X (show 0 < k by omega)
    rw [← hq] at this; linarith
  have h3 : m * m ≤ q := Nat.sqrt_le q
  have h4 : q < (m + 1) * (m + 1) := Nat.lt_succ_sqrt q
  have r1 : (q:ℝ) * k ≤ X := by exact_mod_cast h1
  have r2 : (X:ℝ) < (q + 1) * k := by exact_mod_cast h2
  have r3 : (m:ℝ) * m ≤ q := by exact_mod_cast h3
  have r4 : (q:ℝ) + 1 ≤ (m + 1) * (m + 1) := by exact_mod_cast h4
  have e : Real.sqrt X * (1 / Real.sqrt k) = Real.sqrt ((X:ℝ) / k) := by
    rw [Real.sqrt_div' _ (Nat.cast_nonneg k)]; ring
  rw [e]
  have hq1 : (q:ℝ) ≤ X / k := by rw [le_div_iff₀ hkp]; linarith
  have hq2 : (X:ℝ) / k < q + 1 := by rw [div_lt_iff₀ hkp]; linarith
  have hmle : (m:ℝ) ≤ Real.sqrt ((X:ℝ) / k) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
  have em : (X:ℝ) * (1 / k) = X / k := by ring
  push_cast
  rw [em, abs_le]
  have hm0 : (0:ℝ) ≤ m := by positivity
  constructor <;> nlinarith

lemma M_est (X K : ℕ) :
    |((∑ k ∈ Icc 1 K, Nat.sqrt (X / k) * (Nat.sqrt (X / k) + 1) : ℕ) : ℝ)
        - X * ∑ k ∈ Icc 1 K, (1 / (k:ℝ))| ≤ 2 * Real.sqrt X * Real.sqrt K + K := by
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Icc 1 K, |(((Nat.sqrt (X / k) * (Nat.sqrt (X / k) + 1) : ℕ)) : ℝ) - X * (1 / (k:ℝ))|
      ≤ ∑ k ∈ Icc 1 K, (Real.sqrt X * (1 / Real.sqrt k) + 1) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact m_est X k hk.1
    _ = Real.sqrt X * ∑ k ∈ Icc 1 K, (1 / Real.sqrt k) + K := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ Real.sqrt X * (2 * Real.sqrt K) + K := by
        gcongr
        exact sum_inv_sqrt K
    _ = 2 * Real.sqrt X * Real.sqrt K + K := by ring
lemma log_est (X Y K : ℕ) (hY : 1 ≤ Y) (hK : 1 ≤ K) (h1 : K * (Y + 1) ^ 2 ≤ X)
    (h2 : X < (K + 1) * (Y + 1) ^ 2) :
    -((X:ℝ) * (K * (2 * Y + 1) + (Y + 1) ^ 2) / (Y ^ 2 * K)) ≤
      X * (2 * Real.log Y + Real.log K - Real.log X) ∧
    (X:ℝ) * (2 * Real.log Y + Real.log K - Real.log X) ≤ 0 := by
  have hYp : (0:ℝ) < Y := by exact_mod_cast hY
  have hKp : (0:ℝ) < K := by exact_mod_cast hK
  have r1 : (K:ℝ) * (Y + 1) ^ 2 ≤ X := by exact_mod_cast h1
  have r2 : (X:ℝ) < (K + 1) * (Y + 1) ^ 2 := by exact_mod_cast h2
  have hXp : (0:ℝ) < X := by nlinarith
  set a : ℝ := (Y:ℝ) ^ 2 * K with ha
  have hap : 0 < a := by positivity
  have hL : 2 * Real.log Y + Real.log K - Real.log X = Real.log (a / X) := by
    rw [Real.log_div hap.ne' hXp.ne', ha, Real.log_mul (by positivity) hKp.ne', Real.log_pow]
    push_cast; ring
  rw [hL]
  have haX : a ≤ X := by rw [ha]; nlinarith
  have hup := Real.log_le_sub_one_of_pos (show 0 < a / X by positivity)
  have hlo := Real.one_sub_inv_le_log_of_pos (show 0 < a / X by positivity)
  rw [inv_div] at hlo
  constructor
  · have e : (X:ℝ) * (K * (2 * Y + 1) + (Y + 1) ^ 2) / (Y ^ 2 * K)
        = X * (((K + 1) * (Y + 1) ^ 2 - a) / a) := by rw [ha]; field_simp; ring
    rw [e]
    have : (X:ℝ) / a ≤ (K + 1) * (Y + 1) ^ 2 / a := by
      apply div_le_div_of_nonneg_right r2.le hap.le
    have e2 : ((K:ℝ) + 1) * (Y + 1) ^ 2 / a = ((K + 1) * (Y + 1) ^ 2 - a) / a + 1 := by
      rw [sub_div, div_self hap.ne']; ring
    have : (X:ℝ) * (1 - X / a) ≤ X * Real.log (a / X) :=
      mul_le_mul_of_nonneg_left hlo hXp.le
    nlinarith
  · have : a / X - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hXp]; exact haX
    nlinarith

lemma core (X Y : ℕ) (hY1 : 1 ≤ Y) (hYX : Y ≤ X) (hK : 1 ≤ X / (Y + 1) ^ 2) :
    |2 * (AfifurrahmanWicaksono2026.sumKX X : ℝ) -
        (X * Real.log X + (3 * Real.eulerMascheroniConstant - 1) * X)| ≤
      2 * Y * Y + 2 * X * (1 / Y) + (2 * Real.sqrt X * Real.sqrt (X / (Y + 1) ^ 2 : ℕ)
        + (X / (Y + 1) ^ 2 : ℕ)) + X * (1 / ((X / (Y + 1) ^ 2 : ℕ) : ℝ))
        + ((Y + 1) ^ 2 + (X / (Y + 1) ^ 2 : ℕ) * (Y + 1))
        + (X:ℝ) * ((X / (Y + 1) ^ 2 : ℕ) * (2 * Y + 1) + (Y + 1) ^ 2) /
            (Y ^ 2 * (X / (Y + 1) ^ 2 : ℕ)) := by
  set K := X / (Y + 1) ^ 2 with hKdef
  have h1 : K * (Y + 1) ^ 2 ≤ X := Nat.div_mul_le_self _ _
  have h2 : X < (K + 1) * (Y + 1) ^ 2 := by
    have := Nat.lt_mul_div_succ X (show 0 < (Y + 1) ^ 2 by positivity)
    rw [← hKdef] at this; linarith
  have r1 : (K:ℝ) * (Y + 1) ^ 2 ≤ X := by exact_mod_cast h1
  have r2 : (X:ℝ) < (K + 1) * (Y + 1) ^ 2 := by exact_mod_cast h2
  have hid := ident X Y hYX
  rw [← hKdef] at hid
  have hidR : 2 * (AfifurrahmanWicaksono2026.sumKX X : ℝ) + K * (Y * (Y + 1)) =
      2 * ((∑ x ∈ Icc 1 Y, x * (X / x ^ 2) : ℕ) : ℝ) +
        ((∑ k ∈ Icc 1 K, Nat.sqrt (X / k) * (Nat.sqrt (X / k) + 1) : ℕ) : ℝ) := by
    exact_mod_cast hid
  have hF := F_est X Y
  have hM := M_est X K
  have hHY := harm_est Y hY1
  have hHK := harm_est K hK
  have hL := log_est X Y K hY1 hK h1 h2
  have hX0 : (0:ℝ) ≤ X := by positivity
  set HY := ∑ x ∈ Icc 1 Y, (1 / (x:ℝ))
  set HK := ∑ k ∈ Icc 1 K, (1 / (k:ℝ))
  set γ := Real.eulerMascheroniConstant
  have bY : |(X:ℝ) * (HY - Real.log Y - γ)| ≤ X * (1 / Y) := by
    rw [abs_mul, abs_of_nonneg hX0]; exact mul_le_mul_of_nonneg_left hHY hX0
  have bK : |(X:ℝ) * (HK - Real.log K - γ)| ≤ X * (1 / K) := by
    rw [abs_mul, abs_of_nonneg hX0]; exact mul_le_mul_of_nonneg_left hHK hX0
  have e3 : (K:ℝ) * (Y * (Y + 1)) - X ≤ 0 := by nlinarith
  have e4 : -((Y + 1) ^ 2 + (K:ℝ) * (Y + 1)) ≤ (K:ℝ) * (Y * (Y + 1)) - X := by nlinarith
  have decomp : 2 * (AfifurrahmanWicaksono2026.sumKX X : ℝ) -
        (X * Real.log X + (3 * γ - 1) * X) =
      2 * (((∑ x ∈ Icc 1 Y, x * (X / x ^ 2) : ℕ) : ℝ) - X * HY) + 2 * ((X:ℝ) * (HY - Real.log Y - γ))
      + (((∑ k ∈ Icc 1 K, Nat.sqrt (X / k) * (Nat.sqrt (X / k) + 1) : ℕ) : ℝ) - X * HK)
      + (X:ℝ) * (HK - Real.log K - γ) - ((K:ℝ) * (Y * (Y + 1)) - X)
      + (X:ℝ) * (2 * Real.log Y + Real.log K - Real.log X) := by
    linear_combination hidR
  rw [decomp]
  rw [abs_le] at hF hM bY bK ⊢
  obtain ⟨hL1, hL2⟩ := hL
  constructor
  · linarith
  · linarith

lemma param_K (t y k x : ℝ) (ht8 : 8 ≤ t) (hx : x = t ^ 3) (hy1 : y ≤ t) (hy2 : t < y + 1)
    (hk0 : 0 ≤ k) (r1 : k * (y + 1) ^ 2 ≤ x) (r2 : x < (k + 1) * (y + 1) ^ 2) :
    k ≤ t ∧ t / 2 ≤ k := by
  have ht0 : 0 < t := by linarith
  have hsq : t ^ 2 ≤ (y + 1) ^ 2 := pow_le_pow_left₀ ht0.le hy2.le 2
  constructor
  · have h3 : k * t ^ 2 ≤ t * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hk0
      rw [hx] at r1; nlinarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  · have hsq2 : (y + 1) ^ 2 ≤ (9 / 8 * t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : (k + 1) * (y + 1) ^ 2 ≤ (k + 1) * (9 / 8 * t) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq2 (by linarith)
    have h3 : t ^ 2 * t < t ^ 2 * ((k + 1) * (81 / 64)) := by
      rw [hx] at r2; nlinarith
    have := lt_of_mul_lt_mul_left h3 (by positivity)
    linarith

lemma final_bound (t y k x : ℝ) (ht8 : 8 ≤ t) (hx : x = t ^ 3) (hy1 : y ≤ t) (hy2 : t / 2 ≤ y)
    (hk1 : k ≤ t) (hk2 : t / 2 ≤ k) :
    2 * y * y + 2 * x * (1 / y) + (2 * Real.sqrt x * Real.sqrt k + k) + x * (1 / k)
        + ((y + 1) ^ 2 + k * (y + 1))
        + x * (k * (2 * y + 1) + (y + 1) ^ 2) / (y ^ 2 * k) ≤ 100 * t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hyp : 0 < y := by linarith
  have hkp : 0 < k := by linarith
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have b1 : 2 * y * y ≤ 2 * t ^ 2 := by nlinarith
  have b2 : 2 * x * (1 / y) ≤ 4 * t ^ 2 := by
    rw [mul_one_div, div_le_iff₀ hyp, hx]; nlinarith
  have b3 : Real.sqrt x * Real.sqrt k ≤ t ^ 2 := by
    rw [← Real.sqrt_mul hx0]
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : x * k ≤ t ^ 3 * t := by rw [hx]; exact mul_le_mul_of_nonneg_left hk1 (by positivity)
    nlinarith
  have b4 : x * (1 / k) ≤ 2 * t ^ 2 := by
    rw [mul_one_div, div_le_iff₀ hkp, hx]; nlinarith
  have hy1' : y + 1 ≤ 2 * t := by linarith
  have b5a : (y + 1) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
  have b5b : k * (y + 1) ≤ t * (2 * t) := mul_le_mul hk1 hy1' (by linarith) ht0.le
  have b6 : x * (k * (2 * y + 1) + (y + 1) ^ 2) / (y ^ 2 * k) ≤ 60 * t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hs1 : k * (2 * y + 1) ≤ t * (3 * t) := mul_le_mul hk1 (by linarith) (by linarith) ht0.le
    have hs : k * (2 * y + 1) + (y + 1) ^ 2 ≤ 7 * t ^ 2 := by nlinarith
    have hy2' : (t / 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy2 2
    have hd : (t / 2) ^ 2 * (t / 2) ≤ y ^ 2 * k := mul_le_mul hy2' hk2 (by positivity) (by positivity)
    have hm1 : x * (k * (2 * y + 1) + (y + 1) ^ 2) ≤ t ^ 3 * (7 * t ^ 2) := by
      rw [hx]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    have hm2 : 60 * t ^ 2 * ((t / 2) ^ 2 * (t / 2)) ≤ 60 * t ^ 2 * (y ^ 2 * k) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    nlinarith [pow_nonneg ht0.le 5]
  have hk' : k ≤ t ^ 2 := by nlinarith
  linarith

open AfifurrahmanWicaksono2026 in
theorem solution :
    ∃ C₀ : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      |(sumKX X : ℝ) - (1 / 2 * X * Real.log X + (3 / 2 * γ - 1 / 2) * X)|
          ≤ C₀ * (X : ℝ) ^ ((2 : ℝ) / 3) := by
  refine ⟨50, 512, fun X hX => ?_⟩
  have hXr : (512:ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (X:ℝ) ^ ((1:ℝ) / 3) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have ht3 : t ^ 3 = X := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have ht2 : (X:ℝ) ^ ((2:ℝ) / 3) = t ^ 2 := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have ht8 : 8 ≤ t := by
    by_contra h
    have h' : t < 8 := lt_of_not_ge h
    have : t ^ 3 < 8 ^ 3 := pow_lt_pow_left₀ h' ht0 (by norm_num)
    linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ, Y = ⌊t⌋₊ := ⟨_, rfl⟩
  have hY1 : (Y:ℝ) ≤ t := by rw [hYdef]; exact Nat.floor_le ht0
  have hY2 : t < Y + 1 := by rw [hYdef]; exact Nat.lt_floor_add_one t
  have hYge : t / 2 ≤ Y := by linarith
  have hY1n : 1 ≤ Y := by
    have : (1:ℝ) ≤ Y := by linarith
    exact_mod_cast this
  have hYX : Y ≤ X := by
    have : (Y:ℝ) ≤ X := by nlinarith
    exact_mod_cast this
  have h1 : X / (Y + 1) ^ 2 * (Y + 1) ^ 2 ≤ X := Nat.div_mul_le_self _ _
  have h2 : X < (X / (Y + 1) ^ 2 + 1) * (Y + 1) ^ 2 := by
    have := Nat.lt_mul_div_succ X (show 0 < (Y + 1) ^ 2 by positivity)
    linarith
  have hc0 := core X Y hY1n hYX
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = X / (Y + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hKdef] at h1 h2 hc0
  have r1 : (K:ℝ) * (Y + 1) ^ 2 ≤ X := by exact_mod_cast h1
  have r2 : (X:ℝ) < (K + 1) * (Y + 1) ^ 2 := by exact_mod_cast h2
  obtain ⟨hKle, hKge⟩ := param_K t Y K X ht8 ht3.symm hY1 hY2 (by positivity) r1 r2
  have hK1n : 1 ≤ K := by
    have : (1:ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hc := hc0 hK1n
  have hb := final_bound t Y K X ht8 ht3.symm hY1 hYge hKle hKge
  rw [ht2]
  have hγ : γ = Real.eulerMascheroniConstant := rfl
  rw [hγ]
  have key : 2 * (sumKX X : ℝ) - (X * Real.log X + (3 * Real.eulerMascheroniConstant - 1) * X)
      = 2 * ((sumKX X : ℝ) - (1 / 2 * X * Real.log X
          + (3 / 2 * Real.eulerMascheroniConstant - 1 / 2) * X)) := by ring
  rw [key, abs_mul, abs_two] at hc
  linarith
