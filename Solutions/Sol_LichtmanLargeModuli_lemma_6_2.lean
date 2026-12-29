import Mathlib
import Definitions.Def_LichtmanLargeModuli

namespace L62

open Finset

theorem card_divisors_mul_le (d e : ℕ) :
    (d * e).divisors.card ≤ d.divisors.card * e.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le

theorem harm (N : ℕ) : ∑ m ∈ Icc 1 N, (1 : ℝ) / m ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

theorem step (N k : ℕ) :
    ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ (k + 1) / m ≤
      (∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ k / m) ^ 2 := by
  set G : ℕ → ℝ := fun d => (d.divisors.card : ℝ) ^ k / d with hG
  have hG0 : ∀ d, 0 ≤ G d := fun d => by simp only [hG]; positivity
  calc ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ (k + 1) / m
      ≤ ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, G d * G (m / d) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [show (m.divisors.card : ℝ) ^ (k + 1) / m =
            ∑ d ∈ m.divisors, (m.divisors.card : ℝ) ^ k / m by
          rw [Finset.sum_const, nsmul_eq_mul, pow_succ]; ring]
        apply Finset.sum_le_sum
        intro d hd
        have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        have hmd : d * (m / d) = m := Nat.mul_div_cancel' hdm
        have he0 : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd0
        have hτ : (m.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((m / d).divisors.card : ℝ) := by
          have := card_divisors_mul_le d (m / d)
          rw [hmd] at this
          exact_mod_cast this
        have hcast : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, hmd]
        simp only [hG]
        rw [div_mul_div_comm, ← mul_pow, ← hcast]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hτ k
    _ = ∑ x ∈ (Icc 1 N).sigma (fun m => m.divisorsAntidiagonal), G x.2.1 * G x.2.2 := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro m hm
        exact (Nat.sum_divisorsAntidiagonal (fun i j => G i * G j)).symm
    _ ≤ ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, G p.1 * G p.2 := by
        have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℕ × ℕ) => x.2)
            ((Icc 1 N).sigma (fun m => m.divisorsAntidiagonal) : Set (Σ _ : ℕ, ℕ × ℕ)) := by
          intro x hx y hy hxy
          simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
            Nat.mem_divisorsAntidiagonal] at hx hy
          simp only at hxy
          have h1 : x.1 = y.1 := by rw [← hx.2.1, ← hy.2.1, hxy]
          exact Sigma.ext h1 (heq_of_eq hxy)
        rw [← Finset.sum_image (f := fun p : ℕ × ℕ => G p.1 * G p.2) hinj]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_image, Finset.mem_sigma, Nat.mem_divisorsAntidiagonal,
            Finset.mem_Icc] at hp
          obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3, hx4⟩, rfl⟩ := hp
          have hpos1 : 0 < x.2.1 := Nat.pos_of_ne_zero (fun h => by simp [h] at hx3; omega)
          have hpos2 : 0 < x.2.2 := Nat.pos_of_ne_zero (fun h => by simp [h] at hx3; omega)
          simp only [Finset.mem_product, Finset.mem_Icc]
          refine ⟨⟨hpos1, ?_⟩, ⟨hpos2, ?_⟩⟩
          · have : x.2.1 ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_right _ hpos2
            omega
          · have : x.2.2 ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_left _ hpos1
            omega
        · intro p _ _
          exact mul_nonneg (hG0 _) (hG0 _)
    _ = (∑ m ∈ Icc 1 N, G m) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul_sum]

theorem moment (N : ℕ) : ∀ k : ℕ,
    ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ k / m ≤ (1 + Real.log N) ^ (2 ^ k)
  | 0 => by simpa using harm N
  | k + 1 => by
    have ih := moment N k
    have hS0 : 0 ≤ ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ k / m :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    calc ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ (k + 1) / m
        ≤ (∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ k / m) ^ 2 := step N k
      _ ≤ ((1 + Real.log N) ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ hS0 ih 2
      _ = (1 + Real.log N) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

/-- `q ≤ τ(q) φ(q)`. -/
theorem le_tau_mul_totient (q : ℕ) (hq : q ≠ 0) : q ≤ q.divisors.card * q.totient := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  have hprodpos : 0 < ∏ p ∈ q.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have h2 : ∏ p ∈ q.primeFactors, p ≤ 2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h3 : 2 ^ q.primeFactors.card ≤ q.divisors.card := by
    rw [Nat.card_divisors hq, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    have : 1 ≤ q.factorization p := by
      have := Nat.prime_of_mem_primeFactors hp
      exact (Nat.Prime.dvd_iff_one_le_factorization this hq).mp (Nat.dvd_of_mem_primeFactors hp)
    omega
  have h4 : q * ∏ p ∈ q.primeFactors, p ≤ (2 ^ q.primeFactors.card * q.totient) * ∏ p ∈ q.primeFactors, p := by
    calc q * ∏ p ∈ q.primeFactors, p ≤ q * (2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ = 2 ^ q.primeFactors.card * (q * ∏ p ∈ q.primeFactors, (p - 1)) := by ring
      _ = 2 ^ q.primeFactors.card * (q.totient * ∏ p ∈ q.primeFactors, p) := by rw [h1]
      _ = (2 ^ q.primeFactors.card * q.totient) * ∏ p ∈ q.primeFactors, p := by ring
  have h5 : q ≤ 2 ^ q.primeFactors.card * q.totient := Nat.le_of_mul_le_mul_right h4 hprodpos
  exact h5.trans (Nat.mul_le_mul_right _ h3)

theorem tau_div_totient_le (q : ℕ) (hq : 1 ≤ q) :
    (q.divisors.card : ℝ) / q.totient ≤ (q.divisors.card : ℝ) ^ 2 / q := by
  have ht : 0 < q.totient := Nat.totient_pos.mpr hq
  have h := le_tau_mul_totient q (by omega)
  have hτ : 0 ≤ (q.divisors.card : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by exact_mod_cast ht) (by exact_mod_cast hq)]
  have h' : (q : ℝ) ≤ (q.divisors.card : ℝ) * q.totient := by exact_mod_cast h
  calc (q.divisors.card : ℝ) * q ≤ (q.divisors.card : ℝ) * ((q.divisors.card : ℝ) * q.totient) :=
        mul_le_mul_of_nonneg_left h' hτ
    _ = (q.divisors.card : ℝ) ^ 2 * q.totient := by ring

end L62

open LichtmanLargeModuli L62 in
theorem solution :
    ∀ a : ℤ, a ≠ 0 → ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ E K x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (Q : ℝ) (A : Finset ℕ),
        Q ≤ x ^ (1 - ε) → (∀ n ∈ A, x ≤ n ∧ (n : ℝ) ≤ 2 * x) →
        ∑ q ∈ dyad Q,
            (if Int.gcd (q : ℤ) a = 1 then
              tauR q * |((A.filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) -
                (1 / (q.totient : ℝ)) * ((A.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ)|
            else 0) ≤ K * x ^ δ * (A.card : ℝ) ^ (1 - δ) * Real.log x ^ E := by
  intro a ha δ ε hδ hε
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌈1 / δ⌉₊ + 1 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  have hδk : 1 ≤ δ * k := by
    have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) = ⌈1 / δ⌉₊ + 1 := by rw [hkdef]; push_cast; ring
    have h3 : 1 / δ ≤ k := by rw [h2]; linarith
    rw [div_le_iff₀ hδ] at h3; linarith
  obtain ⟨e, hedef⟩ : ∃ e : ℕ, e = 2 ^ (2 * k) := ⟨_, rfl⟩
  have he4 : 4 ≤ e := by
    rw [hedef]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨(e : ℝ), 2 * (3 : ℝ) ^ δ * (3 : ℝ) ^ e, max (Real.exp 2) (2 * |(a : ℝ)| + 2), ?_⟩
  intro x hx Q A hQ hA
  have hxe : Real.exp 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxa : 2 * |(a : ℝ)| + 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlx : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos _) hxe
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · subst hAe
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero,
      ite_self, Finset.sum_const_zero]
    have : 0 ≤ Real.log x := by linarith
    positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊3 * x⌋₊ := ⟨_, rfl⟩
  have hNx : (N : ℝ) ≤ 3 * x := by rw [hNdef]; exact Nat.floor_le (by positivity)
  have hN1 : 1 ≤ N := by rw [hNdef]; exact Nat.le_floor (by push_cast; linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  -- the shifted values m n = |n - a|
  set m : ℕ → ℕ := fun n => ((n : ℤ) - a).natAbs with hmdef
  have habs : |(a : ℝ)| ≤ x := by linarith [abs_nonneg (a : ℝ)]
  have hm_cast : ∀ n ∈ A, ((m n : ℕ) : ℝ) = (n : ℝ) - a ∧ ((m n : ℕ) : ℤ) = (n : ℤ) - a := by
    intro n hn
    have h1 := (hA n hn).1
    have hpos : (0 : ℝ) ≤ (n : ℝ) - a := by
      have := neg_abs_le (a : ℝ); have := le_abs_self (a : ℝ); linarith
    have hposZ : (0 : ℤ) ≤ (n : ℤ) - a := by
      have : ((0 : ℤ) : ℝ) ≤ (((n : ℤ) - a : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hZ : ((m n : ℕ) : ℤ) = (n : ℤ) - a := Int.natAbs_of_nonneg hposZ
    refine ⟨?_, hZ⟩
    have : (((m n : ℕ) : ℤ) : ℝ) = (((n : ℤ) - a : ℤ) : ℝ) := by rw [hZ]
    push_cast at this
    exact this
  have hm_mem : ∀ n ∈ A, m n ∈ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨h1, h2⟩ := hA n hn
    have hc := (hm_cast n hn).1
    have hle := le_abs_self (a : ℝ)
    have hge := neg_abs_le (a : ℝ)
    rw [Finset.mem_Icc]
    constructor
    · have : (1 : ℝ) ≤ (m n : ℝ) := by rw [hc]; linarith
      exact_mod_cast this
    · rw [hNdef]; apply Nat.le_floor; rw [hc]; linarith
  have hm_ne : ∀ n ∈ A, m n ≠ 0 := fun n hn => by
    have := (Finset.mem_Icc.mp (hm_mem n hn)).1; omega
  have hm_inj : Set.InjOn m (A : Set ℕ) := by
    intro n hn n' hn' h
    have e1 := (hm_cast n hn).2
    have e2 := (hm_cast n' hn').2
    have : (n : ℤ) = n' := by
      have h' : ((m n : ℕ) : ℤ) = ((m n' : ℕ) : ℤ) := by rw [h]
      rw [e1, e2] at h'; linarith
    exact_mod_cast this
  -- card bound
  set c : ℝ := (A.card : ℝ) with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; exact_mod_cast Finset.card_pos.mpr hAne
  have hc0 : 0 < c := by linarith
  have hc3x : c ≤ 3 * x := by
    have hsub : A ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
      intro n hn
      obtain ⟨h1, h2⟩ := hA n hn
      rw [Finset.mem_Icc]
      constructor
      · have : (1 : ℝ) ≤ n := by linarith
        exact_mod_cast this
      · exact Nat.le_floor h2
    have h1 := Finset.card_le_card hsub
    simp only [Nat.card_Icc, add_tsub_cancel_right] at h1
    have h2 : (A.card : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
    rw [hcdef]; linarith
  -- per-modulus bound
  have hterm : ∀ q ∈ dyad Q,
      (if Int.gcd (q : ℤ) a = 1 then
        tauR q * |((A.filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) -
          (1 / (q.totient : ℝ)) * ((A.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ)|
      else 0) ≤ tauR q * ((A.filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) +
        c * (tauR q / q.totient) := by
    intro q hq
    have hτ : 0 ≤ tauR q := by unfold tauR; positivity
    split_ifs with hg
    · set cq : ℝ := ((A.filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ)
      set dq : ℝ := ((A.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ)
      have hcq : 0 ≤ cq := by positivity
      have hdq : 0 ≤ dq := by positivity
      have hdqc : dq ≤ c := by
        simp only [dq, hcdef]; exact_mod_cast Finset.card_filter_le _ _
      have hφ : 0 ≤ 1 / (q.totient : ℝ) := by positivity
      have hmul : 1 / (q.totient : ℝ) * dq ≤ 1 / (q.totient : ℝ) * c :=
        mul_le_mul_of_nonneg_left hdqc hφ
      have hmul0 : 0 ≤ 1 / (q.totient : ℝ) * dq := mul_nonneg hφ hdq
      have habs' : |cq - 1 / (q.totient : ℝ) * dq| ≤ cq + 1 / (q.totient : ℝ) * c := by
        rw [abs_le]; constructor <;> linarith
      calc tauR q * |cq - 1 / (q.totient : ℝ) * dq| ≤ tauR q * (cq + 1 / (q.totient : ℝ) * c) :=
            mul_le_mul_of_nonneg_left habs' hτ
        _ = tauR q * cq + c * (tauR q / q.totient) := by ring
    · have : 0 ≤ tauR q / q.totient := by positivity
      positivity
  -- Part I
  have hpartI : ∑ q ∈ dyad Q, tauR q * ((A.filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) ≤
      ∑ n ∈ A, tauR (m n) ^ 2 := by
    have h1 : ∀ q ∈ dyad Q, tauR q * ((A.filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) =
        ∑ n ∈ A, if (n : ℤ) ≡ a [ZMOD (q : ℤ)] then tauR q else 0 := by
      intro q _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro n hn
    rw [← Finset.sum_filter]
    have hmn := hm_ne n hn
    calc ∑ q ∈ (dyad Q).filter (fun q : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)]), tauR q
        ≤ ∑ q ∈ (m n).divisors, tauR q := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            rw [Finset.mem_filter] at hq
            have hd : (q : ℤ) ∣ (n : ℤ) - a := Int.modEq_iff_dvd.mp hq.2.symm
            exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hd, hmn⟩
          · intro q _ _; unfold tauR; positivity
      _ ≤ ∑ q ∈ (m n).divisors, tauR (m n) := by
          apply Finset.sum_le_sum
          intro q hq
          unfold tauR
          exact_mod_cast Finset.card_le_card
            (Nat.divisors_subset_of_dvd hmn (Nat.dvd_of_mem_divisors hq))
      _ = tauR (m n) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, sq]; rfl
  -- Part II
  have hdyad : dyad Q ⊆ Finset.Icc 1 N := by
    intro q hq
    unfold dyad at hq
    rw [Finset.mem_Ioc] at hq
    rw [Finset.mem_Icc]
    refine ⟨by omega, hq.2.trans ?_⟩
    rw [hNdef]
    apply Nat.floor_le_floor
    have : x ^ (1 - ε) ≤ x := by
      calc x ^ (1 - ε) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    linarith
  have hpartII : ∑ q ∈ dyad Q, tauR q / q.totient ≤ (1 + Real.log N) ^ 4 := by
    calc ∑ q ∈ dyad Q, tauR q / q.totient ≤ ∑ q ∈ dyad Q, (q.divisors.card : ℝ) ^ 2 / q := by
          apply Finset.sum_le_sum
          intro q hq
          exact tau_div_totient_le q (Finset.mem_Icc.mp (hdyad hq)).1
      _ ≤ ∑ q ∈ Finset.Icc 1 N, (q.divisors.card : ℝ) ^ 2 / q :=
          Finset.sum_le_sum_of_subset_of_nonneg hdyad (fun _ _ _ => by positivity)
      _ ≤ (1 + Real.log N) ^ (2 ^ 2) := moment N 2
      _ = (1 + Real.log N) ^ 4 := by norm_num
  -- Part III
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  set Λ : ℝ := (1 + Real.log N) ^ e with hΛdef
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by linarith)
  set T₁ : ℝ := ∑ n ∈ A, tauR (m n) ^ 2 with hT₁def
  have hT₁0 : 0 ≤ T₁ := Finset.sum_nonneg (fun n _ => by unfold tauR; positivity)
  have hpow_sum : ∑ n ∈ A, (tauR (m n) ^ 2) ^ k ≤ N * Λ := by
    calc ∑ n ∈ A, (tauR (m n) ^ 2) ^ k = ∑ n ∈ A, (fun y => (y.divisors.card : ℝ) ^ (2 * k)) (m n) := by
          apply Finset.sum_congr rfl; intro n _; unfold tauR; rw [← pow_mul]
      _ = ∑ y ∈ A.image m, (y.divisors.card : ℝ) ^ (2 * k) :=
          (Finset.sum_image (f := fun y => (y.divisors.card : ℝ) ^ (2 * k)) hm_inj).symm
      _ ≤ ∑ y ∈ Finset.Icc 1 N, (y.divisors.card : ℝ) ^ (2 * k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
            exact hm_mem n hn
          · intro _ _ _; positivity
      _ ≤ ∑ y ∈ Finset.Icc 1 N, (N : ℝ) * ((y.divisors.card : ℝ) ^ (2 * k) / y) := by
          apply Finset.sum_le_sum
          intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
          have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
          have hy2' : (y : ℝ) ≤ N := by exact_mod_cast hy2
          have hτ : 0 ≤ (y.divisors.card : ℝ) ^ (2 * k) := by positivity
          rw [mul_div_assoc', le_div_iff₀ (by linarith), mul_comm (N : ℝ)]
          exact mul_le_mul_of_nonneg_left hy2' hτ
      _ = (N : ℝ) * ∑ y ∈ Finset.Icc 1 N, (y.divisors.card : ℝ) ^ (2 * k) / y := by
          rw [Finset.mul_sum]
      _ ≤ (N : ℝ) * Λ := by
          apply mul_le_mul_of_nonneg_left _ hNpos.le
          rw [hΛdef, hedef]; exact moment N (2 * k)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hjensen := pow_sum_div_card_le_sum_pow (s := A) (f := fun n => tauR (m n) ^ 2)
    (fun n _ => by unfold tauR; positivity) j
  have hT₁k : T₁ ^ (j + 1) ≤ c ^ j * (N * Λ) := by
    have hcj : 0 < c ^ j := pow_pos hc0 j
    have h := hjensen.trans hpow_sum
    rw [div_le_iff₀ (by rw [← hcdef]; exact hcj)] at h
    rw [← hcdef] at h
    linarith [h]
  set Z : ℝ := (3 * x) ^ δ * c ^ (1 - δ) * Λ with hZdef
  have h3x : 0 < 3 * x := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have hZk : c ^ j * (N * Λ) ≤ Z ^ (j + 1) := by
    have e1 : Z ^ (j + 1) = (3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ)) * c ^ ((1 - δ) * ((j + 1 : ℕ) : ℝ)) *
        Λ ^ (j + 1) := by
      rw [hZdef, mul_pow, mul_pow, ← Real.rpow_natCast ((3 * x) ^ δ), ← Real.rpow_mul h3x.le,
        ← Real.rpow_natCast (c ^ (1 - δ)), ← Real.rpow_mul hc0.le]
    have e2 : c ^ j = c ^ ((1 - δ) * ((j + 1 : ℕ) : ℝ)) * c ^ (δ * ((j + 1 : ℕ) : ℝ) - 1) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    have hexp0 : 0 ≤ δ * ((j + 1 : ℕ) : ℝ) - 1 := by linarith
    have h1 : c ^ (δ * ((j + 1 : ℕ) : ℝ) - 1) ≤ (3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ) - 1) :=
      Real.rpow_le_rpow hc0.le hc3x hexp0
    have h2 : (3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ) - 1) * N ≤ (3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ)) := by
      calc (3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ) - 1) * N ≤ (3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ) - 1) * (3 * x) :=
            mul_le_mul_of_nonneg_left hNx (by positivity)
        _ = (3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_sub_one h3x.ne']; field_simp
    have h3 : Λ ≤ Λ ^ (j + 1) := le_self_pow₀ hΛ1 (by omega)
    have hA0 : 0 ≤ c ^ ((1 - δ) * ((j + 1 : ℕ) : ℝ)) := by positivity
    rw [e1, e2]
    calc c ^ ((1 - δ) * ((j + 1 : ℕ) : ℝ)) * c ^ (δ * ((j + 1 : ℕ) : ℝ) - 1) * (N * Λ)
        = c ^ ((1 - δ) * ((j + 1 : ℕ) : ℝ)) * (c ^ (δ * ((j + 1 : ℕ) : ℝ) - 1) * N) * Λ := by ring
      _ ≤ c ^ ((1 - δ) * ((j + 1 : ℕ) : ℝ)) * ((3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ) - 1) * N) * Λ := by
          gcongr
      _ ≤ c ^ ((1 - δ) * ((j + 1 : ℕ) : ℝ)) * (3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ)) * Λ ^ (j + 1) := by
          gcongr
      _ = (3 * x) ^ (δ * ((j + 1 : ℕ) : ℝ)) * c ^ ((1 - δ) * ((j + 1 : ℕ) : ℝ)) * Λ ^ (j + 1) := by ring
  have hT₁Z : T₁ ≤ Z := (pow_le_pow_iff_left₀ hT₁0 hZ0 (by omega : j + 1 ≠ 0)).mp (hT₁k.trans hZk)
  -- Part IV
  have hpartIV : c * (1 + Real.log N) ^ 4 ≤ (3 * x) ^ δ * c ^ (1 - δ) * Λ := by
    have e1 : c ^ (1 - δ) * c ^ δ = c := by
      rw [← Real.rpow_add hc0, sub_add_cancel, Real.rpow_one]
    have h1 : c ^ δ ≤ (3 * x) ^ δ := Real.rpow_le_rpow hc0.le hc3x hδ.le
    have h2 : (1 + Real.log N) ^ 4 ≤ Λ := pow_le_pow_right₀ (by linarith) he4
    calc c * (1 + Real.log N) ^ 4 = c ^ (1 - δ) * c ^ δ * (1 + Real.log N) ^ 4 := by rw [e1]
      _ ≤ c ^ (1 - δ) * (3 * x) ^ δ * Λ := by gcongr
      _ = (3 * x) ^ δ * c ^ (1 - δ) * Λ := by ring
  -- final assembly
  have hΛbound : Λ ≤ (3 : ℝ) ^ e * Real.log x ^ e := by
    have h1 : Real.log N ≤ Real.log (3 * x) := Real.log_le_log hNpos hNx
    have h2 : Real.log (3 * x) = Real.log 3 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
    have h3 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h4 : 1 + Real.log N ≤ 3 * Real.log x := by linarith
    calc Λ = (1 + Real.log N) ^ e := hΛdef
      _ ≤ (3 * Real.log x) ^ e := pow_le_pow_left₀ (by linarith) h4 e
      _ = (3 : ℝ) ^ e * Real.log x ^ e := mul_pow _ _ _
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcII : c * ∑ q ∈ dyad Q, tauR q / q.totient ≤ c * (1 + Real.log N) ^ 4 :=
    mul_le_mul_of_nonneg_left hpartII hc0.le
  have hmain : _ ≤ 2 * ((3 * x) ^ δ * c ^ (1 - δ) * Λ) := hsum.trans (by linarith)
  refine hmain.trans ?_
  rw [Real.mul_rpow (by norm_num) hx0.le, Real.rpow_natCast]
  have hx' : 0 ≤ x ^ δ := by positivity
  have hcd : 0 ≤ c ^ (1 - δ) := by positivity
  have h3d : 0 ≤ (3 : ℝ) ^ δ := by positivity
  calc 2 * ((3 : ℝ) ^ δ * x ^ δ * c ^ (1 - δ) * Λ)
      ≤ 2 * ((3 : ℝ) ^ δ * x ^ δ * c ^ (1 - δ) * ((3 : ℝ) ^ e * Real.log x ^ e)) := by gcongr
    _ = 2 * (3 : ℝ) ^ δ * (3 : ℝ) ^ e * x ^ δ * c ^ (1 - δ) * Real.log x ^ e := by ring
