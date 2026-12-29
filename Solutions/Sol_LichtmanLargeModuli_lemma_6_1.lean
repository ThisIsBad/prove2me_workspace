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

namespace L61

open Finset

/-- largest divisor function value among the divisors `≤ Z` of `n`. -/
def Mw (Z n : ℕ) : ℕ := (n.divisors.filter (· ≤ Z)).sup (fun d => d.divisors.card)

theorem card_divisors_mul_le (d e : ℕ) :
    (d * e).divisors.card ≤ d.divisors.card * e.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le

theorem Mw_mono (Z : ℕ) {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) : Mw Z d ≤ Mw Z n := by
  apply Finset.sup_mono
  intro e he
  rw [Finset.mem_filter] at he ⊢
  exact ⟨Nat.divisors_subset_of_dvd hn hd he.1, he.2⟩

theorem le_Mw (Z : ℕ) {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) (hdZ : d ≤ Z) :
    d.divisors.card ≤ Mw Z n :=
  Finset.le_sup (f := fun d => d.divisors.card)
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, hdZ⟩)

theorem one_le_Mw (Z : ℕ) (hZ : 1 ≤ Z) {n : ℕ} (hn : n ≠ 0) : 1 ≤ Mw Z n := by
  have := le_Mw Z (one_dvd n) hn hZ
  simpa using this

theorem exists_big_div (w Z n : ℕ) (hw : 2 ≤ w) (hZ : Z = w ^ 2) (hn : Z < n) :
    ∃ d, d ∣ n ∧ w < d ∧ (d ≤ Z ∨ d.Prime) := by
  classical
  have hwZ : w * w = Z := by rw [hZ]; ring
  have hn0 : n ≠ 0 := by omega
  have hZ1 : 1 ≤ Z := by nlinarith
  set D := n.divisors.filter (· ≤ Z) with hD
  have hDne : D.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩, hZ1⟩⟩
  set d₀ := D.max' hDne with hd₀def
  have hd₀mem : d₀ ∈ D := D.max'_mem hDne
  rw [hD, Finset.mem_filter, Nat.mem_divisors] at hd₀mem
  obtain ⟨⟨hd₀n, -⟩, hd₀Z⟩ := hd₀mem
  by_cases hbig : w < d₀
  · exact ⟨d₀, hd₀n, hbig, Or.inl hd₀Z⟩
  · push Not at hbig
    have hd₀pos : 0 < d₀ := Nat.pos_of_dvd_of_pos hd₀n (by omega)
    obtain ⟨e, he⟩ := hd₀n
    have hwZ' : w ≤ Z := by nlinarith
    have he1 : e ≠ 1 := by intro h; rw [h, mul_one] at he; omega
    have hp : e.minFac.Prime := Nat.minFac_prime he1
    have hpe : e.minFac ∣ e := Nat.minFac_dvd e
    by_cases hpw : e.minFac ≤ w
    · exfalso
      have hmem : d₀ * e.minFac ∈ D := by
        rw [hD, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, hn0⟩, ?_⟩
        · rw [he]; exact Nat.mul_dvd_mul_left d₀ hpe
        · calc d₀ * e.minFac ≤ w * w := Nat.mul_le_mul hbig hpw
            _ = Z := hwZ
      have hle : d₀ * e.minFac ≤ d₀ := D.le_max' _ hmem
      have : d₀ * 2 ≤ d₀ * e.minFac := Nat.mul_le_mul_left _ hp.two_le
      omega
    · push Not at hpw
      exact ⟨e.minFac, by rw [he]; exact Dvd.dvd.mul_left hpe d₀, hpw, Or.inr hp⟩

theorem tau_le (w Z : ℕ) (hw : 2 ≤ w) (hZ : Z = w ^ 2) : ∀ n : ℕ, ∀ t : ℕ, 1 ≤ n → 1 ≤ t →
    n ≤ w ^ t → n.divisors.card ≤ (2 * Mw Z n) ^ t := by
  have hwZ : w * w = Z := by rw [hZ]; ring
  have hZ1 : 1 ≤ Z := by nlinarith
  have hwZ' : w ≤ Z := by nlinarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn ht hnt
  have hn0 : n ≠ 0 := by omega
  have hM1 : 1 ≤ Mw Z n := one_le_Mw Z hZ1 hn0
  by_cases hsmall : n ≤ Z
  · calc n.divisors.card ≤ Mw Z n := le_Mw _ dvd_rfl hn0 hsmall
      _ ≤ 2 * Mw Z n := by omega
      _ ≤ (2 * Mw Z n) ^ t := Nat.le_self_pow (by omega) _
  · push Not at hsmall
    obtain ⟨d, hdn, hwd, hd⟩ := exists_big_div w Z n hw hZ hsmall
    obtain ⟨e, he⟩ := hdn
    have hd0 : 0 < d := by omega
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h, mul_zero] at he; omega
      · exact h
    have hτd : d.divisors.card ≤ 2 * Mw Z n := by
      rcases hd with hd | hd
      · have := le_Mw Z (Dvd.intro e he.symm) hn0 hd; omega
      · rw [Nat.Prime.divisors hd, Finset.card_pair hd.one_lt.ne]; omega
    have ht2 : 2 ≤ t := by
      by_contra h
      have : t = 1 := by omega
      rw [this, pow_one] at hnt
      omega
    have hpow : w ^ t = w * w ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
    have hew : e ≤ w ^ (t - 1) := by
      by_contra h
      push Not at h
      have : w * w ^ (t - 1) < d * e := Nat.mul_lt_mul'' hwd h
      omega
    have helt : e < n := by
      rw [he]
      have : 2 * e ≤ d * e := Nat.mul_le_mul_right _ (by omega)
      omega
    have ihe := ih e helt (t - 1) he0 (by omega) hew
    have hMe : Mw Z e ≤ Mw Z n := Mw_mono _ (Dvd.intro_left d he.symm) hn0
    calc n.divisors.card = (d * e).divisors.card := by rw [he]
      _ ≤ d.divisors.card * e.divisors.card := card_divisors_mul_le d e
      _ ≤ (2 * Mw Z n) * (2 * Mw Z n) ^ (t - 1) :=
          Nat.mul_le_mul hτd (ihe.trans (Nat.pow_le_pow_left (by omega) _))
      _ = (2 * Mw Z n) ^ t := by rw [← pow_succ']; congr 1; omega

theorem count_le (s : Finset ℕ) (u y : ℝ) (M : ℕ) (hM : 1 ≤ M) (hy : 0 ≤ y)
    (hs : ∀ n ∈ s, u ≤ n ∧ (n : ℝ) ≤ u + y)
    (hcong : ∀ n ∈ s, ∀ n' ∈ s, (M : ℤ) ∣ (n : ℤ) - n') :
    (s.card : ℝ) ≤ y / M + 1 := by
  rcases s.eq_empty_or_nonempty with h | hne
  · simp only [h, Finset.card_empty, Nat.cast_zero]; positivity
  set n₀ := s.min' hne with hn₀def
  have hn₀ : n₀ ∈ s := s.min'_mem hne
  have hdvd : ∀ n ∈ s, M ∣ n - n₀ := by
    intro n hn
    have hle : n₀ ≤ n := s.min'_le n hn
    have := hcong n hn n₀ hn₀
    rw [← Nat.cast_sub hle] at this
    exact Int.natCast_dvd_natCast.mp this
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hmap : ∀ n ∈ s, (n - n₀) / M ∈ Finset.range (⌊y / M⌋₊ + 1) := by
    intro n hn
    have hle : n₀ ≤ n := s.min'_le n hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    rw [le_div_iff₀ hMpos]
    have h1 : (((n - n₀) / M : ℕ) : ℝ) * M = ((n - n₀ : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (hdvd n hn)]
    rw [h1, Nat.cast_sub hle]
    have := (hs n hn).2; have := (hs n₀ hn₀).1; linarith
  have hinj : Set.InjOn (fun n => (n - n₀) / M) (s : Set ℕ) := by
    intro n hn n' hn' h
    simp only at h
    have hle := s.min'_le n hn
    have hle' := s.min'_le n' hn'
    have : n - n₀ = n' - n₀ := by
      rw [← Nat.div_mul_cancel (hdvd n hn), ← Nat.div_mul_cancel (hdvd n' hn'), h]
    omega
  have hcard : s.card ≤ ⌊y / M⌋₊ + 1 := by
    rw [← Finset.card_range (⌊y / M⌋₊ + 1)]
    exact Finset.card_le_card_of_injOn _ hmap hinj
  have : ((⌊y / M⌋₊ : ℕ) : ℝ) ≤ y / M := Nat.floor_le (by positivity)
  calc (s.card : ℝ) ≤ ((⌊y / M⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ y / M + 1 := by push_cast; linarith

theorem count_ap (x y : ℝ) (q d : ℕ) (a c : ℤ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hqd : ((q * d : ℕ) : ℝ) ≤ y) :
    ((((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)])).filter
        (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - c)).card : ℝ) ≤ 2 * y / (Nat.lcm q d) := by
  set M := Nat.lcm q d with hMdef
  have hM : 1 ≤ M := Nat.lcm_pos hq hd
  have hMy : (M : ℝ) ≤ y :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul q d)) hqd
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hy : 0 ≤ y := le_trans hMpos.le hMy
  have h := count_le (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ => x - y ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)])).filter
        (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - c)) (x - y) y M hM hy ?_ ?_
  · have : 1 ≤ y / M := by rw [le_div_iff₀ hMpos]; linarith
    calc _ ≤ y / M + 1 := h
      _ ≤ y / M + y / M := by linarith
      _ = 2 * y / M := by ring
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    refine ⟨hn.1.2.1, ?_⟩
    have hx1 : 1 ≤ x := Nat.floor_pos.mp (by omega)
    have := (Nat.le_floor_iff (by linarith)).mp hn.1.1.2
    linarith
  · intro n hn n' hn'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn hn'
    have h1 : (q : ℤ) ∣ (n : ℤ) - n' := Int.ModEq.dvd (hn.1.2.2.trans hn'.1.2.2.symm).symm
    have h2 : (d : ℤ) ∣ (n : ℤ) - n' := by
      have := dvd_sub hn.2 hn'.2
      rwa [sub_sub_sub_cancel_right] at this
    rw [Int.natCast_dvd] at h1 h2 ⊢
    exact Nat.lcm_dvd h1 h2

end L61

namespace L61

open Finset

theorem gcd_sum (q Z s : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ s / (Nat.lcm q d) ≤
      (1 / q) * ((q.divisors.card : ℝ) ^ (s + 1) * (1 + Real.log Z) ^ (2 ^ s)) := by
  have hmom := L62.moment Z s
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ∀ d ∈ Icc 1 Z, (d.divisors.card : ℝ) ^ s / (Nat.lcm q d) ≤
      (1 / q) * ∑ g ∈ q.divisors,
        (if g ∣ d then (g : ℝ) * ((d.divisors.card : ℝ) ^ s / d) else 0) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hlpos : (0 : ℝ) < (Nat.lcm q d : ℕ) := by exact_mod_cast Nat.lcm_pos hq hd1
    have key : ((Nat.lcm q d : ℕ) : ℝ) * (Nat.gcd q d : ℕ) = q * d := by
      have := Nat.gcd_mul_lcm q d
      rw [mul_comm] at this
      exact_mod_cast this
    rw [← Finset.sum_filter]
    have hg_mem : Nat.gcd q d ∈ q.divisors.filter (· ∣ d) := by
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_left q d, by omega⟩, Nat.gcd_dvd_right q d⟩
    have hsingle : ((Nat.gcd q d : ℕ) : ℝ) * ((d.divisors.card : ℝ) ^ s / d) ≤
        ∑ g ∈ q.divisors.filter (· ∣ d), (g : ℝ) * ((d.divisors.card : ℝ) ^ s / d) :=
      Finset.single_le_sum (f := fun g : ℕ => (g : ℝ) * ((d.divisors.card : ℝ) ^ s / d))
        (fun g _ => by positivity) hg_mem
    have heq : (d.divisors.card : ℝ) ^ s / (Nat.lcm q d : ℕ) =
        (1 / q) * (((Nat.gcd q d : ℕ) : ℝ) * ((d.divisors.card : ℝ) ^ s / d)) := by
      rw [div_eq_iff hlpos.ne']
      calc (d.divisors.card : ℝ) ^ s
          = (d.divisors.card : ℝ) ^ s * ((((Nat.lcm q d : ℕ) : ℝ) * (Nat.gcd q d : ℕ)) / (q * d)) := by
            rw [key, div_self (by positivity), mul_one]
        _ = 1 / q * (((Nat.gcd q d : ℕ) : ℝ) * ((d.divisors.card : ℝ) ^ s / d)) * (Nat.lcm q d : ℕ) := by
            field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsingle (by positivity)
  have hinner : ∀ g ∈ q.divisors, ∑ d ∈ Icc 1 Z,
      (if g ∣ d then (g : ℝ) * ((d.divisors.card : ℝ) ^ s / d) else 0) ≤
        (q.divisors.card : ℝ) ^ s * (1 + Real.log Z) ^ (2 ^ s) := by
    intro g hg
    have hgq : g ∣ q := Nat.dvd_of_mem_divisors hg
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hgpos : (0 : ℝ) < g := by exact_mod_cast hg1
    rw [← Finset.sum_filter]
    have hsub : (Icc 1 Z).filter (g ∣ ·) ⊆ (Icc 1 Z).image (g * ·) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd1, hd2⟩, e, rfl⟩ := hd
      rw [Finset.mem_image]
      refine ⟨e, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos e with h | h
        · rw [h, mul_zero] at hd1; omega
        · exact h
      · have : e ≤ g * e := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hinj : Set.InjOn (g * ·) ((Icc 1 Z : Finset ℕ) : Set ℕ) := by
      intro e _ e' _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    calc ∑ d ∈ (Icc 1 Z).filter (g ∣ ·), (g : ℝ) * ((d.divisors.card : ℝ) ^ s / d)
        ≤ ∑ d ∈ (Icc 1 Z).image (g * ·), (g : ℝ) * ((d.divisors.card : ℝ) ^ s / d) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ e ∈ Icc 1 Z, (g : ℝ) * (((g * e).divisors.card : ℝ) ^ s / ((g * e : ℕ) : ℝ)) :=
          Finset.sum_image (f := fun d : ℕ => (g : ℝ) * ((d.divisors.card : ℝ) ^ s / d)) hinj
      _ ≤ ∑ e ∈ Icc 1 Z, (q.divisors.card : ℝ) ^ s * ((e.divisors.card : ℝ) ^ s / e) := by
          apply Finset.sum_le_sum
          intro e he
          have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
          have hepos : (0 : ℝ) < e := by exact_mod_cast he1
          have hτ : ((g * e).divisors.card : ℝ) ≤ (q.divisors.card : ℝ) * (e.divisors.card : ℝ) := by
            have h1 := card_divisors_mul_le g e
            have h2 : g.divisors.card ≤ q.divisors.card :=
              Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hgq)
            have h3 : (g * e).divisors.card ≤ q.divisors.card * e.divisors.card :=
              h1.trans (Nat.mul_le_mul_right _ h2)
            exact_mod_cast h3
          have hcast : ((g * e : ℕ) : ℝ) = (g : ℝ) * e := by push_cast; ring
          rw [hcast]
          calc (g : ℝ) * (((g * e).divisors.card : ℝ) ^ s / ((g : ℝ) * e))
              = ((g * e).divisors.card : ℝ) ^ s / e := by field_simp
            _ ≤ ((q.divisors.card : ℝ) * (e.divisors.card : ℝ)) ^ s / e := by
                apply div_le_div_of_nonneg_right _ hepos.le
                exact pow_le_pow_left₀ (by positivity) hτ s
            _ = (q.divisors.card : ℝ) ^ s * ((e.divisors.card : ℝ) ^ s / e) := by
                rw [mul_pow]; ring
      _ = (q.divisors.card : ℝ) ^ s * ∑ e ∈ Icc 1 Z, (e.divisors.card : ℝ) ^ s / e := by
          rw [Finset.mul_sum]
      _ ≤ (q.divisors.card : ℝ) ^ s * (1 + Real.log Z) ^ (2 ^ s) :=
          mul_le_mul_of_nonneg_left hmom (by positivity)
  calc ∑ d ∈ Icc 1 Z, (d.divisors.card : ℝ) ^ s / (Nat.lcm q d)
      ≤ ∑ d ∈ Icc 1 Z, (1 / q) * ∑ g ∈ q.divisors,
          (if g ∣ d then (g : ℝ) * ((d.divisors.card : ℝ) ^ s / d) else 0) :=
        Finset.sum_le_sum h1
    _ = (1 / q) * ∑ g ∈ q.divisors, ∑ d ∈ Icc 1 Z,
          (if g ∣ d then (g : ℝ) * ((d.divisors.card : ℝ) ^ s / d) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / q) * ∑ g ∈ q.divisors, (q.divisors.card : ℝ) ^ s * (1 + Real.log Z) ^ (2 ^ s) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
    _ = (1 / q) * ((q.divisors.card : ℝ) ^ (s + 1) * (1 + Real.log Z) ^ (2 ^ s)) := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_succ]; ring

theorem sum_S_bound (x y : ℝ) (q : ℕ) (a c : ℤ) (w Z t j : ℕ) (hw : 2 ≤ w) (hZ : Z = w ^ 2)
    (ht : 1 ≤ t) (hq : 1 ≤ q) (hqZ : ((q * Z : ℕ) : ℝ) ≤ y) (m : ℕ → ℕ)
    (hm : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
      1 ≤ m n ∧ m n ≤ w ^ t)
    (hmd : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
      ∀ d : ℕ, d ∣ m n ↔ (d : ℤ) ∣ (n : ℤ) - c) :
    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
        ((m n).divisors.card : ℝ) ^ j ≤
      2 ^ (t * j) * (2 * y) *
        ((1 / q) * ((q.divisors.card : ℝ) ^ (t * j + 1) * (1 + Real.log Z) ^ (2 ^ (t * j)))) := by
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)]) with hS
  have hZ1 : 1 ≤ Z := by rw [hZ]; nlinarith
  -- pointwise bound
  have hpt : ∀ n ∈ S, ((m n).divisors.card : ℝ) ^ j ≤
      2 ^ (t * j) * ∑ d ∈ Icc 1 Z, (if d ∣ m n then (d.divisors.card : ℝ) ^ (t * j) else 0) := by
    intro n hn
    obtain ⟨hm1, hm2⟩ := hm n hn
    have hm0 : m n ≠ 0 := by omega
    have hD := tau_le w Z hw hZ (m n) t hm1 ht hm2
    have hne : ((m n).divisors.filter (· ≤ Z)).Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hm0⟩, hZ1⟩⟩
    obtain ⟨d₀, hd₀, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun d => d.divisors.card)
    have hMw : Mw Z (m n) = d₀.divisors.card := hsup
    have hfilt : (m n).divisors.filter (· ≤ Z) = (Icc 1 Z).filter (· ∣ m n) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), h3⟩, h1⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨⟨h2, hm0⟩, h3⟩
    calc ((m n).divisors.card : ℝ) ^ j ≤ (((2 * Mw Z (m n)) ^ t : ℕ) : ℝ) ^ j := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast hD
      _ = 2 ^ (t * j) * (d₀.divisors.card : ℝ) ^ (t * j) := by
          rw [hMw]; push_cast; rw [← pow_mul, mul_pow]
      _ ≤ 2 ^ (t * j) * ∑ d ∈ (m n).divisors.filter (· ≤ Z), (d.divisors.card : ℝ) ^ (t * j) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.single_le_sum (f := fun d : ℕ => (d.divisors.card : ℝ) ^ (t * j))
            (fun _ _ => by positivity) hd₀
      _ = 2 ^ (t * j) * ∑ d ∈ Icc 1 Z, (if d ∣ m n then (d.divisors.card : ℝ) ^ (t * j) else 0) := by
          rw [hfilt, Finset.sum_filter]
  have hcount : ∀ d ∈ Icc 1 Z, ∑ n ∈ S, (if d ∣ m n then (d.divisors.card : ℝ) ^ (t * j) else 0) ≤
      (d.divisors.card : ℝ) ^ (t * j) * (2 * y / (Nat.lcm q d)) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hfeq : S.filter (fun n => d ∣ m n) = S.filter (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - c) := by
      apply Finset.filter_congr
      intro n hn
      exact hmd n hn d
    rw [hfeq]
    apply count_ap x y q d a c hq hd1
    refine le_trans ?_ hqZ
    exact_mod_cast Nat.mul_le_mul_left q hd2
  calc ∑ n ∈ S, ((m n).divisors.card : ℝ) ^ j
      ≤ ∑ n ∈ S, 2 ^ (t * j) * ∑ d ∈ Icc 1 Z,
          (if d ∣ m n then (d.divisors.card : ℝ) ^ (t * j) else 0) := Finset.sum_le_sum hpt
    _ = 2 ^ (t * j) * ∑ d ∈ Icc 1 Z, ∑ n ∈ S,
          (if d ∣ m n then (d.divisors.card : ℝ) ^ (t * j) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 ^ (t * j) * ∑ d ∈ Icc 1 Z, (d.divisors.card : ℝ) ^ (t * j) * (2 * y / (Nat.lcm q d)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcount) (by positivity)
    _ = 2 ^ (t * j) * (2 * y) * ∑ d ∈ Icc 1 Z, (d.divisors.card : ℝ) ^ (t * j) / (Nat.lcm q d) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring
    _ ≤ 2 ^ (t * j) * (2 * y) *
        ((1 / q) * ((q.divisors.card : ℝ) ^ (t * j + 1) * (1 + Real.log Z) ^ (2 ^ (t * j)))) := by
        have hy : 0 ≤ y := by
          have : (0 : ℝ) ≤ ((q * Z : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        exact mul_le_mul_of_nonneg_left (gcd_sum q Z (t * j) hq) (by positivity)

end L61

open LichtmanLargeModuli L61 in
theorem solution :
    ∀ (a : ℤ) (C ε : ℝ), 0 < C → 0 < ε →
      ∃ E K x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) (y : ℝ) (b : ℤ),
        1 ≤ q → Int.gcd a q = 1 → |(b : ℝ)| < x - y → (q : ℝ) * x ^ ε ≤ y → y ≤ x →
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
            tauR n ^ C * tauR (((n : ℤ) - b).natAbs) ^ C ≤ K * (y / q) * (tauR q * Real.log x) ^ E := by
  intro a C ε hC hε
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌈C⌉₊ := ⟨_, rfl⟩
  have hCk : C ≤ k := by rw [hkdef]; exact Nat.le_ceil C
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = ⌈4 / ε⌉₊ + 1 := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by omega
  have hεt : 4 ≤ ε * t := by
    have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (t : ℝ) = ⌈4 / ε⌉₊ + 1 := by rw [htdef]; push_cast; ring
    have h3 : 4 / ε ≤ t := by rw [h2]; linarith
    rw [div_le_iff₀ hε] at h3; linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = t * (2 * k) := ⟨_, rfl⟩
  obtain ⟨E', hE'def⟩ : ∃ E' : ℕ, E' = s + 1 + 2 ^ s := ⟨_, rfl⟩
  refine ⟨(E' : ℝ), 2 ^ (s + 2) * (1 + ε) ^ (2 ^ s),
    max (max ((16 : ℝ) ^ (1 / ε)) ((2 : ℝ) ^ (t + 1))) (Real.exp 1), ?_⟩
  intro x hx q y b hq hgcd hb hqy hyx
  have hx16 : (16 : ℝ) ^ (1 / ε) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2t : (2 : ℝ) ^ (t + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hxe
  -- the scale w
  have hxε4 : 4 ≤ x ^ (ε / 2) := by
    have h1 : ((16 : ℝ) ^ (1 / ε)) ^ (ε / 2) ≤ x ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hx16 (by positivity)
    have h2 : ((16 : ℝ) ^ (1 / ε)) ^ (ε / 2) = 4 := by
      rw [← Real.rpow_mul (by norm_num)]
      have : 1 / ε * (ε / 2) = (2 : ℝ)⁻¹ := by field_simp
      rw [this, show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = ⌊x ^ (ε / 2)⌋₊ := ⟨_, rfl⟩
  have hw4 : 4 ≤ w := by rw [hwdef]; exact Nat.le_floor (by push_cast; linarith)
  have hw2 : 2 ≤ w := by omega
  have hwle : (w : ℝ) ≤ x ^ (ε / 2) := by rw [hwdef]; exact Nat.floor_le (by positivity)
  have hwge : x ^ (ε / 2) / 2 ≤ (w : ℝ) := by
    have := Nat.lt_floor_add_one (x ^ (ε / 2))
    rw [← hwdef] at this
    linarith
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ, Z = w ^ 2 := ⟨_, rfl⟩
  have hZle : (Z : ℝ) ≤ x ^ ε := by
    rw [hZdef]; push_cast
    calc (w : ℝ) ^ 2 ≤ (x ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hwle 2
      _ = x ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hZ1 : 1 ≤ Z := by rw [hZdef]; nlinarith
  have hqZ : ((q * Z : ℕ) : ℝ) ≤ y := by
    push_cast
    calc (q : ℝ) * Z ≤ q * x ^ ε := mul_le_mul_of_nonneg_left hZle (by positivity)
      _ ≤ y := hqy
  have hwt : 2 * x ≤ (w : ℝ) ^ t := by
    have h1 : (x ^ (ε / 2) / 2) ^ t ≤ (w : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hwge t
    have h2 : (x ^ (ε / 2) / 2) ^ t = x ^ (ε / 2 * t) / 2 ^ t := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (ε / 2)), ← Real.rpow_mul hx0.le]
    have h3 : x ^ (2 : ℝ) ≤ x ^ (ε / 2 * t) := Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
    have h4 : x ^ (2 : ℝ) = x * x := by rw [Real.rpow_two]; ring
    have h5 : (2 : ℝ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
    have h6 : 2 * x * 2 ^ t ≤ x * x := by
      have : 2 * 2 ^ t * x ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
      linarith
    have h7 : 2 * x ≤ x ^ (ε / 2 * t) / 2 ^ t := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * x * 2 ^ t ≤ x * x := h6
        _ = x ^ (2 : ℝ) := h4.symm
        _ ≤ x ^ (ε / 2 * t) := h3
    linarith
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)]) with hS
  have hmemS : ∀ n ∈ S, 1 ≤ n ∧ x - y ≤ n ∧ (n : ℝ) ≤ x := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.1.1, hn.2.1, (Nat.le_floor_iff hx0.le).mp hn.1.2⟩
  have hbabs := abs_nonneg (b : ℝ)
  have hble := le_abs_self (b : ℝ)
  have hbge := neg_abs_le (b : ℝ)
  -- the second function
  have hm2 : ∀ n ∈ S, 1 ≤ ((n : ℤ) - b).natAbs ∧ (((n : ℤ) - b).natAbs : ℝ) ≤ 2 * x := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hmemS n hn
    have hpos : (0 : ℤ) < (n : ℤ) - b := by
      have : ((0 : ℤ) : ℝ) < (((n : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hZ : ((((n : ℤ) - b).natAbs : ℕ) : ℤ) = (n : ℤ) - b := Int.natAbs_of_nonneg hpos.le
    have hR : ((((n : ℤ) - b).natAbs : ℕ) : ℝ) = (n : ℝ) - b := by
      rw [← Int.cast_natCast, hZ]; push_cast; ring
    refine ⟨by omega, ?_⟩
    rw [hR]; linarith
  have hS1 := sum_S_bound x y q a 0 w Z t (2 * k) hw2 hZdef ht1 hq hqZ id
    (fun n hn => by
      obtain ⟨h1, -, h3⟩ := hmemS n hn
      refine ⟨h1, ?_⟩
      have : (n : ℝ) ≤ (w : ℝ) ^ t := by linarith
      exact_mod_cast this)
    (fun n _ d => by simp only [id, sub_zero]; exact Int.natCast_dvd_natCast.symm)
  have hS2 := sum_S_bound x y q a b w Z t (2 * k) hw2 hZdef ht1 hq hqZ
    (fun n => ((n : ℤ) - b).natAbs)
    (fun n hn => by
      obtain ⟨h1, h2⟩ := hm2 n hn
      refine ⟨h1, ?_⟩
      have : ((((n : ℤ) - b).natAbs : ℕ) : ℝ) ≤ (w : ℝ) ^ t := by linarith
      exact_mod_cast this)
    (fun n _ d => Int.natCast_dvd.symm)
  -- pointwise AM-GM
  have hpt : ∀ n ∈ S, tauR n ^ C * tauR (((n : ℤ) - b).natAbs) ^ C ≤
      ((id n).divisors.card : ℝ) ^ (2 * k) + ((((n : ℤ) - b).natAbs).divisors.card : ℝ) ^ (2 * k) := by
    intro n hn
    have hn1 := (hmemS n hn).1
    have hm1 := (hm2 n hn).1
    have hA : (1 : ℝ) ≤ tauR n := by
      unfold tauR
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hB : (1 : ℝ) ≤ tauR (((n : ℤ) - b).natAbs) := by
      unfold tauR
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    set A := tauR n with hAdef
    set B := tauR (((n : ℤ) - b).natAbs) with hBdef
    have h1 : A ^ C ≤ A ^ k := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hA hCk
    have h2 : B ^ C ≤ B ^ k := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hB hCk
    have hAk : 0 ≤ A ^ k := by positivity
    have hBk : 0 ≤ B ^ k := by positivity
    have h3 : A ^ C * B ^ C ≤ A ^ k * B ^ k :=
      mul_le_mul h1 h2 (by positivity) hAk
    have h4 : A ^ k * B ^ k ≤ (A ^ k) ^ 2 + (B ^ k) ^ 2 := by
      nlinarith [sq_nonneg (A ^ k - B ^ k), mul_nonneg hAk hBk]
    have e1 : (A ^ k) ^ 2 = ((id n).divisors.card : ℝ) ^ (2 * k) := by
      rw [hAdef]; unfold tauR; rw [← pow_mul, mul_comm]; rfl
    have e2 : (B ^ k) ^ 2 = ((((n : ℤ) - b).natAbs).divisors.card : ℝ) ^ (2 * k) := by
      rw [hBdef]; unfold tauR; rw [← pow_mul, mul_comm]
    linarith
  have hsum : ∑ n ∈ S, tauR n ^ C * tauR (((n : ℤ) - b).natAbs) ^ C ≤
      2 * (2 ^ (t * (2 * k)) * (2 * y) *
        ((1 / q) * ((q.divisors.card : ℝ) ^ (t * (2 * k) + 1) *
          (1 + Real.log Z) ^ (2 ^ (t * (2 * k)))))) := by
    calc ∑ n ∈ S, tauR n ^ C * tauR (((n : ℤ) - b).natAbs) ^ C
        ≤ ∑ n ∈ S, (((id n).divisors.card : ℝ) ^ (2 * k) +
            ((((n : ℤ) - b).natAbs).divisors.card : ℝ) ^ (2 * k)) := Finset.sum_le_sum hpt
      _ = ∑ n ∈ S, ((id n).divisors.card : ℝ) ^ (2 * k) +
            ∑ n ∈ S, ((((n : ℤ) - b).natAbs).divisors.card : ℝ) ^ (2 * k) := Finset.sum_add_distrib
      _ ≤ _ := by linarith [hS1, hS2]
  rw [← hsdef] at hsum
  refine hsum.trans ?_
  -- final numerics
  have hτq : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hlogZ0 : 0 ≤ Real.log Z := Real.log_nonneg (by exact_mod_cast hZ1)
  have hlogZ : Real.log Z ≤ ε * Real.log x := by
    have hZpos : (0 : ℝ) < Z := by exact_mod_cast hZ1
    calc Real.log Z ≤ Real.log (x ^ ε) := Real.log_le_log hZpos hZle
      _ = ε * Real.log x := Real.log_rpow hx0 ε
  have hL : 1 + Real.log Z ≤ (1 + ε) * Real.log x := by nlinarith
  have hE1 : s + 1 ≤ E' := by rw [hE'def]; exact Nat.le_add_right _ _
  have hE2 : 2 ^ s ≤ E' := by rw [hE'def]; exact Nat.le_add_left _ _
  have hτE : (q.divisors.card : ℝ) ^ (s + 1) ≤ (q.divisors.card : ℝ) ^ E' := pow_le_pow_right₀ hτq hE1
  have hLE : (1 + Real.log Z) ^ (2 ^ s) ≤ (1 + ε) ^ (2 ^ s) * Real.log x ^ E' := by
    calc (1 + Real.log Z) ^ (2 ^ s) ≤ ((1 + ε) * Real.log x) ^ (2 ^ s) :=
          pow_le_pow_left₀ (by linarith) hL _
      _ = (1 + ε) ^ (2 ^ s) * Real.log x ^ (2 ^ s) := mul_pow _ _ _
      _ ≤ (1 + ε) ^ (2 ^ s) * Real.log x ^ E' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlx hE2) (by positivity)
  have hy0 : 0 ≤ y := le_trans (by positivity) hqy
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.rpow_natCast, mul_pow]
  unfold tauR
  have hprod : (q.divisors.card : ℝ) ^ (s + 1) * (1 + Real.log Z) ^ (2 ^ s) ≤
      (q.divisors.card : ℝ) ^ E' * ((1 + ε) ^ (2 ^ s) * Real.log x ^ E') :=
    mul_le_mul hτE hLE (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  calc 2 * (2 ^ s * (2 * y) * (1 / (q : ℝ) * ((q.divisors.card : ℝ) ^ (s + 1) *
          (1 + Real.log Z) ^ (2 ^ s))))
      = (2 ^ (s + 2) * (y / q)) * ((q.divisors.card : ℝ) ^ (s + 1) * (1 + Real.log Z) ^ (2 ^ s)) := by
        rw [pow_add]; ring
    _ ≤ (2 ^ (s + 2) * (y / q)) * ((q.divisors.card : ℝ) ^ E' * ((1 + ε) ^ (2 ^ s) * Real.log x ^ E')) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 ^ (s + 2) * (1 + ε) ^ (2 ^ s) * (y / q) * ((q.divisors.card : ℝ) ^ E' * Real.log x ^ E') := by
        ring
