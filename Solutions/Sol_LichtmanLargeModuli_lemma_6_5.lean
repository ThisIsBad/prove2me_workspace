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

namespace L65

open Finset

theorem two_pow_card_le_tau (q : ℕ) (hq : q ≠ 0) : 2 ^ q.primeFactors.card ≤ q.divisors.card := by
  rw [Nat.card_divisors hq, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have : 1 ≤ q.factorization p := by
    have := Nat.prime_of_mem_primeFactors hp
    exact (Nat.Prime.dvd_iff_one_le_factorization this hq).mp (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- if no square `m^2 ∣ q` has `m^3 > z`, the `z`-smooth part is at most `z^{ω(q)}`. -/
theorem smooth_le (q : ℕ) (hq : q ≠ 0) (z : ℝ) (hz : 1 ≤ z)
    (hsq : ∀ m : ℕ, m ^ 2 ∣ q → (m : ℝ) ^ 3 ≤ z) :
    ((LichtmanLargeModuli.smoothPart q z : ℕ) : ℝ) ≤ z ^ q.primeFactors.card := by
  have hfac : ∀ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z),
      ((p ^ q.factorization p : ℕ) : ℝ) ≤ z := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.1
    set v := q.factorization p with hv
    by_cases hv1 : v ≤ 1
    · have : ((p ^ v : ℕ) : ℝ) ≤ (p : ℝ) := by
        have : p ^ v ≤ p ^ 1 := Nat.pow_le_pow_right hpp.pos hv1
        rw [pow_one] at this; exact_mod_cast this
      linarith [hp.2]
    · push Not at hv1
      have hdvd : (p ^ (v / 2)) ^ 2 ∣ q := by
        rw [← pow_mul]
        exact (Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd q p)
      have h1 := hsq _ hdvd
      have h2 : p ^ v ≤ (p ^ (v / 2)) ^ 3 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right hpp.pos (by omega)
      have h3 : ((p ^ v : ℕ) : ℝ) ≤ ((p ^ (v / 2) : ℕ) : ℝ) ^ 3 := by exact_mod_cast h2
      linarith
  unfold LichtmanLargeModuli.smoothPart
  rw [Nat.cast_prod]
  calc ∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), ((p ^ q.factorization p : ℕ) : ℝ)
      ≤ ∏ _p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), z :=
        Finset.prod_le_prod (fun _ _ => by positivity) hfac
    _ = z ^ (q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)).card := Finset.prod_const _
    _ ≤ z ^ q.primeFactors.card := pow_le_pow_right₀ hz (Finset.card_filter_le _ _)

theorem square_sum (X h : ℕ) (M₀ : ℝ) (hM₀ : 0 < M₀) :
    ∑ q ∈ (Icc 1 X).filter (fun q => ∃ m ∈ Icc 1 X, M₀ < m ∧ m ^ 2 ∣ q),
        (q.divisors.card : ℝ) ^ h / q ≤
      (1 / M₀) * ((1 + Real.log X) ^ (2 ^ (2 * h)) * (1 + Real.log X) ^ (2 ^ h)) := by
  classical
  set P := ((Icc 1 X).filter (fun m : ℕ => M₀ < m)) ×ˢ Icc 1 X with hP
  have hsub : (Icc 1 X).filter (fun q => ∃ m ∈ Icc 1 X, M₀ < m ∧ m ^ 2 ∣ q) ⊆
      P.image (fun pe : ℕ × ℕ => pe.1 ^ 2 * pe.2) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hq1, hq2⟩, m, hm, hmM, e, he⟩ := hq
    rw [Finset.mem_image]
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · rw [h0, mul_zero] at he; omega
      · exact h0
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    refine ⟨(m, e), ?_, he.symm⟩
    rw [hP, Finset.mem_product, Finset.mem_filter]
    refine ⟨⟨hm, hmM⟩, Finset.mem_Icc.mpr ⟨he0, ?_⟩⟩
    have : e ≤ m ^ 2 * e := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hf0 : ∀ q : ℕ, 0 ≤ (q.divisors.card : ℝ) ^ h / q := fun q => by positivity
  calc ∑ q ∈ (Icc 1 X).filter (fun q => ∃ m ∈ Icc 1 X, M₀ < m ∧ m ^ 2 ∣ q),
        (q.divisors.card : ℝ) ^ h / q
      ≤ ∑ q ∈ P.image (fun pe : ℕ × ℕ => pe.1 ^ 2 * pe.2), (q.divisors.card : ℝ) ^ h / q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hf0 q)
    _ ≤ ∑ pe ∈ P, ((pe.1 ^ 2 * pe.2).divisors.card : ℝ) ^ h / ((pe.1 ^ 2 * pe.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (fun q _ => hf0 q)
    _ ≤ ∑ pe ∈ P, (1 / M₀) * (((pe.1.divisors.card : ℝ) ^ (2 * h) / pe.1) *
          ((pe.2.divisors.card : ℝ) ^ h / pe.2)) := by
        apply Finset.sum_le_sum
        intro pe hpe
        rw [hP, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at hpe
        obtain ⟨⟨⟨hm1, -⟩, hmM⟩, he1, -⟩ := hpe
        have hmpos : (0 : ℝ) < pe.1 := by exact_mod_cast hm1
        have hepos : (0 : ℝ) < pe.2 := by exact_mod_cast he1
        have hτ : ((pe.1 ^ 2 * pe.2).divisors.card : ℝ) ≤
            (pe.1.divisors.card : ℝ) ^ 2 * (pe.2.divisors.card : ℝ) := by
          have h1 := L61.card_divisors_mul_le (pe.1 ^ 2) pe.2
          have h2 := L61.card_divisors_mul_le pe.1 pe.1
          rw [← sq] at h2
          have h3 : (pe.1 ^ 2 * pe.2).divisors.card ≤ pe.1.divisors.card ^ 2 * pe.2.divisors.card := by
            calc (pe.1 ^ 2 * pe.2).divisors.card ≤ (pe.1 ^ 2).divisors.card * pe.2.divisors.card := h1
              _ ≤ (pe.1.divisors.card * pe.1.divisors.card) * pe.2.divisors.card :=
                  Nat.mul_le_mul_right _ h2
              _ = pe.1.divisors.card ^ 2 * pe.2.divisors.card := by ring
          exact_mod_cast h3
        have hcast : ((pe.1 ^ 2 * pe.2 : ℕ) : ℝ) = (pe.1 : ℝ) * pe.1 * pe.2 := by push_cast; ring
        rw [hcast]
        have hmM' : 1 / (pe.1 : ℝ) ≤ 1 / M₀ := one_div_le_one_div_of_le hM₀ hmM.le
        calc ((pe.1 ^ 2 * pe.2).divisors.card : ℝ) ^ h / ((pe.1 : ℝ) * pe.1 * pe.2)
            ≤ ((pe.1.divisors.card : ℝ) ^ 2 * (pe.2.divisors.card : ℝ)) ^ h /
                ((pe.1 : ℝ) * pe.1 * pe.2) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact pow_le_pow_left₀ (by positivity) hτ h
          _ = (1 / (pe.1 : ℝ)) * (((pe.1.divisors.card : ℝ) ^ (2 * h) / pe.1) *
                ((pe.2.divisors.card : ℝ) ^ h / pe.2)) := by
              rw [mul_pow, ← pow_mul]; field_simp
          _ ≤ (1 / M₀) * (((pe.1.divisors.card : ℝ) ^ (2 * h) / pe.1) *
                ((pe.2.divisors.card : ℝ) ^ h / pe.2)) :=
              mul_le_mul_of_nonneg_right hmM' (by positivity)
    _ = (1 / M₀) * ((∑ m ∈ (Icc 1 X).filter (fun m : ℕ => M₀ < m),
          (m.divisors.card : ℝ) ^ (2 * h) / m) * ∑ e ∈ Icc 1 X, (e.divisors.card : ℝ) ^ h / e) := by
        rw [← Finset.mul_sum, hP, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (1 / M₀) * ((1 + Real.log X) ^ (2 ^ (2 * h)) * (1 + Real.log X) ^ (2 ^ h)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul _ (L62.moment X h) (Finset.sum_nonneg (fun _ _ => by positivity))
          (by have := Real.log_natCast_nonneg X; positivity)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)).trans (L62.moment X (2 * h))

theorem big_tau_sum (X h k₀ : ℕ) :
    ∑ q ∈ (Icc 1 X).filter (fun q => 2 ^ k₀ ≤ q.divisors.card), (q.divisors.card : ℝ) ^ h / q ≤
      (1 / 2 ^ k₀) * (1 + Real.log X) ^ (2 ^ (h + 1)) := by
  calc ∑ q ∈ (Icc 1 X).filter (fun q => 2 ^ k₀ ≤ q.divisors.card), (q.divisors.card : ℝ) ^ h / q
      ≤ ∑ q ∈ (Icc 1 X).filter (fun q => 2 ^ k₀ ≤ q.divisors.card),
          (1 / 2 ^ k₀) * ((q.divisors.card : ℝ) ^ (h + 1) / q) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [Finset.mem_filter] at hq
        have h2 : (2 : ℝ) ^ k₀ ≤ (q.divisors.card : ℝ) := by exact_mod_cast hq.2
        have hpos : (0 : ℝ) < 2 ^ k₀ := by positivity
        rw [pow_succ]
        have hq0 : (0 : ℝ) ≤ (q.divisors.card : ℝ) ^ h / q := by positivity
        calc (q.divisors.card : ℝ) ^ h / q = (1 / 2 ^ k₀) * (((q.divisors.card : ℝ) ^ h / q) * 2 ^ k₀) := by
              field_simp
          _ ≤ (1 / 2 ^ k₀) * (((q.divisors.card : ℝ) ^ h / q) * (q.divisors.card : ℝ)) := by gcongr
          _ = (1 / 2 ^ k₀) * ((q.divisors.card : ℝ) ^ h * (q.divisors.card : ℝ) / q) := by ring
    _ ≤ ∑ q ∈ Icc 1 X, (1 / 2 ^ k₀) * ((q.divisors.card : ℝ) ^ (h + 1) / q) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (1 / 2 ^ k₀) * ∑ q ∈ Icc 1 X, (q.divisors.card : ℝ) ^ (h + 1) / q := by rw [Finset.mul_sum]
    _ ≤ (1 / 2 ^ k₀) * (1 + Real.log X) ^ (2 ^ (h + 1)) :=
        mul_le_mul_of_nonneg_left (L62.moment X (h + 1)) (by positivity)

end L65

namespace L65

theorem asymp (N : ℕ) (x : ℝ) (hx : Real.exp (Real.exp (360 * ((N : ℝ) + 1))) ≤ x) :
    Real.log x ^ N ≤ 2 ^ ⌈Real.log (Real.log x) ^ 2⌉₊ ∧
    Real.log x ^ N ≤ (x ^ (1 / Real.log (Real.log x) ^ 3)) ^ ((1 : ℝ) / 3) := by
  have hY : 0 < 360 * ((N : ℝ) + 1) := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlx : Real.exp (360 * ((N : ℝ) + 1)) ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (by positivity) hx
  have hlx0 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlx
  obtain ⟨ll, hlldef⟩ : ∃ l : ℝ, l = Real.log (Real.log x) := ⟨_, rfl⟩
  rw [← hlldef]
  have hll : 360 * ((N : ℝ) + 1) ≤ ll := by
    rw [hlldef, ← Real.log_exp (360 * ((N : ℝ) + 1))]; exact Real.log_le_log (Real.exp_pos _) hlx
  have hll0 : 0 < ll := lt_of_lt_of_le hY hll
  have hexpll : Real.exp ll = Real.log x := by rw [hlldef]; exact Real.exp_log hlx0
  have hpowN : Real.log x ^ N = Real.exp (N * ll) := by rw [← hexpll, ← Real.exp_nat_mul]
  constructor
  · have h1 : (2 : ℝ) ^ (ll ^ 2) ≤ (2 : ℝ) ^ ((⌈ll ^ 2⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h1
    have h2 : (2 : ℝ) ^ (ll ^ 2) = Real.exp (Real.log 2 * ll ^ 2) := Real.rpow_def_of_pos (by norm_num) _
    have hl2 := Real.log_two_gt_d9
    have h3 : (N : ℝ) ≤ ll * Real.log 2 := by nlinarith
    have h4 : (N : ℝ) * ll ≤ Real.log 2 * ll ^ 2 := by nlinarith
    rw [hpowN]
    calc Real.exp (N * ll) ≤ Real.exp (Real.log 2 * ll ^ 2) := Real.exp_le_exp.mpr h4
      _ = (2 : ℝ) ^ (ll ^ 2) := h2.symm
      _ ≤ _ := h1
  · have h1 : (x ^ (1 / ll ^ 3)) ^ ((1 : ℝ) / 3) = Real.exp (Real.log x / (3 * ll ^ 3)) := by
      rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]; congr 1; field_simp
    rw [h1, hpowN]
    apply Real.exp_le_exp.mpr
    have h5 : ll ^ 5 / 120 ≤ Real.exp ll := by
      have := Real.pow_div_factorial_le_exp ll hll0.le 5
      norm_num [Nat.factorial] at this; linarith
    rw [le_div_iff₀ (by positivity)]
    have : (N : ℝ) * ll * (3 * ll ^ 3) ≤ ll ^ 5 / 120 := by
      have h6 : 360 * (N : ℝ) ≤ ll := by linarith
      have hll4 : 0 ≤ ll ^ 4 := by positivity
      have : (N : ℝ) * ll * (3 * ll ^ 3) = 3 * N * ll ^ 4 := by ring
      rw [this]
      have : ll ^ 5 / 120 = ll * ll ^ 4 / 120 := by ring
      rw [this]
      nlinarith
    linarith

theorem sum_tau_pow (N j : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, (b.divisors.card : ℝ) ^ j ≤ N * (1 + Real.log N) ^ (2 ^ j) := by
  calc ∑ b ∈ Finset.Icc 1 N, (b.divisors.card : ℝ) ^ j
      ≤ ∑ b ∈ Finset.Icc 1 N, (N : ℝ) * ((b.divisors.card : ℝ) ^ j / b) := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
        have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
        have hy2' : (y : ℝ) ≤ N := by exact_mod_cast hy2
        have hτ : 0 ≤ (y.divisors.card : ℝ) ^ j := by positivity
        rw [mul_div_assoc', le_div_iff₀ (by linarith), mul_comm (N : ℝ)]
        exact mul_le_mul_of_nonneg_left hy2' hτ
    _ = (N : ℝ) * ∑ b ∈ Finset.Icc 1 N, (b.divisors.card : ℝ) ^ j / b := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ j) :=
        mul_le_mul_of_nonneg_left (L62.moment N j) (by positivity)

theorem perq (x T L Lz qr phiinv : ℝ) (s j e₁ h : ℕ) (hx : 0 ≤ x) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hLz0 : 0 ≤ Lz) (hLz : Lz ≤ L) (hq : 0 < qr) (hphi : 0 ≤ phiinv) (hphi' : phiinv ≤ T / qr)
    (he₁ : e₁ = 2 ^ s + 2 ^ j) (hh : h = s + 1 + j) :
    T ^ j * (2 ^ s * (2 * x) * ((1 / qr) * (T ^ (s + 1) * Lz ^ (2 ^ s))) + phiinv * (x * L ^ (2 ^ j))) ≤
      x * (2 ^ (s + 1) + 1) * L ^ e₁ * (T ^ h / qr) := by
  subst he₁ hh
  have hT0 : 0 ≤ T := by linarith
  have h1 : Lz ^ (2 ^ s) ≤ L ^ (2 ^ s + 2 ^ j) :=
    (pow_le_pow_left₀ hLz0 hLz _).trans (pow_le_pow_right₀ hL (Nat.le_add_right _ _))
  have h2 : L ^ (2 ^ j) ≤ L ^ (2 ^ s + 2 ^ j) := pow_le_pow_right₀ hL (Nat.le_add_left _ _)
  have h3 : T ^ (j + 1) ≤ T ^ (s + 1 + j) := pow_le_pow_right₀ hT (by omega)
  obtain ⟨Le, hLe⟩ : ∃ v : ℝ, v = L ^ (2 ^ s + 2 ^ j) := ⟨_, rfl⟩
  rw [← hLe] at h1 h2 ⊢
  obtain ⟨Th, hTh⟩ : ∃ v : ℝ, v = T ^ (s + 1 + j) := ⟨_, rfl⟩
  rw [← hTh] at h3 ⊢
  have hThe : T ^ j * T ^ (s + 1) = Th := by rw [hTh, ← pow_add]; ring_nf
  have hTj1 : T ^ j * T = T ^ (j + 1) := by rw [pow_succ]
  have hLe0 : 0 ≤ Le := by rw [hLe]; positivity
  have hTh0 : 0 ≤ Th := by rw [hTh]; positivity
  have hA : T ^ j * (2 ^ s * (2 * x) * ((1 / qr) * (T ^ (s + 1) * Lz ^ (2 ^ s)))) =
      (2 ^ (s + 1) * x / qr) * ((T ^ j * T ^ (s + 1)) * Lz ^ (2 ^ s)) := by rw [pow_succ]; ring
  have hB : T ^ j * (phiinv * (x * L ^ (2 ^ j))) = (x * L ^ (2 ^ j)) * (T ^ j * phiinv) := by ring
  rw [mul_add, hA, hB, hThe]
  have hc1 : (2 ^ (s + 1) * x / qr) * (Th * Lz ^ (2 ^ s)) ≤ (2 ^ (s + 1) * x / qr) * (Th * Le) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hTh0) (by positivity)
  have hc2 : (x * L ^ (2 ^ j)) * (T ^ j * phiinv) ≤ (x * Le) * (Th / qr) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hx) _ (by positivity) (by positivity)
    calc T ^ j * phiinv ≤ T ^ j * (T / qr) := mul_le_mul_of_nonneg_left hphi' (by positivity)
      _ = T ^ (j + 1) / qr := by rw [← hTj1]; ring
      _ ≤ Th / qr := div_le_div_of_nonneg_right h3 hq.le
  have hfin : (2 ^ (s + 1) * x / qr) * (Th * Le) + (x * Le) * (Th / qr) =
      x * (2 ^ (s + 1) + 1) * Le * (Th / qr) := by ring
  linarith

theorem final_num2 (lx LX iM iK : ℝ) (h N e₂ : ℕ) (hlx : 1 ≤ lx) (hLX0 : 1 ≤ LX) (hLX : LX ≤ 3 * lx)
    (hiM0 : 0 ≤ iM) (hiK0 : 0 ≤ iK) (hiM : iM ≤ 1 / lx ^ N) (hiK : iK ≤ 1 / lx ^ N)
    (he₂ : e₂ = 2 ^ (2 * h) + 2 ^ h + 2 ^ (h + 1)) :
    iM * (LX ^ (2 ^ (2 * h)) * LX ^ (2 ^ h)) + iK * LX ^ (2 ^ (h + 1)) ≤
      2 * (1 / lx ^ N) * (3 * lx) ^ e₂ := by
  have h1 : LX ^ (2 ^ (2 * h)) * LX ^ (2 ^ h) ≤ (3 * lx) ^ e₂ := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hLX0 (by rw [he₂]; exact Nat.le_add_right _ _)).trans
      (pow_le_pow_left₀ (by linarith) hLX _)
  have h2 : LX ^ (2 ^ (h + 1)) ≤ (3 * lx) ^ e₂ :=
    (pow_le_pow_right₀ hLX0 (by rw [he₂]; exact Nat.le_add_left _ _)).trans
      (pow_le_pow_left₀ (by linarith) hLX _)
  have hP : 0 ≤ (3 * lx) ^ e₂ := by positivity
  have hI : 0 ≤ 1 / lx ^ N := by positivity
  have h3 : iM * (LX ^ (2 ^ (2 * h)) * LX ^ (2 ^ h)) ≤ (1 / lx ^ N) * (3 * lx) ^ e₂ :=
    mul_le_mul hiM h1 (by positivity) hI
  have h4 : iK * LX ^ (2 ^ (h + 1)) ≤ (1 / lx ^ N) * (3 * lx) ^ e₂ :=
    mul_le_mul hiK h2 (by positivity) hI
  linarith

theorem final_num (x lx A : ℝ) (s e₁ e₂ N A' : ℕ) (hx : 0 ≤ x) (hlx : 1 ≤ lx)
    (hN : N = e₁ + e₂ + A') (hA : A ≤ A') :
    x * (2 ^ (s + 1) + 1) * (1 + lx) ^ e₁ * (2 * (1 / lx ^ N) * (3 * lx) ^ e₂) ≤
      (((2 : ℝ) ^ (s + 1) + 1) * 2 ^ e₁ * 3 ^ e₂ * 2) * x / lx ^ A := by
  have hlx0 : 0 < lx := by linarith
  have hpow : lx ^ A ≤ lx ^ (A' : ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlx hA
  have hlxA : 0 < lx ^ A := Real.rpow_pos_of_pos hlx0 A
  have h1 : (1 + lx) ^ e₁ ≤ (2 * lx) ^ e₁ := pow_le_pow_left₀ (by linarith) (by linarith) e₁
  have hlxN : lx ^ N = lx ^ e₁ * lx ^ e₂ * lx ^ A' := by rw [hN, pow_add, pow_add]
  have hK : 0 ≤ ((2 : ℝ) ^ (s + 1) + 1) * 2 ^ e₁ * 3 ^ e₂ * 2 * x := by positivity
  calc x * (2 ^ (s + 1) + 1) * (1 + lx) ^ e₁ * (2 * (1 / lx ^ N) * (3 * lx) ^ e₂)
      ≤ x * (2 ^ (s + 1) + 1) * (2 * lx) ^ e₁ * (2 * (1 / lx ^ N) * (3 * lx) ^ e₂) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (((2 : ℝ) ^ (s + 1) + 1) * 2 ^ e₁ * 3 ^ e₂ * 2) * x / lx ^ (A' : ℕ) := by
        rw [hlxN, mul_pow, mul_pow]; field_simp
    _ ≤ (((2 : ℝ) ^ (s + 1) + 1) * 2 ^ e₁ * 3 ^ e₂ * 2) * x / lx ^ A :=
        div_le_div_of_nonneg_left hK hlxA hpow

end L65

set_option maxHeartbeats 1000000 in
open LichtmanLargeModuli L65 in
theorem solution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ a : ℤ, a ≠ 0 → ∀ A B₀ : ℝ, 0 < A →
        ∃ K x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ Q : ℝ, Q < x ^ (1 - ε) →
          ∀ γ c : ℕ → ℂ, DivBdd B₀ γ → DivBdd B₀ c →
            ‖∑ q ∈ dyad Q,
                if Int.gcd (q : ℤ) a = 1 ∧
                    x ^ (1 / Real.log (Real.log x)) ≤ (smoothPart q (x ^ (1 / Real.log (Real.log x) ^ 3)) : ℝ) then
                  c q * ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, γ b * ((Sn a q b : ℝ) : ℂ)
                else 0‖ ≤ K * x / Real.log x ^ A := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε _hε1 a _ha A B₀ hA
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = ⌈max B₀ 0⌉₊ := ⟨_, rfl⟩
  have hBj : B₀ ≤ j := (le_max_left _ _).trans (hjdef ▸ Nat.le_ceil _)
  obtain ⟨ε', hε'def⟩ : ∃ e : ℝ, e = ε / 2 := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; positivity
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = ⌈4 / ε'⌉₊ + 1 := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by omega
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = t * j := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : ℕ, h = s + 1 + j := ⟨_, rfl⟩
  obtain ⟨e₁, he₁def⟩ : ∃ e : ℕ, e = 2 ^ s + 2 ^ j := ⟨_, rfl⟩
  obtain ⟨e₂, he₂def⟩ : ∃ e : ℕ, e = 2 ^ (2 * h) + 2 ^ h + 2 ^ (h + 1) := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ n : ℕ, n = e₁ + e₂ + ⌈A⌉₊ := ⟨_, rfl⟩
  refine ⟨((2 : ℝ) ^ (s + 1) + 1) * 2 ^ e₁ * 3 ^ e₂ * 2,
    max (max ((16 : ℝ) ^ (1 / ε')) ((2 : ℝ) ^ (t + 1))) (Real.exp (Real.exp (360 * ((N : ℝ) + 1)))),
    ?_⟩
  intro x hx Q hQ γ c hγ hc
  have hx16 : (16 : ℝ) ^ (1 / ε') ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2t : (2 : ℝ) ^ (t + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxee : Real.exp (Real.exp (360 * ((N : ℝ) + 1))) ≤ x := le_trans (le_max_right _ _) hx
  have hee : Real.exp 1 ≤ Real.exp (Real.exp (360 * ((N : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    have := Real.add_one_le_exp (360 * ((N : ℝ) + 1))
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have hxe : Real.exp 1 ≤ x := le_trans hee hxee
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨hasy1, hasy2⟩ := asymp N x hxee
  -- the scale w and Z (as in Lemma 6.1, with ε')
  have hxε4 : 4 ≤ x ^ (ε' / 2) := by
    have h1 : ((16 : ℝ) ^ (1 / ε')) ^ (ε' / 2) ≤ x ^ (ε' / 2) :=
      Real.rpow_le_rpow (by positivity) hx16 (by positivity)
    have h2 : ((16 : ℝ) ^ (1 / ε')) ^ (ε' / 2) = 4 := by
      rw [← Real.rpow_mul (by norm_num)]
      have : 1 / ε' * (ε' / 2) = (2 : ℝ)⁻¹ := by field_simp
      rw [this, show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = ⌊x ^ (ε' / 2)⌋₊ := ⟨_, rfl⟩
  have hw4 : 4 ≤ w := by rw [hwdef]; exact Nat.le_floor (by push_cast; linarith)
  have hw2 : 2 ≤ w := by omega
  have hwle : (w : ℝ) ≤ x ^ (ε' / 2) := by rw [hwdef]; exact Nat.floor_le (by positivity)
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ, Z = w ^ 2 := ⟨_, rfl⟩
  have hZle : (Z : ℝ) ≤ x ^ ε' := by
    rw [hZdef]; push_cast
    calc (w : ℝ) ^ 2 ≤ (x ^ (ε' / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hwle 2
      _ = x ^ ε' := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hZ1 : 1 ≤ Z := by rw [hZdef]; nlinarith
  have hwt : 2 * x ≤ (w : ℝ) ^ t := by
    have hwge : x ^ (ε' / 2) / 2 ≤ (w : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ (ε' / 2))
      rw [← hwdef] at this
      linarith
    have hεt : 4 ≤ ε' * t := by
      have h1 : 4 / ε' ≤ (⌈4 / ε'⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (t : ℝ) = ⌈4 / ε'⌉₊ + 1 := by rw [htdef]; push_cast; ring
      have h3 : 4 / ε' ≤ t := by rw [h2]; linarith
      rw [div_le_iff₀ hε'] at h3; linarith
    have h1 : (x ^ (ε' / 2) / 2) ^ t ≤ (w : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hwge t
    have h2 : (x ^ (ε' / 2) / 2) ^ t = x ^ (ε' / 2 * t) / 2 ^ t := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (ε' / 2)), ← Real.rpow_mul hx0.le]
    have h3 : x ^ (2 : ℝ) ≤ x ^ (ε' / 2 * t) := Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
    have h4 : x ^ (2 : ℝ) = x * x := by rw [Real.rpow_two]; ring
    have h5 : (2 : ℝ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
    have h6 : 2 * x * 2 ^ t ≤ x * x := by
      have : 2 * 2 ^ t * x ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
      linarith
    have h7 : 2 * x ≤ x ^ (ε' / 2 * t) / 2 ^ t := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * x * 2 ^ t ≤ x * x := h6
        _ = x ^ (2 : ℝ) := h4.symm
        _ ≤ x ^ (ε' / 2 * t) := h3
    linarith
  -- q Z ≤ x for q ∈ dyad Q
  have hxε2 : 2 ≤ x ^ (ε / 2) := by
    have : x ^ (ε' / 2) ≤ x ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hε'def]; linarith)
    linarith
  have hqZ : ∀ q ∈ dyad Q, ((q * Z : ℕ) : ℝ) ≤ x := by
    intro q hq
    unfold dyad at hq
    rw [Finset.mem_Ioc] at hq
    have hQ0 : 0 ≤ 2 * Q := by
      by_contra hneg
      push Not at hneg
      have : ⌊2 * Q⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
      omega
    have hq2 : (q : ℝ) ≤ 2 * Q := (Nat.le_floor_iff hQ0).mp hq.2
    have hxsplit : x ^ (1 - ε) * x ^ (ε / 2) * x ^ (ε / 2) = x := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf; exact Real.rpow_one x
    have hZ' : (Z : ℝ) ≤ x ^ (ε / 2) := by rw [hε'def] at hZle; exact hZle
    push_cast
    have hpos : 0 < x ^ (ε / 2) := by positivity
    calc (q : ℝ) * Z ≤ (2 * x ^ (1 - ε)) * x ^ (ε / 2) :=
          mul_le_mul (by linarith) hZ' (by positivity) (by positivity)
      _ ≤ (x ^ (1 - ε) * x ^ (ε / 2)) * x ^ (ε / 2) := by
          have : 0 ≤ x ^ (1 - ε) := by positivity
          nlinarith
      _ = x := hxsplit
  -- divisor-bounded coefficients
  have hτpow : ∀ n : ℕ, 1 ≤ n → tauR n ^ B₀ ≤ (n.divisors.card : ℝ) ^ j := by
    intro n hn
    have h1 : (1 : ℝ) ≤ tauR n := by
      unfold tauR
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 hBj
  have hτ1 : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ (n.divisors.card : ℝ) := fun n hn => by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  -- the inner sum over b
  have hlogx0 : 0 ≤ Real.log x := by linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  have hflx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hT' : ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, (b.divisors.card : ℝ) ^ j ≤ x * (1 + Real.log x) ^ (2 ^ j) := by
    refine (sum_tau_pow ⌊x⌋₊ j).trans ?_
    have hlog : Real.log ⌊x⌋₊ ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) hflx
    have hl0 : 0 ≤ Real.log ⌊x⌋₊ := Real.log_natCast_nonneg _
    apply mul_le_mul hflx (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) hx0.le
  have hinner : ∀ q : ℕ, 1 ≤ q → ((q * Z : ℕ) : ℝ) ≤ x →
      ‖∑ b ∈ Finset.Icc 1 ⌊x⌋₊, γ b * ((Sn a q b : ℝ) : ℂ)‖ ≤
        2 ^ (t * j) * (2 * x) * ((1 / q) * ((q.divisors.card : ℝ) ^ (t * j + 1) *
          (1 + Real.log Z) ^ (2 ^ (t * j)))) + (1 / q.totient) * (x * (1 + Real.log x) ^ (2 ^ j)) := by
    intro q hq hqZ'
    have hS := L61.sum_S_bound x x q a 0 w Z t j hw2 hZdef ht1 hq hqZ' id
      (fun n hn => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        refine ⟨hn.1.1, ?_⟩
        have h1 : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hn.1.2
        have : (n : ℝ) ≤ (w : ℝ) ^ t := by linarith
        exact_mod_cast this)
      (fun n _ d => by simp only [id, sub_zero]; exact Int.natCast_dvd_natCast.symm)
    have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - x ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)]) =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)]) :=
      Finset.filter_congr (fun n _ => by simp)
    rw [hfilt] at hS
    have hφ : 0 ≤ (1 : ℝ) / q.totient := by positivity
    calc ‖∑ b ∈ Finset.Icc 1 ⌊x⌋₊, γ b * ((Sn a q b : ℝ) : ℂ)‖
        ≤ ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, ‖γ b * ((Sn a q b : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, ((if (b : ℤ) ≡ a [ZMOD (q : ℤ)] then (b.divisors.card : ℝ) ^ j else 0) +
            (1 / q.totient) * (b.divisors.card : ℝ) ^ j) := by
          apply Finset.sum_le_sum
          intro b hb
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hg : ‖γ b‖ ≤ (b.divisors.card : ℝ) ^ j := (hγ b).trans (hτpow b hb1)
          have hSn : |Sn a q b| ≤ (if (b : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 else 0) + 1 / q.totient := by
            unfold Sn
            split_ifs <;> (rw [abs_le]; constructor <;> linarith)
          have hτ0 : 0 ≤ (b.divisors.card : ℝ) ^ j := by positivity
          calc ‖γ b‖ * |Sn a q b| ≤ (b.divisors.card : ℝ) ^ j *
                ((if (b : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 else 0) + 1 / q.totient) :=
                mul_le_mul hg hSn (abs_nonneg _) hτ0
            _ = _ := by split_ifs <;> ring
      _ = ∑ b ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
            (b.divisors.card : ℝ) ^ j +
            (1 / q.totient) * ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, (b.divisors.card : ℝ) ^ j := by
          rw [Finset.sum_add_distrib, Finset.sum_filter, ← Finset.mul_sum]
      _ ≤ _ := add_le_add hS (mul_le_mul_of_nonneg_left hT' hφ)
  -- per-modulus bound
  obtain ⟨Cq, hCqdef⟩ : ∃ C : ℝ, C = x * (2 ^ (s + 1) + 1) * (1 + Real.log x) ^ e₁ := ⟨_, rfl⟩
  have hZx : (Z : ℝ) ≤ x := by
    have : x ^ ε' ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hε'def]; linarith)
    rw [Real.rpow_one] at this; linarith
  have hlogZ0 : 0 ≤ Real.log Z := Real.log_natCast_nonneg _
  have hlogZ : Real.log Z ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (show 0 < Z by omega)) hZx
  have key : ∀ q ∈ dyad Q, ‖c q * ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, γ b * ((Sn a q b : ℝ) : ℂ)‖ ≤
      Cq * ((q.divisors.card : ℝ) ^ h / q) := by
    intro q hq
    have hq1 : 1 ≤ q := by
      unfold dyad at hq; rw [Finset.mem_Ioc] at hq; omega
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
    have hc' : ‖c q‖ ≤ (q.divisors.card : ℝ) ^ j := (hc q).trans (hτpow q hq1)
    have hin := hinner q hq1 (hqZ q hq)
    have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hφ0 : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
    have hphi' : (1 : ℝ) / q.totient ≤ (q.divisors.card : ℝ) / q := by
      have h1 := L62.le_tau_mul_totient q (by omega)
      have h1' : (q : ℝ) ≤ (q.divisors.card : ℝ) * q.totient := by exact_mod_cast h1
      rw [div_le_div_iff₀ hφpos hqr]; linarith
    rw [norm_mul, hCqdef]
    rw [← hsdef] at hin
    calc ‖c q‖ * ‖∑ b ∈ Finset.Icc 1 ⌊x⌋₊, γ b * ((Sn a q b : ℝ) : ℂ)‖
        ≤ (q.divisors.card : ℝ) ^ j * (2 ^ s * (2 * x) * ((1 / q) * ((q.divisors.card : ℝ) ^ (s + 1) *
          (1 + Real.log Z) ^ (2 ^ s))) + (1 / q.totient) * (x * (1 + Real.log x) ^ (2 ^ j))) :=
          mul_le_mul hc' hin (norm_nonneg _) (by positivity)
      _ ≤ x * (2 ^ (s + 1) + 1) * (1 + Real.log x) ^ e₁ * ((q.divisors.card : ℝ) ^ h / q) :=
          perq x (q.divisors.card : ℝ) (1 + Real.log x) (1 + Real.log Z) (q : ℝ) (1 / (q.totient : ℝ))
            s j e₁ h hx0.le (hτ1 q hq1) (le_add_of_nonneg_right hlogx0) (add_nonneg zero_le_one hlogZ0)
            (add_le_add_right hlogZ 1) hqr hφ0 hphi' he₁def hhdef
  -- reduce to a sum over moduli with large smooth part
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun q : ℕ => if (Int.gcd (q : ℤ) a = 1 ∧
      x ^ (1 / Real.log (Real.log x)) ≤ (smoothPart q (x ^ (1 / Real.log (Real.log x) ^ 3)) : ℝ)) then
      Cq * ((q.divisors.card : ℝ) ^ h / q) else 0) ?_) ?_
  · intro q hq
    split_ifs with hcond
    · exact key q hq
    · simp
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  -- the parameters ll, z, M₀, k₀, X
  obtain ⟨ll, hlldef⟩ : ∃ l : ℝ, l = Real.log (Real.log x) := ⟨_, rfl⟩
  rw [← hlldef]
  rw [← hlldef] at hasy1 hasy2
  obtain ⟨lx, hlxdef⟩ : ∃ l : ℝ, l = Real.log x := ⟨_, rfl⟩
  have hll0 : 0 < ll := by
    rw [hlldef]; apply Real.log_pos
    have : (360 : ℝ) * ((N : ℝ) + 1) ≤ Real.exp (360 * ((N : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (360 * ((N : ℝ) + 1))]
    have h2 : Real.exp (360 * ((N : ℝ) + 1)) ≤ Real.log x := by
      rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (by positivity) hxee
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  clear hlldef
  obtain ⟨z, hzdef⟩ : ∃ v : ℝ, v = x ^ (1 / ll ^ 3) := ⟨_, rfl⟩
  rw [← hzdef]
  rw [← hzdef] at hasy2
  have hz1 : 1 ≤ z := by rw [hzdef]; exact Real.one_le_rpow hx1 (div_nonneg zero_le_one (pow_nonneg hll0.le 3))
  obtain ⟨M₀, hM₀def⟩ : ∃ v : ℝ, v = z ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  rw [← hM₀def] at hasy2
  have hM₀pos : 0 < M₀ := by rw [hM₀def]; exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hz1) _
  have hM₀cube : M₀ ^ 3 = z := by
    rw [hM₀def, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hz1)]; norm_num
  obtain ⟨k₀, hk₀def⟩ : ∃ k : ℕ, k = ⌈ll ^ 2⌉₊ := ⟨_, rfl⟩
  rw [← hk₀def] at hasy1
  obtain ⟨X, hXdef⟩ : ∃ n : ℕ, n = ⌊2 * Q⌋₊ := ⟨_, rfl⟩
  have hdyad : ∀ q ∈ dyad Q, 1 ≤ q ∧ q ≤ X := by
    intro q hq; unfold dyad at hq; rw [Finset.mem_Ioc] at hq
    exact ⟨(Nat.zero_le _).trans_lt hq.1, hXdef ▸ hq.2⟩
  have hx1' : 1 < x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  -- membership in the two exceptional sets
  have hmem : ∀ q ∈ (dyad Q).filter (fun q : ℕ => Int.gcd (q : ℤ) a = 1 ∧
      x ^ (1 / ll) ≤ (smoothPart q z : ℝ)),
      q ∈ (Finset.Icc 1 X).filter (fun q => ∃ m ∈ Finset.Icc 1 X, M₀ < m ∧ m ^ 2 ∣ q) ∪
        (Finset.Icc 1 X).filter (fun q => 2 ^ k₀ ≤ q.divisors.card) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqd, -, hsm⟩ := hq
    obtain ⟨hq1, hqX⟩ := hdyad q hqd
    rw [Finset.mem_union]
    by_cases hA : ∃ m ∈ Finset.Icc 1 X, M₀ < m ∧ m ^ 2 ∣ q
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqX⟩, hA⟩
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqX⟩, ?_⟩
      have hsq : ∀ m : ℕ, m ^ 2 ∣ q → (m : ℝ) ^ 3 ≤ z := by
        intro m hm
        have hm0 : m ≠ 0 := by
          rintro rfl
          rw [zero_pow two_ne_zero, zero_dvd_iff] at hm; exact (Nat.pos_iff_ne_zero.mp hq1) hm
        have hmq : m ≤ q := (Nat.le_self_pow two_ne_zero m).trans (Nat.le_of_dvd hq1 hm)
        have hmM : (m : ℝ) ≤ M₀ := by
          by_contra hlt
          push Not at hlt
          exact hA ⟨m, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0, hmq.trans hqX⟩, hlt, hm⟩
        rw [← hM₀cube]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmM 3
      have hsl := smooth_le q (Nat.pos_iff_ne_zero.mp hq1) z hz1 hsq
      have hzω : z ^ q.primeFactors.card = x ^ (1 / ll ^ 3 * (q.primeFactors.card : ℝ)) := by
        rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      have h1 : x ^ (1 / ll) ≤ x ^ (1 / ll ^ 3 * (q.primeFactors.card : ℝ)) := by
        rw [← hzω]; exact hsm.trans hsl
      rw [Real.rpow_le_rpow_left_iff hx1'] at h1
      have h2 : ll ^ 2 ≤ (q.primeFactors.card : ℝ) := by
        have hll' : ll ≠ 0 := hll0.ne'
        have e1 : (1 / ll) * ll ^ 3 = ll ^ 2 := by field_simp
        have e2 : (1 / ll ^ 3 * (q.primeFactors.card : ℝ)) * ll ^ 3 = q.primeFactors.card := by
          field_simp
        rw [← e1, ← e2]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hll0.le 3)
      have h3 : k₀ ≤ q.primeFactors.card := by rw [hk₀def]; exact Nat.ceil_le.mpr h2
      exact (Nat.pow_le_pow_right (by norm_num) h3).trans (two_pow_card_le_tau q (Nat.pos_iff_ne_zero.mp hq1))
  -- sum bound
  have hlx1 : 1 ≤ lx := by rw [hlxdef]; exact hlx
  have hXx : (X : ℝ) ≤ 2 * x := by
    rw [hXdef]
    by_cases hQ0 : 0 ≤ 2 * Q
    · have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le hQ0
      have h2 : x ^ (1 - ε) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      rw [Real.rpow_one] at h2
      linarith
    · push Not at hQ0
      rw [Nat.floor_of_nonpos hQ0.le]; push_cast; linarith
  have hLX0 : 1 ≤ 1 + Real.log X := by linarith [Real.log_natCast_nonneg X]
  have hLX : 1 + Real.log X ≤ 3 * lx := by
    rcases Nat.eq_zero_or_pos X with hX0 | hX0
    · rw [hX0]; simp; linarith
    · have h1 : Real.log X ≤ Real.log (2 * x) := Real.log_le_log (by exact_mod_cast hX0) hXx
      rw [Real.log_mul (by norm_num) hx0.ne'] at h1
      have := Real.log_two_lt_d9
      rw [← hlxdef] at h1
      linarith
  have hiM : 1 / M₀ ≤ 1 / lx ^ N := by
    rw [← hlxdef] at hasy2
    exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hlx1) N) hasy2
  have hiK : 1 / (2 : ℝ) ^ k₀ ≤ 1 / lx ^ N := by
    rw [← hlxdef] at hasy1
    exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hlx1) N) hasy1
  have hsumq : ∑ q ∈ (dyad Q).filter (fun q : ℕ => Int.gcd (q : ℤ) a = 1 ∧
      x ^ (1 / ll) ≤ (smoothPart q z : ℝ)), (q.divisors.card : ℝ) ^ h / q ≤
      2 * (1 / lx ^ N) * (3 * lx) ^ e₂ := by
    have hf0 : ∀ q : ℕ, 0 ≤ (q.divisors.card : ℝ) ^ h / q := fun q => by positivity
    calc ∑ q ∈ (dyad Q).filter (fun q : ℕ => Int.gcd (q : ℤ) a = 1 ∧
          x ^ (1 / ll) ≤ (smoothPart q z : ℝ)), (q.divisors.card : ℝ) ^ h / q
        ≤ ∑ q ∈ (Finset.Icc 1 X).filter (fun q => ∃ m ∈ Finset.Icc 1 X, M₀ < m ∧ m ^ 2 ∣ q) ∪
            (Finset.Icc 1 X).filter (fun q => 2 ^ k₀ ≤ q.divisors.card),
            (q.divisors.card : ℝ) ^ h / q :=
          Finset.sum_le_sum_of_subset_of_nonneg hmem (fun q _ _ => hf0 q)
      _ ≤ ∑ q ∈ (Finset.Icc 1 X).filter (fun q => ∃ m ∈ Finset.Icc 1 X, M₀ < m ∧ m ^ 2 ∣ q),
            (q.divisors.card : ℝ) ^ h / q +
          ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 ^ k₀ ≤ q.divisors.card),
            (q.divisors.card : ℝ) ^ h / q := by
          rw [← Finset.sum_union_inter]
          have : 0 ≤ ∑ q ∈ (Finset.Icc 1 X).filter (fun q => ∃ m ∈ Finset.Icc 1 X, M₀ < m ∧ m ^ 2 ∣ q) ∩
            (Finset.Icc 1 X).filter (fun q => 2 ^ k₀ ≤ q.divisors.card),
            (q.divisors.card : ℝ) ^ h / q := Finset.sum_nonneg (fun q _ => hf0 q)
          linarith
      _ ≤ (1 / M₀) * ((1 + Real.log X) ^ (2 ^ (2 * h)) * (1 + Real.log X) ^ (2 ^ h)) +
          (1 / 2 ^ k₀) * (1 + Real.log X) ^ (2 ^ (h + 1)) :=
          add_le_add (square_sum X h M₀ hM₀pos) (big_tau_sum X h k₀)
      _ ≤ 2 * (1 / lx ^ N) * (3 * lx) ^ e₂ :=
          final_num2 lx (1 + Real.log X) (1 / M₀) (1 / 2 ^ k₀) h N e₂ hlx1 hLX0 hLX
            (one_div_nonneg.mpr hM₀pos.le) (one_div_nonneg.mpr (pow_nonneg zero_le_two _)) hiM hiK he₂def
  have hCq0 : 0 ≤ Cq := by
    rw [hCqdef]
    exact mul_nonneg (mul_nonneg hx0.le (by positivity)) (pow_nonneg (add_nonneg zero_le_one hlogx0) _)
  calc Cq * ∑ q ∈ (dyad Q).filter (fun q : ℕ => Int.gcd (q : ℤ) a = 1 ∧
          x ^ (1 / ll) ≤ (smoothPart q z : ℝ)), (q.divisors.card : ℝ) ^ h / q
      ≤ Cq * (2 * (1 / lx ^ N) * (3 * lx) ^ e₂) := mul_le_mul_of_nonneg_left hsumq hCq0
    _ ≤ _ := by
        rw [hCqdef, ← hlxdef]
        exact final_num x lx A s e₁ e₂ N ⌈A⌉₊ hx0.le hlx1 hNdef (Nat.le_ceil A)
