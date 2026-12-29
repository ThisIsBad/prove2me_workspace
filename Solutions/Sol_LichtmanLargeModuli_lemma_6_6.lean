import Mathlib
import Definitions.Def_LichtmanLargeModuli

open LichtmanLargeModuli

namespace L66

open Finset

theorem exists_mod_inj (S L X : ℕ) (hX : 1 ≤ X) (hL : (L + 1) * X ^ (4 * S ^ 2) < 2 ^ L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p ≤ X) (hcard : P.card ≤ 2 * S) :
    ∃ ℓ ∈ Finset.Icc 1 L, Set.InjOn (· % ℓ) (P : Set ℕ) := by
  classical
  set D : ℕ := ∏ p ∈ P, ∏ p' ∈ P.erase p, ((p - p') + (p' - p)) with hD
  have hDpos : 0 < D := by
    apply Finset.prod_pos
    intro p hp
    apply Finset.prod_pos
    intro p' hp'
    have := Finset.ne_of_mem_erase hp'
    omega
  have hDle : D ≤ X ^ (4 * S ^ 2) := by
    have h1 : D ≤ ∏ p ∈ P, X ^ P.card := by
      apply Finset.prod_le_prod'
      intro p hp
      calc ∏ p' ∈ P.erase p, ((p - p') + (p' - p)) ≤ X ^ (P.erase p).card := by
            apply Finset.prod_le_pow_card
            intro p' hp'
            have h1 := hP p hp
            have h2 := hP p' (Finset.mem_of_mem_erase hp')
            omega
        _ ≤ X ^ P.card := Nat.pow_le_pow_right hX (Finset.card_le_card (Finset.erase_subset _ _))
    rw [Finset.prod_const, ← pow_mul] at h1
    refine h1.trans (Nat.pow_le_pow_right hX ?_)
    have : P.card * P.card ≤ (2 * S) * (2 * S) := Nat.mul_le_mul hcard hcard
    nlinarith
  have hlcm : D < Nat.lcmUpto L := by
    have h2 := Chebyshev.two_pow_le_mul_lcmUpto L
    have h3 : (L + 1) * D < (L + 1) * Nat.lcmUpto L := by
      calc (L + 1) * D ≤ (L + 1) * X ^ (4 * S ^ 2) := Nat.mul_le_mul_left _ hDle
        _ < 2 ^ L := hL
        _ ≤ _ := h2
    exact Nat.lt_of_mul_lt_mul_left h3
  have hndvd : ¬ Nat.lcmUpto L ∣ D := fun h => absurd (Nat.le_of_dvd hDpos h) (by omega)
  have : ∃ ℓ ∈ Finset.Icc 1 L, ¬ ℓ ∣ D := by
    by_contra hcon
    push Not at hcon
    exact hndvd (Finset.lcm_dvd (fun b hb => by simpa using hcon b hb))
  obtain ⟨ℓ, hℓ, hℓD⟩ := this
  refine ⟨ℓ, hℓ, ?_⟩
  intro p hp p' hp' heq
  by_contra hne
  apply hℓD
  have hmem : p' ∈ P.erase p := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hp'⟩
  have hfac : ((p - p') + (p' - p)) ∣ D :=
    (Finset.dvd_prod_of_mem (fun p' => ((p - p') + (p' - p))) hmem).trans
      (Finset.dvd_prod_of_mem (fun p => ∏ p' ∈ P.erase p, ((p - p') + (p' - p))) hp)
  refine dvd_trans ?_ hfac
  simp only at heq
  have e1 : (p - p') % ℓ = 0 := Nat.sub_mod_eq_zero_of_mod_eq heq
  have e2 : (p' - p) % ℓ = 0 := Nat.sub_mod_eq_zero_of_mod_eq heq.symm
  exact dvd_add (Nat.dvd_of_mod_eq_zero e1) (Nat.dvd_of_mod_eq_zero e2)

end L66

namespace L66

theorem core (S L X : ℕ) (hX : 1 ≤ X) (hL : (L + 1) * X ^ (4 * S ^ 2) < 2 ^ L) (N : Finset (ℕ × ℕ))
    (hN : ∀ p ∈ N, 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ X ∧ p.2 ≤ X ∧ Nat.Coprime p.1 p.2 ∧
      p.1.primeFactors.card ≤ S ∧ p.2.primeFactors.card ≤ S) :
    ∃ (J : ℕ) (f : ℕ × ℕ → Fin J), J ≤ (L + 1) ^ (S + 1) ∧
      ∀ p ∈ N, ∀ p' ∈ N, f p = f p' → Nat.Coprime p.1 p'.2 ∧ Nat.Coprime p'.1 p.2 := by
  classical
  let P : ℕ × ℕ → Finset ℕ := fun n => n.1.primeFactors ∪ n.2.primeFactors
  have hex : ∀ n ∈ N, ∃ ℓ ∈ Finset.Icc 1 L, Set.InjOn (· % ℓ) (P n : Set ℕ) := by
    intro n hn
    obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := hN n hn
    apply exists_mod_inj S L X hX hL
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Nat.le_of_dvd h1 (Nat.dvd_of_mem_primeFactors hp)).trans h3
      · exact (Nat.le_of_dvd h2 (Nat.dvd_of_mem_primeFactors hp)).trans h4
    · exact (Finset.card_union_le _ _).trans (by omega)
  let ℓf : ℕ × ℕ → ℕ := fun n =>
    if h : ∃ ℓ ∈ Finset.Icc 1 L, Set.InjOn (· % ℓ) (P n : Set ℕ) then Classical.choose h else 0
  have hℓ : ∀ n ∈ N, ℓf n ∈ Finset.Icc 1 L ∧ Set.InjOn (· % ℓf n) (P n : Set ℕ) := by
    intro n hn
    have h := hex n hn
    simp only [ℓf, dif_pos h]
    exact Classical.choose_spec h
  let lst : ℕ × ℕ → List ℕ := fun n => n.1.primeFactors.toList
  let raw : ℕ × ℕ → Fin S → ℕ := fun n i =>
    if (i : ℕ) < (lst n).length then (lst n).getD i 0 % ℓf n else ℓf n
  have hraw_le : ∀ n ∈ N, ∀ i, raw n i ≤ L := by
    intro n hn i
    have hl := Finset.mem_Icc.mp (hℓ n hn).1
    simp only [raw]
    split_ifs
    · exact (Nat.mod_lt _ (by omega)).le.trans hl.2
    · exact hl.2
  -- the key separation property
  have sep : ∀ n ∈ N, ∀ n' ∈ N, ℓf n = ℓf n' → (∀ i, raw n i = raw n' i) →
      ∀ p, p.Prime → p ∣ n.1 → p ∣ n'.2 → False := by
    intro n hn n' hn' hℓeq hraweq p hp hpn hpn'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hN n hn
    obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hN n' hn'
    have hlpos : 1 ≤ ℓf n := (Finset.mem_Icc.mp (hℓ n hn).1).1
    have hpmem : p ∈ lst n := by
      simp only [lst, Finset.mem_toList]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
    obtain ⟨i, hi, hil⟩ := List.getElem_of_mem hpmem
    have hlen : (lst n).length ≤ S := by simp only [lst, Finset.length_toList]; exact h6
    have hiS : i < S := lt_of_lt_of_le hi hlen
    have hr1 : raw n ⟨i, hiS⟩ = p % ℓf n := by
      simp only [raw, if_pos hi]
      rw [List.getD_eq_getElem _ _ hi, hil]
    have hr2 := hraweq ⟨i, hiS⟩
    rw [hr1] at hr2
    have hlt : p % ℓf n < ℓf n := Nat.mod_lt _ (by omega)
    have hi' : i < (lst n').length := by
      by_contra hc
      have : raw n' ⟨i, hiS⟩ = ℓf n' := by simp only [raw]; rw [if_neg hc]
      omega
    have hr3 : raw n' ⟨i, hiS⟩ = (lst n')[i] % ℓf n' := by
      simp only [raw, if_pos hi']
      rw [List.getD_eq_getElem _ _ hi']
    set q := (lst n')[i] with hq
    have hqmem : q ∈ n'.1.primeFactors := Finset.mem_toList.mp (List.getElem_mem hi')
    have hqP : q ∈ P n' := Finset.mem_union_left _ hqmem
    have hpP : p ∈ P n' := Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpn', by omega⟩)
    have hqp : q = p := by
      apply (hℓ n' hn').2 hqP hpP
      simp only
      rw [← hr3, ← hr2, hℓeq]
    have hpd1 : p ∣ n'.1 := hqp ▸ Nat.dvd_of_mem_primeFactors hqmem
    have hg := Nat.dvd_gcd hpd1 hpn'
    rw [Nat.Coprime.gcd_eq_one h5'] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  let T := Fin (L + 1) × (Fin S → Fin (L + 1))
  let v : ℕ × ℕ → T := fun n => (⟨min (ℓf n) L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
    fun i => ⟨min (raw n i) L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  refine ⟨Fintype.card T, fun n => Fintype.equivFin T (v n), ?_, ?_⟩
  · simp [T, Fintype.card_prod, Fintype.card_fin, pow_succ, mul_comm]
  · intro n hn n' hn' hf
    have hv : v n = v n' := (Fintype.equivFin T).injective hf
    have hℓeq : ℓf n = ℓf n' := by
      have h := congrArg (fun t => ((t.1 : Fin (L + 1)) : ℕ)) hv
      simp only [v] at h
      have a1 := (Finset.mem_Icc.mp (hℓ n hn).1).2
      have a2 := (Finset.mem_Icc.mp (hℓ n' hn').1).2
      omega
    have hraweq : ∀ i, raw n i = raw n' i := by
      intro i
      have h := congrArg (fun t => ((t.2 i : Fin (L + 1)) : ℕ)) hv
      simp only [v] at h
      have a1 := hraw_le n hn i
      have a2 := hraw_le n' hn' i
      omega
    constructor
    · exact Nat.coprime_of_dvd (fun p hp h1 h2 => sep n hn n' hn' hℓeq hraweq p hp h1 h2)
    · exact Nat.coprime_of_dvd (fun p hp h1 h2 =>
        sep n' hn' n hn hℓeq.symm (fun i => (hraweq i).symm) p hp h1 h2)

end L66

namespace L66

theorem two_mul_add_one_lt (M : ℕ) (hM : 3 ≤ M) : 2 * M + 1 < 2 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end L66


namespace L66

theorem realA (E₁' E₂' u lx s b : ℝ) (hE₁' : 1 ≤ E₁') (hE₂' : 1 ≤ E₂') (hu : 1 ≤ u) (hulx : u ≤ lx)
    (hs0 : 0 ≤ s) (hs : s ≤ 2 * E₂' * u ^ 3) (hb0 : 0 ≤ b) (hb : b ≤ 4 * E₁' * lx) :
    8 * s ^ 2 * b + 7 ≤ 135 * E₁' * E₂' ^ 2 * lx ^ 7 := by
  have hlx1 : 1 ≤ lx := hu.trans hulx
  have hS2 : s ^ 2 ≤ (2 * E₂' * u ^ 3) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have hSb : s ^ 2 * b ≤ (2 * E₂' * u ^ 3) ^ 2 * (4 * E₁' * lx) :=
    mul_le_mul hS2 hb hb0 (by positivity)
  have hu6 : u ^ 6 ≤ lx ^ 6 := pow_le_pow_left₀ (by linarith) hulx 6
  have hlx7 : 1 ≤ lx ^ 7 := one_le_pow₀ hlx1
  have hE22 : 1 ≤ E₂' ^ 2 := one_le_pow₀ hE₂'
  have hE12 : 1 ≤ E₁' * E₂' ^ 2 := one_le_mul_of_one_le_of_one_le hE₁' hE22
  have key : (2 * E₂' * u ^ 3) ^ 2 * (4 * E₁' * lx) = 16 * (E₁' * E₂' ^ 2) * (u ^ 6 * lx) := by ring
  have hu6lx : u ^ 6 * lx ≤ lx ^ 7 := by
    calc u ^ 6 * lx ≤ lx ^ 6 * lx := mul_le_mul_of_nonneg_right hu6 (by linarith)
      _ = lx ^ 7 := by ring
  have h16 : 16 * (E₁' * E₂' ^ 2) * (u ^ 6 * lx) ≤ 16 * (E₁' * E₂' ^ 2) * lx ^ 7 :=
    mul_le_mul_of_nonneg_left hu6lx (by linarith)
  have h7 : 7 * 1 ≤ 7 * ((E₁' * E₂' ^ 2) * lx ^ 7) := by
    have := one_le_mul_of_one_le_of_one_le hE12 hlx7
    linarith
  have e : 135 * E₁' * E₂' ^ 2 * lx ^ 7 = 128 * ((E₁' * E₂' ^ 2) * lx ^ 7) + 7 * ((E₁' * E₂' ^ 2) * lx ^ 7) := by ring
  have e2 : 16 * (E₁' * E₂' ^ 2) * lx ^ 7 = 16 * ((E₁' * E₂' ^ 2) * lx ^ 7) := by ring
  have hpos : 0 ≤ (E₁' * E₂' ^ 2) * lx ^ 7 := by positivity
  linarith

theorem realB (E₂' u s c lL : ℝ) (hE₂' : 1 ≤ E₂') (hu : 1 ≤ u) (hs : s ≤ 2 * E₂' * u ^ 3)
    (hc : 0 ≤ c) (hlL0 : 0 ≤ lL) (hlL : lL ≤ c + 7 * u) :
    (s + 1) * lL ≤ 3 * E₂' * (c + 7) * u ^ 4 := by
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
  have hEu : 1 ≤ E₂' * u ^ 3 := one_le_mul_of_one_le_of_one_le hE₂' hu3
  have h1 : s + 1 ≤ 3 * E₂' * u ^ 3 := by linarith
  have h2 : c + 7 * u ≤ (c + 7) * u := by
    have : c * 1 ≤ c * u := mul_le_mul_of_nonneg_left hu hc
    linarith
  calc (s + 1) * lL ≤ (3 * E₂' * u ^ 3) * ((c + 7) * u) :=
        mul_le_mul h1 (hlL.trans h2) hlL0 (by positivity)
    _ = 3 * E₂' * (c + 7) * u ^ 4 := by ring

end L66

open L66 in
theorem solution :
    ∀ E₁ E₂ : ℝ, ∃ E₃ K x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ N : Finset (ℕ × ℕ),
      (∀ p ∈ N, 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℝ) ≤ x ^ E₁ ∧ (p.2 : ℝ) ≤ x ^ E₁ ∧ Nat.Coprime p.1 p.2 ∧
        (p.1.primeFactors.card : ℝ) ≤ E₂ * Real.log (Real.log x) ^ 3 ∧
        (p.2.primeFactors.card : ℝ) ≤ E₂ * Real.log (Real.log x) ^ 3) →
      ∃ (J : ℕ) (f : ℕ × ℕ → Fin J), (J : ℝ) ≤ K * Real.exp (E₃ * Real.log (Real.log x) ^ 4) ∧
        ∀ p ∈ N, ∀ p' ∈ N, f p = f p' → Nat.Coprime p.1 p'.2 ∧ Nat.Coprime p'.1 p.2 := by
  intro E₁ E₂
  obtain ⟨E₁', hE₁'def⟩ : ∃ E : ℝ, E = max E₁ 1 := ⟨_, rfl⟩
  obtain ⟨E₂', hE₂'def⟩ : ∃ E : ℝ, E = max E₂ 1 := ⟨_, rfl⟩
  have hE₁' : 1 ≤ E₁' := hE₁'def ▸ le_max_right _ _
  have hE₂' : 1 ≤ E₂' := hE₂'def ▸ le_max_right _ _
  have hE₁le : E₁ ≤ E₁' := hE₁'def ▸ le_max_left _ _
  have hE₂le : E₂ ≤ E₂' := hE₂'def ▸ le_max_left _ _
  obtain ⟨C₁, hC₁def⟩ : ∃ C : ℝ, C = 135 * E₁' * E₂' ^ 2 := ⟨_, rfl⟩
  have hC₁ : 1 ≤ C₁ := by
    have : 1 ≤ E₂' ^ 2 := one_le_pow₀ hE₂'
    have : 1 ≤ E₁' * E₂' ^ 2 := one_le_mul_of_one_le_of_one_le hE₁' this
    rw [hC₁def]; linarith
  have hlogC₁ : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  refine ⟨3 * E₂' * (Real.log C₁ + 7), 1, Real.exp (Real.exp 1), ?_⟩
  intro x hx N hN
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (Real.exp_pos 1).le) hx
  obtain ⟨lx, hlxdef⟩ : ∃ l : ℝ, l = Real.log x := ⟨_, rfl⟩
  rw [← hlxdef] at hN ⊢
  have hlx : Real.exp 1 ≤ lx := by
    rw [hlxdef, ← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hx
  have hlx1 : 1 ≤ lx := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlx
  obtain ⟨u, hudef⟩ : ∃ v : ℝ, v = Real.log lx := ⟨_, rfl⟩
  rw [← hudef] at hN ⊢
  have hu : 1 ≤ u := by
    rw [hudef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hlx
  have hulx : u ≤ lx := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < lx); rw [hudef]; linarith
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ, S = ⌈E₂' * u ^ 3⌉₊ := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ, X = ⌊x ^ E₁⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = Nat.log 2 X + 1 := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = 4 * S ^ 2 * b + 3 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = 2 * M := ⟨_, rfl⟩
  have hX : 1 ≤ X := by omega
  have hL : (L + 1) * X ^ (4 * S ^ 2) < 2 ^ L := by
    have hXb : X < 2 ^ b := by rw [hbdef]; exact Nat.lt_pow_succ_log_self (by norm_num) X
    have h2M : 2 * M + 1 < 2 ^ M := two_mul_add_one_lt M (by omega)
    have hpow : X ^ (4 * S ^ 2) ≤ 2 ^ M := by
      calc X ^ (4 * S ^ 2) ≤ (2 ^ b) ^ (4 * S ^ 2) := Nat.pow_le_pow_left hXb.le _
        _ = 2 ^ (b * (4 * S ^ 2)) := by rw [← pow_mul]
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by rw [hMdef]; exact le_add_right (le_of_eq (by ring)))
    calc (L + 1) * X ^ (4 * S ^ 2) ≤ (L + 1) * 2 ^ M := Nat.mul_le_mul_left _ hpow
      _ < 2 ^ M * 2 ^ M := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ L := by rw [← pow_add]; congr 1; omega
  have hN' : ∀ p ∈ N, 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ X ∧ p.2 ≤ X ∧ Nat.Coprime p.1 p.2 ∧
      p.1.primeFactors.card ≤ S ∧ p.2.primeFactors.card ≤ S := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hN p hp
    have hE : E₂ * u ^ 3 ≤ E₂' * u ^ 3 :=
      mul_le_mul_of_nonneg_right hE₂le (by positivity)
    have hc : E₂' * u ^ 3 ≤ (S : ℝ) := by rw [hSdef]; exact Nat.le_ceil _
    refine ⟨h1, h2, ?_, ?_, h5, ?_, ?_⟩
    · have := Nat.le_floor h3; omega
    · have := Nat.le_floor h4; omega
    · exact_mod_cast (h6.trans hE).trans hc
    · exact_mod_cast (h7.trans hE).trans hc
  obtain ⟨J, f, hJ, hf⟩ := core S L X hX hL N hN'
  refine ⟨J, f, ?_, hf⟩
  -- the real bound
  have hJ' : (J : ℝ) ≤ ((L : ℝ) + 1) ^ (S + 1) := by exact_mod_cast hJ
  have hS : (S : ℝ) ≤ 2 * E₂' * u ^ 3 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ E₂' * u ^ 3)
    have h2 : 1 ≤ E₂' * u ^ 3 := one_le_mul_of_one_le_of_one_le hE₂' hu3
    rw [← hSdef] at h1; linarith
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hxE : (1 : ℝ) ≤ x ^ E₁' := Real.one_le_rpow hx1 (by linarith)
  have hXr : (X : ℝ) ≤ 2 * x ^ E₁' := by
    have h1 : (X : ℝ) = (⌊x ^ E₁⌋₊ : ℝ) + 1 := by rw [hXdef]; push_cast; ring
    have h2 : (⌊x ^ E₁⌋₊ : ℝ) ≤ x ^ E₁ := Nat.floor_le (Real.rpow_nonneg hx0.le _)
    have h3 : x ^ E₁ ≤ x ^ E₁' := Real.rpow_le_rpow_of_exponent_le hx1 hE₁le
    linarith
  have hlogX : Real.log X ≤ Real.log 2 + E₁' * lx := by
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
    calc Real.log X ≤ Real.log (2 * x ^ E₁') := Real.log_le_log hXpos hXr
      _ = Real.log 2 + E₁' * lx := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0, hlxdef]
  have hb : (b : ℝ) ≤ 4 * E₁' * lx := by
    have hk : 2 ^ (Nat.log 2 X) ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hk' : ((2 : ℝ) ^ (Nat.log 2 X)) ≤ (X : ℝ) := by exact_mod_cast hk
    have hk2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log 2 + E₁' * lx := by
      rw [← Real.log_pow]
      exact (Real.log_le_log (by positivity) hk').trans hlogX
    have hl2 := Real.log_two_gt_d9
    have hk3 : (Nat.log 2 X : ℝ) ≤ 1 + 2 * E₁' * lx := by
      by_contra hcon
      push Not at hcon
      have h1 : (1 + 2 * E₁' * lx) * Real.log 2 < (Nat.log 2 X : ℝ) * Real.log 2 :=
        mul_lt_mul_of_pos_right hcon (by linarith)
      have hpos : 0 < E₁' * lx := by positivity
      have h3 : 0 < E₁' * lx * (2 * Real.log 2 - 1) := mul_pos hpos (by linarith)
      have h4 : (1 + 2 * E₁' * lx) * Real.log 2 = Real.log 2 + E₁' * lx +
          E₁' * lx * (2 * Real.log 2 - 1) := by ring
      linarith
    have : (b : ℝ) = (Nat.log 2 X : ℝ) + 1 := by rw [hbdef]; push_cast; ring
    have : 1 ≤ E₁' * lx := one_le_mul_of_one_le_of_one_le hE₁' hlx1
    linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hLr : (L : ℝ) + 1 = 8 * (S : ℝ) ^ 2 * b + 7 := by
    rw [hLdef, hMdef]; push_cast; ring
  have hL1 : (L : ℝ) + 1 ≤ C₁ * lx ^ 7 := by
    rw [hLr, hC₁def]; exact realA E₁' E₂' u lx S b hE₁' hE₂' hu hulx hS0 hS hb0 hb
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hlogL : Real.log ((L : ℝ) + 1) ≤ Real.log C₁ + 7 * u := by
    calc Real.log ((L : ℝ) + 1) ≤ Real.log (C₁ * lx ^ 7) := Real.log_le_log hLpos hL1
      _ = Real.log C₁ + 7 * u := by
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, hudef]; push_cast; ring
  have hlogL0 : 0 ≤ Real.log ((L : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hexp : ((L : ℝ) + 1) ^ (S + 1) = Real.exp (((S : ℝ) + 1) * Real.log ((L : ℝ) + 1)) := by
    rw [← Real.exp_log (pow_pos hLpos (S + 1)), Real.log_pow]; push_cast; ring_nf
  have hprod := realB E₂' u S (Real.log C₁) (Real.log ((L : ℝ) + 1)) hE₂' hu hS hlogC₁ hlogL0 hlogL
  calc (J : ℝ) ≤ ((L : ℝ) + 1) ^ (S + 1) := hJ'
    _ = Real.exp (((S : ℝ) + 1) * Real.log ((L : ℝ) + 1)) := hexp
    _ ≤ Real.exp (3 * E₂' * (Real.log C₁ + 7) * u ^ 4) := Real.exp_le_exp.mpr hprod
    _ = 1 * Real.exp (3 * E₂' * (Real.log C₁ + 7) * u ^ 4) := by ring
