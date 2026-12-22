import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_QuadExt_Main_Sources
import Definitions.Def_QuadExt_Main_Closeness
import Definitions.Def_QuadExt_Main_SeededExt

open QuadExt.Main

namespace L61

lemma v_add_self {σ : Type*} (v : σ → ZMod 2) : v + v = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v i) with h | h <;> rw [h] <;> decide

lemma char2_eq {σ : Type*} (a s : σ → ZMod 2) (h : a + s = 0) : a = s := by
  calc a = a + s + s := by rw [add_assoc, v_add_self, add_zero]
    _ = s := by rw [h, zero_add]

lemma map_toReal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (p : PMF α) (f : α → β)
    (b : β) : (p.map f b).toReal = ∑ a, if f a = b then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : f a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro a _
    split_ifs
    · exact PMF.apply_ne_top p a
    · simp

lemma exp_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (p : PMF α) (f : α → β)
    (w : β → ℝ) : ∑ b, (p.map f b).toReal * w b = ∑ a, (p a).toReal * w (f a) := by
  simp_rw [map_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

lemma unifJ (s : ℕ) (c : Fin s → ZMod 2) :
    ((PMF.uniformOfFintype (Fin s → ZMod 2)) c).toReal = 1 / 2 ^ s := by
  simp [PMF.uniformOfFintype_apply, ZMod.card]

lemma src_apply {s n : ℕ} (G : (Fin s → ZMod 2) → (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    ((source G) y).toReal = ((Finset.univ.filter (fun c => G c = y)).card : ℝ) / 2 ^ s := by
  rw [source, map_toReal]
  simp_rw [unif, unifJ]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

lemma sum_toReal {β : Type*} [Fintype β] (p : PMF β) : ∑ a, (p a).toReal = 1 := by
  have := PMF.tsum_coe p
  rw [tsum_fintype] at this
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), this]
  simp

lemma point_le {β : Type*} [Fintype β] (P Q : PMF β) (v : β) :
    (P v).toReal ≤ (Q v).toReal + 2 * SSNonExt.TV P Q := by
  unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
  have : |(P v).toReal - (Q v).toReal| ≤ ∑ x, |(P x).toReal - (Q x).toReal| :=
    Finset.single_le_sum (f := fun x => |(P x).toReal - (Q x).toReal|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ v)
  have := le_abs_self ((P v).toReal - (Q v).toReal)
  linarith

lemma tv_nonneg {β : Type*} [Fintype β] (P Q : PMF β) : 0 ≤ SSNonExt.TV P Q := by
  unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
  have : 0 ≤ ∑ x, |(P x).toReal - (Q x).toReal| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

lemma prob_eq {α : Type} [Fintype α] (μ : PMF α) (E : α → Prop) [DecidablePred E] :
    prob μ E = ∑ x, if E x then (μ x).toReal else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : E x <;> simp [Set.indicator_apply, h]
  · intro x _
    by_cases h : E x <;> simp [Set.indicator_apply, h, PMF.apply_ne_top]

lemma le_of_minEnt {β : Type} [Fintype β] [Nonempty β] (P : PMF β) (k : ℝ)
    (h : k ≤ SSNonExt.minEntropy P) (y : β) : (P y).toReal ≤ (2:ℝ) ^ (-k) := by
  unfold SSNonExt.minEntropy at h
  have hy : (P y).toReal ≤ Finset.univ.sup' Finset.univ_nonempty (fun x => (P x).toReal) :=
    Finset.le_sup' (fun x => (P x).toReal) (Finset.mem_univ y)
  rcases eq_or_lt_of_le (le_trans ENNReal.toReal_nonneg hy) with h0 | hpos
  · rw [← h0] at hy; exact hy.trans (by positivity)
  · have : Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty (fun x => (P x).toReal)) ≤ -k := by
      linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num) hpos] at this
    exact hy.trans this

lemma card_shift {s : ℕ} {γ : Type} (G : (Fin s → ZMod 2) → γ) [DecidableEq γ] (y : Fin s → ZMod 2) :
    (Finset.univ.filter (fun c => G c = G y)).card =
      (Finset.univ.filter (fun a => G (y + a) = G y)).card := by
  simp only [Finset.card_filter]
  exact (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun a => rfl)).symm

lemma tv_cp {s m : ℕ} (G : (Fin s → ZMod 2) → (Fin m → ZMod 2)) :
    4 * SSNonExt.TV ((unif (Fin s)).map G) (PMF.uniformOfFintype (Fin m → ZMod 2)) ^ 2 ≤
      2 ^ m * ((1 / 2 ^ s) * ∑ a, ((Finset.univ.filter (fun y => G (y + a) = G y)).card : ℝ) /
        2 ^ s) - 1 := by
  set Dv : (Fin m → ZMod 2) → ℝ := fun v => (((unif (Fin s)).map G) v).toReal with hDv
  have hsum1 : ∑ v, Dv v = 1 := sum_toReal _
  have hD : ∀ y, Dv (G y) = ((Finset.univ.filter (fun a => G (y + a) = G y)).card : ℝ) / 2 ^ s := by
    intro y
    simp only [hDv]
    rw [show (unif (Fin s)).map G = source G from rfl, src_apply, card_shift]
  have hnat : ∑ y, (Finset.univ.filter (fun a => G (y + a) = G y)).card =
      ∑ a, (Finset.univ.filter (fun y => G (y + a) = G y)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsq : ∑ v, Dv v * Dv v = (1 / 2 ^ s) * ∑ a,
      ((Finset.univ.filter (fun y => G (y + a) = G y)).card : ℝ) / 2 ^ s := by
    rw [exp_map (unif (Fin s)) G Dv]
    simp_rw [unif, unifJ, hD]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, ← Nat.cast_sum, hnat]
  rw [← hsq]
  unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
  simp_rw [unifJ]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun v => |Dv v - 1 / 2 ^ m|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, sq_abs, nsmul_eq_mul, mul_one,
    Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcs
  have hexp : ∑ v, (Dv v - 1 / 2 ^ m) ^ 2 = ∑ v, Dv v * Dv v - 1 / 2 ^ m := by
    have : ∀ v, (Dv v - 1 / 2 ^ m) ^ 2 = Dv v * Dv v - (2 / 2 ^ m) * Dv v + 1 / 2 ^ m * (1 / 2 ^ m) :=
      fun v => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [hexp] at hcs
  push_cast at hcs
  change 4 * ((∑ x, |Dv x - 1 / 2 ^ m|) / 2) ^ 2 ≤ _
  have h2m : (0:ℝ) < 2 ^ m := by positivity
  have : (2:ℝ) ^ m * (∑ v, Dv v * Dv v - 1 / 2 ^ m) = 2 ^ m * ∑ v, Dv v * Dv v - 1 := by
    field_simp
  nlinarith

end L61

open L61

theorem solution (n s t d m : ℕ) (k ε δ : ℝ) (hε : 0 ≤ ε)
    (f : (Fin s ⊕ Fin t → ZMod 2) → (Fin n → ZMod 2)) (hf : IsQuadraticMap f)
    (f₁ : (Fin s → ZMod 2) → (Fin n → ZMod 2))
    (f₂ : (Fin s → ZMod 2) → (Fin t → ZMod 2) → (Fin n → ZMod 2))
    (f₃ : (Fin t → ZMod 2) → (Fin n → ZMod 2))
    (hdec : ∀ y w, f (join y w) = f₁ y + f₂ y w + f₃ w) (hf₂ : IsBilinear f₂)
    (hderiv : ∀ a : Fin s → ZMod 2, a ≠ 0 → k ≤ SSNonExt.minEntropy (source (dirDeriv a f₁)))
    (LExt : (Fin n → ZMod 2) → (Fin d → ZMod 2) → (Fin m → ZMod 2)) (hLExt : IsSLSE k ε ε LExt)
    (μ : PMF ((Fin t → ZMod 2) × (Fin d → ZMod 2))) :
    (SSNonExt.TV (μ.map Prod.snd) (PMF.uniformOfFintype (Fin d → ZMod 2)) ≤ δ →
      1 - (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (-(s : ℝ)) + 2 * ε + δ) ^ (1 / 2 : ℝ) ≤
        prob μ fun zw =>
          SSNonExt.TV ((unif (Fin s)).map fun y => LExt (f (join y zw.1)) zw.2)
              (PMF.uniformOfFintype (Fin m → ZMod 2)) ≤
            (2 : ℝ) ^ ((m : ℝ) / 2) * ((2 : ℝ) ^ (-(s : ℝ)) + 2 * ε + δ) ^ (1 / 4 : ℝ)) ∧
    ∀ Δ : ℝ, SmoothMinEntropyGE δ (μ.map Prod.snd) ((d : ℝ) - Δ) →
      1 - (2 : ℝ) ^ (m : ℝ) *
          ((2 : ℝ) ^ (-(s : ℝ)) + (2 : ℝ) ^ (Δ + 1) * ε + δ) ^ (1 / 2 : ℝ) ≤
        prob μ fun zw =>
          SSNonExt.TV ((unif (Fin s)).map fun y => LExt (f (join y zw.1)) zw.2)
              (PMF.uniformOfFintype (Fin m → ZMod 2)) ≤
            (2 : ℝ) ^ ((m : ℝ) / 2) *
              ((2 : ℝ) ^ (-(s : ℝ)) + (2 : ℝ) ^ (Δ + 1) * ε + δ) ^ (1 / 4 : ℝ) := by
  classical
  obtain ⟨_, hlin, hext⟩ := hLExt
  let good : (Fin s → ZMod 2) → (Fin d → ZMod 2) → Prop := fun a w =>
    SSNonExt.TV ((source (dirDeriv a f₁)).map fun x => LExt x w)
      (PMF.uniformOfFintype (Fin m → ZMod 2)) ≤ ε
  let β : (Fin d → ZMod 2) → ℝ := fun w =>
    ((Finset.univ.filter (fun a => a ≠ 0 ∧ ¬ good a w)).card : ℝ) / 2 ^ s
  let h : (Fin t → ZMod 2) × (Fin d → ZMod 2) → (Fin s → ZMod 2) → (Fin m → ZMod 2) :=
    fun zw y => LExt (f (join y zw.1)) zw.2
  let T : (Fin t → ZMod 2) × (Fin d → ZMod 2) → ℝ := fun zw =>
    2 ^ m * ((1 / 2 ^ s) * ∑ a,
      ((Finset.univ.filter (fun y => h zw (y + a) = h zw y)).card : ℝ) / 2 ^ s) - 1
  have hTV_T : ∀ zw, 4 * SSNonExt.TV ((unif (Fin s)).map (h zw))
      (PMF.uniformOfFintype (Fin m → ZMod 2)) ^ 2 ≤ T zw := fun zw => tv_cp (h zw)
  have hshift : ∀ (z : Fin t → ZMod 2) (y a : Fin s → ZMod 2),
      f (join (y + a) z) = dirDeriv a f₁ y + f₂ a z + f (join y z) := by
    intro z y a
    have h2 : f₂ (y + a) z = f₂ y z + f₂ a z := (hf₂.1 z).map_add y a
    rw [hdec, hdec, h2]
    unfold dirDeriv
    funext i
    simp only [Pi.add_apply]
    ring_nf
    reduce_mod_char
  have hcard_le : ∀ (P : (Fin s → ZMod 2) → Prop) [DecidablePred P],
      ((Finset.univ.filter P).card : ℝ) ≤ 2 ^ s := by
    intro P _
    have := Finset.card_filter_le (Finset.univ : Finset (Fin s → ZMod 2)) P
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  have hPa : ∀ (zw : (Fin t → ZMod 2) × (Fin d → ZMod 2)) (a : Fin s → ZMod 2), good a zw.2 →
      ((Finset.univ.filter (fun y => h zw (y + a) = h zw y)).card : ℝ) / 2 ^ s ≤
        1 / 2 ^ m + 2 * ε := by
    intro zw a hg
    have hfilt : Finset.univ.filter (fun y => h zw (y + a) = h zw y) =
        Finset.univ.filter (fun y => LExt (dirDeriv a f₁ y) zw.2 = LExt (f₂ a zw.1) zw.2) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
      rw [hshift, (hlin zw.2).map_add, (hlin zw.2).map_add]
      constructor
      · intro H
        exact char2_eq _ _ (add_eq_right.mp H)
      · intro H
        rw [H, v_add_self, zero_add]
    rw [hfilt]
    have hs := src_apply (fun y => LExt (dirDeriv a f₁ y) zw.2) (LExt (f₂ a zw.1) zw.2)
    rw [← hs]
    have hmap : source (fun y => LExt (dirDeriv a f₁ y) zw.2) =
        (source (dirDeriv a f₁)).map fun x => LExt x zw.2 := by
      rw [source, source, PMF.map_comp]; rfl
    rw [hmap]
    have := point_le ((source (dirDeriv a f₁)).map fun x => LExt x zw.2)
      (PMF.uniformOfFintype (Fin m → ZMod 2)) (LExt (f₂ a zw.1) zw.2)
    rw [unifJ] at this
    have hg' : SSNonExt.TV ((source (dirDeriv a f₁)).map fun x => LExt x zw.2)
      (PMF.uniformOfFintype (Fin m → ZMod 2)) ≤ ε := hg
    linarith
  have hT_bound : ∀ zw, T zw ≤ 2 ^ m * (1 / 2 ^ s + 2 * ε + β zw.2) := by
    intro zw
    have hper : ∀ a, ((Finset.univ.filter (fun y => h zw (y + a) = h zw y)).card : ℝ) / 2 ^ s ≤
        (if a = 0 then 1 else 0) + (1 / 2 ^ m + 2 * ε) +
          (if a ≠ 0 ∧ ¬ good a zw.2 then 1 else 0) := by
      intro a
      have h1 : ((Finset.univ.filter (fun y => h zw (y + a) = h zw y)).card : ℝ) / 2 ^ s ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hcard_le _
      have hpos : (0:ℝ) ≤ 1 / 2 ^ m + 2 * ε := by positivity
      by_cases ha : a = 0
      · have e1 : (if a = 0 then (1:ℝ) else 0) = 1 := if_pos ha
        have e2 : (0:ℝ) ≤ (if a ≠ 0 ∧ ¬ good a zw.2 then 1 else 0) := by
          split_ifs <;> norm_num
        linarith
      · by_cases hg : good a zw.2
        · have := hPa zw a hg
          simp only [ha, hg, if_false, not_true_eq_false, and_false]
          linarith
        · simp only [ha, hg, if_false, ne_eq, not_false_eq_true, and_self, if_true]
          linarith
    have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hper a)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const,
      Finset.sum_boole] at hsum
    simp only [Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    simp only [T, β]
    have h2s : (0:ℝ) < 2 ^ s := by positivity
    have h2m : (0:ℝ) < 2 ^ m := by positivity
    have key : (1 / 2 ^ s) * ∑ a, ((Finset.univ.filter (fun y => h zw (y + a) = h zw y)).card : ℝ) /
        2 ^ s ≤ 1 / 2 ^ s + (1 / 2 ^ m + 2 * ε) +
          ((Finset.univ.filter (fun a => a ≠ 0 ∧ ¬ good a zw.2)).card : ℝ) / 2 ^ s := by
      calc (1 / 2 ^ s) * ∑ a, ((Finset.univ.filter (fun y => h zw (y + a) = h zw y)).card : ℝ) /
            2 ^ s ≤ (1 / 2 ^ s) * (1 + (2:ℝ) ^ s * (1 / 2 ^ m + 2 * ε) +
              ((Finset.univ.filter (fun a => a ≠ 0 ∧ ¬ good a zw.2)).card : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            push_cast at hsum ⊢
            linarith
        _ = _ := by field_simp
    have := mul_le_mul_of_nonneg_left key h2m.le
    have e : (2:ℝ) ^ m * (1 / 2 ^ s + (1 / 2 ^ m + 2 * ε) +
        ((Finset.univ.filter (fun a => a ≠ 0 ∧ ¬ good a zw.2)).card : ℝ) / 2 ^ s) - 1 =
        2 ^ m * (1 / 2 ^ s + 2 * ε +
        ((Finset.univ.filter (fun a => a ≠ 0 ∧ ¬ good a zw.2)).card : ℝ) / 2 ^ s) := by
      field_simp; ring
    linarith
  have hβ01 : ∀ w, 0 ≤ β w ∧ β w ≤ 1 := by
    intro w
    refine ⟨by positivity, ?_⟩
    simp only [β]
    rw [div_le_one (by positivity)]; exact hcard_le _
  have hβU : ∑ w, β w ≤ ε * 2 ^ d := by
    have hper : ∀ a : Fin s → ZMod 2,
        ((Finset.univ.filter (fun w => a ≠ 0 ∧ ¬ good a w)).card : ℝ) ≤ ε * 2 ^ d := by
      intro a
      by_cases ha : a = 0
      · simp [ha]; positivity
      · have h1 := hext (source (dirDeriv a f₁)) (hderiv a ha)
        have h2 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin d → ZMod 2))) (fun w => good a w)
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h2
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
        have e : Finset.univ.filter (fun w => a ≠ 0 ∧ ¬ good a w) =
            Finset.univ.filter (fun w => ¬ good a w) := by
          ext w; simp [ha]
        rw [e]
        have h2' : ((Finset.univ.filter (fun w => good a w)).card : ℝ) +
            ((Finset.univ.filter (fun w => ¬ good a w)).card : ℝ) = 2 ^ d := by
          exact_mod_cast h2
        have h1' : (1 - ε) * (2:ℝ) ^ d ≤ ((Finset.univ.filter (fun w => good a w)).card : ℝ) := by
          push_cast at h1; exact h1
        linarith
    have hnat : ∑ w, (Finset.univ.filter (fun a => a ≠ 0 ∧ ¬ good a w)).card =
        ∑ a, (Finset.univ.filter (fun w => a ≠ 0 ∧ ¬ good a w)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    simp only [β]
    rw [← Finset.sum_div, ← Nat.cast_sum, hnat, Nat.cast_sum, div_le_iff₀ (by positivity)]
    calc ∑ a, ((Finset.univ.filter (fun w => a ≠ 0 ∧ ¬ good a w)).card : ℝ)
        ≤ ∑ _a : Fin s → ZMod 2, ε * 2 ^ d := Finset.sum_le_sum fun a _ => hper a
      _ = ε * 2 ^ d * 2 ^ s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring
  -- generic finish
  have finish : ∀ η X : ℝ, 0 < X →
      (∑ w, ((μ.map Prod.snd) w).toReal * β w ≤ η) → (1 / 2 ^ s + 2 * ε + η ≤ 4 * X) →
      1 - 2 ^ (m : ℝ) * X ^ (1 / 2 : ℝ) ≤ prob μ (fun zw =>
        SSNonExt.TV ((unif (Fin s)).map fun y => LExt (f (join y zw.1)) zw.2)
          (PMF.uniformOfFintype (Fin m → ZMod 2)) ≤ 2 ^ ((m : ℝ) / 2) * X ^ (1 / 4 : ℝ)) := by
    intro η X hX hη hK
    set B := (2:ℝ) ^ ((m : ℝ) / 2) * X ^ (1 / 4 : ℝ) with hBdef
    have hBpos : 0 < B := by positivity
    have hB2 : B ^ 2 = 2 ^ m * X ^ (1 / 2 : ℝ) := by
      rw [hBdef, mul_pow, ← Real.rpow_natCast ((2:ℝ) ^ ((m:ℝ) / 2)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (X ^ (1 / 4 : ℝ)), ← Real.rpow_mul hX.le]
      norm_num
    rw [prob_eq]
    have hET : ∑ zw, (μ zw).toReal * T zw ≤ 2 ^ m * (1 / 2 ^ s + 2 * ε + η) := by
      calc ∑ zw, (μ zw).toReal * T zw
          ≤ ∑ zw, (μ zw).toReal * (2 ^ m * (1 / 2 ^ s + 2 * ε + β zw.2)) :=
            Finset.sum_le_sum fun zw _ =>
              mul_le_mul_of_nonneg_left (hT_bound zw) ENNReal.toReal_nonneg
        _ = 2 ^ m * (1 / 2 ^ s + 2 * ε) * ∑ zw, (μ zw).toReal +
              2 ^ m * ∑ zw, (μ zw).toReal * β zw.2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun zw _ => ?_
            ring
        _ = 2 ^ m * (1 / 2 ^ s + 2 * ε) + 2 ^ m * ∑ w, ((μ.map Prod.snd) w).toReal * β w := by
            rw [sum_toReal, exp_map μ Prod.snd β, mul_one]
        _ ≤ 2 ^ m * (1 / 2 ^ s + 2 * ε) + 2 ^ m * η := by gcongr
        _ = _ := by ring
    have hmk : ∀ zw, (μ zw).toReal - (μ zw).toReal * T zw / (4 * B ^ 2) ≤
        (if SSNonExt.TV ((unif (Fin s)).map fun y => LExt (f (join y zw.1)) zw.2)
          (PMF.uniformOfFintype (Fin m → ZMod 2)) ≤ B then (μ zw).toReal else 0) := by
      intro zw
      have hT := hTV_T zw
      have hμ0 : 0 ≤ (μ zw).toReal := ENNReal.toReal_nonneg
      have htv0 := tv_nonneg ((unif (Fin s)).map (h zw)) (PMF.uniformOfFintype (Fin m → ZMod 2))
      split_ifs with hg
      · have : 0 ≤ T zw := le_trans (by positivity) hT
        have : 0 ≤ (μ zw).toReal * T zw / (4 * B ^ 2) := by positivity
        linarith
      · push_neg at hg
        have hBT : 4 * B ^ 2 ≤ T zw := by
          refine le_trans ?_ hT
          have : B ^ 2 ≤ SSNonExt.TV ((unif (Fin s)).map (h zw))
              (PMF.uniformOfFintype (Fin m → ZMod 2)) ^ 2 := by
            have hg' : B < SSNonExt.TV ((unif (Fin s)).map (h zw))
              (PMF.uniformOfFintype (Fin m → ZMod 2)) := hg
            nlinarith
          linarith
        have : (μ zw).toReal ≤ (μ zw).toReal * T zw / (4 * B ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        linarith
    have hsum := Finset.sum_le_sum (fun zw (_ : zw ∈ Finset.univ) => hmk zw)
    rw [Finset.sum_sub_distrib, sum_toReal, ← Finset.sum_div] at hsum
    have hfin : (∑ zw, (μ zw).toReal * T zw) / (4 * B ^ 2) ≤ 2 ^ (m : ℝ) * X ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity), hB2, Real.rpow_natCast]
      have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
        rw [← Real.rpow_add hX]; norm_num
      have h2m : (1:ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      have hXp : 0 < X ^ (1 / 2 : ℝ) := by positivity
      have : (2:ℝ) ^ m * (1 / 2 ^ s + 2 * ε + η) ≤ 2 ^ m * X ^ (1 / 2 : ℝ) *
          (4 * (2 ^ m * X ^ (1 / 2 : ℝ))) := by
        have : 2 ^ m * X ^ (1 / 2 : ℝ) * (4 * (2 ^ m * X ^ (1 / 2 : ℝ))) =
            4 * (2:ℝ) ^ m * 2 ^ m * X := by
          rw [show (4:ℝ) * 2 ^ m * 2 ^ m * X =
            4 * 2 ^ m * 2 ^ m * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) by rw [hsq]]
          ring
        rw [this]
        have h4 : (2:ℝ) ^ m * (1 / 2 ^ s + 2 * ε + η) ≤ 2 ^ m * (4 * X) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
        have h6 : 0 ≤ 4 * (2:ℝ) ^ m * X := by positivity
        have h7 := mul_le_mul_of_nonneg_left h2m h6
        linarith
      linarith
    linarith
  have hs_eq : (2:ℝ) ^ (-(s:ℝ)) = 1 / 2 ^ s := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hEU : ∑ w, ((PMF.uniformOfFintype (Fin d → ZMod 2)) w).toReal * β w ≤ ε := by
    simp_rw [unifJ]
    rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ (by positivity)]
    linarith [hβU]
  have htrans : ∀ ν : PMF (Fin d → ZMod 2), ∑ w, ((μ.map Prod.snd) w).toReal * β w ≤
      ∑ w, (ν w).toReal * β w + 2 * SSNonExt.TV (μ.map Prod.snd) ν := by
    intro ν
    unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
    have : ∑ w, ((μ.map Prod.snd) w).toReal * β w - ∑ w, (ν w).toReal * β w ≤
        ∑ w, |((μ.map Prod.snd) w).toReal - (ν w).toReal| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← sub_mul]
      have := hβ01 w
      have := le_abs_self (((μ.map Prod.snd) w).toReal - (ν w).toReal)
      have := abs_nonneg (((μ.map Prod.snd) w).toReal - (ν w).toReal)
      nlinarith
    linarith
  constructor
  · intro hδ
    have hδ0 : 0 ≤ δ := le_trans (tv_nonneg _ _) hδ
    rw [hs_eq]
    apply finish (ε + 2 * δ) _ (by positivity)
    · have := htrans (PMF.uniformOfFintype (Fin d → ZMod 2))
      linarith
    · have : (0:ℝ) < 1 / 2 ^ s := by positivity
      linarith
  · intro Δ hsm
    obtain ⟨Q, hQ, hTVQ⟩ := hsm
    have hδ0 : 0 ≤ δ := le_trans (tv_nonneg _ _) hTVQ
    have hQle : ∀ w, (Q w).toReal ≤ 2 ^ Δ / 2 ^ d := by
      intro w
      have := le_of_minEnt Q _ hQ w
      rwa [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_natCast] at this
    have hΔ : 0 ≤ Δ := by
      by_contra hneg
      push_neg at hneg
      have h1 := sum_toReal Q
      have h2 : ∑ w, (Q w).toReal ≤ ∑ _w : Fin d → ZMod 2, (2:ℝ) ^ Δ / 2 ^ d :=
        Finset.sum_le_sum fun w _ => hQle w
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul] at h2
      have h3 : (2:ℝ) ^ Δ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
      have h4 : ((2 ^ d : ℕ) : ℝ) * (2 ^ Δ / 2 ^ d) = 2 ^ Δ := by
        push_cast; field_simp
      linarith
    have hEQ : ∑ w, (Q w).toReal * β w ≤ 2 ^ Δ * ε := by
      calc ∑ w, (Q w).toReal * β w ≤ ∑ w, (2 ^ Δ / 2 ^ d) * β w :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hQle w) (hβ01 w).1
        _ = 2 ^ Δ / 2 ^ d * ∑ w, β w := by rw [Finset.mul_sum]
        _ ≤ 2 ^ Δ / 2 ^ d * (ε * 2 ^ d) := by
            apply mul_le_mul_of_nonneg_left hβU (by positivity)
        _ = 2 ^ Δ * ε := by field_simp
    have h1Δ : (1:ℝ) ≤ 2 ^ Δ := Real.one_le_rpow (by norm_num) hΔ
    have hΔ1 : (2:ℝ) ^ (Δ + 1) = 2 * 2 ^ Δ := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    rw [hs_eq]
    apply finish (2 ^ Δ * ε + 2 * δ) _ (by positivity)
    · have := htrans Q
      linarith
    · have : (0:ℝ) < 1 / 2 ^ s := by positivity
      rw [hΔ1]
      nlinarith
