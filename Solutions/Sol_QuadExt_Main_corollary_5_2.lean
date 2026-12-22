import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_QuadExt_Main_Sources
import Definitions.Def_QuadExt_Main_Closeness
import Definitions.Def_QuadExt_Main_Pure

open QuadExt.Main

namespace C51

lemma v_add_self {σ : Type*} (v : σ → ZMod 2) : v + v = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v i) with h | h <;> rw [h] <;> decide

lemma char2_eq {σ : Type*} (a s : σ → ZMod 2) (h : a + s = 0) : a = s := by
  calc a = a + s + s := by rw [add_assoc, v_add_self, add_zero]
    _ = s := by rw [h, zero_add]

lemma minEnt_const {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (c : Fin n → ZMod 2) :
    SSNonExt.minEntropy (source (fun _ : σ → ZMod 2 => c)) ≤ 0 := by
  unfold SSNonExt.minEntropy
  have h1 : ((source (fun _ : σ → ZMod 2 => c)) c).toReal = 1 := by
    show (((unif σ).map (Function.const _ c)) c).toReal = 1
    rw [PMF.map_const, PMF.pure_apply_self]
    simp
  have h2 : (1:ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun x => ((source (fun _ : σ → ZMod 2 => c)) x).toReal) := by
    rw [← h1]
    exact Finset.le_sup' (fun x => ((source (fun _ : σ → ZMod 2 => c)) x).toReal)
      (Finset.mem_univ c)
  have := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h2
  linarith

lemma minEnt_lb {β : Type} [Fintype β] [Nonempty β] (P : PMF β) (M : ℝ)
    (hM : ∀ y, (P y).toReal ≤ M) (y0 : β) (hy0 : 0 < (P y0).toReal) :
    -Real.logb 2 M ≤ SSNonExt.minEntropy P := by
  unfold SSNonExt.minEntropy
  have hS : Finset.univ.sup' Finset.univ_nonempty (fun x => (P x).toReal) ≤ M :=
    Finset.sup'_le _ _ fun x _ => hM x
  have hSpos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun x => (P x).toReal) :=
    lt_of_lt_of_le hy0 (Finset.le_sup' (fun x => (P x).toReal) (Finset.mem_univ y0))
  have := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hSpos hS
  linarith

lemma unifJ (s : ℕ) (c : Fin s → ZMod 2) :
    ((PMF.uniformOfFintype (Fin s → ZMod 2)) c).toReal = 1 / 2 ^ s := by
  simp [PMF.uniformOfFintype_apply, ZMod.card]

lemma sum_toReal {β : Type*} [Fintype β] (p : PMF β) : ∑ a, (p a).toReal = 1 := by
  have := PMF.tsum_coe p
  rw [tsum_fintype] at this
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), this]
  simp

lemma tv_le_one {β : Type*} [Fintype β] (P Q : PMF β) : SSNonExt.TV P Q ≤ 1 := by
  unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
  have h1 := sum_toReal P
  have h2 := sum_toReal Q
  have : ∑ x, |(P x).toReal - (Q x).toReal| ≤ ∑ x, ((P x).toReal + (Q x).toReal) :=
    Finset.sum_le_sum fun x _ => by
      have a1 : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg
      have a2 : 0 ≤ (Q x).toReal := ENNReal.toReal_nonneg
      rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib] at this
  linarith

lemma unif_minEnt (n : ℕ) : (n : ℝ) ≤ SSNonExt.minEntropy (PMF.uniformOfFintype (Fin n → ZMod 2)) := by
  have := minEnt_lb (PMF.uniformOfFintype (Fin n → ZMod 2)) (1 / 2 ^ n)
    (fun y => by rw [unifJ]) 0 (by rw [unifJ]; positivity)
  have h2 : -Real.logb 2 (1 / 2 ^ n) = n := by
    rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  linarith

lemma quad0 {σ : Type} {n : ℕ} : IsQuadraticMap (fun _ : σ → ZMod 2 => (0 : Fin n → ZMod 2)) :=
  fun _ => ⟨0, by simp, fun x => by simp⟩

lemma smooth0 {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    SmoothMinEntropyGE ((1:ℝ) ^ 3) (source (fun _ : σ → ZMod 2 => (0 : Fin n → ZMod 2))) n :=
  ⟨PMF.uniformOfFintype _, unif_minEnt n, by rw [one_pow]; exact tv_le_one _ _⟩

/-- the derivative part of a decomposition of the zero map has zero min-entropy -/
lemma deriv_zero {s' z n : ℕ} (g₁ : (Fin s' → ZMod 2) → (Fin n → ZMod 2))
    (g₂ : (Fin s' → ZMod 2) → (Fin z → ZMod 2) → (Fin n → ZMod 2))
    (g₃ : (Fin z → ZMod 2) → (Fin n → ZMod 2)) (hb : IsBilinear g₂)
    (heq : ∀ y w, (0 : Fin n → ZMod 2) = g₁ y + g₂ y w + g₃ w) (a : Fin s' → ZMod 2) :
    SSNonExt.minEntropy (source (dirDeriv a g₁)) ≤ 0 := by
  have hg : ∀ y, g₁ y = g₃ 0 := by
    intro y
    have h := heq y 0
    rw [(hb.2 y).map_zero, add_zero] at h
    exact char2_eq _ _ h.symm
  have : dirDeriv a g₁ = fun _ => 0 := by
    funext x
    simp only [dirDeriv, hg, v_add_self]
  rw [this]
  exact minEnt_const 0

lemma pure0 {σ : Type} {n : ℕ} (q : ℝ) (hq : 0 < q) :
    IsPure q (fun _ : σ → ZMod 2 => (0 : Fin n → ZMod 2)) := by
  rintro ⟨V, _, hV⟩
  have hsub : ((fun _ : σ → ZMod 2 => (0 : Fin n → ZMod 2)) '' (V : Set _)).Subsingleton := by
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl
  rw [direction_affineSpan, (vectorSpan_eq_bot_iff_subsingleton (k := ZMod 2)).mpr hsub, finrank_bot] at hV
  norm_num at hV
  linarith

end C51

open C51

theorem solution : ¬ (∀ (n k ℓ s z : ℕ) (hsz : s + z = k + ℓ) (ε : ℝ)
    (f : (Fin s ⊕ Fin z → ZMod 2) → (Fin n → ZMod 2)) (hf : IsQuadraticMap f)
    (hX : SmoothMinEntropyGE (ε ^ 3) (source f) k)
    (r t : ℕ) (hrt : 2 * (r * t) ≤ s) (hpure : IsPure ((t : ℝ) - ℓ - 1) f),
    CloseToMixture ε (source f) fun Q =>
      ∃ (s' : ℕ) (L : (Fin s' → ZMod 2) → (Fin s → ZMod 2)),
          IsInjAffine L ∧ s ≤ 2 * s' ∧
          (∃ (g₁ : (Fin s' → ZMod 2) → (Fin n → ZMod 2))
              (g₂ : (Fin s' → ZMod 2) → (Fin z → ZMod 2) → (Fin n → ZMod 2))
              (g₃ : (Fin z → ZMod 2) → (Fin n → ZMod 2)),
            IsBilinear g₂ ∧ (∀ y w, f (join (L y) w) = g₁ y + g₂ y w + g₃ w) ∧
            ∀ a : Fin s' → ZMod 2, a ≠ 0 → (r : ℝ) ≤ SSNonExt.minEntropy (source (dirDeriv a g₁))) ∧
          Q = source (fun x : Fin s' ⊕ Fin z → ZMod 2 =>
            f (join (L fun i => x (Sum.inl i)) fun j => x (Sum.inr j))) ∧
          SmoothMinEntropyGE (ε ^ 2) Q ((s' : ℝ) + z - ℓ)) := by
  intro H
  have hC := H 4 4 0 4 0 rfl 1 (fun _ => 0) quad0 (smooth0 4) 1 2 (by norm_num)
    (pure0 _ (by norm_num))
  obtain ⟨J, _, lam, Q, hQ, _⟩ := hC
  obtain ⟨j, _⟩ := lam.support_nonempty
  obtain ⟨s', L, _, hs', ⟨g₁, g₂, g₃, hb, heq, hder⟩, _, _⟩ := hQ j
  have hs1 : 1 ≤ s' := by omega
  have ha : (fun _ => 1 : Fin s' → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hs1⟩
    simp at this
  have h1 := hder _ ha
  have h2 := deriv_zero g₁ g₂ g₃ hb heq (fun _ => 1)
  norm_num at h1
  linarith
