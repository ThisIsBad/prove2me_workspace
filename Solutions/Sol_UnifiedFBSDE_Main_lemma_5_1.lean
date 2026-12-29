import Mathlib
import Definitions.Def_UnifiedFBSDE_Main_BackwardODE

open MeasureTheory Set
open scoped Nat

namespace Gb15


lemma abs_exp_sub_exp_le' {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · have := this hb ha (not_le.mp hab).le
    rwa [abs_sub_comm (Real.exp b), abs_sub_comm b a] at this
  have h1 : 0 ≤ a - b := sub_nonneg.mpr hab
  have key : Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
    have h2 := Real.add_one_le_exp (b - a)
    have he : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    nlinarith [Real.exp_pos a]
  have hpos : 0 ≤ Real.exp a - Real.exp b := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  rw [abs_of_nonneg hpos, abs_of_nonneg h1]
  calc Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := key
    _ ≤ Real.exp M * (a - b) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) h1

lemma clamp_lip (a b v w : ℝ) : |max a (min v b) - max a (min w b)| ≤ |v - w| := by
  have h1 : |min v b - min w b| ≤ |v - w| := by
    have := abs_min_sub_min_le_max v b w b
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
  have h2 := abs_max_sub_max_le_abs (min v b) (min w b) a
  rw [max_comm a, max_comm a]
  exact h2.trans h1

lemma ratio_clamp {L a b d : ℝ} (hab : |a - b| ≤ L * |d|) :
    max (-L) (min ((a - b) / d) L) * d = a - b := by
  by_cases hd : d = 0
  · subst hd
    simp only [abs_zero, mul_zero] at hab
    have : a - b = 0 := abs_nonpos_iff.mp hab
    rw [this, mul_zero]
  · have hdpos : 0 < |d| := abs_pos.mpr hd
    have hr : |(a - b) / d| ≤ L := by
      rw [abs_div, div_le_iff₀ hdpos]; exact hab
    have hr2 := abs_le.mp hr
    rw [min_eq_left hr2.2, max_eq_right hr2.1, div_mul_cancel₀ _ hd]

lemma abs_clampL_le {L : ℝ} (hL : 0 ≤ L) (r : ℝ) : |max (-L) (min r L)| ≤ L := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

lemma ii_of {T t : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable f volume t T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    (hf.mono_set (Icc_subset_Icc ht.1 le_rfl))

lemma comp_nonneg {T A C L : ℝ} {β k d c : ℝ → ℝ}
    (hβm : Measurable β) (hβb : ∀ s, |β s| ≤ L)
    (hk : IntegrableOn k (Icc 0 T)) (hc : IntegrableOn c (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, d t = A + ∫ s in t..T, k s)
    (hkc : ∀ s ∈ Icc 0 T, β s * d s - c s ≤ k s)
    (hC : ∀ t ∈ Icc 0 T, ∫ s in t..T, Real.exp (-∫ r in s..T, β r) * c s ≤ C)
    (hAC : C ≤ A) : ∀ t ∈ Icc 0 T, 0 ≤ d t := by
  intro t ht
  have hL : 0 ≤ L := (abs_nonneg _).trans (hβb 0)
  have htT : t ≤ T := ht.2
  have hsub : uIcc t T ⊆ Icc 0 T := by
    rw [uIcc_of_le htT]; exact Icc_subset_Icc ht.1 le_rfl
  have hβi : ∀ a b : ℝ, IntervalIntegrable β volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := L)).mono_fun hβm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun s => by
      simp only [Real.norm_eq_abs]; exact (hβb s).trans (le_abs_self L))
  have hki : IntervalIntegrable k volume t T := ii_of hk ht
  have hci : IntervalIntegrable c volume t T := ii_of hc ht
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun s => ∫ r in T..s, β r := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s => Real.exp (Φ s) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun s => A - ∫ r in T..s, k r := ⟨_, rfl⟩
  have hDd : ∀ s ∈ Icc 0 T, D s = d s := by
    intro s hs
    rw [hd s hs, hD]
    simp only
    rw [intervalIntegral.integral_symm s T]; ring
  have hΦdiff : ∀ s s', |Φ s - Φ s'| ≤ L * |s - s'| := by
    intro s s'
    have h1 : Φ s - Φ s' = ∫ r in s'..s, β r := by
      rw [hΦ]
      exact intervalIntegral.integral_interval_sub_left (hβi T s) (hβi T s')
    rw [h1]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s') (b := s) (C := L)
      (f := β) (fun x _ => by rw [Real.norm_eq_abs]; exact hβb x)
    rw [Real.norm_eq_abs] at h2
    exact h2
  have hΦle : ∀ s ∈ uIcc t T, Φ s ≤ L * T := by
    intro s hs
    have h0 : Φ T = 0 := by rw [hΦ]; simp
    have h1 := hΦdiff s T
    rw [h0, sub_zero] at h1
    have hs' := hsub hs
    have h2 : |s - T| ≤ T := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hs'.2])]; linarith [hs'.1]
    calc Φ s ≤ |Φ s| := le_abs_self _
      _ ≤ L * |s - T| := h1
      _ ≤ L * T := mul_le_mul_of_nonneg_left h2 hL
  have hElip : LipschitzOnWith (Real.toNNReal (Real.exp (L * T) * L)) E (uIcc t T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), hE]
    calc |Real.exp (Φ x) - Real.exp (Φ y)| ≤ Real.exp (L * T) * |Φ x - Φ y| :=
          abs_exp_sub_exp_le' (hΦle x hx) (hΦle y hy)
      _ ≤ Real.exp (L * T) * (L * |x - y|) :=
          mul_le_mul_of_nonneg_left (hΦdiff x y) (Real.exp_pos _).le
      _ = Real.exp (L * T) * L * |x - y| := by ring
  have hEac : AbsolutelyContinuousOnInterval E t T := hElip.absolutelyContinuousOnInterval
  have hIac : AbsolutelyContinuousOnInterval (fun x => ∫ v in T..x, k v) t T :=
    hki.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc
  have hCac : AbsolutelyContinuousOnInterval (fun _ : ℝ => A) t T :=
    (LipschitzWith.const (α := ℝ) A).lipschitzOnWith.absolutelyContinuousOnInterval
  have hDac : AbsolutelyContinuousOnInterval D t T := by
    rw [hD]; exact hCac.sub hIac
  have hEDac : AbsolutelyContinuousOnInterval (fun s => E s * D s) t T := hEac.mul hDac
  have hFTC : ∫ x in t..T, deriv (fun s => E s * D s) x = E T * D T - E t * D t :=
    hEDac.integral_deriv_eq_sub
  have hderiv : ∀ᵐ x ∂volume, x ∈ Set.uIoc t T →
      deriv (fun s => E s * D s) x = -(E x * (k x - β x * D x)) := by
    filter_upwards [(hβi t T).ae_hasDerivAt_integral, hki.ae_hasDerivAt_integral]
      with x h1 h2 hx
    have hxu : x ∈ uIcc t T := uIoc_subset_uIcc hx
    have hb := h1 hxu T right_mem_uIcc
    have hkx := h2 hxu T right_mem_uIcc
    have hEx : HasDerivAt E (E x * β x) x := by
      rw [hE]; rw [hΦ]; exact hb.exp
    have hDx : HasDerivAt D (-k x) x := by
      rw [hD]; exact hkx.const_sub A
    have h3 : HasDerivAt (fun s => E s * D s) (E x * β x * D x + E x * -k x) x := hEx.mul hDx
    rw [h3.deriv]; ring
  rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_neg] at hFTC
  have hET : E T = 1 := by rw [hE, hΦ]; simp
  have hDT : D T = A := by rw [hD]; simp
  rw [hET, hDT] at hFTC
  have hEc : ContinuousOn E (uIcc t T) := hEac.continuousOn
  have hDc : ContinuousOn D (uIcc t T) := hDac.continuousOn
  have hint1 : IntervalIntegrable (fun x => E x * (k x - β x * D x)) volume t T :=
    (hki.sub ((hβi t T).mul_continuousOn hDc)).continuousOn_mul hEc
  have hint2 : IntervalIntegrable (fun x => E x * c x) volume t T := hci.continuousOn_mul hEc
  have hmono : ∫ x in t..T, -(E x * c x) ≤ ∫ x in t..T, E x * (k x - β x * D x) := by
    apply intervalIntegral.integral_mono_on htT hint2.neg hint1
    intro x hx
    have hx0 : x ∈ Icc 0 T := ⟨ht.1.trans hx.1, hx.2⟩
    have h1 := hkc x hx0
    simp only [Pi.neg_apply]
    rw [hDd x hx0]
    have hEpos : 0 < E x := by rw [hE]; exact Real.exp_pos _
    have h3 : 0 ≤ E x * (k x - (β x * d x - c x)) := mul_nonneg hEpos.le (by linarith)
    nlinarith
  rw [intervalIntegral.integral_neg] at hmono
  have hEeq : ∀ x, E x = Real.exp (-∫ r in x..T, β r) := by
    intro x; rw [hE, hΦ]; simp only; rw [intervalIntegral.integral_symm x T]
  have hEC : ∫ x in t..T, E x * c x ≤ C := by
    simp_rw [hEeq]; exact hC t ht
  have hEt : 0 < E t := by rw [hE]; exact Real.exp_pos _
  have key : 0 ≤ E t * D t := by linarith
  have hDt : 0 ≤ D t := by nlinarith
  rw [← hDd t ht]; exact hDt



lemma picard_exists {T L h : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (G : ℝ → ℝ → ℝ)
    (hGm : Measurable (Function.uncurry G)) (M : ℝ → ℝ) (hM : IntegrableOn M (Icc 0 T))
    (hGb : ∀ s ∈ Icc 0 T, ∀ v, |G s v| ≤ M s)
    (hGl : ∀ s ∈ Icc 0 T, ∀ v w, |G s v - G s w| ≤ L * |v - w|) :
    ∃ y : ℝ → ℝ, Continuous y ∧ IntegrableOn (fun s => G s (y s)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, y t = h + ∫ s in t..T, G s (y s) := by
  have hGint : ∀ u : ℝ → ℝ, Continuous u → IntegrableOn (fun s => G s (u s)) (Icc 0 T) := by
    intro u hu
    refine Integrable.mono' hM ?_ ?_
    · exact (hGm.comp (measurable_id.prodMk hu.measurable)).aestronglyMeasurable
    · exact ae_restrict_of_forall_mem measurableSet_Icc (fun s hs => by
        rw [Real.norm_eq_abs]; exact hGb s hs (u s))
  obtain ⟨p, hp, hpI⟩ : ∃ p : ℝ → Icc (0:ℝ) T, Continuous p ∧
      ∀ s (hs : s ∈ Icc (0:ℝ) T), p s = ⟨s, hs⟩ :=
    ⟨projIcc 0 T hT, continuous_projIcc, fun s hs => projIcc_of_mem hT hs⟩
  have hcont : ∀ y : C(Icc (0:ℝ) T, ℝ), Continuous (fun s => y (p s)) :=
    fun y => y.continuous.comp hp
  have hprim : ∀ y : C(Icc (0:ℝ) T, ℝ),
      Continuous (fun t : Icc (0:ℝ) T => h + ∫ s in (t:ℝ)..T, G s (y (p s))) := by
    intro y
    have h1 := intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := T)
      (μ := volume) (f := fun s => G s (y (p s)))
      (by rw [uIcc_of_le hT]; exact hGint _ (hcont y))
    rw [uIcc_of_le hT] at h1
    exact continuous_const.add (h1.comp_continuous continuous_subtype_val (fun t => t.2))
  obtain ⟨Φ, hΦapp⟩ : ∃ Φ : C(Icc (0:ℝ) T, ℝ) → C(Icc (0:ℝ) T, ℝ),
      ∀ y t, Φ y t = h + ∫ s in (t:ℝ)..T, G s (y (p s)) :=
    ⟨fun y => ⟨fun t => h + ∫ s in (t:ℝ)..T, G s (y (p s)), hprim y⟩, fun y t => rfl⟩
  have hstep : ∀ (u v : C(Icc (0:ℝ) T, ℝ)) (n : ℕ) (D : ℝ),
      (∀ t : Icc (0:ℝ) T, |u t - v t| ≤ (L * (T - t)) ^ n / n ! * D) →
      ∀ t : Icc (0:ℝ) T, |Φ u t - Φ v t| ≤ (L * (T - t)) ^ (n+1) / (n+1) ! * D := by
    intro u v n D hn t
    have htT : (t:ℝ) ≤ T := t.2.2
    have ht0 : (0:ℝ) ≤ t := t.2.1
    rw [hΦapp, hΦapp, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (ii_of (hGint _ (hcont u)) t.2)
        (ii_of (hGint _ (hcont v)) t.2)]
    have hbound : ∀ᵐ s ∂volume, s ∈ Ioc (t:ℝ) T →
        ‖G s (u (p s)) - G s (v (p s))‖ ≤ L * ((L * (T - s)) ^ n / n ! * D) := by
      refine Filter.Eventually.of_forall (fun s hs => ?_)
      have hs0 : s ∈ Icc (0:ℝ) T := ⟨ht0.trans hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs]
      refine (hGl s hs0 _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hL
      rw [hpI s hs0]
      exact hn ⟨s, hs0⟩
    have hcb : Continuous fun s : ℝ => L * ((L * (T - s)) ^ n / (n ! : ℝ) * D) := by fun_prop
    have h1 := intervalIntegral.norm_integral_le_of_norm_le htT hbound
      (hcb.intervalIntegrable _ _)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (le_of_eq ?_)
    have h2 : ∀ s : ℝ, L * ((L * (T - s)) ^ n / n ! * D) = (L ^ (n+1) * D / n !) * (T - s) ^ n := by
      intro s; rw [mul_pow]; ring
    simp_rw [h2]
    have h3 : ∫ s in (t:ℝ)..T, (T - s) ^ n = ∫ x in T - T..T - t, x ^ n :=
      intervalIntegral.integral_comp_sub_left (fun x => x ^ n) T
    rw [intervalIntegral.integral_const_mul, h3, integral_pow, sub_self, Nat.factorial_succ,
      zero_pow (Nat.succ_ne_zero n), sub_zero, mul_pow]
    push_cast
    have hfac : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    field_simp
  have hiter : ∀ (n : ℕ) (y z : C(Icc (0:ℝ) T, ℝ)) (t : Icc (0:ℝ) T),
      |Φ^[n] y t - Φ^[n] z t| ≤ (L * (T - t)) ^ n / n ! * dist y z := by
    intro n y z
    induction n with
    | zero =>
      intro t
      simp only [Function.iterate_zero, id, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_mul]
      have := ContinuousMap.dist_apply_le_dist (f := y) (g := z) t
      rwa [Real.dist_eq] at this
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep _ _ n _ ih t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (L * T) ^ N / N ! < 1 := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (L * T)).eventually
      (gt_mem_nhds zero_lt_one)
    exact this.exists
  have hK0 : 0 ≤ (L * T) ^ N / N ! := by positivity
  have hcontr : ContractingWith (Real.toNNReal ((L * T) ^ N / N !)) (Φ^[N]) := by
    refine ⟨Real.toNNReal_lt_one.mpr hN, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.coe_toNNReal _ hK0]
    refine (ContinuousMap.dist_le (mul_nonneg hK0 dist_nonneg)).mpr (fun t => ?_)
    rw [Real.dist_eq]
    refine (hiter N y z t).trans ?_
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (mul_nonneg hL (by linarith [t.2.2]))
    exact mul_le_mul_of_nonneg_left (by linarith [t.2.1]) hL
  have : Nonempty C(Icc (0:ℝ) T, ℝ) := ⟨0⟩
  obtain ⟨ystar, hys⟩ : ∃ y, Φ y = y := ⟨_, hcontr.isFixedPt_fixedPoint_iterate⟩
  refine ⟨fun s => ystar (p s), hcont ystar, hGint _ (hcont ystar), ?_⟩
  intro t ht
  show ystar (p t) = h + ∫ s in t..T, G s (ystar (p s))
  rw [hpI t ht, show ystar ⟨t, ht⟩ = Φ ystar ⟨t, ht⟩ from by rw [hys], hΦapp]


open UnifiedFBSDE.Main

lemma sol_cont {T h : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy : SolvesBackwardODE T h F y) : ContinuousOn y (Icc 0 T) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hint : IntegrableOn (fun s => F s (y s)) (Icc 0 T) := (hy 0 h0).1
  have h1 := intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := T)
    (μ := volume) (f := fun s => F s (y s)) (by rw [uIcc_of_le hT]; exact hint)
  rw [uIcc_of_le hT] at h1
  exact (continuousOn_const.add h1).congr (fun t ht => (hy t ht).2)

lemma ext_cont {T : ℝ} (hT : 0 ≤ T) {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 T)) :
    Continuous (fun s => y (projIcc 0 T hT s)) :=
  hy.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun s => (projIcc 0 T hT s).2)

lemma ext_eq {T : ℝ} (hT : 0 ≤ T) (y : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    y (projIcc 0 T hT s) = y s := by
  rw [projIcc_of_mem hT hs]

lemma uniq_le {T h L : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ → ℝ}
    (hFm : Measurable (Function.uncurry F)) {u v : ℝ → ℝ}
    (hu : SolvesBackwardODE T h F u) (hv : SolvesBackwardODE T h F v)
    (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc 0 T, |F t (v t) - F t (u t)| ≤ L * |v t - u t|) :
    ∀ t ∈ Icc 0 T, u t ≤ v t := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨U, hUc, hUe⟩ : ∃ U : ℝ → ℝ, Continuous U ∧ ∀ s ∈ Icc 0 T, U s = u s :=
    ⟨_, ext_cont hT (sol_cont hT hu), fun s hs => ext_eq hT u hs⟩
  obtain ⟨V, hVc, hVe⟩ : ∃ V : ℝ → ℝ, Continuous V ∧ ∀ s ∈ Icc 0 T, V s = v s :=
    ⟨_, ext_cont hT (sol_cont hT hv), fun s hs => ext_eq hT v hs⟩
  obtain ⟨β, hβ, hβm⟩ : ∃ β : ℝ → ℝ,
      (∀ s, β s = max (-L) (min ((F s (V s) - F s (U s)) / (V s - U s)) L)) ∧ Measurable β := by
    refine ⟨_, fun s => rfl, ?_⟩
    have h1 : Measurable (fun s => F s (V s)) := hFm.comp (measurable_id.prodMk hVc.measurable)
    have h2 : Measurable (fun s => F s (U s)) := hFm.comp (measurable_id.prodMk hUc.measurable)
    exact measurable_const.max
      (((h1.sub h2).div (hVc.measurable.sub hUc.measurable)).min measurable_const)
  have hui : IntegrableOn (fun s => F s (u s)) (Icc 0 T) := (hu 0 h0).1
  have hvi : IntegrableOn (fun s => F s (v s)) (Icc 0 T) := (hv 0 h0).1
  have key := comp_nonneg (T := T) (A := 0) (C := 0) (L := L) (β := β)
    (k := fun s => F s (v s) - F s (u s)) (d := fun s => v s - u s) (c := fun _ => 0)
    hβm (fun s => by rw [hβ]; exact abs_clampL_le hL _) (hvi.sub hui) integrableOn_zero
    (by
      intro t ht
      have e1 : u t = h + ∫ s in t..T, F s (u s) := (hu t ht).2
      have e2 : v t = h + ∫ s in t..T, F s (v s) := (hv t ht).2
      show v t - u t = 0 + ∫ s in t..T, (F s (v s) - F s (u s))
      rw [intervalIntegral.integral_sub (ii_of hvi ht) (ii_of hui ht), e1, e2]; ring)
    (by
      intro s hs
      show β s * (v s - u s) - 0 ≤ F s (v s) - F s (u s)
      rw [hβ, hUe s hs, hVe s hs, ratio_clamp (hlip s hs), sub_zero])
    (by intro t ht; simp) le_rfl
  intro t ht
  have := key t ht
  have h3 : 0 ≤ v t - u t := this
  linarith

end Gb15

open UnifiedFBSDE.Main Gb15

theorem solution (T : ℝ) (hT : 0 < T) (F0 F1 F2 : ℝ → ℝ → ℝ)
    (hF0 : Measurable (Function.uncurry F0)) (hF1 : Measurable (Function.uncurry F1))
    (hF2 : Measurable (Function.uncurry F2))
    (c1 c2 : ℝ → ℝ) (hc1 : IntegrableOn c1 (Icc 0 T)) (hc2 : IntegrableOn c2 (Icc 0 T))
    (h0 h1 h2 C1 C2 L : ℝ) (hL : 0 ≤ L) (y1 y2 : ℝ → ℝ)
    -- (i)
    (hh : h1 ≤ h0 ∧ h0 ≤ h2)
    (hF : ∀ t ∈ Icc 0 T, ∀ y : ℝ, F1 t y ≤ F0 t y ∧ F0 t y ≤ F2 t y)
    -- (ii)
    (hy1 : SolvesBackwardODE T (h1 - C1) (fun s y => F1 s y + c1 s) y1) (hy1b : BoundedOn T y1)
    (hy2 : SolvesBackwardODE T (h2 + C2) (fun s y => F2 s y - c2 s) y2) (hy2b : BoundedOn T y2)
    (hy12 : ∀ t ∈ Icc 0 T, y1 t ≤ y2 t)
    -- (iii)
    (hLip : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (y1 t) (y2 t), ∀ y' ∈ Icc (y1 t) (y2 t),
      |F0 t y - F0 t y'| ≤ L * |y - y'| ∧ |F1 t y - F1 t y'| ≤ L * |y - y'| ∧
        |F2 t y - F2 t y'| ≤ L * |y - y'|)
    -- (iv)
    (hC1 : ∀ α : ℝ → ℝ, Measurable α → (∀ s, |α s| ≤ L) → ∀ t ∈ Icc 0 T,
      ∫ s in t..T, Real.exp (-∫ r in s..T, α r) * c1 s ≤ C1)
    (hC2 : ∀ α : ℝ → ℝ, Measurable α → (∀ s, |α s| ≤ L) → ∀ t ∈ Icc 0 T,
      ∫ s in t..T, Real.exp (-∫ r in s..T, α r) * c2 s ≤ C2) :
    ∃ y0 : ℝ → ℝ, SolvesBackwardODE T h0 F0 y0 ∧
      (∀ t ∈ Icc 0 T, y1 t ≤ y0 t ∧ y0 t ≤ y2 t) ∧
      ∀ y : ℝ → ℝ, SolvesBackwardODE T h0 F0 y → (∀ t ∈ Icc 0 T, y1 t ≤ y t ∧ y t ≤ y2 t) →
        ∀ t ∈ Icc 0 T, y t = y0 t := by
  have hT0 : (0:ℝ) ≤ T := hT.le
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
  obtain ⟨Y1, hY1, hY1e⟩ : ∃ Y1 : ℝ → ℝ, Continuous Y1 ∧ ∀ s ∈ Icc 0 T, Y1 s = y1 s :=
    ⟨_, ext_cont hT0 (sol_cont hT0 hy1), fun s hs => ext_eq hT0 y1 hs⟩
  obtain ⟨Y2, hY2, hY2e⟩ : ∃ Y2 : ℝ → ℝ, Continuous Y2 ∧ ∀ s ∈ Icc 0 T, Y2 s = y2 s :=
    ⟨_, ext_cont hT0 (sol_cont hT0 hy2), fun s hs => ext_eq hT0 y2 hs⟩
  have hy1i : IntegrableOn (fun s => F1 s (y1 s) + c1 s) (Icc 0 T) := (hy1 0 hz).1
  have hy2i : IntegrableOn (fun s => F2 s (y2 s) - c2 s) (Icc 0 T) := (hy2 0 hz).1
  have hF1i : IntegrableOn (fun s => F1 s (y1 s)) (Icc 0 T) :=
    (hy1i.sub hc1).congr_fun (fun s _ => by simp) measurableSet_Icc
  have hF2i : IntegrableOn (fun s => F2 s (y2 s)) (Icc 0 T) :=
    (hy2i.add hc2).congr_fun (fun s _ => by simp) measurableSet_Icc
  obtain ⟨π, hπm, hπmem, hπid, hπlip⟩ : ∃ π : ℝ → ℝ → ℝ, Measurable (Function.uncurry π) ∧
      (∀ s ∈ Icc 0 T, ∀ v, π s v ∈ Icc (y1 s) (y2 s)) ∧
      (∀ s ∈ Icc 0 T, ∀ v ∈ Icc (y1 s) (y2 s), π s v = v) ∧
      (∀ s v w, |π s v - π s w| ≤ |v - w|) := by
    refine ⟨fun s v => max (Y1 s) (min v (Y2 s)), ?_, ?_, ?_, ?_⟩
    · exact (hY1.measurable.comp measurable_fst).max
        (measurable_snd.min (hY2.measurable.comp measurable_fst))
    · intro s hs v
      show max (Y1 s) (min v (Y2 s)) ∈ Icc (y1 s) (y2 s)
      rw [hY1e s hs, hY2e s hs]
      exact ⟨le_max_left _ _, max_le (hy12 s hs) (min_le_right _ _)⟩
    · intro s hs v hv
      show max (Y1 s) (min v (Y2 s)) = v
      rw [hY1e s hs, hY2e s hs, min_eq_left hv.2, max_eq_right hv.1]
    · intro s v w
      exact clamp_lip _ _ _ _
  have hy1m : ∀ s ∈ Icc 0 T, y1 s ∈ Icc (y1 s) (y2 s) := fun s hs => ⟨le_rfl, hy12 s hs⟩
  have hy2m : ∀ s ∈ Icc 0 T, y2 s ∈ Icc (y1 s) (y2 s) := fun s hs => ⟨hy12 s hs, le_rfl⟩
  -- the clamped equation
  have hGm : Measurable (Function.uncurry fun s v => F0 s (π s v)) :=
    hF0.comp (measurable_fst.prodMk hπm)
  have hM : IntegrableOn (fun s => |F1 s (y1 s)| + |F2 s (y2 s)| + L * (Y2 s - Y1 s))
      (Icc 0 T) :=
    (hF1i.abs.add hF2i.abs).add ((hY2.sub hY1).integrableOn_Icc.const_mul L)
  have hGb : ∀ s ∈ Icc 0 T, ∀ v, |F0 s (π s v)| ≤
      |F1 s (y1 s)| + |F2 s (y2 s)| + L * (Y2 s - Y1 s) := by
    intro s hs v
    have hq := hπmem s hs v
    have hl1 := (hLip s hs _ hq (y1 s) (hy1m s hs)).2.1
    have hl2 := (hLip s hs _ hq (y2 s) (hy2m s hs)).2.2
    have e1 : L * |π s v - y1 s| ≤ L * (y2 s - y1 s) :=
      mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith [hq.1])]; linarith [hq.2]) hL
    have e2 : L * |π s v - y2 s| ≤ L * (y2 s - y1 s) :=
      mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith [hq.2])]; linarith [hq.1]) hL
    have a1 := abs_le.mp hl1
    have a2 := abs_le.mp hl2
    have b1 := neg_abs_le (F1 s (y1 s))
    have b2 := le_abs_self (F2 s (y2 s))
    have b3 := abs_nonneg (F1 s (y1 s))
    have b4 := abs_nonneg (F2 s (y2 s))
    have hFq := hF s hs (π s v)
    rw [hY1e s hs, hY2e s hs, abs_le]
    constructor <;> linarith [hFq.1, hFq.2]
  have hGl : ∀ s ∈ Icc 0 T, ∀ v w, |F0 s (π s v) - F0 s (π s w)| ≤ L * |v - w| :=
    fun s hs v w => (hLip s hs _ (hπmem s hs v) _ (hπmem s hs w)).1.trans
      (mul_le_mul_of_nonneg_left (hπlip s v w) hL)
  obtain ⟨y0, hy0c, hy0i, hy0e⟩ := picard_exists (h := h0) hT0 hL (fun s v => F0 s (π s v))
    hGm _ hM hGb hGl
  have hy0i' : IntegrableOn (fun s => F0 s (π s (y0 s))) (Icc 0 T) := hy0i
  have hy0e' : ∀ t ∈ Icc 0 T, y0 t = h0 + ∫ s in t..T, F0 s (π s (y0 s)) := hy0e
  have hπy0 : Measurable (fun s => π s (y0 s)) := hπm.comp (measurable_id.prodMk hy0c.measurable)
  -- lower comparison
  obtain ⟨β1, hβ1, hβ1m⟩ : ∃ β : ℝ → ℝ,
      (∀ s, β s = max (-L) (min ((F1 s (π s (y0 s)) - F1 s (Y1 s)) / (y0 s - Y1 s)) L)) ∧
        Measurable β := by
    refine ⟨_, fun s => rfl, ?_⟩
    have h1 : Measurable (fun s => F1 s (π s (y0 s))) := hF1.comp (measurable_id.prodMk hπy0)
    have h2 : Measurable (fun s => F1 s (Y1 s)) := hF1.comp (measurable_id.prodMk hY1.measurable)
    exact measurable_const.max
      (((h1.sub h2).div (hy0c.measurable.sub hY1.measurable)).min measurable_const)
  have hβ1b : ∀ s, |β1 s| ≤ L := fun s => by rw [hβ1]; exact abs_clampL_le hL _
  have low := comp_nonneg (T := T) (A := h0 - (h1 - C1)) (C := C1) (L := L) (β := β1)
    (k := fun s => F0 s (π s (y0 s)) - (F1 s (y1 s) + c1 s)) (d := fun s => y0 s - y1 s)
    (c := c1) hβ1m hβ1b (hy0i'.sub hy1i) hc1
    (by
      intro t ht
      have e1 : y1 t = h1 - C1 + ∫ s in t..T, (F1 s (y1 s) + c1 s) := (hy1 t ht).2
      show y0 t - y1 t = h0 - (h1 - C1) + ∫ s in t..T, (F0 s (π s (y0 s)) - (F1 s (y1 s) + c1 s))
      rw [intervalIntegral.integral_sub (ii_of hy0i' ht) (ii_of hy1i ht), e1, hy0e' t ht]; ring)
    (by
      intro s hs
      show β1 s * (y0 s - y1 s) - c1 s ≤ F0 s (π s (y0 s)) - (F1 s (y1 s) + c1 s)
      have hq := hπmem s hs (y0 s)
      have hlip1 : |F1 s (π s (y0 s)) - F1 s (y1 s)| ≤ L * |y0 s - y1 s| := by
        refine (hLip s hs _ hq (y1 s) (hy1m s hs)).2.1.trans (mul_le_mul_of_nonneg_left ?_ hL)
        have e := hπid s hs (y1 s) (hy1m s hs)
        calc |π s (y0 s) - y1 s| = |π s (y0 s) - π s (y1 s)| := by rw [e]
          _ ≤ |y0 s - y1 s| := hπlip s _ _
      have e3 : β1 s * (y0 s - y1 s) = F1 s (π s (y0 s)) - F1 s (y1 s) := by
        rw [hβ1, hY1e s hs]; exact ratio_clamp hlip1
      have hF' := (hF s hs (π s (y0 s))).1
      rw [e3]; linarith)
    (hC1 β1 hβ1m hβ1b) (by linarith [hh.1])
  -- upper comparison
  obtain ⟨β2, hβ2, hβ2m⟩ : ∃ β : ℝ → ℝ,
      (∀ s, β s = max (-L) (min ((F2 s (Y2 s) - F2 s (π s (y0 s))) / (Y2 s - y0 s)) L)) ∧
        Measurable β := by
    refine ⟨_, fun s => rfl, ?_⟩
    have h1 : Measurable (fun s => F2 s (π s (y0 s))) := hF2.comp (measurable_id.prodMk hπy0)
    have h2 : Measurable (fun s => F2 s (Y2 s)) := hF2.comp (measurable_id.prodMk hY2.measurable)
    exact measurable_const.max
      (((h2.sub h1).div (hY2.measurable.sub hy0c.measurable)).min measurable_const)
  have hβ2b : ∀ s, |β2 s| ≤ L := fun s => by rw [hβ2]; exact abs_clampL_le hL _
  have up := comp_nonneg (T := T) (A := h2 + C2 - h0) (C := C2) (L := L) (β := β2)
    (k := fun s => (F2 s (y2 s) - c2 s) - F0 s (π s (y0 s))) (d := fun s => y2 s - y0 s)
    (c := c2) hβ2m hβ2b (hy2i.sub hy0i') hc2
    (by
      intro t ht
      have e1 : y2 t = h2 + C2 + ∫ s in t..T, (F2 s (y2 s) - c2 s) := (hy2 t ht).2
      show y2 t - y0 t = h2 + C2 - h0 + ∫ s in t..T, ((F2 s (y2 s) - c2 s) - F0 s (π s (y0 s)))
      rw [intervalIntegral.integral_sub (ii_of hy2i ht) (ii_of hy0i' ht), e1, hy0e' t ht]; ring)
    (by
      intro s hs
      show β2 s * (y2 s - y0 s) - c2 s ≤ (F2 s (y2 s) - c2 s) - F0 s (π s (y0 s))
      have hq := hπmem s hs (y0 s)
      have hlip2 : |F2 s (y2 s) - F2 s (π s (y0 s))| ≤ L * |y2 s - y0 s| := by
        refine (hLip s hs (y2 s) (hy2m s hs) _ hq).2.2.trans (mul_le_mul_of_nonneg_left ?_ hL)
        have e := hπid s hs (y2 s) (hy2m s hs)
        calc |y2 s - π s (y0 s)| = |π s (y2 s) - π s (y0 s)| := by rw [e]
          _ ≤ |y2 s - y0 s| := hπlip s _ _
      have e3 : β2 s * (y2 s - y0 s) = F2 s (y2 s) - F2 s (π s (y0 s)) := by
        rw [hβ2, hY2e s hs]; exact ratio_clamp hlip2
      have hF' := (hF s hs (π s (y0 s))).2
      rw [e3]; linarith)
    (hC2 β2 hβ2m hβ2b) (by linarith [hh.2])
  have hband : ∀ t ∈ Icc 0 T, y1 t ≤ y0 t ∧ y0 t ≤ y2 t := by
    intro t ht
    have a1 : 0 ≤ y0 t - y1 t := low t ht
    have a2 : 0 ≤ y2 t - y0 t := up t ht
    constructor <;> linarith
  have heq : EqOn (fun s => F0 s (π s (y0 s))) (fun s => F0 s (y0 s)) (Icc 0 T) := by
    intro s hs
    show F0 s (π s (y0 s)) = F0 s (y0 s)
    rw [hπid s hs (y0 s) (hband s hs)]
  have hsol : SolvesBackwardODE T h0 F0 y0 := by
    intro t ht
    have hi : IntegrableOn (fun s => F0 s (y0 s)) (Icc 0 T) :=
      hy0i'.congr_fun heq measurableSet_Icc
    refine ⟨hi.mono_set (Icc_subset_Icc ht.1 le_rfl), ?_⟩
    rw [hy0e' t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.2] at hs
    exact heq ⟨ht.1.trans hs.1, hs.2⟩
  refine ⟨y0, hsol, hband, ?_⟩
  intro y hy hyb t ht
  have hle1 := uniq_le hT0 hF0 hy hsol hL
    (fun s hs => (hLip s hs (y0 s) (hband s hs) (y s) (hyb s hs)).1) t ht
  have hle2 := uniq_le hT0 hF0 hsol hy hL
    (fun s hs => (hLip s hs (y s) (hyb s hs) (y0 s) (hband s hs)).1) t ht
  linarith
