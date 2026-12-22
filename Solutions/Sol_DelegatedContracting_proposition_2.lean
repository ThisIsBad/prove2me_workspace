import Mathlib
import Definitions.Def_DelegatedContracting_Procurement

set_option linter.all false
open MeasureTheory Set DelegatedContracting Filter Topology

namespace DP2

/-- subgradient inequality ⇒ envelope formula -/
theorem env {a b : ℝ} (hab : a ≤ b) {U g : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, U x + (y - x) * g x ≤ U y) :
    MonotoneOn g (Icc a b) ∧ IntervalIntegrable g volume a b ∧ ∫ x in a..b, g x = U b - U a := by
  have hm : MonotoneOn g (Icc a b) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with h1 | h1
    · rw [h1]
    · have h2 := h x hx y hy
      have h3 := h y hy x hx
      have : (y - x) * g x ≤ (y - x) * g y := by nlinarith
      exact le_of_mul_le_mul_left this (sub_pos.2 h1)
  have hi : IntervalIntegrable g volume a b := by
    apply MonotoneOn.intervalIntegrable; rwa [uIcc_of_le hab]
  refine ⟨hm, hi, ?_⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hc : ContinuousOn U (Icc a b) := by
    let K : ℝ := max |g a| |g b|
    have hK : ∀ x ∈ Icc a b, |g x| ≤ K := by
      intro x hx
      have h1 := hm ha hx hx.1
      have h2 := hm hx hb hx.2
      rw [abs_le]
      constructor
      · have := neg_abs_le (g a); have := le_max_left |g a| |g b|; linarith
      · have := le_abs_self (g b); have := le_max_right |g a| |g b|; linarith
    have hl : LipschitzOnWith (Real.toNNReal K) U (Icc a b) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a ha)
      rw [Real.coe_toNNReal _ hK0, Real.dist_eq, Real.dist_eq]
      have h1 := h x hx y hy
      have h2 := h y hy x hx
      have h3 := abs_le.1 (hK x hx)
      have h4 := abs_le.1 (hK y hy)
      rcases le_total x y with h5 | h5
      · rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
        rw [abs_le]; constructor <;> nlinarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
        rw [abs_le]; constructor <;> nlinarith
    exact hl.continuousOn
  refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le U g hab
    (s := {x ∈ Icc a b | ¬ ContinuousWithinAt g (Icc a b) x})
    hm.countable_not_continuousWithinAt hc ?_ hi
  rintro x ⟨hx, hxs⟩
  have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
  have hgc : ContinuousAt g x := by
    have : ContinuousWithinAt g (Icc a b) x := by
      by_contra hcon; exact hxs ⟨hx', hcon⟩
    exact this.continuousAt (Icc_mem_nhds hx.1 hx.2)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  have h1 : ∀ᶠ y in nhds x, |g y - g x| < c := by
    have := Metric.tendsto_nhds.1 hgc c hc0
    simpa [Real.dist_eq] using this
  filter_upwards [h1, Icc_mem_nhds hx.1 hx.2] with y hy hyI
  have h2 := h x hx' y hyI
  have h3 := h y hyI x hx'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h4 : |U y - U x - (y - x) * g x| ≤ |(y - x) * (g y - g x)| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ U y - U x - (y - x) * g x)]
    refine le_trans ?_ (le_abs_self _); linarith
  refine h4.trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)


/-- cost function -/
structure KK (k : ℝ → ℝ) : Prop where
  zero : k 0 = 0
  inc : StrictMonoOn k (Ici 0)
  conv : ConvexOn ℝ (Ici 0) k
  diff : ∀ x, 0 < x → DifferentiableAt ℝ k x

namespace KK
variable {k : ℝ → ℝ} (hk : KK k)
include hk

theorem mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : k x ≤ k y :=
  hk.inc.monotoneOn hx (hx.trans h) h
theorem nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ k x := by
  rw [← hk.zero]; exact hk.mono le_rfl hx

theorem supp {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) : k x + deriv k x * (y - x) ≤ k y := by
  have hd := (hk.diff x hx).hasDerivAt
  rcases lt_trichotomy x y with h | h | h
  · have h1 := hk.conv.le_slope_of_hasDerivAt (mem_Ici.2 hx.le) (mem_Ici.2 hy) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · subst h; simp
  · have h1 := hk.conv.slope_le_of_hasDerivAt (mem_Ici.2 hy) (mem_Ici.2 hx.le) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

theorem dpos {x : ℝ} (hx : 0 < x) : 0 < deriv k x := by
  have h1 := hk.supp hx le_rfl
  have h2 := hk.inc (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx
  rw [hk.zero] at h1 h2
  by_contra h; push Not at h; nlinarith

theorem dmono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : deriv k x ≤ deriv k y := by
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · have h1 := hk.supp hx (hx.trans h).le
    have h2 := hk.supp (hx.trans h) hx.le
    by_contra h3; push Not at h3; nlinarith
end KK

/-- weighted integral of a function with nonpositive upper tails -/
theorem tail {a : ℝ} (ha : a ≤ 1) {H w : ℝ → ℝ} (hH : Monotone H) (hH0 : ∀ z, 0 ≤ H z)
    (hw : Measurable w) {B : ℝ} (hB : ∀ z, |w z| ≤ B)
    (ht : ∀ s ∈ Icc a 1, ∫ z in s..1, w z ≤ 0) :
    ∫ z in a..1, H z * w z ≤ 0 := by
  set T := H 1 with hT
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let G : ℝ → ℝ → ℝ := fun z t => if t < H z then w z else 0
  have hGm : Measurable (fun p : ℝ × ℝ => G p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_snd (hH.measurable.comp measurable_fst))
      (hw.comp measurable_fst) measurable_const
  have hGi : Integrable (fun p : ℝ × ℝ => G p.1 p.2)
      ((volume.restrict (Ioc a 1)).prod (volume.restrict (Ioc 0 T))) := by
    refine Integrable.mono' (integrable_const B) hGm.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    show ‖(if p.2 < H p.1 then w p.1 else 0)‖ ≤ B
    split_ifs
    · exact hB _
    · simpa using hB0
  have h1 : ∀ z ∈ Ioc a 1, H z * w z = ∫ t in Ioc 0 T, G z t := by
    intro z hz
    have hzT : H z ≤ T := hH hz.2
    have : (fun t => G z t) = indicator (Iio (H z)) (fun _ => w z) := by
      funext t; simp [G, indicator]
    rw [this, setIntegral_indicator measurableSet_Iio]
    have h2 : Ioc 0 T ∩ Iio (H z) = Ioo 0 (H z) := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hzT⟩, h.2⟩⟩
    rw [h2]
    simp [measureReal_def, Real.volume_Ioo, hH0 z]
  rw [intervalIntegral.integral_of_le ha, setIntegral_congr_fun measurableSet_Ioc h1,
    integral_integral_swap (f := G) hGi]
  refine integral_nonpos_of_ae (Eventually.of_forall fun t => ?_)
  show ∫ z in Ioc a 1, G z t ≤ 0
  have h3 : (fun z => G z t) = indicator {z | t < H z} w := by
    funext z; simp [G, indicator]
  have hms : MeasurableSet {z | t < H z} := measurableSet_lt measurable_const hH.measurable
  rw [h3, setIntegral_indicator hms]
  set A := Ioc a 1 ∩ {z | t < H z} with hA
  rcases A.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  have hbd : BddBelow A := ⟨a, fun z hz => hz.1.1.le⟩
  set s := sInf A with hs
  have hsa : a ≤ s := le_csInf hne fun z hz => hz.1.1.le
  have hs1 : s ≤ 1 := by obtain ⟨z, hz⟩ := hne; exact (csInf_le hbd hz).trans hz.1.2
  have h4 : (A : Set ℝ) =ᵐ[volume] Ioc s 1 := by
    have h5 : ∀ᵐ z : ℝ, z ≠ s := by simp [ae_iff]
    filter_upwards [h5] with z hz
    refine propext ⟨fun h => ⟨lt_of_le_of_ne (csInf_le hbd h) (Ne.symm hz), h.1.2⟩, fun h => ?_⟩
    obtain ⟨y, hy, hyz⟩ := exists_lt_of_csInf_lt hne h.1
    exact ⟨⟨hy.1.1.trans hyz, h.2⟩, lt_of_lt_of_le hy.2 (hH hyz.le)⟩
  rw [setIntegral_congr_set h4, ← intervalIntegral.integral_of_le hs1]
  exact ht s ⟨hsa, hs1⟩

theorem bdd_ii {w : ℝ → ℝ} (hw : Measurable w) {B : ℝ} (hB : ∀ z, |w z| ≤ B) (x y : ℝ) :
    IntervalIntegrable w volume x y := by
  refine (intervalIntegrable_const (c := B)).mono_fun hw.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  show |w z| ≤ |B|
  exact (hB z).trans (le_abs_self B)

/-- **Key inequality** on the line -/
theorem key {k : ℝ → ℝ} (hk : KK k) {a : ℝ} (ha : a ≤ 1) {G p q : ℝ → ℝ} (hG : Monotone G)
    (hG0 : ∀ z, 0 < G z) {BG : ℝ} (hGB : ∀ z, G z ≤ BG) (hp : Antitone p) (hq : Antitone q) (hp0 : ∀ z, p z ∈ Icc (0:ℝ) 1)
    (hq0 : ∀ z, q z ∈ Icc (0:ℝ) 1)
    (ht : ∀ s ∈ Icc a 1, ∫ z in s..1, k (q z) ≤ ∫ z in s..1, k (p z)) :
    ∫ z in a..1, G z * q z ≤ ∫ z in a..1, G z * p z := by
  classical
  have hKp : Antitone fun z => k (p z) := fun x y h => hk.mono (hp0 y).1 (hp h)
  have hKq : Antitone fun z => k (q z) := fun x y h => hk.mono (hq0 y).1 (hq h)
  have hKpb : ∀ z, k (p z) ∈ Icc 0 (k 1) := fun z => ⟨hk.nonneg (hp0 z).1, hk.mono (hp0 z).1 (hp0 z).2⟩
  have hKqb : ∀ z, k (q z) ∈ Icc 0 (k 1) := fun z => ⟨hk.nonneg (hq0 z).1, hk.mono (hq0 z).1 (hq0 z).2⟩
  let w : ℝ → ℝ := fun z => k (q z) - k (p z)
  have hw : Measurable w := hKq.measurable.sub hKp.measurable
  have hwB : ∀ z, |w z| ≤ k 1 := fun z => by
    have h1 := hKpb z; have h2 := hKqb z
    simp only [w]; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hBG : 0 ≤ BG := (hG0 0).le.trans (hGB 0)
  -- on `{p = 0}`, `q = 0` a.e.
  have hz : ∀ᵐ z : ℝ, z ∈ Ioc a 1 → p z = 0 → q z = 0 := by
    have hsub : {z | z ∈ Ioc a 1 ∧ p z = 0 ∧ q z ≠ 0}.Subsingleton := by
      have hh : ∀ x ∈ {z | z ∈ Ioc a 1 ∧ p z = 0 ∧ q z ≠ 0},
          ∀ y ∈ {z | z ∈ Ioc a 1 ∧ p z = 0 ∧ q z ≠ 0}, ¬ x < y := by
        rintro x ⟨hx, hpx, -⟩ y ⟨hy, -, hqy⟩ hxy
        have h1 := ht x ⟨hx.1.le, hx.2⟩
        have h2 : ∫ z in x..1, k (p z) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => 0)]
          · simp
          · intro z hz
            rw [uIcc_of_le hx.2] at hz
            have : p z = 0 := le_antisymm (hpx ▸ hp hz.1) (hp0 z).1
            simp only [this, hk.zero]
        have h3 : (y - x) * k (q y) ≤ ∫ z in x..y, k (q z) := by
          have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => k (q y)) hxy.le
            intervalIntegrable_const (hKq.intervalIntegrable) (fun z hz => hKq hz.2)
          simpa using this
        have h4 : 0 ≤ ∫ z in y..1, k (q z) :=
          intervalIntegral.integral_nonneg hy.2 fun z _ => (hKqb z).1
        have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (f := fun z => k (q z)) (a := x) (b := y) (c := 1) hKq.intervalIntegrable
          hKq.intervalIntegrable
        have h6 : 0 < k (q y) := by
          have := hk.inc (mem_Ici.2 le_rfl) (mem_Ici.2 (hq0 y).1) (lt_of_le_of_ne (hq0 y).1 (Ne.symm hqy))
          rwa [hk.zero] at this
        have : 0 < (y - x) * k (q y) := mul_pos (sub_pos.2 hxy) h6
        linarith
      intro x hx y hy
      exact le_antisymm (not_lt.1 (hh y hy x hx)) (not_lt.1 (hh x hx y hy))
    have h0 := hsub.measure_zero (volume : Measure ℝ)
    filter_upwards [compl_mem_ae_iff.2 h0] with z hz h1 h2
    by_contra h3; exact hz ⟨h1, h2, h3⟩
  let ψ : ℕ → ℝ → ℝ := fun N z => if p z = 0 then (N:ℝ) else min (1 / deriv k (p z)) N
  let r : ℕ → ℝ → ℝ := fun N z => if p z ≠ 0 ∧ (N:ℝ) < 1 / deriv k (p z) then 2 else 0
  have hppos : ∀ z, p z ≠ 0 → 0 < p z := fun z h => lt_of_le_of_ne (hp0 z).1 (Ne.symm h)
  have hψ0 : ∀ N z, 0 ≤ ψ N z := by
    intro N z; simp only [ψ]; split_ifs with h
    · positivity
    · exact le_min (one_div_nonneg.2 (hk.dpos (hppos z h)).le) (by positivity)
  have hψN : ∀ N z, ψ N z ≤ N := by
    intro N z; simp only [ψ]; split_ifs with h
    · exact le_rfl
    · exact min_le_right _ _
  have hψm : ∀ N, Monotone (ψ N) := by
    intro N x y hxy
    by_cases hy : p y = 0
    · have : ψ N y = N := by simp [ψ, hy]
      rw [this]; exact hψN N x
    · have hx : p x ≠ 0 := fun h => hy (le_antisymm (h ▸ hp hxy) (hp0 y).1)
      simp only [ψ, hx, hy, if_false]
      exact min_le_min_right _ (one_div_le_one_div_of_le (hk.dpos (hppos y hy))
        (hk.dmono (hppos y hy) (hp hxy)))
  have hdm : Antitone fun z => (if p z = 0 then 0 else deriv k (p z)) := by
    intro x y hxy
    by_cases hy : p y = 0
    · simp only [hy, if_true]; split_ifs with h
      · exact le_rfl
      · exact (hk.dpos (hppos x h)).le
    · have hx : p x ≠ 0 := fun h => hy (le_antisymm (h ▸ hp hxy) (hp0 y).1)
      simp only [hx, hy, if_false]
      exact hk.dmono (hppos y hy) (hp hxy)
  have hrm : ∀ N, Measurable (r N) := by
    intro N
    have : r N = fun z => if p z ≠ 0 ∧ (N:ℝ) < 1 / (if p z = 0 then 0 else deriv k (p z)) then 2 else 0 := by
      funext z; simp only [r]
      by_cases h : p z = 0 <;> simp [h]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hp.measurable (measurableSet_singleton 0).compl).inter
      (measurableSet_lt measurable_const (hdm.measurable.const_div 1))
  have hrb : ∀ N z, r N z ∈ Icc (0:ℝ) 2 := by
    intro N z; simp only [r]; split_ifs <;> constructor <;> norm_num
  -- pointwise inequality
  have hpt : ∀ N : ℕ, ∀ᵐ z : ℝ, z ∈ Ioc a 1 →
      G z * q z - G z * p z ≤ (G z * ψ N z) * w z + G z * r N z := by
    intro N
    filter_upwards [hz] with z h0 hzI
    have h0 := h0 hzI
    suffices h : q z - p z ≤ ψ N z * w z + r N z by
      have := mul_le_mul_of_nonneg_left h (hG0 z).le; linarith
    by_cases h : p z = 0
    · have h1 := h0 h
      have h2 : w z = 0 := by simp [w, h, h1]
      rw [h2, h, h1]; linarith [(hrb N z).1]
    · have hpz := hppos z h
      have hd := hk.dpos hpz
      have h1 := hk.supp hpz (hq0 z).1
      by_cases h2 : (N:ℝ) < 1 / deriv k (p z)
      · have h3 : ψ N z = N := by simp only [ψ, h, if_false]; exact min_eq_right h2.le
        have h4 : r N z = 2 := by simp only [r]; rw [if_pos ⟨h, h2⟩]
        rw [h3, h4]
        have h5 := hk.supp hpz le_rfl
        rw [hk.zero] at h5
        have h6 : (N:ℝ) * k (p z) ≤ p z := by
          calc (N:ℝ) * k (p z) ≤ 1 / deriv k (p z) * k (p z) :=
                mul_le_mul_of_nonneg_right h2.le (hKpb z).1
            _ ≤ p z := by rw [one_div, inv_mul_le_iff₀ hd]; linarith
        have h7 : 0 ≤ (N:ℝ) * k (q z) := mul_nonneg (by positivity) (hKqb z).1
        simp only [w]; rw [mul_sub]
        linarith [(hp0 z).1, (hp0 z).2, (hq0 z).2]
      · have h3 : ψ N z = 1 / deriv k (p z) := by
          simp only [ψ, h, if_false]; exact min_eq_left (not_lt.1 h2)
        rw [h3]
        have h4 : q z - p z ≤ 1 / deriv k (p z) * w z := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hd]; simp only [w]; linarith
        linarith [(hrb N z).1]
  have hGm := hG.measurable
  have hii1 : IntervalIntegrable (fun z => G z * q z) volume a 1 :=
    bdd_ii (hGm.mul hq.measurable) (B := BG * 1) (fun z => by
      show |G z * q z| ≤ _
      rw [abs_mul, abs_of_pos (hG0 z), abs_of_nonneg (hq0 z).1]
      exact mul_le_mul (hGB z) (hq0 z).2 (hq0 z).1 hBG) _ _
  have hii2 : IntervalIntegrable (fun z => G z * p z) volume a 1 :=
    bdd_ii (hGm.mul hp.measurable) (B := BG * 1) (fun z => by
      show |G z * p z| ≤ _
      rw [abs_mul, abs_of_pos (hG0 z), abs_of_nonneg (hp0 z).1]
      exact mul_le_mul (hGB z) (hp0 z).2 (hp0 z).1 hBG) _ _
  have hrB : ∀ N z, |G z * r N z| ≤ BG * 2 := fun N z => by
    rw [abs_mul, abs_of_pos (hG0 z), abs_of_nonneg (hrb N z).1]
    exact mul_le_mul (hGB z) (hrb N z).2 (hrb N z).1 hBG
  have hstep : ∀ N : ℕ, (∫ z in a..1, G z * q z) - ∫ z in a..1, G z * p z ≤
      ∫ z in a..1, G z * r N z := by
    intro N
    have hHB : ∀ z, |(G z * ψ N z) * w z| ≤ (BG * N) * k 1 := fun z => by
      rw [abs_mul, abs_mul, abs_of_pos (hG0 z), abs_of_nonneg (hψ0 N z)]
      exact mul_le_mul (mul_le_mul (hGB z) (hψN N z) (hψ0 N z) hBG) (hwB z) (abs_nonneg _)
        (mul_nonneg hBG (by positivity))
    have hi1 : IntervalIntegrable (fun z => (G z * ψ N z) * w z) volume a 1 := bdd_ii ((hGm.mul (hψm N).measurable).mul hw) hHB a 1
    have hi2 : IntervalIntegrable (fun z => G z * r N z) volume a 1 := bdd_ii (hGm.mul (hrm N)) (hrB N) a 1
    have h1 : ∫ z in a..1, (G z * ψ N z) * w z ≤ 0 := by
      refine tail ha (H := fun z => G z * ψ N z)
        (fun x y h => mul_le_mul (hG h) (hψm N h) (hψ0 N x) (hG0 y).le)
        (fun z => mul_nonneg (hG0 z).le (hψ0 N z)) hw hwB ?_
      intro s hs
      simp only [w]
      rw [intervalIntegral.integral_sub hKq.intervalIntegrable hKp.intervalIntegrable]
      linarith [ht s hs]
    rw [← intervalIntegral.integral_sub hii1 hii2]
    have h2 : ∫ z in a..1, (G z * q z - G z * p z) ≤
        ∫ z in a..1, ((G z * ψ N z) * w z + G z * r N z) := by
      rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
      refine setIntegral_mono_ae_restrict ?_ ?_ ?_
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1 (hii1.sub hii2))
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1 (hi1.add hi2))
      · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]; exact hpt N
    rw [intervalIntegral.integral_add hi1 hi2] at h2
    linarith
  have hlim : Tendsto (fun N : ℕ => ∫ z in a..1, G z * r N z) atTop (𝓝 (∫ z in a..1, (0:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => BG * 2)
      (Eventually.of_forall fun N => (hGm.mul (hrm N)).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun z _ => hrB N z)
      intervalIntegrable_const (Eventually.of_forall fun z _ => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N0, hN0⟩ := exists_nat_ge (1 / deriv k (p z))
    filter_upwards [eventually_ge_atTop N0] with N hN
    have : r N z = 0 := by
      simp only [r]; rw [if_neg]
      rintro ⟨_, h⟩
      have : (N0:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [this, mul_zero]
  have := ge_of_tendsto' hlim hstep
  simp at this
  linarith


section S
variable {a : ℝ} (ha : a ≤ 1)

/-- extension to the line -/
noncomputable def ex (q : Icc a 1 → ℝ) (z : ℝ) : ℝ := q (projIcc a 1 ha z)

theorem ex_val (q : Icc a 1 → ℝ) (s : Icc a 1) : ex ha q s = q s := by
  unfold ex; rw [projIcc_val]
theorem ex_mem (q : Icc a 1 → ℝ) {z : ℝ} (hz : z ∈ Icc a 1) : ex ha q z = q ⟨z, hz⟩ := by
  unfold ex; rw [projIcc_of_mem ha hz]
theorem ex_anti {q : Icc a 1 → ℝ} (hq : Antitone q) : Antitone (ex ha q) :=
  fun _ _ h => hq (monotone_projIcc ha h)

def one : Icc a 1 := ⟨1, ha, le_rfl⟩

include ha

/-- the density as a globally monotone function -/
theorem lawμ (μ : Measure (Icc a 1)) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hg : ∀ x ∈ Icc a 1, (μ {s : Icc a 1 | (s : ℝ) ≤ x}).toReal = ∫ t in a..x, g t)
    (hgpos : ∀ s ∈ Icc a 1, 0 < g s) (hginc : MonotoneOn g (Icc a 1)) :
    ∃ G : ℝ → ℝ, Monotone G ∧ (∀ z, 0 < G z) ∧ (∀ z, G z ≤ g 1) ∧
      μ.map Subtype.val = (volume.restrict (Icc a 1)).withDensity (fun z => ENNReal.ofReal (G z)) := by
  let G : ℝ → ℝ := fun z => g (projIcc a 1 ha z)
  have hGm : Monotone G := fun x y h => hginc (projIcc a 1 ha x).2 (projIcc a 1 ha y).2
    (monotone_projIcc ha h)
  have hG0 : ∀ z, 0 < G z := fun z => hgpos _ (projIcc a 1 ha z).2
  have hGB : ∀ z, G z ≤ g 1 := fun z => hginc (projIcc a 1 ha z).2 ⟨ha, le_rfl⟩ (projIcc a 1 ha z).2.2
  refine ⟨G, hGm, hG0, hGB, ?_⟩
  have hGi : IntegrableOn G (Icc a 1) := by
    refine Integrable.mono' (integrable_const (g 1)) hGm.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hG0 z)]; exact hGB z
  have hpm : IsProbabilityMeasure (μ.map (Subtype.val : Icc a 1 → ℝ)) :=
    Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  by_cases hx : x < a
  · have h1 : (Subtype.val : Icc a 1 → ℝ) ⁻¹' Iic x = ∅ := by
      ext s; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hx.trans_le s.2.1
    have h2 : Iic x ∩ Icc a 1 = ∅ := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2.1]
    rw [h1, h2]; simp
  · push Not at hx
    have hy : min x 1 ∈ Icc a 1 := ⟨le_min hx ha, min_le_right _ _⟩
    have h1 : (Subtype.val : Icc a 1 → ℝ) ⁻¹' Iic x = {s : Icc a 1 | (s:ℝ) ≤ min x 1} := by
      ext s; simp only [mem_preimage, mem_Iic, mem_setOf_eq, le_min_iff, s.2.2, and_true]
    have h2 : Iic x ∩ Icc a 1 = Icc a (min x 1) := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
    rw [h1, h2, ← ofReal_integral_eq_lintegral_ofReal
      (hGi.mono_set (Icc_subset_Icc_right hy.2)) (Eventually.of_forall fun z => (hG0 z).le),
      ← ENNReal.ofReal_toReal (measure_ne_top μ _), hg _ hy, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy.1]
    congr 1
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hy.1] at hz
    have : z ∈ Icc a 1 := ⟨hz.1, hz.2.trans hy.2⟩
    simp only [G, projIcc_of_mem ha this]

theorem int_law {μ : Measure (Icc a 1)} {G : ℝ → ℝ} (hGm : Monotone G) (hG0 : ∀ z, 0 < G z)
    (h : μ.map Subtype.val = (volume.restrict (Icc a 1)).withDensity (fun z => ENNReal.ofReal (G z)))
    {q : ℝ → ℝ} (hq : Measurable q) : ∫ s, q (s:ℝ) ∂μ = ∫ z in a..1, G z * q z := by
  have h1 : ∫ s, q (s:ℝ) ∂μ = ∫ z, q z ∂(μ.map Subtype.val) :=
    (integral_map measurable_subtype_coe.aemeasurable hq.aestronglyMeasurable).symm
  rw [h1, h, integral_withDensity_eq_integral_toReal_smul hGm.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha]
  refine intervalIntegral.integral_congr fun z _ => ?_
  simp only [ENNReal.toReal_ofReal (hG0 z).le, smul_eq_mul]

theorem ae_law {μ : Measure (Icc a 1)} {G : ℝ → ℝ} (hGm : Monotone G) (hG0 : ∀ z, 0 < G z)
    (h : μ.map Subtype.val = (volume.restrict (Icc a 1)).withDensity (fun z => ENNReal.ofReal (G z)))
    {p : ℝ → Prop} (hp : MeasurableSet {z | p z}) (hae : ∀ᵐ s : Icc a 1 ∂μ, p (s:ℝ)) :
    ∀ᵐ z ∂(volume.restrict (Icc a 1)), p z := by
  have h1 : ∀ᵐ z ∂(μ.map Subtype.val), p z := (ae_map_iff measurable_subtype_coe.aemeasurable hp).2 hae
  rw [h] at h1
  exact (withDensity_absolutelyContinuous' hGm.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun z => by simp [hG0 z])).ae_le h1

variable {k : ℝ → ℝ} (hk : KK k)
include hk

/-- integrated costs above `s` -/
noncomputable def R (k : ℝ → ℝ) (q : Icc a 1 → ℝ) (s : ℝ) : ℝ := ∫ z in s..1, k (ex ha q z)

theorem kex_anti {q : Icc a 1 → ℝ} (hq : Antitone q) (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) :
    Antitone fun z => k (ex ha q z) := fun x y h => hk.mono (hq0 _).1 (ex_anti ha hq h)

theorem R_cont {q : Icc a 1 → ℝ} (hq : Antitone q) (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) :
    Continuous (R ha k q) := by
  have h1 : Continuous fun s => ∫ z in (1:ℝ)..s, k (ex ha q z) :=
    intervalIntegral.continuous_primitive
      (fun _ _ => (kex_anti ha hk hq hq0).intervalIntegrable) 1
  have : R ha k q = fun s => - ∫ z in (1:ℝ)..s, k (ex ha q z) := by
    funext s; exact intervalIntegral.integral_symm _ _
  rw [this]; exact h1.neg

theorem R_nonneg {q : Icc a 1 → ℝ} (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) (s : Icc a 1) : 0 ≤ R ha k q s :=
  intervalIntegral.integral_nonneg s.2.2 fun _ _ => hk.nonneg (hq0 _).1

theorem R_sub {q : Icc a 1 → ℝ} (hq : Antitone q) (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) (x y : Icc a 1) :
    ((x:ℝ) - y) * k (q x) + R ha k q x ≤ R ha k q y := by
  have hK := kex_anti ha hk hq hq0
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun z => k (ex ha q z)) (a := y) (b := x) (c := 1) hK.intervalIntegrable hK.intervalIntegrable
  have h2 : ((x:ℝ) - y) * k (q x) ≤ ∫ z in (y:ℝ)..x, k (ex ha q z) := by
    have hx : k (q x) = k (ex ha q x) := by rw [ex_val]
    rw [hx]
    rcases le_total (y:ℝ) x with h | h
    · have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => k (ex ha q x)) h
        intervalIntegrable_const (hK.intervalIntegrable) (fun z hz => hK hz.2)
      simpa using this
    · have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => k (ex ha q x)) h
        (hK.intervalIntegrable) intervalIntegrable_const (fun z hz => hK hz.1)
      rw [intervalIntegral.integral_symm]
      simp at this; linarith
  unfold R; linarith

/-- the mechanism built from a decreasing quantity -/
noncomputable def mk (k : ℝ → ℝ) (q : Icc a 1 → ℝ) (s : Icc a 1) : ℝ × ℝ := (q s, s * k (q s) + R ha k q s)

theorem tmeas {q : Icc a 1 → ℝ} (hq : Antitone q) (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) :
    Measurable (fun s : Icc a 1 => (s:ℝ) * k (q s) + R ha k q s) := by
  have hkq : Antitone fun s => k (q s) := fun x y h => hk.mono (hq0 y).1 (hq h)
  exact (measurable_subtype_coe.mul hkq.measurable).add
    ((R_cont ha hk hq hq0).measurable.comp measurable_subtype_coe)

theorem tint (ha0 : 0 ≤ a) (μ : Measure (Icc a 1)) [IsProbabilityMeasure μ]
    {q : Icc a 1 → ℝ} (hq : Antitone q) (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) :
    Integrable (fun s : Icc a 1 => (s:ℝ) * k (q s) + R ha k q s) μ := by
  refine Integrable.mono' (integrable_const (k 1 + R ha k q a))
    (tmeas ha hk hq hq0).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  have h1 := R_nonneg ha hk hq0 s
  have h2 := hk.nonneg (hq0 s).1
  have h3 := hk.mono (hq0 s).1 (hq0 s).2
  have h4 : 0 ≤ (s:ℝ) := ha0.trans s.2.1
  have h5 := R_sub ha hk hq hq0 s ⟨a, le_rfl, ha⟩
  have h6 : 0 ≤ ((s:ℝ) - a) * k (q s) := mul_nonneg (sub_nonneg.2 s.2.1) h2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : (s:ℝ) * k (q s) ≤ 1 * k 1 := mul_le_mul s.2.2 h3 h2 zero_le_one
  simp only at h5
  linarith

theorem mk_mech (ha0 : 0 ≤ a) (μ : Measure (Icc a 1)) [IsProbabilityMeasure μ]
    {q : Icc a 1 → ℝ} (hq : Antitone q) (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) :
    IsScreeningMechanism μ (fun s q => (s:ℝ) * k q) (mk ha k q) := by
  refine ⟨hq.measurable.prodMk (tmeas ha hk hq hq0), hq0, fun s s' => ?_, fun s => ?_,
    tint ha hk ha0 μ hq hq0⟩
  · have := R_sub ha hk hq hq0 s' s
    simp only [mk]; linarith
  · have := R_nonneg ha hk hq0 s
    simp only [mk]; linarith

/-- structure of incentive compatible mechanisms -/
theorem mech_str {m : Icc a 1 → ℝ × ℝ} (h0 : ∀ s, (m s).1 ∈ Icc (0:ℝ) 1)
    (hIC : ∀ s s' : Icc a 1, (m s').2 - s * k (m s').1 ≤ (m s).2 - s * k (m s).1) :
    Antitone (fun s => (m s).1) ∧ ∀ s, (m s).2 = ((m (one ha)).2 - k (m (one ha)).1) +
      (s * k (m s).1 + R ha k (fun s => (m s).1) s) := by
  have hanti : Antitone (fun s => (m s).1) := by
    intro x y hxy
    rcases eq_or_lt_of_le hxy with h | h
    · rw [h]
    · have h1 := hIC x y
      have h2 := hIC y x
      have h3 : (x:ℝ) < y := h
      have h4 : k (m y).1 ≤ k (m x).1 := by
        by_contra hc; push Not at hc; nlinarith
      exact (hk.inc.le_iff_le (mem_Ici.2 (h0 y).1) (mem_Ici.2 (h0 x).1)).1 h4
  refine ⟨hanti, fun s => ?_⟩
  have h := env (a := s) (b := 1) s.2.2
    (U := fun z => ex ha (fun s => (m s).2) z - z * k (ex ha (fun s => (m s).1) z))
    (g := fun z => - k (ex ha (fun s => (m s).1) z)) (fun x hx y hy => by
      have hx' : x ∈ Icc a 1 := ⟨s.2.1.trans hx.1, hx.2⟩
      have hy' : y ∈ Icc a 1 := ⟨s.2.1.trans hy.1, hy.2⟩
      simp only [ex_mem ha _ hx', ex_mem ha _ hy']
      have := hIC ⟨y, hy'⟩ ⟨x, hx'⟩
      simp only at this; linarith)
  have h1 := h.2.2
  rw [intervalIntegral.integral_neg] at h1
  have e1 : ∀ q : Icc a 1 → ℝ, ex ha q 1 = q (one ha) := fun q => ex_mem ha q ⟨ha, le_rfl⟩
  simp only [ex_val, e1, one_mul] at h1
  unfold R; linarith

end S


section F
variable {a : ℝ} (ha : a ≤ 1) (ha0 : 0 ≤ a) {k : ℝ → ℝ} (hk : KK k)
  (μ : Measure (Icc a 1)) [IsProbabilityMeasure μ]
include hk ha0

noncomputable def A (k : ℝ → ℝ) (μ : Measure (Icc a 1)) (q : Icc a 1 → ℝ) : ℝ :=
  ∫ s, ((s:ℝ) * k (q s) + R ha k q s) ∂μ

omit hk ha0 in
theorem qint {q : Icc a 1 → ℝ} (hq : Antitone q) (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) : Integrable q μ := by
  refine Integrable.mono' (integrable_const (1:ℝ)) hq.measurable.aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hq0 s).1]; exact (hq0 s).2

theorem J_eq (b : ℝ) {m : Icc a 1 → ℝ × ℝ} (hm : IsScreeningMechanism μ (fun s q => (s:ℝ) * k q) m) :
    ∫ s, (b * (m s).1 - (m s).2) ∂μ = b * ∫ s, (m s).1 ∂μ -
      (((m (one ha)).2 - k (m (one ha)).1) + A ha k μ (fun s => (m s).1)) := by
  obtain ⟨h1, h2⟩ := mech_str ha hk hm.2.1 hm.2.2.1
  rw [integral_sub ((qint μ h1 hm.2.1).const_mul b) hm.2.2.2.2, integral_const_mul]
  congr 1
  rw [integral_congr_ae (Eventually.of_forall h2), integral_add (integrable_const _)
    (tint ha hk ha0 μ h1 hm.2.1)]
  simp [A]

theorem U1_nonneg {m : Icc a 1 → ℝ × ℝ} (hm : IsScreeningMechanism μ (fun s q => (s:ℝ) * k q) m) :
    0 ≤ (m (one ha)).2 - k (m (one ha)).1 := by
  have := hm.2.2.2.1 (one ha)
  simpa [one] using this

/-- value of a decreasing quantity profile -/
theorem J_mk (b : ℝ) {q : Icc a 1 → ℝ} (hq : Antitone q) (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) :
    ∫ s, (b * (mk ha k q s).1 - (mk ha k q s).2) ∂μ = b * ∫ s, q s ∂μ - A ha k μ q := by
  rw [J_eq ha ha0 hk μ b (mk_mech ha hk ha0 μ hq hq0)]
  have : (mk ha k q (one ha)).2 - k (mk ha k q (one ha)).1 = 0 := by
    simp [mk, one, R]
  rw [this, zero_add]; rfl

theorem sol_facts {b : ℝ} {m : Icc a 1 → ℝ × ℝ}
    (hm : IsScreeningSolution μ (fun s q => (s:ℝ) * k q) b m) :
    Antitone (fun s => (m s).1) ∧ (∀ s, (m s).2 = s * k (m s).1 + R ha k (fun s => (m s).1) s) ∧
    ∀ q : Icc a 1 → ℝ, Antitone q → (∀ s, q s ∈ Icc (0:ℝ) 1) →
      b * ∫ s, q s ∂μ - A ha k μ q ≤ b * ∫ s, (m s).1 ∂μ - A ha k μ (fun s => (m s).1) := by
  obtain ⟨h1, h2⟩ := mech_str ha hk hm.1.2.1 hm.1.2.2.1
  have h3 : ∀ q : Icc a 1 → ℝ, Antitone q → (∀ s, q s ∈ Icc (0:ℝ) 1) →
      b * ∫ s, q s ∂μ - A ha k μ q ≤ b * ∫ s, (m s).1 ∂μ -
        (((m (one ha)).2 - k (m (one ha)).1) + A ha k μ (fun s => (m s).1)) := by
    intro q hq hq0
    rw [← J_eq ha ha0 hk μ b hm.1, ← J_mk ha ha0 hk μ b hq hq0]
    exact hm.2 _ (mk_mech ha hk ha0 μ hq hq0)
  have h4 := U1_nonneg ha ha0 hk μ hm.1
  have h5 := h3 _ h1 hm.1.2.1
  have h6 : (m (one ha)).2 - k (m (one ha)).1 = 0 := by linarith
  refine ⟨h1, fun s => by rw [h2 s, h6, zero_add], fun q hq hq0 => ?_⟩
  have := h3 q hq hq0
  rw [h6, zero_add] at this; exact this

theorem A_mod {p q : Icc a 1 → ℝ} (hp : Antitone p) (hq : Antitone q) (hp0 : ∀ s, p s ∈ Icc (0:ℝ) 1)
    (hq0 : ∀ s, q s ∈ Icc (0:ℝ) 1) :
    A ha k μ (fun s => min (p s) (q s)) + A ha k μ (fun s => max (p s) (q s)) = A ha k μ p + A ha k μ q := by
  have hmin : Antitone (fun s => min (p s) (q s)) := fun x y h => min_le_min (hp h) (hq h)
  have hmax : Antitone (fun s => max (p s) (q s)) := fun x y h => max_le_max (hp h) (hq h)
  have hmin0 : ∀ s, min (p s) (q s) ∈ Icc (0:ℝ) 1 := fun s =>
    ⟨le_min (hp0 s).1 (hq0 s).1, (min_le_left _ _).trans (hp0 s).2⟩
  have hmax0 : ∀ s, max (p s) (q s) ∈ Icc (0:ℝ) 1 := fun s =>
    ⟨(hp0 s).1.trans (le_max_left _ _), max_le (hp0 s).2 (hq0 s).2⟩
  have hkk : ∀ x y : ℝ, k (min x y) + k (max x y) = k x + k y := by
    intro x y; rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  unfold A
  rw [← integral_add (tint ha hk ha0 μ hmin hmin0) (tint ha hk ha0 μ hmax hmax0),
    ← integral_add (tint ha hk ha0 μ hp hp0) (tint ha hk ha0 μ hq hq0)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hR : R ha k (fun s => min (p s) (q s)) s + R ha k (fun s => max (p s) (q s)) s =
      R ha k p s + R ha k q s := by
    unfold R
    rw [← intervalIntegral.integral_add (kex_anti ha hk hmin hmin0).intervalIntegrable
      (kex_anti ha hk hmax hmax0).intervalIntegrable,
      ← intervalIntegral.integral_add (kex_anti ha hk hp hp0).intervalIntegrable
      (kex_anti ha hk hq hq0).intervalIntegrable]
    exact intervalIntegral.integral_congr fun z _ => hkk _ _
  have := hkk (p s) (q s)
  show (s:ℝ) * k (min (p s) (q s)) + R ha k (fun s => min (p s) (q s)) s +
    ((s:ℝ) * k (max (p s) (q s)) + R ha k (fun s => max (p s) (q s)) s) = _
  dsimp only
  linear_combination (s:ℝ) * this + hR

/-- rents increase with the delegate's type -/
theorem rents {G : ℝ → ℝ} (hGm : Monotone G) (hG0 : ∀ z, 0 < G z)
    (hlaw : μ.map Subtype.val = (volume.restrict (Icc a 1)).withDensity (fun z => ENNReal.ofReal (G z)))
    {b₁ b₂ : ℝ} (hb : b₁ < b₂) {m₁ m₂ : Icc a 1 → ℝ × ℝ}
    (h₁ : IsScreeningSolution μ (fun s q => (s:ℝ) * k q) b₁ m₁)
    (h₂ : IsScreeningSolution μ (fun s q => (s:ℝ) * k q) b₂ m₂) (s : Icc a 1) :
    R ha k (fun s => (m₁ s).1) s ≤ R ha k (fun s => (m₂ s).1) s := by
  obtain ⟨a1, -, c1⟩ := sol_facts ha ha0 hk μ h₁
  obtain ⟨a2, -, c2⟩ := sol_facts ha ha0 hk μ h₂
  have p0 := h₁.1.2.1
  have q0 := h₂.1.2.1
  set p := fun s => (m₁ s).1 with hp
  set q := fun s => (m₂ s).1 with hq
  have hmin : Antitone (fun s => min (p s) (q s)) := fun x y h => min_le_min (a1 h) (a2 h)
  have hmax : Antitone (fun s => max (p s) (q s)) := fun x y h => max_le_max (a1 h) (a2 h)
  have hmin0 : ∀ s, min (p s) (q s) ∈ Icc (0:ℝ) 1 := fun s =>
    ⟨le_min (p0 s).1 (q0 s).1, (min_le_left _ _).trans (p0 s).2⟩
  have hmax0 : ∀ s, max (p s) (q s) ∈ Icc (0:ℝ) 1 := fun s =>
    ⟨(p0 s).1.trans (le_max_left _ _), max_le (p0 s).2 (q0 s).2⟩
  have e1 : b₁ * ∫ s, min (p s) (q s) ∂μ - A ha k μ (fun s => min (p s) (q s)) ≤
    b₁ * ∫ s, p s ∂μ - A ha k μ p := c1 _ hmin hmin0
  have e2 : b₂ * ∫ s, max (p s) (q s) ∂μ - A ha k μ (fun s => max (p s) (q s)) ≤
    b₂ * ∫ s, q s ∂μ - A ha k μ q := c2 _ hmax hmax0
  have e3 := A_mod ha ha0 hk μ a1 a2 p0 q0
  have ip := qint μ a1 p0
  have iq := qint μ a2 q0
  have imin := qint μ hmin hmin0
  have imax := qint μ hmax hmax0
  have e4 : ∫ s, min (p s) (q s) ∂μ + ∫ s, max (p s) (q s) ∂μ = ∫ s, p s ∂μ + ∫ s, q s ∂μ := by
    rw [← integral_add imin imax, ← integral_add ip iq]
    exact integral_congr_ae (Eventually.of_forall fun s => min_add_max _ _)
  have e5 : ∫ s, max (p s) (q s) ∂μ ≤ ∫ s, q s ∂μ := by
    by_contra hc; push Not at hc
    have : 0 < (b₂ - b₁) * (∫ s, max (p s) (q s) ∂μ - ∫ s, q s ∂μ) :=
      mul_pos (sub_pos.2 hb) (sub_pos.2 hc)
    have e4' := congrArg (fun x => b₁ * x) e4
    simp only [mul_add] at e4'
    rw [mul_sub, sub_mul, sub_mul] at this
    linarith
  have e6 : ∀ᵐ s ∂μ, p s ≤ q s := by
    have h0 : 0 ≤ᵐ[μ] fun s => max (p s) (q s) - q s :=
      Eventually.of_forall fun s => sub_nonneg.2 (le_max_right _ _)
    have h1 : ∫ s, (max (p s) (q s) - q s) ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae h0)
      rw [integral_sub imax iq]; linarith
    have h2 := (integral_eq_zero_iff_of_nonneg_ae h0 (imax.sub iq)).1 h1
    filter_upwards [h2] with s hs
    have : max (p s) (q s) = q s := sub_eq_zero.1 hs
    exact this ▸ le_max_left _ _
  have e7 : ∀ᵐ z ∂(volume.restrict (Icc a 1)), ex ha p z ≤ ex ha q z := by
    refine ae_law ha hGm hG0 hlaw
      (measurableSet_le (ex_anti ha a1).measurable (ex_anti ha a2).measurable) ?_
    filter_upwards [e6] with s hs
    rw [ex_val, ex_val]; exact hs
  unfold R
  refine intervalIntegral.integral_mono_ae_restrict s.2.2
    (kex_anti ha hk a1 p0).intervalIntegrable (kex_anti ha hk a2 q0).intervalIntegrable ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left s.2.1) e7] with z hz
  exact hk.mono (p0 _).1 hz

end F

end DP2

open DP2 in
theorem solution (sLow : ℝ) (hsLow : sLow ∈ Set.Ioo (0 : ℝ) 1)
    (νb : MeasureTheory.Measure unitInterval) [IsProbabilityMeasure νb] (f : ℝ → ℝ)
    (μ : MeasureTheory.Measure (Set.Icc sLow 1)) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc sLow 1,
      (μ {s : Set.Icc sLow 1 | (s : ℝ) ≤ a}).toReal = ∫ t in sLow..a, g t)
    (hgpos : ∀ s ∈ Set.Icc sLow 1, 0 < g s) (hginc : MonotoneOn g (Set.Icc sLow 1))
    (k : ℝ → ℝ) (hkinc : StrictMonoOn k (Set.Ici 0)) (hkconv : StrictConvexOn ℝ (Set.Ici 0) k)
    (hkdiff : DifferentiableOn ℝ k (Set.Ioi 0))
    (hk0 : Tendsto (deriv k) (𝓝[>] 0) (𝓝 0)) (hkinf : Tendsto (deriv k) atTop atTop)
    (v : ℝ → ℝ)
    (hA : ProcurementAssumptions νb f μ (fun s q => (s : ℝ) * k q) v)
    (sol : ℝ → Set.Icc sLow 1 → ℝ × ℝ)
    (hsol : ∀ b ∈ Set.Icc (0 : ℝ) 1, IsScreeningSolution μ (fun s q => (s : ℝ) * k q) b (sol b))
    (bHat : ℝ) (hbHat : bHat ∈ Set.Ico (0 : ℝ) 1)
    (hopt : PrincipalOptimalRights νb μ (fun s q => (s : ℝ) * k q) v
      (intervalDelegation sol bHat)) :
    ∀ b ∈ Set.Icc (0 : ℝ) 1,
      Menu.ofSet (insert (0, 0) (Set.range (sol (min b bHat)))) ∈ frontierRights sol bHat ∧
      ∀ m : Set.Icc sLow 1 → ℝ × ℝ, IsAgentICMechanism μ (fun s q => (s : ℝ) * k q) m →
        (∀ s, m s ∈ insert (0, 0) (belowFrontier sol bHat)) →
        ∫ s, (b * (m s).1 - (m s).2) ∂μ ≤
          ∫ s, (b * (sol (min b bHat) s).1 - (sol (min b bHat) s).2) ∂μ := by
  have ha : sLow ≤ 1 := hsLow.2.le
  have ha0 : 0 ≤ sLow := hsLow.1.le
  have hk : KK k := by
    refine ⟨?_, hkinc, hkconv.convexOn, fun x hx => (hkdiff x hx).differentiableAt (Ioi_mem_nhds hx)⟩
    have := hA.2.2.2.2.2.2.2.1 (one ha)
    simpa [one] using this
  intro b hb
  have hb' : min b bHat ∈ Icc (0:ℝ) bHat := ⟨le_min hb.1 hbHat.1, min_le_right _ _⟩
  have hin : ∀ b' ∈ Icc (0:ℝ) bHat, b' ∈ Icc (0:ℝ) 1 := fun b' h => ⟨h.1, h.2.trans hbHat.2.le⟩
  refine ⟨⟨?_, Or.inl rfl⟩, ?_⟩
  · rintro z (h | ⟨s, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨(hsol _ (hin _ hb')).1.2.1 s, ?_⟩
      unfold DelegatedContracting.frontier
      exact le_iSup₂_of_le (min b bHat) hb' (le_iSup₂_of_le s le_rfl le_rfl)
  intro m hm hmem
  have hm1 : ∀ s, (m s).1 ∈ Icc (0:ℝ) 1 := by
    intro s; rcases hmem s with h | h
    · rw [h]; simp
    · exact h.1
  have hmS : IsScreeningMechanism μ (fun s q => (s:ℝ) * k q) m := ⟨hm.1, hm1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  rcases le_or_gt b bHat with hbb | hbb
  · rw [min_eq_left hbb]; exact (hsol b hb).2 m hmS
  rw [min_eq_right hbb.le]
  have hbH : bHat ∈ Icc (0:ℝ) 1 := ⟨hbHat.1, hbHat.2.le⟩
  have hS := hsol bHat hbH
  obtain ⟨G, hGm, hG0, hGB, hlaw⟩ := lawμ ha μ g hg hgpos hginc
  obtain ⟨qa, qt, -⟩ := sol_facts ha ha0 hk μ hS
  obtain ⟨ma, mt⟩ := mech_str ha hk hm1 hm.2.1
  have mU := U1_nonneg ha ha0 hk μ hmS
  -- rents below the frontier
  have hrent : ∀ s : Icc sLow 1, (m s).2 - s * k (m s).1 ≤ R ha k (fun s => (sol bHat s).1) s := by
    intro s
    rcases hmem s with h | h
    · rw [h]; simp only [hk.zero, mul_zero, sub_zero]; exact R_nonneg ha hk hS.1.2.1 s
    · have h2 : ((m s).2 : EReal) ≤
          ((R ha k (fun s => (sol bHat s).1) s + s * k (m s).1 : ℝ) : EReal) := by
        refine h.2.trans ?_
        unfold DelegatedContracting.frontier
        refine iSup₂_le fun b' hb'' => iSup₂_le fun s' hs' => ?_
        rw [EReal.coe_le_coe_iff]
        have hS' := hsol b' (hin b' hb'')
        obtain ⟨-, qt', -⟩ := sol_facts ha ha0 hk μ hS'
        have h3 := hS'.1.2.2.1 s s'
        have h4 := qt' s
        have h5 : R ha k (fun s => (sol b' s).1) s ≤ R ha k (fun s => (sol bHat s).1) s := by
          rcases eq_or_lt_of_le hb''.2 with h | h
          · rw [h]
          · exact rents ha ha0 hk μ hGm hG0 hlaw h hS' hS s
        have h6 : (s:ℝ) * k (sol b' s').1 ≤ s * k (m s).1 :=
          mul_le_mul_of_nonneg_left (hk.mono (hS'.1.2.1 s').1 hs') (ha0.trans s.2.1)
        dsimp only at h3
        linarith
      rw [EReal.coe_le_coe_iff] at h2; linarith
  have hE : ∫ s, (m s).1 ∂μ ≤ ∫ s, (sol bHat s).1 ∂μ := by
    have h1 := key hk ha (G := G) (p := ex ha fun s => (sol bHat s).1) (q := ex ha fun s => (m s).1)
      hGm hG0 hGB (ex_anti ha qa) (ex_anti ha ma) (fun _ => hS.1.2.1 _) (fun _ => hm1 _) (by
        intro z hz
        have h1 := hrent ⟨z, hz⟩
        have h2 := mt ⟨z, hz⟩
        have h3 : R ha k (fun s => (m s).1) z ≤ R ha k (fun s => (sol bHat s).1) z := by
          simp only at h1 h2; linarith
        exact h3)
    rw [← int_law ha hGm hG0 hlaw (ex_anti ha qa).measurable,
      ← int_law ha hGm hG0 hlaw (ex_anti ha ma).measurable] at h1
    simpa only [ex_val] using h1
  have hlin : ∀ m' : Icc sLow 1 → ℝ × ℝ, Antitone (fun s => (m' s).1) → (∀ s, (m' s).1 ∈ Icc (0:ℝ) 1) →
      Integrable (fun s => (m' s).2) μ →
      ∫ s, (b * (m' s).1 - (m' s).2) ∂μ =
        ∫ s, (bHat * (m' s).1 - (m' s).2) ∂μ + (b - bHat) * ∫ s, (m' s).1 ∂μ := by
    intro m' h1 h2 h3
    have h4 := qint μ h1 h2
    rw [integral_sub (h4.const_mul b) h3, integral_sub (h4.const_mul bHat) h3, integral_const_mul,
      integral_const_mul]; ring
  rw [hlin m ma hm1 hm.2.2.2, hlin _ qa hS.1.2.1 hS.1.2.2.2.2]
  have := hS.2 m hmS
  have := mul_le_mul_of_nonneg_left hE (sub_nonneg.2 hbb.le)
  linarith

