import Mathlib
import Definitions.Def_ConfoundRobust_Minimax_Setting

open MeasureTheory ConfoundRobust.Minimax

namespace Gc5P3

theorem sum_sSup {ι α : Type*} [Fintype ι] (U0 V U : Set α) (f : ι → α → ℝ) (Bd : ℝ)
    (hVU : V ⊆ U) (hUU0 : U ⊆ U0) (hV : V.Nonempty)
    (h1 : ∀ W ∈ U0, ∀ t, ∃ W' ∈ V, f t W ≤ f t W')
    (h2 : ∀ Wt : ι → α, (∀ t, Wt t ∈ V) → ∃ W ∈ U0, ∀ t, f t W = f t (Wt t))
    (h3 : ∀ W ∈ U0, ∀ t, f t W ≤ Bd) :
    sSup ((fun W => ∑ t, f t W) '' U0) = ∑ t, sSup (f t '' U) := by
  have hbdd : ∀ t, BddAbove (f t '' U) := fun t =>
    ⟨Bd, by rintro _ ⟨W, hW, rfl⟩; exact h3 W (hUU0 hW) t⟩
  have hne : ∀ t, (f t '' U).Nonempty := fun t => (hV.mono hVU).image _
  apply le_antisymm
  · apply csSup_le
    · obtain ⟨W, hW⟩ := hV
      exact ⟨_, W, hUU0 (hVU hW), rfl⟩
    · rintro _ ⟨W, hW, rfl⟩
      apply Finset.sum_le_sum
      intro t _
      obtain ⟨W', hW', hle⟩ := h1 W hW t
      exact hle.trans (le_csSup (hbdd t) ⟨W', hVU hW', rfl⟩)
  · have hbddS : BddAbove ((fun W => ∑ t, f t W) '' U0) :=
      ⟨∑ _t : ι, Bd, by
        rintro _ ⟨W, hW, rfl⟩
        exact Finset.sum_le_sum fun t _ => h3 W hW t⟩
    apply le_of_forall_pos_lt_add
    intro ε hε
    have hc : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
    have hδ : 0 < ε / ((Fintype.card ι : ℝ) + 1) := div_pos hε hc
    have hex : ∀ t, ∃ W ∈ V, sSup (f t '' U) - ε / ((Fintype.card ι : ℝ) + 1) < f t W := by
      intro t
      obtain ⟨_, ⟨W, hW, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne t)
        (show sSup (f t '' U) - ε / ((Fintype.card ι : ℝ) + 1) < sSup (f t '' U) by linarith)
      obtain ⟨W', hW', hle⟩ := h1 W (hUU0 hW) t
      exact ⟨W', hW', hlt.trans_le hle⟩
    choose Wt hWtV hWt using hex
    obtain ⟨W, hW, hWeq⟩ := h2 Wt hWtV
    have hmem : ∑ t, f t W ≤ sSup ((fun W => ∑ t, f t W) '' U0) := le_csSup hbddS ⟨W, hW, rfl⟩
    have hsum : ∑ t, sSup (f t '' U) ≤ ∑ t, (f t W + ε / ((Fintype.card ι : ℝ) + 1)) :=
      Finset.sum_le_sum fun t _ => by rw [hWeq t]; linarith [hWt t]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hlt : (Fintype.card ι : ℝ) * (ε / ((Fintype.card ι : ℝ) + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hc]; nlinarith
    linarith

theorem key_pt (s r a b w : ℝ) (ha : a ≤ w) (hb : w ≤ b) :
    s * w - r * w ≤ s * (a + (if r < s then 1 else 0) * (b - a)) -
      r * (a + (if r < s then 1 else 0) * (b - a)) := by
  split_ifs with h
  · nlinarith
  · push Not at h; nlinarith

theorem ratio_le (N D N' D' r : ℝ) (hD : 0 < D) (hD' : 0 < D') (hr : r = N / D)
    (h : N - r * D ≤ N' - r * D') : r ≤ N' / D' := by
  have h0 : N - r * D = 0 := by rw [hr, div_mul_cancel₀ _ hD.ne']; ring
  rw [le_div_iff₀ hD']; linarith

variable {𝒳 : Type} [MeasurableSpace 𝒳] {m : ℕ}

theorem pol_le_one {π : 𝒳 → Fin m → ℝ} (hπ : IsPolicy π) (x : 𝒳) (t : Fin m) : π x t ≤ 1 := by
  have := Finset.single_le_sum (f := fun i => π x i) (fun i _ => (hπ.2 x).1 i) (Finset.mem_univ t)
  rw [(hπ.2 x).2] at this
  exact this

theorem abs_pol_sub_le {π π0 : 𝒳 → Fin m → ℝ} (hπ : IsPolicy π) (hπ0 : IsPolicy π0) (x : 𝒳)
    (t : Fin m) : |π x t - π0 x t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [pol_le_one hπ x t, pol_le_one hπ0 x t, (hπ.2 x).1 t, (hπ0.2 x).1 t]

theorem meas_fin {α : Type*} [MeasurableSpace α] {g : Fin m → α → ℝ} (hg : ∀ t, Measurable (g t))
    {T : α → Fin m} (hT : Measurable T) : Measurable (fun z => g (T z) z) := by
  have : Measurable (fun p : α × Fin m => g p.2 p.1) :=
    measurable_from_prod_countable_left (fun t => hg t)
  exact this.comp (measurable_id.prodMk hT)

theorem hTmeas (t : Fin m) : MeasurableSet {z : Obs 𝒳 m | z.2.1 = t} :=
  measurable_snd.fst (measurableSet_singleton t)

theorem aG_ge_one {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ} (hpos : ∀ t x, 0 < e t x)
    (he1 : ∀ t x, e t x ≤ 1) (t : Fin m) (x : 𝒳) : 1 ≤ aG Γ e t x := by
  unfold aG
  have h1 : 1 ≤ 1 / e t x := by rw [le_div_iff₀ (hpos t x)]; linarith [he1 t x]
  have : 0 ≤ Γ⁻¹ * (1 / e t x - 1) := mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith)
  linarith

theorem aG_le_bG {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ} (hpos : ∀ t x, 0 < e t x)
    (he1 : ∀ t x, e t x ≤ 1) (t : Fin m) (x : 𝒳) : aG Γ e t x ≤ bG Γ e t x := by
  unfold aG bG
  have h1 : 1 ≤ 1 / e t x := by rw [le_div_iff₀ (hpos t x)]; linarith [he1 t x]
  have : Γ⁻¹ ≤ Γ := by have := inv_le_one_of_one_le₀ hΓ; linarith
  nlinarith

theorem bG_le {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ} {ν : ℝ} (hν : 0 < ν)
    (heν : ∀ t x, ν ≤ e t x) (t : Fin m) (x : 𝒳) : bG Γ e t x ≤ 1 + Γ * (1 / ν) := by
  unfold bG
  have : 1 / e t x ≤ 1 / ν := one_div_le_one_div_of_le hν (heν t x)
  nlinarith

theorem aG_meas {Γ : ℝ} {e : Fin m → 𝒳 → ℝ} (he : ∀ t, Measurable (e t)) (t : Fin m) :
    Measurable (aG Γ e t) := by
  show Measurable (fun x => 1 + Γ⁻¹ * (1 / e t x - 1))
  exact ((((he t).const_div 1).sub_const 1).const_mul Γ⁻¹).const_add 1

theorem bG_meas {Γ : ℝ} {e : Fin m → 𝒳 → ℝ} (he : ∀ t, Measurable (e t)) (t : Fin m) :
    Measurable (bG Γ e t) := by
  show Measurable (fun x => 1 + Γ * (1 / e t x - 1))
  exact ((((he t).const_div 1).sub_const 1).const_mul Γ).const_add 1

theorem aT_meas {Γ : ℝ} {e : Fin m → 𝒳 → ℝ} (he : ∀ t, Measurable (e t)) :
    Measurable (fun z : Obs 𝒳 m => aG Γ e z.2.1 z.1) :=
  meas_fin (g := fun t (z : Obs 𝒳 m) => aG Γ e t z.1) (fun t => (aG_meas he t).comp measurable_fst)
    measurable_snd.fst

theorem bT_meas {Γ : ℝ} {e : Fin m → 𝒳 → ℝ} (he : ∀ t, Measurable (e t)) :
    Measurable (fun z : Obs 𝒳 m => bG Γ e z.2.1 z.1) :=
  meas_fin (g := fun t (z : Obs 𝒳 m) => bG Γ e t z.1) (fun t => (bG_meas he t).comp measurable_fst)
    measurable_snd.fst

theorem score_meas {π π0 : 𝒳 → Fin m → ℝ} (hπ : IsPolicy π) (hπ0 : IsPolicy π0) :
    Measurable (score π π0) := by
  have h : Measurable (fun z : Obs 𝒳 m => π z.1 z.2.1 - π0 z.1 z.2.1) :=
    meas_fin (g := fun t (z : Obs 𝒳 m) => π z.1 t - π0 z.1 t)
      (fun t => ((hπ.1 t).comp measurable_fst).sub ((hπ0.1 t).comp measurable_fst))
      measurable_snd.fst
  exact measurable_snd.snd.mul h

theorem wbar_sub {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ} (he : ∀ t, Measurable (e t))
    (hpos : ∀ t x, 0 < e t x) (he1 : ∀ t x, e t x ≤ 1) {π π0 : 𝒳 → Fin m → ℝ}
    (hπ : IsPolicy π) (hπ0 : IsPolicy π0) : WbarSet Γ e π π0 ⊆ WSet Γ e := by
  rintro W ⟨u, hu, hW⟩
  have hWeq : W = fun z => aG Γ e z.2.1 z.1 +
      u (score π π0 z) * (bG Γ e z.2.1 z.1 - aG Γ e z.2.1 z.1) := funext hW
  refine ⟨?_, fun z => ?_⟩
  · rw [hWeq]
    exact (aT_meas he).add ((hu.1.measurable.comp (score_meas hπ hπ0)).mul
      ((bT_meas he).sub (aT_meas he)))
  · rw [hW z]
    have hab := aG_le_bG hΓ hpos he1 z.2.1 z.1
    have h0 := (hu.2 (score π π0 z)).1
    have h1 := (hu.2 (score π π0 z)).2
    constructor <;> nlinarith

theorem wbarN_sub {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ}
    (hpos : ∀ t x, 0 < e t x) (he1 : ∀ t x, e t x ≤ 1) {π π0 : 𝒳 → Fin m → ℝ} {n : ℕ}
    (ω : Fin n → Obs 𝒳 m) : WbarSetN Γ e π π0 ω ⊆ WSetN Γ e ω := by
  rintro _ ⟨W, ⟨u, hu, hW⟩, rfl⟩ i
  show aG Γ e (ω i).2.1 (ω i).1 ≤ W (ω i) ∧ W (ω i) ≤ bG Γ e (ω i).2.1 (ω i).1
  rw [hW (ω i)]
  have hab := aG_le_bG hΓ hpos he1 (ω i).2.1 (ω i).1
  have h0 := (hu.2 (score π π0 (ω i))).1
  have h1 := (hu.2 (score π π0 (ω i))).2
  constructor <;> nlinarith

theorem zero_mem_wbar {Γ : ℝ} {e : Fin m → 𝒳 → ℝ} {π π0 : 𝒳 → Fin m → ℝ} :
    (fun z : Obs 𝒳 m => aG Γ e z.2.1 z.1 + (fun _ : ℝ => (0 : ℝ)) (score π π0 z) *
      (bG Γ e z.2.1 z.1 - aG Γ e z.2.1 z.1)) ∈ WbarSet Γ e π π0 :=
  ⟨fun _ => 0, ⟨monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun _ => rfl⟩

theorem unit_step (r : ℝ) : IsUnitMonotone (fun s : ℝ => if r < s then (1 : ℝ) else 0) := by
  refine ⟨fun a b hab => ?_, fun s => ?_⟩
  · dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans_le hab) h2
    · exact zero_le_one
    · exact le_rfl
  · dsimp only
    split_ifs <;> norm_num


section Pop

variable {μ : Measure (Obs 𝒳 m)} [IsProbabilityMeasure μ]

theorem int_F1 {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M) (hB : ∀ᵐ z ∂μ, |z.2.2| ≤ B)
    {π π0 : 𝒳 → Fin m → ℝ} (hπ : IsPolicy π) (hπ0 : IsPolicy π0) {W : Obs 𝒳 m → ℝ}
    (hWm : Measurable W) (hWM : ∀ z, |W z| ≤ M) (t : Fin m) :
    Integrable (fun z : Obs 𝒳 m => if z.2.1 = t then (π z.1 t - π0 z.1 t) * W z * z.2.2 else 0) μ := by
  refine Integrable.of_bound ?_ (M * B) ?_
  · exact (Measurable.ite (hTmeas t) (((((hπ.1 t).comp measurable_fst).sub
      ((hπ0.1 t).comp measurable_fst)).mul hWm).mul measurable_snd.snd) measurable_const).aestronglyMeasurable
  · filter_upwards [hB] with z hz
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have := abs_pol_sub_le hπ hπ0 z.1 t
      have := hWM z
      calc |π z.1 t - π0 z.1 t| * |W z| * |z.2.2| ≤ 1 * M * B := by gcongr
        _ = M * B := by ring
    · simp only [norm_zero]; positivity

theorem int_F2 {M : ℝ} (hM0 : 0 ≤ M) {W : Obs 𝒳 m → ℝ}
    (hWm : Measurable W) (hWM : ∀ z, |W z| ≤ M) (t : Fin m) :
    Integrable (fun z : Obs 𝒳 m => if z.2.1 = t then W z else 0) μ := by
  refine Integrable.of_bound ?_ M ?_
  · exact (Measurable.ite (hTmeas t) hWm measurable_const).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun z => ?_)
    split_ifs
    · rw [Real.norm_eq_abs]; exact hWM z
    · simp only [norm_zero]; exact hM0

theorem D_ge {M : ℝ} (hM0 : 0 ≤ M) {W : Obs 𝒳 m → ℝ}
    (hWm : Measurable W) (hWM : ∀ z, |W z| ≤ M) (hW1 : ∀ z, 1 ≤ W z) (t : Fin m) :
    μ.real {z : Obs 𝒳 m | z.2.1 = t} ≤ ∫ z, (if z.2.1 = t then W z else 0) ∂μ := by
  rw [← integral_indicator_one (hTmeas t)]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator (hTmeas t)) (int_F2 hM0 hWm hWM t)
  intro z
  by_cases h : z.2.1 = t
  · simp [Set.indicator_apply, h, hW1 z]
  · simp [Set.indicator_apply, h]

theorem regretT_zero {π π0 : 𝒳 → Fin m → ℝ} {W : Obs 𝒳 m → ℝ} {t : Fin m}
    (h0 : μ {z : Obs 𝒳 m | z.2.1 = t} = 0) : regretT μ π π0 W t = 0 := by
  have hae : ∀ᵐ z ∂μ, z ∉ {z : Obs 𝒳 m | z.2.1 = t} := measure_eq_zero_iff_ae_notMem.1 h0
  unfold regretT
  have h1 : ∫ z, (if z.2.1 = t then (π z.1 t - π0 z.1 t) * W z * z.2.2 else 0) ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hae] with z hz
    have hz' : ¬ z.2.1 = t := hz
    simp [hz']
  rw [h1, zero_div]

theorem NrD_eq {π π0 : 𝒳 → Fin m → ℝ} {W : Obs 𝒳 m → ℝ} {t : Fin m} (r : ℝ)
    (h1 : Integrable (fun z : Obs 𝒳 m => if z.2.1 = t then (π z.1 t - π0 z.1 t) * W z * z.2.2 else 0) μ)
    (h2 : Integrable (fun z : Obs 𝒳 m => if z.2.1 = t then W z else 0) μ) :
    (∫ z, (if z.2.1 = t then (π z.1 t - π0 z.1 t) * W z * z.2.2 else 0) ∂μ) -
        r * ∫ z, (if z.2.1 = t then W z else 0) ∂μ
      = ∫ z, ((if z.2.1 = t then (π z.1 t - π0 z.1 t) * W z * z.2.2 else 0) -
          r * (if z.2.1 = t then W z else 0)) ∂μ := by
  rw [integral_sub h1 (h2.const_mul r), integral_const_mul]

theorem wset_ge_one {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ}
    (hpos : ∀ t x, 0 < e t x) (he1 : ∀ t x, e t x ≤ 1) {W : Obs 𝒳 m → ℝ} (hW : W ∈ WSet Γ e)
    (z : Obs 𝒳 m) : 1 ≤ W z :=
  (aG_ge_one hΓ hpos he1 z.2.1 z.1).trans (hW.2 z).1

theorem wset_abs_le {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ} {ν : ℝ} (hν : 0 < ν)
    (heν : ∀ t x, ν ≤ e t x) (he1 : ∀ t x, e t x ≤ 1) {W : Obs 𝒳 m → ℝ} (hW : W ∈ WSet Γ e)
    (z : Obs 𝒳 m) : |W z| ≤ 1 + Γ * (1 / ν) := by
  have hpos : ∀ t x, 0 < e t x := fun t x => hν.trans_le (heν t x)
  rw [abs_of_nonneg (by linarith [wset_ge_one hΓ hpos he1 hW z])]
  exact (hW.2 z).2.trans (bG_le hΓ hν heν z.2.1 z.1)

theorem lfp_pop {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ} (he : ∀ t, Measurable (e t)) {ν : ℝ}
    (hν : 0 < ν) (heν : ∀ t x, ν ≤ e t x) (he1 : ∀ t x, e t x ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ z ∂μ, |z.2.2| ≤ B) {π π0 : 𝒳 → Fin m → ℝ} (hπ : IsPolicy π) (hπ0 : IsPolicy π0)
    (W : Obs 𝒳 m → ℝ) (hW : W ∈ WSet Γ e) (t : Fin m) :
    ∃ W' ∈ WbarSet Γ e π π0, regretT μ π π0 W t ≤ regretT μ π π0 W' t := by
  have hpos : ∀ t x, 0 < e t x := fun t x => hν.trans_le (heν t x)
  by_cases h0 : μ {z : Obs 𝒳 m | z.2.1 = t} = 0
  · exact ⟨_, zero_mem_wbar, by rw [regretT_zero h0, regretT_zero h0]⟩
  · set r := regretT μ π π0 W t with hr
    obtain ⟨u, hudef⟩ : ∃ u : ℝ → ℝ, u = fun s => if r < s then 1 else 0 := ⟨_, rfl⟩
    have hu : IsUnitMonotone u := by rw [hudef]; exact unit_step r
    obtain ⟨W', hW'def⟩ : ∃ W' : Obs 𝒳 m → ℝ, W' = fun z => aG Γ e z.2.1 z.1 +
        u (score π π0 z) * (bG Γ e z.2.1 z.1 - aG Γ e z.2.1 z.1) := ⟨_, rfl⟩
    have hW'mem : W' ∈ WbarSet Γ e π π0 := ⟨u, hu, fun z => by rw [hW'def]⟩
    have hW'S : W' ∈ WSet Γ e := wbar_sub hΓ he hpos he1 hπ hπ0 hW'mem
    refine ⟨W', hW'mem, ?_⟩
    have hM0 : (0 : ℝ) ≤ 1 + Γ * (1 / ν) := by
      have : (0:ℝ) ≤ Γ := by linarith
      positivity
    have hWM := wset_abs_le hΓ hν heν he1 hW
    have hW'M := wset_abs_le hΓ hν heν he1 hW'S
    have hi1 := int_F1 (μ := μ) hB0 hM0 hB hπ hπ0 hW.1 hWM t
    have hi2 := int_F2 (μ := μ) hM0 hW.1 hWM t
    have hi1' := int_F1 (μ := μ) hB0 hM0 hB hπ hπ0 hW'S.1 hW'M t
    have hi2' := int_F2 (μ := μ) hM0 hW'S.1 hW'M t
    have hpT : 0 < μ.real {z : Obs 𝒳 m | z.2.1 = t} := by
      rw [measureReal_def]; exact ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have hD := hpT.trans_le (D_ge hM0 hW.1 hWM (wset_ge_one hΓ hpos he1 hW) t)
    have hD' := hpT.trans_le (D_ge hM0 hW'S.1 hW'M (wset_ge_one hΓ hpos he1 hW'S) t)
    apply ratio_le _ _ _ _ r hD hD' hr
    rw [NrD_eq r hi1 hi2, NrD_eq r hi1' hi2']
    apply integral_mono (hi1.sub (hi2.const_mul r)) (hi1'.sub (hi2'.const_mul r))
    intro z
    by_cases h : z.2.1 = t
    · simp only [Pi.sub_apply, if_pos h]
      have hs : ∀ V : Obs 𝒳 m → ℝ, (π z.1 t - π0 z.1 t) * V z * z.2.2 = score π π0 z * V z := by
        intro V; unfold score; rw [h]; ring
      rw [hs W, hs W']
      have hW'z : W' z = aG Γ e z.2.1 z.1 + (if r < score π π0 z then 1 else 0) *
          (bG Γ e z.2.1 z.1 - aG Γ e z.2.1 z.1) := by rw [hW'def, hudef]
      rw [hW'z]
      exact key_pt _ _ _ _ _ (hW.2 z).1 (hW.2 z).2
    · simp [Pi.sub_apply, if_neg h]

theorem regretT_le {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ} {ν : ℝ}
    (hν : 0 < ν) (heν : ∀ t x, ν ≤ e t x) (he1 : ∀ t x, e t x ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ z ∂μ, |z.2.2| ≤ B) {π π0 : 𝒳 → Fin m → ℝ} (hπ : IsPolicy π) (hπ0 : IsPolicy π0)
    {W : Obs 𝒳 m → ℝ} (hW : W ∈ WSet Γ e) (t : Fin m) : regretT μ π π0 W t ≤ B := by
  have hpos : ∀ t x, 0 < e t x := fun t x => hν.trans_le (heν t x)
  have hM0 : (0 : ℝ) ≤ 1 + Γ * (1 / ν) := by
    have : (0:ℝ) ≤ Γ := by linarith
    positivity
  have hWM := wset_abs_le hΓ hν heν he1 hW
  have hi2 := int_F2 (μ := μ) hM0 hW.1 hWM t
  have hW1 := wset_ge_one hΓ hpos he1 hW
  have hD0 : 0 ≤ ∫ z, (if z.2.1 = t then W z else 0) ∂μ := by
    apply integral_nonneg
    intro z
    show (0:ℝ) ≤ (if z.2.1 = t then W z else 0)
    split_ifs
    · linarith [hW1 z]
    · exact le_rfl
  have hN : (∫ z, (if z.2.1 = t then (π z.1 t - π0 z.1 t) * W z * z.2.2 else 0) ∂μ) ≤
      B * ∫ z, (if z.2.1 = t then W z else 0) ∂μ := by
    rw [← integral_const_mul]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (hi2.const_mul B) ?_)
    filter_upwards [hB] with z hz
    split_ifs
    · have hW0 : 0 ≤ W z := by linarith [hW1 z]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hW0]
      have := abs_pol_sub_le hπ hπ0 z.1 t
      calc |π z.1 t - π0 z.1 t| * W z * |z.2.2| ≤ 1 * W z * B := by gcongr
        _ = B * W z := by ring
    · simp
  unfold regretT
  rcases hD0.lt_or_eq with hD | hD
  · rw [div_le_iff₀ hD]; linarith
  · rw [← hD, div_zero]; exact hB0

theorem glue_pop {Γ : ℝ} {e : Fin m → 𝒳 → ℝ} {π π0 : 𝒳 → Fin m → ℝ}
    (Wt : Fin m → Obs 𝒳 m → ℝ) (hWt : ∀ t, Wt t ∈ WSet Γ e) :
    ∃ W ∈ WSet Γ e, ∀ t, regretT μ π π0 W t = regretT μ π π0 (Wt t) t := by
  refine ⟨fun z => Wt z.2.1 z, ⟨meas_fin (fun t => (hWt t).1) measurable_snd.fst,
    fun z => (hWt z.2.1).2 z⟩, fun t => ?_⟩
  have h1 : (fun z : Obs 𝒳 m => if z.2.1 = t then (π z.1 t - π0 z.1 t) * Wt z.2.1 z * z.2.2 else 0)
      = (fun z => if z.2.1 = t then (π z.1 t - π0 z.1 t) * Wt t z * z.2.2 else 0) := by
    funext z; split_ifs with h
    · rw [h]
    · rfl
  have h2 : (fun z : Obs 𝒳 m => if z.2.1 = t then Wt z.2.1 z else 0)
      = (fun z => if z.2.1 = t then Wt t z else 0) := by
    funext z; split_ifs with h
    · rw [h]
    · rfl
  unfold regretT
  show (∫ z, (if z.2.1 = t then (π z.1 t - π0 z.1 t) * Wt z.2.1 z * z.2.2 else 0) ∂μ) /
      (∫ z, (if z.2.1 = t then Wt z.2.1 z else 0) ∂μ) =
    (∫ z, (if z.2.1 = t then (π z.1 t - π0 z.1 t) * Wt t z * z.2.2 else 0) ∂μ) /
      (∫ z, (if z.2.1 = t then Wt t z else 0) ∂μ)
  rw [h1, h2]

theorem main_pop {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ} (he : ∀ t, Measurable (e t)) {ν : ℝ}
    (hν : 0 < ν) (heν : ∀ t x, ν ≤ e t x) (he1 : ∀ t x, e t x ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ z ∂μ, |z.2.2| ≤ B) {π π0 : 𝒳 → Fin m → ℝ} (hπ : IsPolicy π) (hπ0 : IsPolicy π0)
    (U : Set (Obs 𝒳 m → ℝ)) (hVU : WbarSet Γ e π π0 ⊆ U) (hUU0 : U ⊆ WSet Γ e) :
    worstRegret μ π π0 (WSet Γ e) = ∑ t, sSup ((fun W => regretT μ π π0 W t) '' U) := by
  have hpos : ∀ t x, 0 < e t x := fun t x => hν.trans_le (heν t x)
  unfold worstRegret regret
  exact sum_sSup (WSet Γ e) (WbarSet Γ e π π0) U (fun t W => regretT μ π π0 W t) B hVU hUU0
    ⟨_, zero_mem_wbar⟩ (fun W hW t => lfp_pop hΓ he hν heν he1 hB0 hB hπ hπ0 W hW t)
    (fun Wt hWt => glue_pop Wt (fun t => wbar_sub hΓ he hpos he1 hπ hπ0 (hWt t)))
    (fun W hW t => regretT_le hΓ hν heν he1 hB0 hB hπ hπ0 hW t)

end Pop


section Samp

theorem sregretT_zero {n : ℕ} {ω : Fin n → Obs 𝒳 m} {π π0 : 𝒳 → Fin m → ℝ} {w : Fin n → ℝ}
    {t : Fin m} (h : ∀ i, (ω i).2.1 ≠ t) : sRegretT ω π π0 w t = 0 := by
  unfold sRegretT
  simp [h]

theorem sD_pos {n : ℕ} {ω : Fin n → Obs 𝒳 m} {w : Fin n → ℝ} {t : Fin m} (i : Fin n)
    (hi : (ω i).2.1 = t) (hw : ∀ j, 1 ≤ w j) :
    0 < (n : ℝ)⁻¹ * ∑ j, (if (ω j).2.1 = t then w j else 0) := by
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
    exact_mod_cast this
  apply mul_pos (inv_pos.2 hn)
  calc (0:ℝ) < 1 := one_pos
    _ ≤ w i := hw i
    _ = (if (ω i).2.1 = t then w i else 0) := by rw [if_pos hi]
    _ ≤ ∑ j, (if (ω j).2.1 = t then w j else 0) :=
      Finset.single_le_sum (f := fun j => if (ω j).2.1 = t then w j else 0)
        (fun j _ => by
          show (0:ℝ) ≤ (if (ω j).2.1 = t then w j else 0)
          split_ifs
          · linarith [hw j]
          · exact le_rfl) (Finset.mem_univ i)

theorem sNrD_eq {n : ℕ} (ω : Fin n → Obs 𝒳 m) (π π0 : 𝒳 → Fin m → ℝ) (w : Fin n → ℝ)
    (t : Fin m) (r : ℝ) :
    (n : ℝ)⁻¹ * (∑ i, if (ω i).2.1 = t then (π (ω i).1 t - π0 (ω i).1 t) * (ω i).2.2 * w i else 0) -
        r * ((n : ℝ)⁻¹ * ∑ i, if (ω i).2.1 = t then w i else 0)
      = (n : ℝ)⁻¹ * ∑ i, ((if (ω i).2.1 = t then (π (ω i).1 t - π0 (ω i).1 t) * (ω i).2.2 * w i
          else 0) - r * (if (ω i).2.1 = t then w i else 0)) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

theorem lfp_samp {n : ℕ} (ω : Fin n → Obs 𝒳 m) {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ}
    (hpos : ∀ t x, 0 < e t x) (he1 : ∀ t x, e t x ≤ 1) {π π0 : 𝒳 → Fin m → ℝ}
    (w : Fin n → ℝ) (hw : w ∈ WSetN Γ e ω) (t : Fin m) :
    ∃ w' ∈ WbarSetN Γ e π π0 ω, sRegretT ω π π0 w t ≤ sRegretT ω π π0 w' t := by
  by_cases h0 : ∃ i, (ω i).2.1 = t
  · obtain ⟨i, hi⟩ := h0
    set r := sRegretT ω π π0 w t with hr
    obtain ⟨u, hudef⟩ : ∃ u : ℝ → ℝ, u = fun s => if r < s then 1 else 0 := ⟨_, rfl⟩
    have hu : IsUnitMonotone u := by rw [hudef]; exact unit_step r
    obtain ⟨W', hW'def⟩ : ∃ W' : Obs 𝒳 m → ℝ, W' = fun z => aG Γ e z.2.1 z.1 +
        u (score π π0 z) * (bG Γ e z.2.1 z.1 - aG Γ e z.2.1 z.1) := ⟨_, rfl⟩
    have hW'mem : W' ∈ WbarSet Γ e π π0 := ⟨u, hu, fun z => by rw [hW'def]⟩
    refine ⟨fun j => W' (ω j), ⟨W', hW'mem, rfl⟩, ?_⟩
    have hw1 : ∀ j, 1 ≤ w j := fun j => (aG_ge_one hΓ hpos he1 _ _).trans (hw j).1
    have hw'1 : ∀ j, 1 ≤ W' (ω j) := fun j =>
      (aG_ge_one hΓ hpos he1 _ _).trans ((wbarN_sub hΓ hpos he1 ω ⟨W', hW'mem, rfl⟩) j).1
    apply ratio_le _ _ _ _ r (sD_pos i hi hw1) (sD_pos i hi hw'1) hr
    rw [sNrD_eq, sNrD_eq]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg n))
    apply Finset.sum_le_sum
    intro j _
    by_cases h : (ω j).2.1 = t
    · simp only [if_pos h]
      have hs : (π (ω j).1 t - π0 (ω j).1 t) * (ω j).2.2 = score π π0 (ω j) := by
        unfold score; rw [h]; ring
      rw [hs]
      have hW'z : W' (ω j) = aG Γ e (ω j).2.1 (ω j).1 + (if r < score π π0 (ω j) then 1 else 0) *
          (bG Γ e (ω j).2.1 (ω j).1 - aG Γ e (ω j).2.1 (ω j).1) := by rw [hW'def, hudef]
      rw [hW'z]
      exact key_pt _ _ _ _ _ (hw j).1 (hw j).2
    · simp [if_neg h]
  · push Not at h0
    exact ⟨_, ⟨_, zero_mem_wbar, rfl⟩, by rw [sregretT_zero h0, sregretT_zero h0]⟩

theorem sregretT_le {n : ℕ} (ω : Fin n → Obs 𝒳 m) {π π0 : 𝒳 → Fin m → ℝ} (hπ : IsPolicy π)
    (hπ0 : IsPolicy π0) {w : Fin n → ℝ} (hw0 : ∀ i, 0 ≤ w i) (t : Fin m) :
    sRegretT ω π π0 w t ≤ ∑ i, |(ω i).2.2| := by
  have hB0 : 0 ≤ ∑ i, |(ω i).2.2| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hD0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i, (if (ω i).2.1 = t then w i else 0) :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => by
      show (0:ℝ) ≤ (if (ω i).2.1 = t then w i else 0)
      split_ifs
      · exact hw0 i
      · exact le_rfl)
  have hN : (n : ℝ)⁻¹ * ∑ i, (if (ω i).2.1 = t then (π (ω i).1 t - π0 (ω i).1 t) * (ω i).2.2 * w i
      else 0) ≤ (∑ i, |(ω i).2.2|) * ((n : ℝ)⁻¹ * ∑ i, (if (ω i).2.1 = t then w i else 0)) := by
    calc (n : ℝ)⁻¹ * ∑ i, (if (ω i).2.1 = t then (π (ω i).1 t - π0 (ω i).1 t) * (ω i).2.2 * w i
          else 0) ≤ (n : ℝ)⁻¹ * ∑ i, ((∑ j, |(ω j).2.2|) * (if (ω i).2.1 = t then w i else 0)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg n))
          apply Finset.sum_le_sum
          intro i _
          split_ifs
          · have h1 := abs_pol_sub_le hπ hπ0 (ω i).1 t
            have h2 : |(ω i).2.2| ≤ ∑ j, |(ω j).2.2| :=
              Finset.single_le_sum (f := fun j => |(ω j).2.2|) (fun j _ => abs_nonneg _)
                (Finset.mem_univ i)
            have h3 : (π (ω i).1 t - π0 (ω i).1 t) * (ω i).2.2 ≤ ∑ j, |(ω j).2.2| := by
              calc _ ≤ |(π (ω i).1 t - π0 (ω i).1 t) * (ω i).2.2| := le_abs_self _
                _ = |π (ω i).1 t - π0 (ω i).1 t| * |(ω i).2.2| := abs_mul _ _
                _ ≤ 1 * ∑ j, |(ω j).2.2| := by gcongr
                _ = ∑ j, |(ω j).2.2| := one_mul _
            exact mul_le_mul_of_nonneg_right h3 (hw0 i)
          · simp
      _ = (∑ i, |(ω i).2.2|) * ((n : ℝ)⁻¹ * ∑ i, (if (ω i).2.1 = t then w i else 0)) := by
          rw [← Finset.mul_sum]; ring
  unfold sRegretT
  rcases hD0.lt_or_eq with hD | hD
  · rw [div_le_iff₀ hD]; linarith
  · rw [← hD, div_zero]; exact hB0

theorem glue_samp {n : ℕ} (ω : Fin n → Obs 𝒳 m) {Γ : ℝ} {e : Fin m → 𝒳 → ℝ}
    {π π0 : 𝒳 → Fin m → ℝ} (wt : Fin m → Fin n → ℝ) (hwt : ∀ t, wt t ∈ WSetN Γ e ω) :
    ∃ w ∈ WSetN Γ e ω, ∀ t, sRegretT ω π π0 w t = sRegretT ω π π0 (wt t) t := by
  refine ⟨fun i => wt (ω i).2.1 i, fun i => hwt (ω i).2.1 i, fun t => ?_⟩
  have h1 : ∀ i, (if (ω i).2.1 = t then (π (ω i).1 t - π0 (ω i).1 t) * (ω i).2.2 * wt (ω i).2.1 i
      else 0) = (if (ω i).2.1 = t then (π (ω i).1 t - π0 (ω i).1 t) * (ω i).2.2 * wt t i else 0) := by
    intro i; split_ifs with h
    · rw [h]
    · rfl
  have h2 : ∀ i, (if (ω i).2.1 = t then wt (ω i).2.1 i else 0) =
      (if (ω i).2.1 = t then wt t i else 0) := by
    intro i; split_ifs with h
    · rw [h]
    · rfl
  unfold sRegretT
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun i _ => h2 i)]

theorem main_samp {n : ℕ} (ω : Fin n → Obs 𝒳 m) {Γ : ℝ} (hΓ : 1 ≤ Γ) {e : Fin m → 𝒳 → ℝ}
    (hpos : ∀ t x, 0 < e t x) (he1 : ∀ t x, e t x ≤ 1) {π π0 : 𝒳 → Fin m → ℝ}
    (hπ : IsPolicy π) (hπ0 : IsPolicy π0)
    (U : Set (Fin n → ℝ)) (hVU : WbarSetN Γ e π π0 ω ⊆ U) (hUU0 : U ⊆ WSetN Γ e ω) :
    sWorstRegret ω π π0 (WSetN Γ e ω) = ∑ t, sSup ((fun w => sRegretT ω π π0 w t) '' U) := by
  unfold sWorstRegret sRegret
  exact sum_sSup (WSetN Γ e ω) (WbarSetN Γ e π π0 ω) U (fun t w => sRegretT ω π π0 w t)
    (∑ i, |(ω i).2.2|) hVU hUU0 ⟨_, ⟨_, zero_mem_wbar, rfl⟩⟩
    (fun w hw t => lfp_samp ω hΓ hpos he1 w hw t)
    (fun wt hwt => glue_samp ω wt (fun t => wbarN_sub hΓ hpos he1 ω (hwt t)))
    (fun w hw t => sregretT_le ω hπ hπ0 (fun i => by
      linarith [aG_ge_one hΓ hpos he1 (ω i).2.1 (ω i).1, (hw i).1]) t)

end Samp

end Gc5P3

open Gc5P3 in
theorem solution {𝒳 : Type} [MeasurableSpace 𝒳] (m : ℕ) (hm : 2 ≤ m)
    (μ : Measure (Obs 𝒳 m)) [IsProbabilityMeasure μ]
    (e : Fin m → 𝒳 → ℝ) (he : IsNominalPropensity μ e) (ν : ℝ) (hν : 0 < ν)
    (heν : ∀ t x, ν ≤ e t x) (he1 : ∀ t x, e t x ≤ 1)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ᵐ z ∂μ, |z.2.2| ≤ B)
    (Γ : ℝ) (hΓ : 1 ≤ Γ)
    (π0 : 𝒳 → Fin m → ℝ) (hπ0 : IsPolicy π0)
    (π : 𝒳 → Fin m → ℝ) (hπ : IsPolicy π) :
    worstRegret μ π π0 (WSet Γ e) =
        ∑ t, sSup ((fun W => regretT μ π π0 W t) '' WbarSet Γ e π π0) ∧
      ∀ (n : ℕ) (ω : Fin n → Obs 𝒳 m),
        sWorstRegret ω π π0 (WSetN Γ e ω) =
          ∑ t, sSup ((fun w => sRegretT ω π π0 w t) '' WbarSetN Γ e π π0 ω) := by
  have hpos : ∀ t x, 0 < e t x := fun t x => hν.trans_le (heν t x)
  refine ⟨main_pop hΓ he.1 hν heν he1 hB0 hB hπ hπ0 _ subset_rfl
    (wbar_sub hΓ he.1 hpos he1 hπ hπ0), fun n ω => ?_⟩
  exact main_samp ω hΓ hpos he1 hπ hπ0 _ subset_rfl (wbarN_sub hΓ hpos he1 ω)
