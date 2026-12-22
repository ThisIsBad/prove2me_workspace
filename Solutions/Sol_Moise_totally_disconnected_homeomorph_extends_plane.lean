import Mathlib

namespace MoiseKoebe
open Set Metric Complex Topology

/-- every nonvanishing continuous function has a continuous square root -/
def HasSqrt (V : Set ℂ) : Prop :=
  ∀ F : ℂ → ℂ, ContinuousOn F V → (∀ z ∈ V, F z ≠ 0) → ∃ s : ℂ → ℂ, ContinuousOn s V ∧ ∀ z ∈ V, s z ^ 2 = F z

lemma holo_sqrt {V : Set ℂ} (hV : IsOpen V) (h : HasSqrt V) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F V)
    (h0 : ∀ z ∈ V, F z ≠ 0) : ∃ s : ℂ → ℂ, DifferentiableOn ℂ s V ∧ ∀ z ∈ V, s z ^ 2 = F z := by
  obtain ⟨s, hs, hsq⟩ := h F hF.continuousOn h0
  refine ⟨s, fun z hz => ?_, hsq⟩
  have hsz : s z ≠ 0 := fun h => h0 z hz (by rw [← hsq z hz, h]; simp)
  have hc : ContinuousAt s z := hs.continuousAt (hV.mem_nhds hz)
  -- local inverse of the square
  have hsd : HasStrictDerivAt (fun w : ℂ => w ^ 2) (2 * s z) (s z) := by
    simpa using hasStrictDerivAt_pow 2 (s z)
  have hne : (2 * s z) ≠ 0 := mul_ne_zero two_ne_zero hsz
  have h1 := hsd.to_localInverse hne
  have h2 : ∀ᶠ y in 𝓝 (s z), hsd.localInverse _ _ _ hne (y ^ 2) = y :=
    (hsd.hasStrictFDerivAt_equiv hne).eventually_left_inverse
  have h3 : ∀ᶠ y in 𝓝 z, s y = hsd.localInverse _ _ _ hne (F y) := by
    filter_upwards [hc.eventually h2, hV.mem_nhds hz] with y hy hyV
    rw [← hsq y hyV, hy]
  have h4 : DifferentiableAt ℂ (fun y => hsd.localInverse _ _ _ hne (F y)) z := by
    have : DifferentiableAt ℂ (hsd.localInverse _ _ _ hne) (F z) := by
      rw [← hsq z hz]; exact h1.hasDerivAt.differentiableAt
    exact this.comp z (hF.differentiableAt (hV.mem_nhds hz))
  exact (h4.congr_of_eventuallyEq h3).differentiableWithinAt

/-- disk automorphism -/
noncomputable def bl (b z : ℂ) : ℂ := (z - b) / (1 - (starRingEnd ℂ) b * z)

lemma bl_id (b z : ℂ) : ‖1 - (starRingEnd ℂ) b * z‖ ^ 2 - ‖z - b‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

lemma bl_den {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) : 1 - (starRingEnd ℂ) b * z ≠ 0 := by
  intro h
  have : ‖(starRingEnd ℂ) b * z‖ = 1 := by
    rw [← sub_eq_zero.1 h]; simp
  rw [norm_mul, RCLike.norm_conj] at this
  nlinarith [norm_nonneg b, norm_nonneg z]

lemma bl_sq {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) :
    (1 - ‖bl b z‖ ^ 2) * ‖1 - (starRingEnd ℂ) b * z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  have h := norm_ne_zero_iff.2 (bl_den hb hz)
  rw [← bl_id b z, bl, norm_div, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h)]

lemma bl_lt {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) : ‖bl b z‖ < 1 := by
  have h := norm_pos_iff.2 (bl_den hb hz)
  have h1 := bl_sq hb hz
  have h2 : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖b‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg b])
  rw [← h1] at h2
  have h3 := (pos_iff_pos_of_mul_pos h2).2 (by positivity)
  nlinarith [norm_nonneg (bl b z)]

lemma bl_inj {b z w : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (h : bl b z = bl b w) : z = w := by
  unfold bl at h
  rw [div_eq_div_iff (bl_den hb hz) (bl_den hb hw)] at h
  have h1 : (z - w) * (1 - (starRingEnd ℂ) b * b) = 0 := by linear_combination h
  have h2 := bl_den hb hb
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2)

lemma bl_self (b : ℂ) : bl b b = 0 := by simp [bl]
lemma bl_zero (b : ℂ) : bl b 0 = -b := by simp [bl]

lemma bl_deriv {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (bl b) ((1 - (starRingEnd ℂ) b * b) / (1 - (starRingEnd ℂ) b * z) ^ 2) z := by
  have h1 : HasDerivAt (fun z => z - b) 1 z := (hasDerivAt_id z).sub_const b
  have h2 : HasDerivAt (fun z => 1 - (starRingEnd ℂ) b * z) (- (starRingEnd ℂ) b) z := by
    simpa using ((hasDerivAt_id z).const_mul ((starRingEnd ℂ) b)).const_sub 1
  have := h1.div h2 (bl_den hb hz)
  refine this.congr_deriv ?_
  congr 1; ring

/-- the family -/
structure Fam (V : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f V
  inj : InjOn f V
  maps : MapsTo f V (ball 0 1)
  zero : f a = 0

lemma conj_norm (b : ℂ) : (starRingEnd ℂ) b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Koebe's square root step -/
lemma koebe_step {V : Set ℂ} (hV : IsOpen V) (hsq : HasSqrt V) {a : ℂ} (ha : a ∈ V) {f : ℂ → ℂ}
    (hf : Fam V a f) {w : ℂ} (hw : ‖w‖ < 1) (hwf : w ∉ f '' V) :
    ∃ g, Fam V a g ∧ ∃ u : ℝ, 0 < u ∧ u ^ 2 = ‖w‖ ∧ 2 * u * ‖deriv g a‖ = (1 + u ^ 2) * ‖deriv f a‖ := by
  have hfn : ∀ z ∈ V, ‖f z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hf.maps hz)
  have hFd : ∀ z ∈ V, DifferentiableAt ℂ f z := fun z hz => hf.diff.differentiableAt (hV.mem_nhds hz)
  obtain ⟨h, hh, hh2⟩ := holo_sqrt hV hsq (fun z => bl w (f z))
    (fun z hz => ((bl_deriv hw (hfn z hz)).differentiableAt.comp z (hFd z hz)).differentiableWithinAt)
    (fun z hz h0 => hwf ⟨z, hz, bl_inj hw (hfn z hz) hw (by rw [h0, bl_self])⟩)
  have hhn : ∀ z ∈ V, ‖h z‖ < 1 := by
    intro z hz
    have h1 := bl_lt hw (hfn z hz)
    rw [← hh2 z hz, norm_pow] at h1
    nlinarith [norm_nonneg (h z)]
  have hha : h a ^ 2 = -w := by rw [hh2 a ha, hf.zero, bl_zero]
  have hw0 : w ≠ 0 := fun h => hwf ⟨a, ha, by rw [hf.zero, h]⟩
  have hu2 : ‖h a‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hha, norm_neg]
  have hu : 0 < ‖h a‖ := by
    refine norm_pos_iff.2 fun h0 => hw0 ?_
    rw [h0] at hha; simpa using hha.symm
  have hhd : HasDerivAt h (deriv h a) a := (hh.differentiableAt (hV.mem_nhds ha)).hasDerivAt
  have hfd : HasDerivAt f (deriv f a) a := (hFd a ha).hasDerivAt
  have d1 : 2 * h a * deriv h a = (1 - (starRingEnd ℂ) w * w) * deriv f a := by
    have e1 : HasDerivAt (fun z => h z ^ 2) (2 * h a * deriv h a) a := by
      simpa using hhd.fun_pow 2
    have e2 : HasDerivAt (fun z => bl w (f z)) ((1 - (starRingEnd ℂ) w * w) * deriv f a) a := by
      have := (bl_deriv hw (hfn a ha)).comp a hfd
      simpa [hf.zero, Function.comp_def] using this
    refine e1.unique (e2.congr_of_eventuallyEq ?_)
    filter_upwards [hV.mem_nhds ha] with z hz using hh2 z hz
  have d2 : HasDerivAt (fun z => bl (h a) (h z)) ((1 - (starRingEnd ℂ) (h a) * h a)⁻¹ * deriv h a) a := by
    have := (bl_deriv (hhn a ha) (hhn a ha)).comp a hhd
    refine this.congr_deriv ?_
    have := bl_den (hhn a ha) (hhn a ha)
    field_simp
  refine ⟨fun z => bl (h a) (h z), ⟨?_, ?_, ?_, bl_self _⟩, ‖h a‖, hu, hu2, ?_⟩
  · exact fun z hz => ((bl_deriv (hhn a ha) (hhn z hz)).differentiableAt.comp z
      (hh.differentiableAt (hV.mem_nhds hz))).differentiableWithinAt
  · intro z hz z' hz' e
    have e1 := bl_inj (hhn a ha) (hhn z hz) (hhn z' hz') e
    refine hf.inj hz hz' (bl_inj hw (hfn z hz) (hfn z' hz') ?_)
    rw [← hh2 z hz, ← hh2 z' hz', e1]
  · exact fun z hz => mem_ball_zero_iff.2 (bl_lt (hhn a ha) (hhn z hz))
  · rw [d2.deriv]
    have n1 := congrArg norm d1
    have hu1 := hhn a ha
    have p1 : 0 < 1 - ‖h a‖ ^ 2 := by nlinarith
    have p2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    rw [conj_norm, ← ofReal_one, ← ofReal_sub, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg p2.le] at n1
    rw [conj_norm, ← ofReal_one, ← ofReal_sub, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg p1.le]
    have h2 : ‖(2:ℂ)‖ = 2 := by simp
    rw [h2, ← hu2] at n1
    field_simp
    linear_combination n1

theorem koebe {V : Set ℂ} (hV : IsOpen V) (hb : Bornology.IsBounded V) (hsq : HasSqrt V) {a : ℂ} (ha : a ∈ V)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) : ∃ f, Fam V a f ∧ ball 0 ρ ⊆ f '' V := by
  let S : Set ℝ := {x | ∃ f, Fam V a f ∧ x = ‖deriv f a‖}
  obtain ⟨R, hR⟩ := hb.subset_ball a
  have hR0 : 0 < R := (dist_nonneg).trans_lt (mem_ball.1 (hR ha))
  have hS1 : R⁻¹ ∈ S := by
    refine ⟨fun z => (z - a) / R, ⟨by fun_prop, ?_, ?_, by simp⟩, ?_⟩
    · intro z _ z' _ h
      have : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
      have h : (z - a) / R = (z' - a) / R := h
      field_simp at h
      linear_combination h
    · intro z hz
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR0.le, div_lt_one hR0, ← dist_eq_norm]
      exact mem_ball.1 (hR hz)
    · have : HasDerivAt (fun z : ℂ => (z - a) / R) (1 / R) a := ((hasDerivAt_id a).sub_const a).div_const _
      rw [this.deriv]; simp [abs_of_pos hR0]
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV a ha
  have hS2 : BddAbove S := by
    refine ⟨1 / δ, ?_⟩
    rintro x ⟨f, hf, rfl⟩
    refine norm_deriv_le_div_of_mapsTo_ball (hf.diff.mono hδV) ?_ hδ
    intro z hz
    rw [hf.zero]
    exact ball_subset_closedBall (hf.maps (hδV hz))
  have hs : 0 < sSup S := (inv_pos.2 hR0).trans_le (le_csSup hS2 hS1)
  let v := Real.sqrt ρ
  have hv : 0 < v := Real.sqrt_pos.2 hρ
  have hv2 : v ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hv1 : v < 1 := by nlinarith
  have hκ : 2 * v / (1 + v ^ 2) * sSup S < sSup S := by
    have : 2 * v / (1 + v ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg (1 - v), mul_pos (sub_pos.2 hv1) (sub_pos.2 hv1)]
    nlinarith
  obtain ⟨x, ⟨f, hf, rfl⟩, hx⟩ := exists_lt_of_lt_csSup ⟨_, hS1⟩ hκ
  refine ⟨f, hf, fun w hw => ?_⟩
  by_contra hwf
  rw [mem_ball_zero_iff] at hw
  obtain ⟨g, hg, u, hu, hu2, hug⟩ := koebe_step hV hsq ha hf (hw.trans hρ1) hwf
  have h1 : ‖deriv g a‖ ≤ sSup S := le_csSup hS2 ⟨g, hg, rfl⟩
  have huv : u < v := by nlinarith
  have h2 : 2 * v * sSup S < (1 + v ^ 2) * ‖deriv f a‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hx; linarith
  have h3 : (1 + u ^ 2) * ‖deriv f a‖ ≤ 2 * u * sSup S := by rw [← hug]; gcongr
  have h4 : 0 ≤ (v - u) * (1 - u * v) := mul_nonneg (by linarith) (by nlinarith)
  have h5 : 0 ≤ ‖deriv f a‖ := norm_nonneg _
  -- (1+u²) v ≥ (1+v²) u
  have h6 : (1 + v ^ 2) * u ≤ (1 + u ^ 2) * v := by nlinarith
  have h7 := mul_lt_mul_of_pos_left h2 hu
  have h8 := mul_le_mul_of_nonneg_left h3 hv.le
  have h9 := mul_le_mul_of_nonneg_right h6 h5
  nlinarith

/-- Schwarz–Pick: uniform bounds on compact subsets -/
lemma pick_step {f : ℂ → ℂ} {z₀ z : ℂ} {r σ : ℝ} (hσ : 0 < σ) (hd : DifferentiableOn ℂ f (ball z₀ r))
    (hm : MapsTo f (ball z₀ r) (ball 0 1)) (h0 : ‖f z₀‖ ≤ 1 - σ) (hz : z ∈ ball z₀ (r / 2)) :
    ‖f z‖ ≤ 1 - 3 / 8 * σ ^ 2 := by
  have hr2 : 0 < r / 2 := dist_nonneg.trans_lt (mem_ball.1 hz)
  have hr : 0 < r := by linarith
  have hz' : z ∈ ball z₀ r := ball_subset_ball (by linarith) hz
  have hz0 : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hb : ‖f z₀‖ < 1 := mem_ball_zero_iff.1 (hm hz0)
  have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.1 (hm hz')
  have h1 := dist_le_div_mul_dist_of_mapsTo_ball (f := fun z => bl (f z₀) (f z)) (c := z₀) (z := z) (R₁ := r) (R₂ := 1)
    (fun y hy => ((bl_deriv hb (mem_ball_zero_iff.1 (hm hy))).differentiableAt.comp y
      (hd.differentiableAt (isOpen_ball.mem_nhds hy))).differentiableWithinAt)
    (by
      intro y hy
      simp only [bl_self]
      exact ball_subset_closedBall (mem_ball_zero_iff.2 (bl_lt hb (mem_ball_zero_iff.1 (hm hy))))) hz'
  simp only [bl_self, dist_zero_right] at h1
  have h2 : ‖bl (f z₀) (f z)‖ ≤ 1 / 2 := by
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hr]
    linarith [mem_ball.1 hz]
  have h3 := bl_sq hb hfz
  have h4 : σ ≤ ‖1 - (starRingEnd ℂ) (f z₀) * f z‖ := by
    have : ‖(1:ℂ)‖ - ‖(starRingEnd ℂ) (f z₀) * f z‖ ≤ ‖1 - (starRingEnd ℂ) (f z₀) * f z‖ := norm_sub_norm_le _ _
    rw [norm_mul, RCLike.norm_conj, norm_one] at this
    nlinarith [norm_nonneg (f z), norm_nonneg (f z₀)]
  have h5 : 3 / 4 ≤ 1 - ‖bl (f z₀) (f z)‖ ^ 2 := by nlinarith [norm_nonneg (bl (f z₀) (f z))]
  have h6 : 3 / 4 * σ ^ 2 ≤ (1 - ‖f z‖ ^ 2) * (1 - ‖f z₀‖ ^ 2) := by
    rw [← h3]
    exact mul_le_mul h5 (pow_le_pow_left₀ hσ.le h4 2) (by positivity) (by linarith)
  have h7 : 0 ≤ 1 - ‖f z‖ ^ 2 := by nlinarith [norm_nonneg (f z)]
  nlinarith [norm_nonneg (f z), norm_nonneg (f z₀), mul_nonneg h7 (sq_nonneg ‖f z₀‖)]

lemma pick {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) {a : ℂ} (ha : a ∈ V) {C : Set ℂ} (hC : IsCompact C)
    (hCV : C ⊆ V) : ∃ σ > 0, ∀ f, Fam V a f → ∀ z ∈ C, ‖f z‖ ≤ 1 - σ := by
  let P : Set ℂ → Prop := fun s => ∃ σ > 0, ∀ f, Fam V a f → ∀ z ∈ s, ‖f z‖ ≤ 1 - σ
  let G : Set ℂ := {z | ∃ s, IsOpen s ∧ z ∈ s ∧ P s}
  have hG : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨s, h1, h2, h3⟩
    exact Filter.mem_of_superset (h1.mem_nhds h2) fun y hy => ⟨s, h1, hy, h3⟩
  have key : ∀ z₀ r, ball z₀ r ⊆ V → P {z₀} → P (ball z₀ (r / 2)) := by
    rintro z₀ r hr ⟨σ, hσ, h⟩
    refine ⟨3 / 8 * σ ^ 2, by positivity, fun f hf z hz => ?_⟩
    exact pick_step hσ (hf.diff.mono hr) (hf.maps.mono_left hr) (h f hf z₀ rfl) hz
  have hVG : V ⊆ G := by
    let H : Set ℂ := {z | ∃ r > 0, ball z r ⊆ V ∧ ¬ P {z}}
    by_contra hcon
    have hcov : V ⊆ G ∪ interior (V \ G) := by
      intro z hz
      by_cases hzG : z ∈ G
      · exact Or.inl hzG
      right
      obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV z hz
      rw [mem_interior]
      refine ⟨ball z (r / 4), ?_, isOpen_ball, mem_ball_self (by linarith)⟩
      intro y hy
      refine ⟨hrV (ball_subset_ball (by linarith) hy), fun hyG => hzG ?_⟩
      obtain ⟨s, h1, h2, σ, h3, h4⟩ := hyG
      refine ⟨ball y (r / 2 / 2), isOpen_ball, ?_, key y (r / 2) ?_ ⟨σ, h3, fun f hf z hz => h4 f hf z (by rw [mem_singleton_iff.1 hz]; exact h2)⟩⟩
      · rw [mem_ball, dist_comm]; have := mem_ball.1 hy; linarith
      · exact (ball_subset_ball' (by linarith [mem_ball.1 hy])).trans hrV
    have haG : a ∈ G := by
      obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV a ha
      exact ⟨ball a (r / 2), isOpen_ball, mem_ball_self (by linarith), key a r hrV
        ⟨1, one_pos, fun f hf z hz => by rw [mem_singleton_iff.1 hz, hf.zero]; simp⟩⟩
    obtain ⟨z, hz, hzG⟩ := not_subset.1 hcon
    obtain ⟨y, _, hy1, hy2⟩ := hc G (interior (V \ G)) hG isOpen_interior hcov ⟨a, ha, haG⟩
      ⟨z, hz, (hcov hz).resolve_left hzG⟩
    exact (interior_subset hy2).2 hy1
  refine hC.induction_on (p := P) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨σ, h1, h2⟩; exact ⟨σ, h1, fun f hf z hz => h2 f hf z (hst hz)⟩
  · rintro s t ⟨σ, h1, h2⟩ ⟨σ', h1', h2'⟩
    refine ⟨min σ σ', lt_min h1 h1', fun f hf z hz => ?_⟩
    rcases hz with hz | hz
    · exact (h2 f hf z hz).trans (by linarith [min_le_left σ σ'])
    · exact (h2' f hf z hz).trans (by linarith [min_le_right σ σ'])
  · intro z hz
    obtain ⟨s, h1, h2, h3⟩ := hVG (hCV hz)
    exact ⟨s, mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2), h3⟩

/-- compact subsets of a bounded domain with square roots are contained in open topological disks -/
theorem disk_engulf {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) (hb : Bornology.IsBounded V) (hsq : HasSqrt V)
    {C : Set ℂ} (hC : IsCompact C) (hCV : C ⊆ V) (hne : C.Nonempty) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, C ⊆ e.source ∧ e.source ⊆ V ∧ ∃ ρ > 0, e.target = ball 0 ρ := by
  obtain ⟨a, ha⟩ := hne
  have haV := hCV ha
  obtain ⟨σ, hσ, h⟩ := pick hV hc haV hC hCV
  let ρ := max (1 / 2) (1 - σ / 2)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt (by norm_num) (by linarith)
  have hρ2 : 1 - σ < ρ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨f, hf, hfρ⟩ := koebe hV hb hsq haV hρ0 hρ1
  let D := V ∩ f ⁻¹' ball 0 ρ
  have hD : IsOpen D := hf.diff.continuousOn.isOpen_inter_preimage hV isOpen_ball
  have hDi : f '' D = ball 0 ρ := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact hz.2
    · intro hw
      obtain ⟨z, hz, rfl⟩ := hfρ hw
      exact ⟨z, ⟨hz, hw⟩, rfl⟩
  have hopen : ∀ s ⊆ V, IsOpen s → IsOpen (f '' s) := by
    rcases (hf.diff.analyticOnNhd hV).is_constant_or_isOpen hc with ⟨w, hw⟩ | h
    · exfalso
      obtain ⟨z, hz, hz'⟩ : (ρ / 2 : ℂ) ∈ f '' V := hfρ (by
        rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hρ0.le]; simp; linarith)
      rw [hw z hz, ← hw a haV, hf.zero] at hz'
      have : (ρ : ℂ) = 0 := by linear_combination (-2 : ℂ) * hz'
      exact hρ0.ne' (by exact_mod_cast this)
    · exact h
  let pe : PartialEquiv ℂ ℂ := (hf.inj.mono inter_subset_left : InjOn f D).toPartialEquiv f D
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict pe (hf.diff.continuousOn.mono inter_subset_left) ?_ hD, ?_, ?_, ρ, hρ0, hDi⟩
  · intro s hs
    have : (D.domRestrict f) '' s = f '' (Subtype.val '' s) := by rw [image_image]; rfl
    show IsOpen ((D.domRestrict f) '' s)
    rw [this]
    refine hopen _ ?_ (hD.isOpenMap_subtype_val _ hs)
    rintro _ ⟨z, _, rfl⟩; exact z.2.1
  · intro z hz
    exact ⟨hCV hz, mem_ball_zero_iff.2 ((h f hf z hz).trans_lt hρ2)⟩
  · exact inter_subset_left

end MoiseKoebe

namespace MoiseGrid
open Set Metric Complex Topology

/-! ### a discrete cohomological lemma -/

lemma sq1 (u : ℤˣ) : u * u = 1 := Int.units_mul_self u

/-- defect of a pair of edge functions at a lattice vertex -/
def dd (H W : ℤ → ℤ → ℤˣ) (v : ℤ × ℤ) : ℤˣ :=
  H v.1 v.2 * W (v.1 + 1) v.2 * H v.1 (v.2 + 1) * W v.1 v.2

/-- the edge function vanishes on edges between good squares -/
def Wall (N : Set (ℤ × ℤ)) (H W : ℤ → ℤ → ℤˣ) : Prop :=
  (∀ i j, (i, j) ∉ N → (i + 1, j) ∉ N → H i j = 1) ∧ (∀ i j, (i, j) ∉ N → (i, j + 1) ∉ N → W i j = 1)

def pt (v : ℤ × ℤ) (u : ℤˣ) (w : ℤ × ℤ) : ℤˣ := if w = v then u else 1

def Mov (N : Set (ℤ × ℤ)) (v v' : ℤ × ℤ) : Prop :=
  ∀ u : ℤˣ, ∃ H W, Wall N H W ∧ ∀ w, dd H W w = pt v u w * pt v' u w

lemma dd_mul (H W H' W' : ℤ → ℤ → ℤˣ) (v : ℤ × ℤ) :
    dd (fun i j => H i j * H' i j) (fun i j => W i j * W' i j) v = dd H W v * dd H' W' v := by
  simp only [dd]; ac_rfl

lemma Wall.mul {N : Set (ℤ × ℤ)} {H W H' W' : ℤ → ℤ → ℤˣ} (h : Wall N H W) (h' : Wall N H' W') :
    Wall N (fun i j => H i j * H' i j) (fun i j => W i j * W' i j) :=
  ⟨fun i j a b => by simp [h.1 i j a b, h'.1 i j a b], fun i j a b => by simp [h.2 i j a b, h'.2 i j a b]⟩

lemma Mov.refl (N : Set (ℤ × ℤ)) (v : ℤ × ℤ) : Mov N v v := fun u =>
  ⟨fun _ _ => 1, fun _ _ => 1, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun w => by rw [sq1]; simp [dd]⟩

lemma Mov.symm {N : Set (ℤ × ℤ)} {v v' : ℤ × ℤ} (h : Mov N v v') : Mov N v' v := fun u => by
  obtain ⟨H, W, h1, h2⟩ := h u
  exact ⟨H, W, h1, fun w => by rw [h2, mul_comm]⟩

lemma Mov.trans {N : Set (ℤ × ℤ)} {v v' v'' : ℤ × ℤ} (h : Mov N v v') (h' : Mov N v' v'') : Mov N v v'' :=
  fun u => by
    obtain ⟨H, W, h1, h2⟩ := h u
    obtain ⟨H', W', h1', h2'⟩ := h' u
    refine ⟨_, _, h1.mul h1', fun w => ?_⟩
    rw [dd_mul, h2, h2']
    calc pt v u w * pt v' u w * (pt v' u w * pt v'' u w)
        = pt v u w * (pt v' u w * pt v' u w) * pt v'' u w := by ac_rfl
      _ = _ := by rw [sq1, mul_one]

/-- flipping the vertical wall `H i j` -/
lemma movH {N : Set (ℤ × ℤ)} {i j : ℤ} (h : (i, j) ∈ N ∨ (i + 1, j) ∈ N) : Mov N (i, j) (i, j - 1) := by
  intro u
  refine ⟨fun a b => if a = i ∧ b = j then u else 1, fun _ _ => 1, ⟨?_, fun _ _ _ _ => rfl⟩, ?_⟩
  · intro a b h1 h2
    refine if_neg ?_
    rintro ⟨rfl, rfl⟩
    exact h.elim h1 h2
  · rintro ⟨a, b⟩
    simp only [dd, pt, Prod.mk.injEq, mul_one]
    have e : (a = i ∧ b + 1 = j) ↔ (a = i ∧ b = j - 1) := and_congr_right fun _ => by omega
    simp only [e]

lemma movW {N : Set (ℤ × ℤ)} {i j : ℤ} (h : (i, j) ∈ N ∨ (i, j + 1) ∈ N) : Mov N (i, j) (i - 1, j) := by
  intro u
  refine ⟨fun _ _ => 1, fun a b => if a = i ∧ b = j then u else 1, ⟨fun _ _ _ _ => rfl, ?_⟩, ?_⟩
  · intro a b h1 h2
    refine if_neg ?_
    rintro ⟨rfl, rfl⟩
    exact h.elim h1 h2
  · rintro ⟨a, b⟩
    simp only [dd, pt, Prod.mk.injEq, mul_one, one_mul]
    have e : (a + 1 = i ∧ b = j) ↔ (a = i - 1 ∧ b = j) := and_congr_left fun _ => by omega
    simp only [e]
    rw [mul_comm]

/-- `v` is a corner of the square `q` -/
def Cor (q v : ℤ × ℤ) : Prop := (v.1 = q.1 ∨ v.1 = q.1 - 1) ∧ (v.2 = q.2 ∨ v.2 = q.2 - 1)

lemma mov_corner {N : Set (ℤ × ℤ)} {q v : ℤ × ℤ} (hq : q ∈ N) (hv : Cor q v) : Mov N q v := by
  obtain ⟨i, j⟩ := q
  obtain ⟨a, b⟩ := v
  have h1 : Mov N (i, j) (i, j - 1) := movH (Or.inl hq)
  have h2 : Mov N (i, j) (i - 1, j) := movW (Or.inl hq)
  have h3 : Mov N (i - 1, j) (i - 1, j - 1) := movH (Or.inr (by simpa using hq))
  obtain ⟨ha, hb⟩ := hv
  simp only at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Mov.refl _ _
  · exact h1
  · exact h2
  · exact h2.trans h3

/-- adjacency of bad squares -/
def Adj (N : Set (ℤ × ℤ)) (q q' : ℤ × ℤ) : Prop :=
  q ∈ N ∧ q' ∈ N ∧ |q.1 - q'.1| ≤ 1 ∧ |q.2 - q'.2| ≤ 1

lemma mov_adj {N : Set (ℤ × ℤ)} {q q' : ℤ × ℤ} (h : Adj N q q') : Mov N q q' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [abs_le] at h3 h4
  have : ∃ v, Cor q v ∧ Cor q' v := by
    refine ⟨(min q.1 q'.1, min q.2 q'.2), ?_, ?_⟩ <;> constructor <;> dsimp only <;> omega
  obtain ⟨v, hv, hv'⟩ := this
  exact (mov_corner h1 hv).trans (mov_corner h2 hv').symm

lemma mov_chain {N : Set (ℤ × ℤ)} {q q' : ℤ × ℤ} (h : Relation.ReflTransGen (Adj N) q q') : Mov N q q' := by
  induction h with
  | refl => exact Mov.refl _ _
  | tail _ h ih => exact ih.trans (mov_adj h)

lemma primitive (h : ℤ → ℤˣ) (R : ℤ) : ∃ p : ℤ → ℤˣ, ∀ i ≥ R, p (i + 1) = p i * h i := by
  refine ⟨fun i => ∏ k ∈ Finset.range (i - R).toNat, h (R + k), fun i hi => ?_⟩
  have : (i + 1 - R).toNat = (i - R).toNat + 1 := by omega
  simp only [this]
  rw [Finset.prod_range_succ]
  congr 2; omega

theorem discrete (N : Set (ℤ × ℤ)) (R : ℤ) (hN : ∀ q : ℤ × ℤ, q ∉ N → -R ≤ q.1 ∧ q.1 < R ∧ -R ≤ q.2 ∧ q.2 < R)
    (hfar : ∀ q ∈ N, ∃ q', Relation.ReflTransGen (Adj N) q q' ∧ R ≤ q'.1)
    (H W : ℤ → ℤ → ℤˣ)
    (hd : ∀ i j, (i, j) ∉ N → (i + 1, j) ∉ N → (i, j + 1) ∉ N → (i + 1, j + 1) ∉ N → dd H W (i, j) = 1) :
    ∃ δ : ℤ → ℤ → ℤˣ, (∀ i j, (i, j) ∉ N → (i + 1, j) ∉ N → δ (i + 1) j = δ i j * H i j) ∧
      (∀ i j, (i, j) ∉ N → (i, j + 1) ∉ N → δ i (j + 1) = δ i j * W i j) := by
  classical
  -- every defect can be moved to the far region
  have hmv : ∀ v : ℤ × ℤ, ∃ v' : ℤ × ℤ, dd H W v ≠ 1 → R ≤ v'.1 ∧ Mov N v v' := by
    rintro ⟨i, j⟩
    by_cases h : dd H W (i, j) = 1
    · exact ⟨0, fun h' => absurd h h'⟩
    have : ∃ q ∈ N, Cor q (i, j) := by
      by_contra hcon
      push Not at hcon
      refine h (hd i j ?_ ?_ ?_ ?_) <;> intro hq <;> refine hcon _ hq ⟨?_, ?_⟩ <;> simp
    obtain ⟨q, hq, hc⟩ := this
    obtain ⟨q', h1, h2⟩ := hfar q hq
    exact ⟨q', fun _ => ⟨h2, (mov_corner hq hc).symm.trans (mov_chain h1)⟩⟩
  choose far hfar' using hmv
  have hfix : ∀ v : ℤ × ℤ, ∃ A B, Wall N A B ∧ ∀ w : ℤ × ℤ, w.1 < R → dd A B w = pt v (dd H W v) w := by
    intro v
    by_cases h : dd H W v = 1
    · exact ⟨fun _ _ => 1, fun _ _ => 1, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun w _ => by rw [h]; simp [dd, pt]⟩
    · obtain ⟨h1, h2⟩ := hfar' v h
      obtain ⟨A, B, h3, h4⟩ := h2 (dd H W v)
      refine ⟨A, B, h3, fun w hw => ?_⟩
      rw [h4, show pt (far v) (dd H W v) w = 1 from if_neg (by rintro rfl; omega), mul_one]
  choose A B hAB hAB' using hfix
  have hprod : ∀ s : Finset (ℤ × ℤ), ∃ A' B', Wall N A' B' ∧ ∀ w : ℤ × ℤ, w.1 < R →
      dd A' B' w = if w ∈ s then dd H W w else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 1, fun _ _ => 1, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun w _ => by simp [dd]⟩
    | insert v s hv ih =>
      obtain ⟨A', B', h1, h2⟩ := ih
      refine ⟨_, _, h1.mul (hAB v), fun w hw => ?_⟩
      rw [dd_mul, h2 w hw, hAB' v w hw, pt]
      by_cases hwv : w = v
      · subst hwv; simp [hv]
      · simp [hwv]
  obtain ⟨A', B', hw1, hw2⟩ := hprod (Finset.Ico (-R) R ×ˢ Finset.Ico (-R) R)
  let H' : ℤ → ℤ → ℤˣ := fun i j => H i j * A' i j
  let W' : ℤ → ℤ → ℤˣ := fun i j => W i j * B' i j
  have hd' : ∀ i j, -R ≤ i → i < R → -R ≤ j → j < R → dd H' W' (i, j) = 1 := by
    intro i j h1 h2 h3 h4
    rw [show dd H' W' (i, j) = dd H W (i, j) * dd A' B' (i, j) from dd_mul _ _ _ _ _, hw2 _ h2, if_pos, sq1]
    simp; omega
  obtain ⟨p, hp⟩ := primitive (fun i => H' i (-R)) (-R)
  choose r hr using fun i => primitive (fun j => W' i j) (-R)
  let δ : ℤ → ℤ → ℤˣ := fun i j => p i * r i (-R) * r i j
  have h0 : ∀ i, δ i (-R) = p i := fun i => by simp only [δ]; rw [mul_assoc, sq1, mul_one]
  have hW : ∀ i j, -R ≤ j → δ i (j + 1) = δ i j * W' i j := fun i j hj => by
    simp only [δ]; rw [hr i j hj, ← mul_assoc]
  have hH : ∀ i, -R ≤ i → i < R → ∀ j, -R ≤ j → j < R → δ (i + 1) j = δ i j * H' i j := by
    intro i hi hiR j hj
    induction j, hj using Int.leInduction with
    | base => intro _; rw [h0, h0, hp i hi]
    | succ j hj ih =>
      intro hjR
      rw [hW _ j hj, hW _ j hj, ih (by omega)]
      have h1 := hd' i j hi hiR hj (by omega)
      simp only [dd] at h1
      have h2 : H' i j * W' (i + 1) j = W' i j * H' i (j + 1) := by
        have : H' i j * W' (i + 1) j * (H' i (j + 1) * W' i j) = 1 := by rw [← h1]; ac_rfl
        rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at this
        rw [this, mul_comm]
      rw [mul_assoc, h2, ← mul_assoc]
  refine ⟨δ, fun i j h1 h2 => ?_, fun i j h1 h2 => ?_⟩
  · have := hN _ h1
    rw [hH i this.1 this.2.1 j this.2.2.1 this.2.2.2]
    simp only [H', hw1.1 i j h1 h2, mul_one]
  · have := hN _ h1
    rw [hW i j this.2.2.1]
    simp only [W', hw1.2 i j h1 h2, mul_one]

end MoiseGrid

namespace MoiseGrid
open Set Metric Complex Topology MoiseKoebe

lemma csq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- closed lattice squares -/
def sq (η : ℝ) (q : ℤ × ℤ) : Set ℂ :=
  {z | (q.1 * η ≤ z.re ∧ z.re ≤ (q.1 + 1) * η) ∧ (q.2 * η ≤ z.im ∧ z.im ≤ (q.2 + 1) * η)}

def dom (η : ℝ) (N : Set (ℤ × ℤ)) : Set ℂ := {z | ∀ q ∈ N, z ∉ sq η q}

lemma one_adj {η x : ℝ} (hη : 0 < η) {i k : ℤ} (h1 : i * η ≤ x) (h2 : x ≤ (k + 1) * η) : i ≤ k + 1 := by
  have : (i : ℝ) * η ≤ ((k + 1 : ℤ) : ℝ) * η := by push_cast; linarith
  exact_mod_cast le_of_mul_le_mul_right this hη

lemma sq_adj {η : ℝ} (hη : 0 < η) {p q : ℤ × ℤ} {z : ℂ} (hp : z ∈ sq η p) (hq : z ∈ sq η q) :
    |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1 := by
  have h1 := one_adj hη hp.1.1 hq.1.2
  have h2 := one_adj hη hq.1.1 hp.1.2
  have h3 := one_adj hη hp.2.1 hq.2.2
  have h4 := one_adj hη hq.2.1 hp.2.2
  constructor <;> rw [abs_le] <;> constructor <;> omega

lemma exists_sq {η : ℝ} (hη : 0 < η) (z : ℂ) : ∃ q, z ∈ sq η q := by
  refine ⟨(⌊z.re / η⌋, ⌊z.im / η⌋), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← le_div_iff₀ hη]; exact Int.floor_le _
  · rw [← div_le_iff₀ hη]; exact (Int.lt_floor_add_one _).le
  · rw [← le_div_iff₀ hη]; exact Int.floor_le _
  · rw [← div_le_iff₀ hη]; exact (Int.lt_floor_add_one _).le

lemma sq_closed (η : ℝ) (q : ℤ × ℤ) : IsClosed (sq η q) := by
  refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
  · exact isClosed_le continuous_const continuous_re
  · exact isClosed_le continuous_re continuous_const
  · exact isClosed_le continuous_const continuous_im
  · exact isClosed_le continuous_im continuous_const

lemma sq_lf {η : ℝ} (hη : 0 < η) : LocallyFinite (sq η) := by
  intro z
  refine ⟨ball z η, ball_mem_nhds _ hη, ?_⟩
  refine Set.Finite.subset ((finite_Icc ⌊z.re / η - 2⌋ ⌈z.re / η + 1⌉).prod (finite_Icc ⌊z.im / η - 2⌋ ⌈z.im / η + 1⌉)) ?_
  have key : ∀ (x y : ℝ) (i : ℤ), |y - x| < η → i * η ≤ y → y ≤ (i + 1) * η → i ∈ Icc ⌊x / η - 2⌋ ⌈x / η + 1⌉ := by
    intro x y i h1 h2 h3
    rw [abs_lt] at h1
    constructor
    · have : (⌊x / η - 2⌋ : ℝ) ≤ i := by
        refine (Int.floor_le _).trans ?_
        rw [sub_le_iff_le_add, div_le_iff₀ hη]; nlinarith
      exact_mod_cast this
    · have : (i : ℝ) ≤ ⌈x / η + 1⌉ := by
        refine le_trans ?_ (Int.le_ceil _)
        rw [← sub_le_iff_le_add, le_div_iff₀ hη]; nlinarith
      exact_mod_cast this
  rintro ⟨i, j⟩ ⟨w, hw, hwz⟩
  rw [mem_ball, dist_eq_norm] at hwz
  refine ⟨key _ w.re i ?_ hw.1.1 hw.1.2, key _ w.im j ?_ hw.2.1 hw.2.2⟩
  · rw [← sub_re]; exact (abs_re_le_norm _).trans_lt hwz
  · rw [← sub_im]; exact (abs_im_le_norm _).trans_lt hwz

lemma one_conv {η x y a b : ℝ} (hη : 0 < η) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) {i k : ℤ}
    (hx : i * η ≤ x ∧ x ≤ (i + 1) * η) (hy : i * η ≤ y ∧ y ≤ (i + 1) * η)
    (hu : k * η ≤ a * x + b * y ∧ a * x + b * y ≤ (k + 1) * η) : k * η ≤ x ∧ x ≤ (k + 1) * η := by
  obtain rfl : b = 1 - a := by linarith
  rcases lt_trichotomy k i with h | rfl | h
  · have h1 : ((k : ℝ) + 1) * η ≤ i * η := by
      have : (k : ℝ) + 1 ≤ i := by exact_mod_cast h
      nlinarith
    refine ⟨by nlinarith, ?_⟩
    have h2 : a * x ≤ a * ((k + 1) * η) := by nlinarith [mul_le_mul_of_nonneg_left (h1.trans hy.1) hb.le]
    exact le_of_mul_le_mul_left h2 ha
  · exact hx
  · have h1 : ((i : ℝ) + 1) * η ≤ k * η := by
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
      nlinarith
    refine ⟨?_, by nlinarith⟩
    have h2 : a * (k * η) ≤ a * x := by nlinarith [mul_le_mul_of_nonneg_left (hy.2.trans h1) hb.le]
    exact le_of_mul_le_mul_left h2 ha

lemma cell_convex {η : ℝ} (hη : 0 < η) (N : Set (ℤ × ℤ)) (q : ℤ × ℤ) : Convex ℝ (sq η q ∩ dom η N) := by
  rw [convex_iff_forall_pos]
  intro z hz w hw a b ha hb hab
  have e1 : (a • z + b • w).re = a * z.re + b * w.re := by simp
  have e2 : (a • z + b • w).im = a * z.im + b * w.im := by simp
  obtain rfl : b = 1 - a := by linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e1]
    have h1 := hz.1.1; have h2 := hw.1.1
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 ha.le, mul_le_mul_of_nonneg_left h1.2 ha.le,
      mul_le_mul_of_nonneg_left h2.1 hb.le, mul_le_mul_of_nonneg_left h2.2 hb.le]
  · rw [e2]
    have h1 := hz.1.2; have h2 := hw.1.2
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 ha.le, mul_le_mul_of_nonneg_left h1.2 ha.le,
      mul_le_mul_of_nonneg_left h2.1 hb.le, mul_le_mul_of_nonneg_left h2.2 hb.le]
  · intro p hp hup
    refine hz.2 p hp ⟨?_, ?_⟩
    · exact one_conv hη ha hb hab hz.1.1 hw.1.1 (by rw [← e1]; exact hup.1)
    · exact one_conv hη ha hb hab hz.1.2 hw.1.2 (by rw [← e2]; exact hup.2)

lemma convex_sqrt {T : Set ℂ} (hT : Convex ℝ T) (F : ℂ → ℂ) (hF : ContinuousOn F T) (h0 : ∀ z ∈ T, F z ≠ 0) :
    ∃ s : ℂ → ℂ, ContinuousOn s T ∧ ∀ z ∈ T, s z ^ 2 = F z := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, by simp, by simp⟩
  have cov := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  have hmem : ∀ (t : unitInterval) (z : T), (1 - (t : ℝ)) • c + (t : ℝ) • (z : ℂ) ∈ T := fun t z =>
    hT hc z.2 (by linarith [t.2.2]) t.2.1 (by ring)
  let H : C(unitInterval × T, {x : ℂ // x ≠ 0}) :=
    ⟨fun p => ⟨F ((1 - (p.1 : ℝ)) • c + (p.1 : ℝ) • (p.2 : ℂ)), h0 _ (hmem _ _)⟩, by
      refine Continuous.subtype_mk ?_ _
      exact hF.comp_continuous (by fun_prop) fun p => hmem _ _⟩
  let r : {x : ℂ // x ≠ 0} := ⟨exp (log (F c) / 2), exp_ne_zero _⟩
  have hr : (r : ℂ) ^ 2 = F c := by
    show exp (log (F c) / 2) ^ 2 = F c
    rw [← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (log (F c) / 2) = log (F c) by push_cast; ring, exp_log (h0 c hc)]
  let L := cov.liftHomotopy H (ContinuousMap.const T r) (fun z => by
    apply Subtype.ext
    show F _ = (r : ℂ) ^ 2
    rw [hr]; simp)
  have hL := cov.liftHomotopy_lifts H (ContinuousMap.const T r) (fun z => by
    apply Subtype.ext
    show F _ = (r : ℂ) ^ 2
    rw [hr]; simp)
  refine ⟨fun z => if hz : z ∈ T then (L (1, ⟨z, hz⟩) : ℂ) else 0, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (T.domRestrict fun z => if hz : z ∈ T then (L (1, ⟨z, hz⟩) : ℂ) else 0) = fun z : T => (L (1, z) : ℂ) := by
      funext z; simp only [domRestrict_apply, dif_pos z.2]
    rw [this]
    fun_prop
  · simp only [dif_pos hz]
    have := congrArg Subtype.val (congr_fun hL (1, ⟨z, hz⟩))
    have h2 : (L (1, ⟨z, hz⟩) : ℂ) ^ 2 = F ((1 - ((1 : unitInterval) : ℝ)) • c + ((1 : unitInterval) : ℝ) • z) := this
    rw [h2]; simp

lemma sign_const {E : Set ℂ} (hE : IsPreconnected E) {s s' : ℂ → ℂ} (h : ContinuousOn s E) (h' : ContinuousOn s' E)
    (he : ∀ z ∈ E, s z ^ 2 = s' z ^ 2) (h0 : ∀ z ∈ E, s' z ≠ 0) : ∃ u : ℤˣ, ∀ z ∈ E, s z = ((u : ℤ) : ℂ) * s' z := by
  rcases hE.eq_or_eq_neg_of_sq_eq h h' he (fun hz => h0 _ hz) with h1 | h1
  · exact ⟨1, fun z hz => by simp [h1 hz]⟩
  · exact ⟨-1, fun z hz => by simp [h1 hz]⟩

theorem grid_sqrt {η : ℝ} (hη : 0 < η) (N : Set (ℤ × ℤ)) (R : ℤ)
    (hN : ∀ q : ℤ × ℤ, q ∉ N → -R ≤ q.1 ∧ q.1 < R ∧ -R ≤ q.2 ∧ q.2 < R)
    (hfar : ∀ q ∈ N, ∃ q', Relation.ReflTransGen (Adj N) q q' ∧ R ≤ q'.1) : HasSqrt (dom η N) := by
  intro F hF hF0
  choose s hs hs2 using fun q => convex_sqrt (cell_convex hη N q) F (hF.mono inter_subset_right) (fun z hz => hF0 z hz.2)
  have hs0 : ∀ q, ∀ z ∈ sq η q ∩ dom η N, s q z ≠ 0 := fun q z hz h => hF0 z hz.2 (by rw [← hs2 q z hz, h]; simp)
  have hsign : ∀ q q' : ℤ × ℤ, ∃ u : ℤˣ, ∀ z ∈ (sq η q ∩ dom η N) ∩ (sq η q' ∩ dom η N),
      s q' z = ((u : ℤ) : ℂ) * s q z := fun q q' =>
    sign_const ((cell_convex hη N q).inter (cell_convex hη N q')).isPreconnected ((hs q').mono inter_subset_right)
      ((hs q).mono inter_subset_left) (fun z hz => by rw [hs2 q' z hz.2, hs2 q z hz.1]) (fun z hz => hs0 q z hz.1)
  choose U hU using hsign
  let H : ℤ → ℤ → ℤˣ := fun i j => U (i, j) (i + 1, j)
  let W : ℤ → ℤ → ℤˣ := fun i j => U (i, j) (i, j + 1)
  have hcast : ∀ u v : ℤˣ, ((u : ℤ) : ℂ) = ((v : ℤ) : ℂ) → u = v := fun u v h =>
    Units.ext (by exact_mod_cast h)
  obtain ⟨δ, hδ1, hδ2⟩ := discrete N R hN hfar H W (by
    intro i j h1 h2 h3 h4
    let z : ℂ := ⟨(i + 1) * η, (j + 1) * η⟩
    have m1 : z ∈ sq η (i, j) := by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z] <;> nlinarith
    have m2 : z ∈ sq η (i + 1, j) := by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z] <;> push_cast <;> nlinarith
    have m3 : z ∈ sq η (i, j + 1) := by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z] <;> push_cast <;> nlinarith
    have m4 : z ∈ sq η (i + 1, j + 1) := by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z] <;> push_cast <;> nlinarith
    have hz : z ∈ dom η N := by
      rintro ⟨a, b⟩ hp hzp
      have a1 := sq_adj hη hzp m1
      have a4 := sq_adj hη hzp m4
      simp only [abs_le] at a1 a4
      have ha : a = i ∨ a = i + 1 := by omega
      have hb : b = j ∨ b = j + 1 := by omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact h1 hp
      · exact h3 hp
      · exact h2 hp
      · exact h4 hp
    have e1 := hU (i, j) (i + 1, j) z ⟨⟨m1, hz⟩, m2, hz⟩
    have e2 := hU (i, j) (i, j + 1) z ⟨⟨m1, hz⟩, m3, hz⟩
    have e3 := hU (i + 1, j) (i + 1, j + 1) z ⟨⟨m2, hz⟩, m4, hz⟩
    have e4 := hU (i, j + 1) (i + 1, j + 1) z ⟨⟨m3, hz⟩, m4, hz⟩
    have hne := hs0 (i, j) z ⟨m1, hz⟩
    have e5 : H i j * W (i + 1) j = H i (j + 1) * W i j := by
      apply hcast
      push_cast
      refine mul_right_cancel₀ hne ?_
      show ((U (i, j) (i + 1, j) : ℤ) : ℂ) * ((U (i + 1, j) (i + 1, j + 1) : ℤ) : ℂ) * _ =
        ((U (i, j + 1) (i + 1, j + 1) : ℤ) : ℂ) * ((U (i, j) (i, j + 1) : ℤ) : ℂ) * _
      linear_combination -((U (i + 1, j) (i + 1, j + 1) : ℤ) : ℂ) * e1 - e3 + e4 + ((U (i, j + 1) (i + 1, j + 1) : ℤ) : ℂ) * e2
    simp only [dd]
    rw [e5, mul_assoc]
    exact sq1 _)
  have hgood : ∀ {q z}, z ∈ sq η q → z ∈ dom η N → q ∉ N := fun hz hd hq => hd _ hq hz
  have hc1 : ∀ i i' j z, z ∈ sq η (i, j) → z ∈ sq η (i', j) → z ∈ dom η N → 
      ((δ i j : ℤ) : ℂ) * s (i, j) z = ((δ i' j : ℤ) : ℂ) * s (i', j) z := by
    have key : ∀ i j z, z ∈ sq η (i, j) → z ∈ sq η (i + 1, j) → z ∈ dom η N → 
      ((δ i j : ℤ) : ℂ) * s (i, j) z = ((δ (i + 1) j : ℤ) : ℂ) * s (i + 1, j) z := by
      intro i j z h1 h2 h3
      rw [hδ1 i j (hgood h1 h3) (hgood h2 h3), hU (i, j) (i + 1, j) z ⟨⟨h1, h3⟩, h2, h3⟩]
      have h4 : ((H i j : ℤ) : ℂ) * ((H i j : ℤ) : ℂ) = 1 := csq _
      push_cast
      show _ = _ * ((H i j : ℤ) : ℂ) * (((H i j : ℤ) : ℂ) * _)
      linear_combination (-((δ i j : ℤ) : ℂ) * s (i, j) z) * h4
    intro i i' j z h1 h2 h3
    have h4 := (sq_adj hη h1 h2).1
    simp only [abs_le] at h4
    have : i' = i ∨ i' = i + 1 ∨ i = i' + 1 := by omega
    rcases this with rfl | rfl | rfl
    · rfl
    · exact key _ _ _ h1 h2 h3
    · exact (key _ _ _ h2 h1 h3).symm
  have hc2 : ∀ i j j' z, z ∈ sq η (i, j) → z ∈ sq η (i, j') → z ∈ dom η N → 
      ((δ i j : ℤ) : ℂ) * s (i, j) z = ((δ i j' : ℤ) : ℂ) * s (i, j') z := by
    have key : ∀ i j z, z ∈ sq η (i, j) → z ∈ sq η (i, j + 1) → z ∈ dom η N → 
      ((δ i j : ℤ) : ℂ) * s (i, j) z = ((δ i (j + 1) : ℤ) : ℂ) * s (i, j + 1) z := by
      intro i j z h1 h2 h3
      rw [hδ2 i j (hgood h1 h3) (hgood h2 h3), hU (i, j) (i, j + 1) z ⟨⟨h1, h3⟩, h2, h3⟩]
      have h4 : ((W i j : ℤ) : ℂ) * ((W i j : ℤ) : ℂ) = 1 := csq _
      push_cast
      show _ = _ * ((W i j : ℤ) : ℂ) * (((W i j : ℤ) : ℂ) * _)
      linear_combination (-((δ i j : ℤ) : ℂ) * s (i, j) z) * h4
    intro i j j' z h1 h2 h3
    have h4 := (sq_adj hη h1 h2).2
    simp only [abs_le] at h4
    have : j' = j ∨ j' = j + 1 ∨ j = j' + 1 := by omega
    rcases this with rfl | rfl | rfl
    · rfl
    · exact key _ _ _ h1 h2 h3
    · exact (key _ _ _ h2 h1 h3).symm
  choose Q hQ using exists_sq hη
  let S : ℂ → ℂ := fun z => ((δ (Q z).1 (Q z).2 : ℤ) : ℂ) * s (Q z) z
  have hS : ∀ q z, z ∈ sq η q → z ∈ dom η N → S z = ((δ q.1 q.2 : ℤ) : ℂ) * s q z := by
    rintro ⟨i, j⟩ z h1 h2
    have h3 := hQ z
    have h4 : z ∈ sq η ((Q z).1, j) := ⟨h3.1, h1.2⟩
    exact (hc2 (Q z).1 (Q z).2 j z h3 h4 h2).trans (hc1 (Q z).1 i j z h4 h1 h2)
  refine ⟨S, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((sq_lf hη).preimage_continuous (continuous_subtype_val (p := (· ∈ dom η N)))).continuous ?_
      (fun q => (sq_closed η q).preimage continuous_subtype_val) (fun q => ?_)
    · refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨Q z, hQ z⟩
    · have h1 : ContinuousOn (fun z : dom η N => ((δ q.1 q.2 : ℤ) : ℂ) * s q z) (Subtype.val ⁻¹' sq η q) :=
        continuousOn_const.mul ((hs q).comp continuous_subtype_val.continuousOn fun z hz => ⟨hz, z.2⟩)
      exact h1.congr fun z hz => hS q z hz z.2
  · simp only [S]
    rw [mul_pow, hs2 _ z ⟨hQ z, hz⟩]
    rw [pow_two, csq, one_mul]

theorem region {Λ C : Set ℂ} (hΛ : IsClosed Λ) (hc : IsPreconnected Λ) {R₀ : ℝ} (hR : (ball 0 R₀)ᶜ ⊆ Λ)
    (hC : IsCompact C) (hd : Disjoint C Λ) :
    ∃ V, IsOpen V ∧ Bornology.IsBounded V ∧ HasSqrt V ∧ C ⊆ V ∧ Disjoint V Λ := by
  obtain ⟨d, hd0, hd⟩ := hd.exists_thickenings hC hΛ
  have hdist : ∀ z ∈ C, ∀ w ∈ Λ, d ≤ dist z w := by
    intro z hz w hw
    by_contra h
    push Not at h
    exact disjoint_left.1 hd (self_subset_thickening hd0 _ hz) (mem_thickening_iff.2 ⟨w, hw, h⟩)
  let η := d / 4
  have hη : 0 < η := by positivity
  let N : Set (ℤ × ℤ) := {q | (sq η q ∩ Λ).Nonempty}
  let R : ℤ := max (⌈R₀ / η⌉ + 1) 1
  have hRη : R₀ < R * η := by
    have h1 : R₀ / η ≤ ⌈R₀ / η⌉ := Int.le_ceil _
    have h2 : (⌈R₀ / η⌉ : ℝ) + 1 ≤ R := by exact_mod_cast le_max_left _ _
    rw [div_le_iff₀ hη] at h1; nlinarith
  have hN : ∀ q : ℤ × ℤ, q ∉ N → -R ≤ q.1 ∧ q.1 < R ∧ -R ≤ q.2 ∧ q.2 < R := by
    intro q hq
    let z : ℂ := ⟨q.1 * η, q.2 * η⟩
    have hz : z ∈ sq η q := by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z] <;> nlinarith
    have h1 : z ∈ ball (0 : ℂ) R₀ := by
      by_contra h
      exact hq ⟨z, hz, hR h⟩
    rw [mem_ball_zero_iff] at h1
    have h2 : |(q.1 : ℝ) * η| < R * η := ((abs_re_le_norm z).trans_lt h1).trans hRη
    have h3 : |(q.2 : ℝ) * η| < R * η := ((abs_im_le_norm z).trans_lt h1).trans hRη
    rw [abs_mul, abs_of_pos hη] at h2 h3
    have h2 := abs_lt.1 (lt_of_mul_lt_mul_right h2 hη.le)
    have h3 := abs_lt.1 (lt_of_mul_lt_mul_right h3 hη.le)
    have a1 : -R < q.1 := by exact_mod_cast h2.1
    have a2 : q.1 < R := by exact_mod_cast h2.2
    have a3 : -R < q.2 := by exact_mod_cast h3.1
    have a4 : q.2 < R := by exact_mod_cast h3.2
    exact ⟨a1.le, a2, a3.le, a4⟩
  have hfar : ∀ q ∈ N, ∃ q', Relation.ReflTransGen (Adj N) q q' ∧ R ≤ q'.1 := by
    intro q hq
    let A : Set ℂ := ⋃ p : {p // Relation.ReflTransGen (Adj N) q p}, sq η p
    let B : Set ℂ := ⋃ p : {p // ¬ Relation.ReflTransGen (Adj N) q p}, sq η p
    have hA : IsClosed A := ((sq_lf hη).comp_injective Subtype.val_injective).isClosed_iUnion fun p => sq_closed _ _
    have hB : IsClosed B := ((sq_lf hη).comp_injective Subtype.val_injective).isClosed_iUnion fun p => sq_closed _ _
    have hcov : Λ ⊆ A ∪ B := by
      intro z _
      obtain ⟨p, hp⟩ := exists_sq hη z
      by_cases h : Relation.ReflTransGen (Adj N) q p
      · exact Or.inl (mem_iUnion.2 ⟨⟨p, h⟩, hp⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨p, h⟩, hp⟩)
    obtain ⟨x, hx, hxΛ⟩ := hq
    have hsub : ¬ (Λ ∩ B).Nonempty := by
      intro hne
      obtain ⟨z, hzΛ, hzA, hzB⟩ := isPreconnected_closed_iff.1 hc A B hA hB hcov
        ⟨x, hxΛ, mem_iUnion.2 ⟨⟨q, Relation.ReflTransGen.refl⟩, hx⟩⟩ hne
      obtain ⟨⟨p, hp⟩, hzp⟩ := mem_iUnion.1 hzA
      obtain ⟨⟨p', hp'⟩, hzp'⟩ := mem_iUnion.1 hzB
      exact hp' (hp.tail ⟨⟨z, hzp, hzΛ⟩, ⟨z, hzp', hzΛ⟩, sq_adj hη hzp hzp'⟩)
    let z : ℂ := ⟨R * η, 0⟩
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast le_max_right _ _
    have hzΛ : z ∈ Λ := by
      refine hR fun h => ?_
      rw [mem_ball_zero_iff] at h
      have h2 : |(R : ℝ) * η| < R₀ := (abs_re_le_norm z).trans_lt h
      rw [abs_of_pos (by positivity)] at h2
      linarith
    have hzs : z ∈ sq η (R, 0) := by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z] <;> push_cast <;> nlinarith
    refine ⟨(R, 0), ?_, le_rfl⟩
    by_contra h
    exact hsub ⟨z, hzΛ, mem_iUnion.2 ⟨⟨_, h⟩, hzs⟩⟩
  have hdis : Disjoint (dom η N) Λ := by
    rw [disjoint_left]
    intro z hz hzΛ
    obtain ⟨p, hp⟩ := exists_sq hη z
    exact hz p ⟨z, hp, hzΛ⟩ hp
  refine ⟨dom η N, ?_, ?_, grid_sqrt hη N R hN hfar, ?_, hdis⟩
  · have : dom η N = (⋃ p : N, sq η p)ᶜ := by
      ext z; simp [dom]
    rw [this]
    exact (((sq_lf hη).comp_injective Subtype.val_injective).isClosed_iUnion fun p => sq_closed _ _).isOpen_compl
  · refine (isBounded_ball (x := (0:ℂ)) (r := R₀)).subset fun z hz => ?_
    by_contra h
    exact disjoint_left.1 hdis hz (hR h)
  · rintro z hz p ⟨w, hwp, hwΛ⟩ hzp
    have h1 := hdist z hz w hwΛ
    have h2 : dist z w ≤ 2 * η := by
      rw [dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      have a1 : |(z - w).re| ≤ η := by
        rw [sub_re, abs_le]; have := hwp.1; have := hzp.1; constructor <;> nlinarith
      have a2 : |(z - w).im| ≤ η := by
        rw [sub_im, abs_le]; have := hwp.2; have := hzp.2; constructor <;> nlinarith
      linarith
    have h3 : d = 4 * η := by simp only [η]; ring
    linarith

end MoiseGrid

open Metric Set MeasureTheory

namespace AGT.BrouwerAux

/-! Brouwer fixed-point theorem, analytic (Milnor–Rogers) route.

* (A)–(D), (L1): there is no `C¹` retraction `r` of the closed unit ball `B ⊆ ℝᵈ` onto the
  sphere. For small `t`, `x ↦ x + t (r x - x)` is a bijection of `B`, so by change of variables
  `∫_B det(1 + t A) = vol B`; the left side is a polynomial in `t`, hence equals `vol B` at
  `t = 1`, where the integrand `det (Dr)` vanishes because `r` takes values on the sphere.
* (L2): a fixed-point-free `C¹` self-map of `B` would give such a retraction.
* (L3): continuous maps are approximated by `C¹` maps (Stone–Weierstrass).
* (L4): a compact convex set is a retract of a ball (nearest-point map) after a linear
  identification of `E` with `ℝᵈ`. -/

/-- Helper for `A_perturb`: a Lipschitz map vanishing on the sphere is controlled by the
distance to any point outside the ball. -/
theorem A_perturb_boundary {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : NNReal) (hL : LipschitzOnWith L h (closedBall 0 1))
    (h0 : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, h x = 0)
    {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hz : z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖h x‖ ≤ L * dist x z := by
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  have hz' : 1 < ‖z‖ := by simpa using hz
  have hcont : ContinuousOn (fun s : ℝ => ‖x + s • (z - x)‖) (Icc 0 1) := by
    fun_prop
  have h1 : (1 : ℝ) ∈ Icc ((fun s : ℝ => ‖x + s • (z - x)‖) 0)
      ((fun s : ℝ => ‖x + s • (z - x)‖) 1) := by
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel]
    exact ⟨hx', hz'.le⟩
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc zero_le_one hcont h1
  have hwS : x + s • (z - x) ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hs
  have hwB : x + s • (z - x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    sphere_subset_closedBall hwS
  have hhw : h (x + s • (z - x)) = 0 := h0 _ hwS
  calc ‖h x‖ = dist (h x) (h (x + s • (z - x))) := by rw [hhw, dist_zero_right]
    _ ≤ L * dist x (x + s • (z - x)) := hL.dist_le_mul x hx _ hwB
    _ ≤ L * dist x z := by
      gcongr
      rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hs0, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) hs1

/-- Helper for `A_perturb`: the extension by zero outside the ball is globally Lipschitz. -/
theorem A_perturb_ext_lip {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : NNReal) (hL : LipschitzOnWith L h (closedBall 0 1))
    (h0 : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, h x = 0) :
    LipschitzWith L ((closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator h) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    exact hL.dist_le_mul x hx y hy
  · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy, dist_zero_right]
    exact A_perturb_boundary h L hL h0 hx hy
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, dist_zero_left, dist_comm]
    exact A_perturb_boundary h L hL h0 hy hx
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, dist_self]
    positivity

/-- (A) Lipschitz perturbation of the identity on the unit ball: injective and onto the ball. -/
theorem A_perturb {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : NNReal)
    (hL : LipschitzOnWith L h (closedBall 0 1))
    (h0 : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, h x = 0)
    (hB : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, x + h x ∈ closedBall 0 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htL : t * L < 1) :
    InjOn (fun x => x + t • h x) (closedBall 0 1) ∧
      (fun x => x + t • h x) '' closedBall 0 1 = closedBall 0 1 := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only at hxy
    have h1 : x - y = t • h y - t • h x := by
      rw [sub_eq_sub_iff_add_eq_add, hxy, add_comm]
    have h2 : ‖x - y‖ ≤ t * L * ‖x - y‖ := by
      calc ‖x - y‖ = t * ‖h y - h x‖ := by
            rw [h1, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0]
        _ ≤ t * (L * ‖y - x‖) := by
          gcongr
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact hL.dist_le_mul y hy x hx
        _ = t * L * ‖x - y‖ := by rw [norm_sub_rev]; ring
    have h3 : ‖x - y‖ ≤ 0 := by
      have := norm_nonneg (x - y)
      nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hc : x + t • h x = (1 - t) • x + t • (x + h x) := by
        rw [smul_add, sub_smul, one_smul]; abel
      simp only
      rw [hc]
      exact convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 hx (hB x hx)
        (sub_nonneg.2 ht1) ht0 (by ring)
    · intro y hy
      set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator h with hg
      have hgL : LipschitzWith L g := A_perturb_ext_lip h L hL h0
      set G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => y - t • g x
        with hG
      have hGc : ContractingWith (Real.toNNReal t * L) G := by
        refine ⟨?_, ?_⟩
        · rw [← NNReal.coe_lt_coe]
          simpa [Real.coe_toNNReal t ht0] using htL
        · refine LipschitzWith.of_dist_le_mul fun a b => ?_
          have : dist (G a) (G b) = t * dist (g a) (g b) := by
            simp only [hG, dist_eq_norm]
            rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0,
              norm_sub_rev]
          rw [this, NNReal.coe_mul, Real.coe_toNNReal t ht0, mul_assoc]
          gcongr
          exact hgL.dist_le_mul a b
      set x := ContractingWith.fixedPoint G hGc with hx
      have hfix : G x = x := ContractingWith.fixedPoint_isFixedPt hGc
      by_cases hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
      · refine ⟨x, hxB, ?_⟩
        have : y - t • h x = x := by simpa [hG, hg, Set.indicator_of_mem hxB] using hfix
        exact (sub_eq_iff_eq_add.mp this).symm
      · exfalso
        have : y = x := by simpa [hG, hg, Set.indicator_of_notMem hxB] using hfix
        exact hxB (this ▸ hy)

section C_poly_section
open Polynomial

/-- `t ↦ det (1 + t • T)` is a real polynomial of degree `≤ d`. -/
theorem C_poly_det_poly {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t : ℝ, (1 + t • T).det = p.eval t := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M := LinearMap.toMatrix b b (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin d) (Fin d) ℝ).map C), ?_, ?_⟩
  · simpa using natDegree_det_X_add_C_le M 1
  · intro t
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [M, h] <;> ring

/-- Lagrange interpolation at `d + 1` distinct nodes recovers the value at `1`
of any polynomial of degree `≤ d`. -/
theorem C_poly_interp {d : ℕ} (v : Fin (d+1) → ℝ) (hv : Function.Injective v) (p : ℝ[X])
    (hp : p.natDegree ≤ d) :
    p.eval 1 = ∑ i, (Lagrange.basis Finset.univ v i).eval 1 * p.eval (v i) := by
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (d+1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hp).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
  conv_lhs => rw [Lagrange.eq_interpolate hv.injOn hdeg]
  simp [Lagrange.interpolate_apply, eval_finsetSum, mul_comm]

end C_poly_section

/-- (C) If `t ↦ ∫_s det(1 + t A)` is constant on an interval `(0, t₀)`, it has the same value at `t = 1`. -/
theorem C_poly {d : ℕ} (A : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : MeasurableSet s) (hfin : volume s < ⊤)
    (hA : ∃ C, ∀ x ∈ s, ‖A x‖ ≤ C) (hmeas : AEStronglyMeasurable A (volume.restrict s))
    (c t₀ : ℝ) (ht₀ : 0 < t₀)
    (hconst : ∀ t ∈ Ioo 0 t₀, ∫ x in s, (1 + t • A x).det = c) :
    ∫ x in s, (1 + A x).det = c := by
  classical
  obtain ⟨C, hC⟩ := hA
  -- interpolation nodes in `(0, t₀)`
  set v : Fin (d+1) → ℝ := fun i => t₀ * ((i : ℕ) + 1 : ℝ) / ((d : ℝ) + 2) with hv_def
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hv_inj : Function.Injective v := by
    intro i j hij
    simp only [v] at hij
    have h1 : t₀ * (((i : ℕ) : ℝ) + 1) = t₀ * (((j : ℕ) : ℝ) + 1) := by
      have := congrArg (· * ((d : ℝ) + 2)) hij
      simpa [div_mul_cancel₀, hd2.ne'] using this
    have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
      have := mul_left_cancel₀ ht₀.ne' h1
      linarith
    exact Fin.ext (by exact_mod_cast h2)
  have hv_mem : ∀ i, v i ∈ Ioo 0 t₀ := by
    intro i
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (d : ℝ) + 1 := by
      have : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
      have : ((i : ℕ) : ℝ) ≤ d := by exact_mod_cast this
      linarith
    refine ⟨by positivity, ?_⟩
    simp only [v]
    rw [div_lt_iff₀ hd2]
    nlinarith
  -- interpolation weights
  set ℓ : Fin (d+1) → ℝ := fun i => (Lagrange.basis Finset.univ v i).eval 1 with hℓ_def
  have key : ∀ T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (1 + T).det = ∑ i, ℓ i * (1 + v i • T).det := by
    intro T
    obtain ⟨p, hp, hpt⟩ := C_poly_det_poly T
    have hint := C_poly_interp v hv_inj p hp
    rw [show (1 + T) = 1 + (1 : ℝ) • T by simp, hpt 1, hint]
    simp [ℓ, hpt]
  have hsum : ∑ i, ℓ i = 1 := by
    have h0 : ∀ a : ℝ, a • (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = 0 :=
      fun a => by ext x; simp
    have h1 : (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det = 1 := by
      simp [ContinuousLinearMap.det]
    have := key 0
    simp only [h0, add_zero, h1, mul_one] at this
    exact this.symm
  -- integrability of `x ↦ det (1 + t • A x)` on `s`
  have hint : ∀ t : ℝ, IntegrableOn (fun x => (1 + t • A x).det) s volume := by
    intro t
    have hcont : Continuous fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (1 + t • T).det :=
      ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_const_smul t))
    obtain ⟨K, hK⟩ := (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) C).exists_bound_of_continuousOn
      hcont.continuousOn
    refine IntegrableOn.of_bound hfin (hcont.comp_aestronglyMeasurable hmeas) K ?_
    refine ae_restrict_of_forall_mem hs (fun x hx => hK _ ?_)
    rw [mem_closedBall, dist_zero_right]
    exact hC x hx
  calc ∫ x in s, (1 + A x).det = ∫ x in s, ∑ i, ℓ i * (1 + v i • A x).det := by
        congr 1
        funext x
        exact key (A x)
    _ = ∑ i, ∫ x in s, ℓ i * (1 + v i • A x).det :=
        integral_finsetSum _ (fun i _ => (hint (v i)).const_mul (ℓ i))
    _ = ∑ i, ℓ i * c := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [integral_const_mul, hconst _ (hv_mem i)]
    _ = c := by rw [← Finset.sum_mul, hsum, one_mul]

/-- (D) A map with values on the unit sphere near `x` has singular derivative at `x`. -/
theorem D_det_zero {d : ℕ} (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin d))) (hU : U ∈ nhds x)
    (hr : DifferentiableAt ℝ r x) (hsph : ∀ y ∈ U, ‖r y‖ = 1) :
    (fderiv ℝ r x).det = 0 := by
  classical
  set Dr := fderiv ℝ r x with hDr
  -- derivative of `y ↦ ⟪r y, r y⟫` via the product rule
  have hφ : HasFDerivAt (fun y => inner ℝ (r y) (r y))
      ((fderivInnerCLM ℝ (r x, r x)).comp (Dr.prod Dr)) x :=
    hr.hasFDerivAt.inner ℝ hr.hasFDerivAt
  -- but `⟪r y, r y⟫ = 1` near `x`, so the derivative vanishes
  have hconst : (fun y => inner ℝ (r y) (r y)) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [hU] with y hy
    rw [real_inner_self_eq_norm_sq, hsph y hy]
    norm_num
  have h0 : HasFDerivAt (fun y => inner ℝ (r y) (r y))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hconst
  have heq := hφ.unique h0
  have horth : ∀ v, inner ℝ (r x) (Dr v) = 0 := by
    intro v
    have hv := congrArg (fun L => L v) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at hv
    have hc := real_inner_comm (Dr v) (r x)
    linarith
  -- if `det Dr ≠ 0`, then `Dr` is surjective, so `r x ∈ range Dr`, forcing `⟪r x, r x⟫ = 0`
  by_contra hdet
  have hunit : IsUnit (Dr : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hsurj : Function.Surjective
      (Dr : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [← LinearMap.range_eq_top]
    exact (LinearMap.isUnit_iff_range_eq_top _).1 hunit
  obtain ⟨v, hv⟩ := hsurj (r x)
  have h1 := horth v
  have hv' : Dr v = r x := hv
  rw [hv', real_inner_self_eq_norm_sq, hsph x (mem_of_mem_nhds hU)] at h1
  norm_num at h1

/-- Helper: `1 + T` has positive determinant when `‖T‖ < 1`. -/
theorem L1_no_retraction_det_pos {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (hT : ‖T‖ < 1) :
    0 < (1 + T).det := by
  set f : ℝ → ℝ := fun s => (1 + s • T).det with hf
  have hcont : Continuous f :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, f s ≠ 0 := by
    intro s hs
    have hn : ‖-(s • T)‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖T‖ ≤ 1 * ‖T‖ := by gcongr; exact hs.2
        _ = ‖T‖ := one_mul _
        _ < 1 := hT
    have hu : IsUnit (1 + s • T) := by
      have := (Units.oneSub (-(s • T)) hn).isUnit
      simpa [Units.val_oneSub, sub_neg_eq_add] using this
    have hu' : IsUnit ((1 + s • T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      hu.map ContinuousLinearMap.toLinearMapRingHom
    exact (LinearMap.isUnit_det _ hu').ne_zero
  have h0 : f 0 = 1 := by simp [hf, ContinuousLinearMap.det]
  by_contra hneg
  rw [not_lt] at hneg
  have h1 : f 1 ≤ 0 := by simpa [hf] using hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨h1, by rw [h0]; exact zero_le_one⟩)
  exact hne s hs hs0

/-- (L1) No `C¹` retraction of the closed unit ball onto the unit sphere. -/
theorem L1_no_retraction {d : ℕ} (hd : 0 < d)
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U) (hBU : closedBall 0 1 ⊆ U)
    (hr : ContDiffOn ℝ 1 r U)
    (hmaps : MapsTo r (closedBall 0 1) (sphere 0 1))
    (hid : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, r x = x) : False := by
  classical
  have hdiff : ∀ x ∈ U, HasFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    ((hr.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hcontD : ContinuousOn (fderiv ℝ r) U := hr.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
    (hcontD.mono hBU)
  set K : ℝ := max M 0 + 1 with hK
  have hK1 : 1 ≤ K := by
    have := le_max_right M 0
    linarith
  have hKpos : 0 < K := by linarith
  set A : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun x => fderiv ℝ r x - 1 with hA
  have hAbound : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖A x‖ ≤ K := by
    intro x hx
    calc ‖A x‖ ≤ ‖fderiv ℝ r x‖ +
          ‖(1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := norm_sub_le _ _
      _ ≤ max M 0 + 1 :=
          add_le_add ((hM x hx).trans (le_max_left _ _)) ContinuousLinearMap.norm_id_le
  set h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => r x - x with hh
  have hhderiv : ∀ x ∈ U, HasFDerivAt h (A x) x := fun x hx =>
    (hdiff x hx).sub (hasFDerivAt_id x)
  set L : NNReal := ⟨K, hKpos.le⟩ with hL
  have hLip : LipschitzOnWith L h (closedBall 0 1) := by
    apply (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := A)
    · intro x hx
      exact (hhderiv x (hBU hx)).hasFDerivWithinAt
    · intro x hx
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact hAbound x hx
  have h0 : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, h x = 0 := by
    intro x hx
    simp [hh, hid x hx]
  have hB : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, x + h x ∈ closedBall 0 1 := by
    intro x hx
    have : x + h x = r x := by simp [hh]
    rw [this]
    exact sphere_subset_closedBall (hmaps hx)
  set t₀ : ℝ := 1 / K with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have ht₀le : t₀ ≤ 1 := by
    rw [ht₀, div_le_one hKpos]
    exact hK1
  have hconst : ∀ t ∈ Ioo 0 t₀, ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 + t • A x).det = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro t ht
    have htK : t * K < 1 := by
      have := ht.2
      rw [ht₀, lt_div_iff₀ hKpos] at this
      exact this
    have htL : t * (L : ℝ) < 1 := htK
    obtain ⟨hinj, himg⟩ := A_perturb h L hLip h0 hB ht.1.le (ht.2.le.trans ht₀le) htL
    have hFd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        HasFDerivWithinAt (fun x => x + t • h x) (1 + t • A x) (closedBall 0 1) x := by
      intro x hx
      exact ((hasFDerivAt_id x).add ((hhderiv x (hBU hx)).const_smul t)).hasFDerivWithinAt
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
      hFd hinj (fun _ => (1 : ℝ))
    rw [himg, setIntegral_const, smul_eq_mul, mul_one] at hcov
    rw [hcov]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    simp only [smul_eq_mul, mul_one]
    have hn : ‖t • A x‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      calc t * ‖A x‖ ≤ t * K := mul_le_mul_of_nonneg_left (hAbound x hx) ht.1.le
        _ < 1 := htK
    exact (abs_of_pos (L1_no_retraction_det_pos _ hn)).symm
  have hmeas : AEStronglyMeasurable A (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    (measurable_fderiv ℝ r).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hC := C_poly A (closedBall 0 1) measurableSet_closedBall measure_closedBall_lt_top
    ⟨K, hAbound⟩ hmeas _ t₀ ht₀pos hconst
  simp only [hA, add_sub_cancel] at hC
  have hzero : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (fderiv ℝ r x).det = 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact hd)
    have hsph : volume (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = 0 :=
      Measure.addHaar_sphere volume 0 1
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        x ∉ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      measure_eq_zero_iff_ae_notMem.1 hsph
    have : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (fderiv ℝ r x).det =
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (0 : ℝ) := by
      apply setIntegral_congr_ae measurableSet_closedBall
      filter_upwards [hae] with x hx hxB
      have hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := lt_of_le_of_ne hxB hx
      refine D_det_zero r x (ball 0 1) (isOpen_ball.mem_nhds hxb)
        (hdiff x (hBU (ball_subset_closedBall hxb))).differentiableAt ?_
      intro y hy
      have := hmaps (ball_subset_closedBall hy)
      simpa using this
    rw [this, integral_zero]
  have hpos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  rw [hzero] at hC
  linarith

/-- Expansion of `‖x + λ v‖²`. -/
theorem L2_brouwer_C1_norm_sq_eq {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ‖x + lam • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * lam * inner ℝ x v + lam ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- (L2) Brouwer for globally `C¹` self-maps of the closed unit ball. -/
theorem L2_brouwer_C1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 1 f) (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f x = x := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨0, by simp, Subsingleton.elim _ _⟩
  by_contra hne
  push Not at hne
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      v = fun x => x - f x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin d) → ℝ, a = fun x => inner ℝ x (v x) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, b = fun x => ‖v x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin d) → ℝ, c = fun x => 1 - ‖x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨disc, hdisc⟩ : ∃ disc : EuclideanSpace ℝ (Fin d) → ℝ,
      disc = fun x => a x ^ 2 + b x * c x := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : EuclideanSpace ℝ (Fin d) → ℝ,
      lam = fun x => (-(a x) + Real.sqrt (disc x)) / b x := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      r = fun x => x + lam x • v x := ⟨_, rfl⟩
  -- smoothness of the ingredients
  have hvC : ContDiff ℝ 1 v := by rw [hv]; exact contDiff_id.sub hf
  have haC : ContDiff ℝ 1 a := by rw [ha]; exact contDiff_id.inner ℝ hvC
  have hbC : ContDiff ℝ 1 b := by rw [hb]; exact hvC.norm_sq ℝ
  have hcC : ContDiff ℝ 1 c := by rw [hc]; exact contDiff_const.sub (contDiff_norm_sq ℝ)
  have hdiscC : ContDiff ℝ 1 disc := by rw [hdisc]; exact (haC.pow 2).add (hbC.mul hcC)
  -- the open set
  set U : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < disc x ∧ 0 < b x} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const hdiscC.continuous).inter
      (isOpen_lt continuous_const hbC.continuous)
  -- key identity: `2 a = ‖x‖² - ‖f x‖² + b`
  have hkey : ∀ x, 2 * a x = ‖x‖ ^ 2 - ‖f x‖ ^ 2 + b x := by
    intro x
    have hfx : f x = x - v x := by rw [hv]; simp
    have h2 := norm_sub_sq_real x (v x)
    rw [← hfx] at h2
    rw [ha, hb]
    simp only
    linarith
  have hb_pos : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < b x := by
    intro x hx
    have hvx : v x ≠ 0 := by
      rw [hv]; exact sub_ne_zero.mpr (hne x hx).symm
    rw [hb]
    simp only
    have := norm_pos_iff.mpr hvx
    positivity
  have hfx1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖f x‖ ≤ 1 :=
    fun x hx => mem_closedBall_zero_iff.mp (hmaps hx)
  have hc_nonneg : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ c x := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    rw [hc]
    simp only
    nlinarith [norm_nonneg x]
  have hdisc_pos : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < disc x := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hbx := hb_pos x hx
    have hk := hkey x
    have hf1 := hfx1 x hx
    have hcx := hc_nonneg x hx
    rw [hdisc]
    simp only
    rcases hx1.lt_or_eq with hlt | heq
    · have hcpos : 0 < c x := by
        rw [hc]; simp only; nlinarith [norm_nonneg x]
      nlinarith [sq_nonneg (a x), mul_pos hbx hcpos]
    · have hax : 0 < a x := by
        rw [heq] at hk; nlinarith [norm_nonneg (f x)]
      nlinarith [mul_nonneg hbx.le hcx]
  have hBU : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ U :=
    fun x hx => ⟨hdisc_pos x hx, hb_pos x hx⟩
  -- `r` is `C¹` on `U`
  have hrC : ContDiffOn ℝ 1 r U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hsq : ContDiffAt ℝ 1 (fun y => Real.sqrt (disc y)) x :=
      hdiscC.contDiffAt.sqrt hx.1.ne'
    have hlamC : ContDiffAt ℝ 1 lam x := by
      rw [hlam]
      exact (haC.contDiffAt.neg.add hsq).fun_div hbC.contDiffAt hx.2.ne'
    rw [hr]
    exact contDiffAt_id.add (hlamC.smul hvC.contDiffAt)
  -- `r` maps the ball to the sphere
  have hr_norm : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖r x‖ = 1 := by
    intro x hx
    have hbx := hb_pos x hx
    have hdx := hdisc_pos x hx
    have hs : Real.sqrt (disc x) ^ 2 = a x ^ 2 + b x * c x := by
      rw [Real.sq_sqrt hdx.le, hdisc]
    have hl : lam x * b x = -(a x) + Real.sqrt (disc x) := by
      rw [hlam]; simp only; field_simp
    have hcx : c x = 1 - ‖x‖ ^ 2 := by rw [hc]
    have h1 : ‖r x‖ ^ 2 = 1 := by
      have e : ‖r x‖ ^ 2 = ‖x‖ ^ 2 + 2 * lam x * a x + lam x ^ 2 * b x := by
        rw [hr, ha, hb]
        simp only
        exact L2_brouwer_C1_norm_sq_eq x (v x) (lam x)
      rw [e]
      apply mul_left_cancel₀ hbx.ne'
      linear_combination (lam x * b x + Real.sqrt (disc x) + a x) * hl + hs + b x * hcx
    have h0 := norm_nonneg (r x)
    nlinarith
  have hmapsr : MapsTo r (closedBall 0 1) (sphere 0 1) :=
    fun x hx => mem_sphere_zero_iff_norm.mpr (hr_norm x hx)
  -- `r` is the identity on the sphere
  have hid : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, r x = x := by
    intro x hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      sphere_subset_closedBall hx
    have hbx := hb_pos x hxB
    have hk := hkey x
    have hf1 := hfx1 x hxB
    have hcx : c x = 0 := by rw [hc]; simp [hx1]
    have hax : 0 < a x := by
      rw [hx1] at hk; nlinarith [norm_nonneg (f x)]
    have hdx : disc x = a x ^ 2 := by rw [hdisc]; simp [hcx]
    have hlx : lam x = 0 := by
      rw [hlam]; simp only; rw [hdx, Real.sqrt_sq hax.le]; simp
    rw [hr]; simp [hlx]
  exact L1_no_retraction hd r U hUo hBU hrC hmapsr hid

theorem L3_brouwer_ball_scalar_approx {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContinuousOn φ (closedBall 0 1)) (η : ℝ) (hη : 0 < η) :
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 G ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |G x - φ x| < η := by
  set B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 1 with hB
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let A : Subalgebra ℝ C(B, ℝ) :=
    { carrier := {g | ∃ G : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 G ∧ ∀ x : B, g x = G x}
      mul_mem' := by
        rintro a b ⟨Ga, hGa, ha⟩ ⟨Gb, hGb, hb⟩
        exact ⟨fun x => Ga x * Gb x, hGa.mul hGb, fun x => by simp [ha, hb]⟩
      add_mem' := by
        rintro a b ⟨Ga, hGa, ha⟩ ⟨Gb, hGb, hb⟩
        exact ⟨fun x => Ga x + Gb x, hGa.add hGb, fun x => by simp [ha, hb]⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => by simp⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have : ∃ i, (x : EuclideanSpace ℝ (Fin d)) i ≠ (y : EuclideanSpace ℝ (Fin d)) i := by
      by_contra h
      push Not at h
      apply hxy
      apply Subtype.ext
      ext i
      exact h i
    obtain ⟨i, hi⟩ := this
    refine ⟨fun z : B => (z : EuclideanSpace ℝ (Fin d)) i, ?_, hi⟩
    refine ⟨⟨fun z : B => (z : EuclideanSpace ℝ (Fin d)) i, by fun_prop⟩, ?_, rfl⟩
    exact ⟨fun z => z i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff,
      fun z => rfl⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
    (fun x : B => φ x) hφ.domRestrict η hη
  obtain ⟨G, hG, hgG⟩ := g.2
  refine ⟨G, hG, fun x hx => ?_⟩
  have := hg ⟨x, hx⟩
  rw [Real.norm_eq_abs] at this
  simpa [hgG] using this

theorem L3_brouwer_ball_vec_approx {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : ContinuousOn f (closedBall 0 1)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 G ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖G x - f x‖ < δ := by
  set η : ℝ := δ / (d + 1) with hη_def
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hη : 0 < η := div_pos hδ hd1
  have hcoord : ∀ i : Fin d, ∃ Gi : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 Gi ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |Gi x - f x i| < η := by
    intro i
    refine L3_brouwer_ball_scalar_approx (fun x => f x i) ?_ η hη
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn hf
  choose Gi hGi hGiapprox using hcoord
  refine ⟨fun x => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Gi i x), ?_, ?_⟩
  · exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => hGi i)
  · intro x hx
    set v := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Gi i x) - f x with hv
    have hvi : ∀ i, v i = Gi i x - f x i := by
      intro i
      simp [hv]
    have hsq : ‖v‖ ^ 2 ≤ d * η ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, (v i) ^ 2 ≤ ∑ _i : Fin d, η ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [hvi i]
            have := hGiapprox i x hx
            rw [← sq_abs]
            have h0 : 0 ≤ |Gi i x - f x i| := abs_nonneg _
            nlinarith
        _ = d * η ^ 2 := by simp
    have hlt : ‖v‖ ^ 2 < δ ^ 2 := by
      have hδη : δ = (d + 1) * η := by rw [hη_def]; field_simp
      rw [hδη]
      have : (d : ℝ) * η ^ 2 < ((d : ℝ) + 1) ^ 2 * η ^ 2 := by
        have hdd : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
        have := pow_pos hη 2
        nlinarith
      nlinarith
    have hn : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith

/-- (L3) Brouwer for continuous self-maps of the closed unit ball. -/
theorem L3_brouwer_ball {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : ContinuousOn f (closedBall 0 1)) (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f x = x := by
  by_contra hno
  push Not at hno
  -- Step 1: minimal displacement
  have hcpt : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := isCompact_closedBall 0 1
  have hne : (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  have hcont : ContinuousOn (fun x => ‖f x - x‖) (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (hf.sub continuousOn_id).norm
  obtain ⟨x₀, hx₀, hmin⟩ := hcpt.exists_isMinOn hne hcont
  set ε : ℝ := ‖f x₀ - x₀‖ with hε_def
  have hε : 0 < ε := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀ hx₀))
  have hεle : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ε ≤ ‖f x - x‖ :=
    fun x hx => hmin hx
  -- Step 2: smooth approximation
  set η : ℝ := ε / 2 with hη_def
  have hη : 0 < η := half_pos hε
  obtain ⟨G, hG, hGapprox⟩ := L3_brouwer_ball_vec_approx f hf η hη
  -- Step 3: rescale
  set c : ℝ := 1 + η with hc_def
  have hc : 0 < c := by positivity
  set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => c⁻¹ • G x with hg_def
  have hgC1 : ContDiff ℝ 1 g := hG.const_smul c⁻¹
  have hGnorm : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖G x‖ ≤ c := by
    intro x hx
    have h1 : ‖f x‖ ≤ 1 := by simpa using hmaps hx
    have h2 := hGapprox x hx
    calc ‖G x‖ = ‖(G x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖G x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ c := by rw [hc_def]; linarith
  have hgmaps : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro x hx
    rw [mem_closedBall_zero_iff, hg_def]
    simp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    calc c⁻¹ * ‖G x‖ ≤ c⁻¹ * c := by
          exact mul_le_mul_of_nonneg_left (hGnorm x hx) (inv_pos.2 hc).le
      _ = 1 := inv_mul_cancel₀ hc.ne'
  have hgf : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖g x - f x‖ < ε := by
    intro x hx
    have h1 : ‖f x‖ ≤ 1 := by simpa using hmaps hx
    have h2 := hGapprox x hx
    have hkey : c • (g x - f x) = (G x - f x) - η • f x := by
      rw [hg_def]
      simp only
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, hc_def, add_smul, one_smul]
      abel
    have hnorm : c * ‖g x - f x‖ ≤ ‖G x - f x‖ + η * ‖f x‖ := by
      have := congrArg norm hkey
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at this
      rw [this]
      calc ‖(G x - f x) - η • f x‖ ≤ ‖G x - f x‖ + ‖η • f x‖ := norm_sub_le _ _
        _ = ‖G x - f x‖ + η * ‖f x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    have hc1 : 1 ≤ c := by rw [hc_def]; linarith
    have hn0 : 0 ≤ ‖g x - f x‖ := norm_nonneg _
    have : η * ‖f x‖ ≤ η := by nlinarith
    nlinarith
  obtain ⟨x, hx, hfix⟩ := L2_brouwer_C1 g hgC1 hgmaps
  have h1 := hεle x hx
  have h2 := hgf x hx
  rw [hfix, norm_sub_rev] at h2
  linarith

/-- Nearest-point retraction onto a nonempty complete convex set in a real inner product space. -/
theorem L4_retraction {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Set F} (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K) :
    ∃ p : F → F, Continuous p ∧ (∀ x, p x ∈ K) ∧ (∀ x ∈ K, p x = x) := by
  choose p hpK hpeq using exists_norm_eq_iInf_of_complete_convex hne hc hconv
  have hin : ∀ x, ∀ w ∈ K, inner ℝ (x - p x) (w - p x) ≤ 0 := fun x =>
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hpK x)).1 (hpeq x)
  refine ⟨p, ?_, hpK, ?_⟩
  · have hlip : LipschitzWith 1 p := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have h1 := hin x (p y) (hpK y)
      have h2 := hin y (p x) (hpK x)
      have key : ‖p x - p y‖ ^ 2 ≤ inner ℝ (x - y) (p x - p y) := by
        have e : inner ℝ (x - y) (p x - p y) - ‖p x - p y‖ ^ 2 =
            -inner ℝ (x - p x) (p y - p x) - inner ℝ (y - p y) (p x - p y) := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, real_inner_comm]
          ring
        linarith
      have hcs := real_inner_le_norm (x - y) (p x - p y)
      rcases eq_or_lt_of_le (norm_nonneg (p x - p y)) with h | h
      · rw [← h]; exact norm_nonneg _
      · nlinarith
    exact hlip.continuous
  · intro x hx
    have h0 : ‖x - p x‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact hin x x hx
    have h1 : ‖x - p x‖ = 0 := by nlinarith [norm_nonneg (x - p x)]
    exact (norm_sub_eq_zero_iff.1 h1).symm

/-- Brouwer for compact convex nonempty subsets of `EuclideanSpace ℝ (Fin d)`. -/
theorem L4_brouwer_euclid {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hKconv : Convex ℝ K)
    (hKcpt : IsCompact K) (hKne : K.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hf : ContinuousOn f K)
    (hfK : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  obtain ⟨p, hpc, hpK, hpid⟩ := L4_retraction hKne hKcpt.isComplete hKconv
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hKcpt.isBounded
  set R : ℝ := max R₀ 1 with hR
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : K ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z => R⁻¹ • f (p (R • z))
  have hgc : ContinuousOn g (closedBall 0 1) := by
    have hc : ContinuousOn (fun z => f (p (R • z))) univ :=
      hf.comp (hpc.comp (continuous_const_smul R)).continuousOn (fun z _ => hpK _)
    exact (hc.mono (subset_univ _)).const_smul R⁻¹
  have hgm : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro z _
    have h1 := hKR (hfK (hpK (R • z)))
    rw [mem_closedBall_zero_iff] at h1 ⊢
    simp only [g, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRpos]
    rw [inv_mul_le_iff₀ hRpos]
    linarith
  obtain ⟨z, -, hz⟩ := L3_brouwer_ball g hgc hgm
  have hx : f (p (R • z)) = R • z := by
    have := congrArg (fun v => R • v) hz
    simpa [g, smul_smul, mul_inv_cancel₀ hRpos.ne'] using this
  have hxK : R • z ∈ K := hx ▸ hfK (hpK _)
  refine ⟨R • z, hxK, ?_⟩
  rw [hpid _ hxK] at hx
  exact hx

end AGT.BrouwerAux

open AGT.BrouwerAux in
/-- (L4) The target statement. -/
theorem brouwer {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hKconv : Convex ℝ K) (hKcpt : IsCompact K) (hKne : K.Nonempty)
    (f : E → E) (hf : ContinuousOn f K) (hfK : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  classical
  let φ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hconv' : Convex ℝ (φ '' K) :=
    hKconv.linear_image (φ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have hcont : ContinuousOn (φ ∘ f ∘ φ.symm) (φ '' K) := by
    refine φ.continuous.comp_continuousOn (hf.comp φ.symm.continuous.continuousOn ?_)
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  have hmaps : MapsTo (φ ∘ f ∘ φ.symm) (φ '' K) (φ '' K) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨f y, hfK hy, by simp⟩
  obtain ⟨x, ⟨y, hyK, rfl⟩, hx⟩ :=
    L4_brouwer_euclid hconv' (hKcpt.image φ.continuous) (hKne.image φ) _ hcont hmaps
  refine ⟨y, hyK, ?_⟩
  apply φ.injective
  simpa using hx

namespace MoiseSep
open Set Metric Complex

lemma eilenberg {K A : Set ℂ} (hA : IsOpen A) (hAb : Bornology.IsBounded A)
    (hcl : closure A ⊆ A ∪ K) {p q : ℂ} (hp : p ∈ A) (hq : q ∉ A)
    (g : ℂ → ℂ) (hg : Continuous g) (h : ∀ z ∈ K, exp (g z) * (z - q) = z - p) : False := by
  classical
  let F : ℂ → ℂ := fun z => if z ∈ A then exp (g z) * (z - q) else z - p
  have hF : Continuous F := by
    refine Continuous.if ?_ (by fun_prop) (by fun_prop)
    intro z hz
    have hz : z ∈ frontier A := hz
    rw [hA.frontier_eq] at hz
    exact h z ((hcl hz.1).resolve_left hz.2)
  have hF0 : ∀ z, F z ≠ 0 := by
    intro z
    by_cases hz : z ∈ A
    · simp only [F, if_pos hz]
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun h => hq (h ▸ hz))
    · simp only [F, if_neg hz]
      exact sub_ne_zero.2 fun h => hz (h ▸ hp)
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, A ⊆ ball p R := by
    obtain ⟨R, hR⟩ := hAb.subset_ball p
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨z, hz, hfz⟩ := brouwer (convex_closedBall p R) (isCompact_closedBall p R)
    ⟨p, mem_closedBall_self hR0.le⟩ (fun z => p - ((R / ‖F z‖ : ℝ) : ℂ) * F z)
    (by
      refine Continuous.continuousOn ?_
      refine continuous_const.sub (Continuous.mul (continuous_ofReal.comp ?_) hF)
      exact continuous_const.div hF.norm fun z => norm_ne_zero_iff.2 (hF0 z))
    (by
      intro z _
      have : ‖F z‖ ≠ 0 := norm_ne_zero_iff.2 (hF0 z)
      rw [mem_closedBall, dist_eq_norm]
      rw [show p - ((R / ‖F z‖ : ℝ) : ℂ) * F z - p = -(((R / ‖F z‖ : ℝ) : ℂ) * F z) by ring, norm_neg, norm_mul,
        norm_real, norm_div, norm_norm, Real.norm_eq_abs, abs_of_pos hR0]
      rw [div_mul_cancel₀ _ this])
  have hn : ‖F z‖ ≠ 0 := norm_ne_zero_iff.2 (hF0 z)
  have h1 : ‖z - p‖ = R := by
    have : z - p = - (((R / ‖F z‖ : ℝ) : ℂ) * F z) := by linear_combination -hfz
    rw [this, norm_neg, norm_mul, norm_real, norm_div, norm_norm, Real.norm_eq_abs, abs_of_pos hR0,
      div_mul_cancel₀ _ hn]
  have h2 : z ∉ A := fun h => by
    have := mem_ball.1 (hR h)
    rw [dist_eq_norm] at this; linarith
  have h3 : F z = z - p := by simp only [F, if_neg h2]
  rw [h3, h1, div_self hR0.ne'] at hfz
  have h4 : z - p = 0 := by
    have : 2 * (z - p) = 0 := by
      have : p - (z - p) = z := by simpa using hfz
      linear_combination -this
    simpa using this
  rw [h4, norm_zero] at h1
  exact hR0.ne h1

/-- small relatively clopen neighbourhoods in a compact totally disconnected set -/
lemma small_clopen {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} (hM : IsCompact M)
    (hd : IsTotallyDisconnected M) {x : X} (hx : x ∈ M) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ M ∩ V ⊆ U ∧ IsClosed (M ∩ V) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have : TotallyDisconnectedSpace M := totallyDisconnectedSpace_subtype_iff.2 hd
  obtain ⟨V, hV, h1, h2⟩ := compact_exists_isClopen_in_isOpen (X := M) (U := Subtype.val ⁻¹' U)
    (hU.preimage continuous_subtype_val) (x := ⟨x, hx⟩) hxU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV.2
  have e : M ∩ W = Subtype.val '' ((Subtype.val : M → X) ⁻¹' W) := by
    rw [Subtype.image_preimage_coe]
  refine ⟨W, hW, h1, fun y hy => h2 (show (⟨y, hy.1⟩ : M) ∈ _ from hy.2), ?_⟩
  rw [e]
  exact ((hV.1.isCompact).image continuous_subtype_val).isClosed

lemma ext_cont {K : Set ℂ} (hK : IsClosed K) (g : ℂ → ℂ) (hg : ContinuousOn g K) :
    ∃ G : ℂ → ℂ, Continuous G ∧ ∀ z ∈ K, G z = g z := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK ⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩
  exact ⟨G, G.continuous, fun z hz => DFunLike.congr_fun hG ⟨z, hz⟩⟩

lemma glue_log {X : Type*} [TopologicalSpace X] (ψ : X → ℂ) {W₁ W₂ : Set X} (h1 : IsClopen W₁)
    (f₁ f₂ : X → ℂ) (c1 : ∀ x ∈ W₁, ContinuousAt f₁ x) (c2 : ∀ x ∈ W₂, ContinuousAt f₂ x)
    (e1 : ∀ x ∈ W₁, exp (f₁ x) = ψ x) (e2 : ∀ x ∈ W₂, exp (f₂ x) = ψ x) :
    ∃ f : X → ℂ, (∀ x ∈ W₁ ∪ W₂, ContinuousAt f x) ∧ ∀ x ∈ W₁ ∪ W₂, exp (f x) = ψ x := by
  classical
  refine ⟨fun x => if x ∈ W₁ then f₁ x else f₂ x, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ W₁
    · refine (c1 x h).congr ?_
      filter_upwards [h1.isOpen.mem_nhds h] with y hy
      rw [if_pos hy]
    · refine (c2 x (hx.resolve_left h)).congr ?_
      filter_upwards [h1.compl.isOpen.mem_nhds h] with y hy
      rw [if_neg hy]
  · intro x hx
    by_cases h : x ∈ W₁
    · simp only [if_pos h]; exact e1 x h
    · simp only [if_neg h]; exact e2 x (hx.resolve_left h)

lemma log_ext {K S M : Set ℂ} (hK : IsCompact K) (hS : IsClosed S) (hSK : S ⊆ K)
    (hM : IsCompact M) (hd : IsTotallyDisconnected M) (hKM : K \ S ⊆ M)
    (φ : ℂ → ℂ) (hφ : ContinuousOn φ K) (hφ0 : ∀ z ∈ K, φ z ≠ 0)
    (g₀ : ℂ → ℂ) (hg₀ : ContinuousOn g₀ S) (h₀ : ∀ z ∈ S, exp (g₀ z) = φ z) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z ∈ K, exp (g z) = φ z := by
  classical
  obtain ⟨G, hG, hG0⟩ := ext_cont hS g₀ hg₀
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let ψ : K → ℂ := fun z => φ z * exp (- G z)
  have hψ : Continuous ψ := by
    refine Continuous.mul (continuousOn_iff_continuous_domRestrict.1 hφ) ?_
    fun_prop
  have hψ0 : ∀ z, ψ z ≠ 0 := fun z => mul_ne_zero (hφ0 z z.2) (exp_ne_zero _)
  have hψS : ∀ z : K, (z : ℂ) ∈ S → ψ z = 1 := fun z hz => by
    simp only [ψ]; rw [hG0 _ hz, ← h₀ _ hz, ← Complex.exp_add]; simp
  let O : Set K := ψ ⁻¹' slitPlane
  have hO : IsOpen O := isOpen_slitPlane.preimage hψ
  let P : Set K → Prop := fun s => ∃ W, IsClopen W ∧ s ⊆ W ∧
    ∃ f : K → ℂ, (∀ x ∈ W, ContinuousAt f x) ∧ ∀ x ∈ W, exp (f x) = ψ x
  have hP : P Oᶜ := by
    refine hO.isClosed_compl.isCompact.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨∅, isClopen_empty, subset_rfl, 0, by simp, by simp⟩
    · rintro s t hst ⟨W, h1, h2, h3⟩; exact ⟨W, h1, hst.trans h2, h3⟩
    · rintro s t ⟨W, h1, h2, f, h3, h4⟩ ⟨W', h1', h2', f', h3', h4'⟩
      obtain ⟨f'', a, b⟩ := glue_log ψ h1 f f' h3 h3' h4 h4'
      exact ⟨W ∪ W', h1.union h1', union_subset_union h2 h2', f'', a, b⟩
    · intro x hx
      have hxS : (x : ℂ) ∉ S := fun h => hx (by
        show ψ x ∈ slitPlane
        rw [hψS x h]; exact one_mem_slitPlane)
      have hopen : IsOpen {y : K | ψ y / ψ x ∈ slitPlane} :=
        isOpen_slitPlane.preimage (hψ.div_const _)
      obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 hopen
      have hxU : (x : ℂ) ∈ U := by
        have : x ∈ Subtype.val ⁻¹' U := by
          rw [hU']; show ψ x / ψ x ∈ slitPlane
          rw [div_self (hψ0 x)]; exact one_mem_slitPlane
        exact this
      obtain ⟨V, hV, hxV, hVU, hVc⟩ := small_clopen hM hd (hKM ⟨x.2, hxS⟩)
        (U := U ∩ Sᶜ) (hU.inter hS.isOpen_compl) ⟨hxU, hxS⟩
      have e : {y : K | (y : ℂ) ∈ M ∩ V} = {y : K | (y : ℂ) ∈ V ∩ Sᶜ} := by
        ext y
        exact ⟨fun (h : (y : ℂ) ∈ M ∩ V) => (⟨h.2, (hVU h).2⟩ : (y : ℂ) ∈ V ∩ Sᶜ),
          fun (h : (y : ℂ) ∈ V ∩ Sᶜ) => (⟨hKM ⟨y.2, h.2⟩, h.1⟩ : (y : ℂ) ∈ M ∩ V)⟩
      have hW : IsClopen {y : K | (y : ℂ) ∈ M ∩ V} := by
        refine ⟨hVc.preimage continuous_subtype_val, ?_⟩
        rw [e]
        exact (hV.inter hS.isOpen_compl).preimage continuous_subtype_val
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hW.isOpen.mem_nhds ⟨hKM ⟨x.2, hxS⟩, hxV⟩), _, hW, subset_rfl,
        fun y => log (ψ y / ψ x) + log (ψ x), ?_, ?_⟩
      · intro y hy
        have hy' : ψ y / ψ x ∈ slitPlane := by
          have : y ∈ Subtype.val ⁻¹' U := (hVU hy).1
          rwa [hU'] at this
        exact ((hψ.div_const _).continuousAt.clog hy').add continuousAt_const
      · intro y _
        rw [Complex.exp_add, exp_log (div_ne_zero (hψ0 y) (hψ0 x)), exp_log (hψ0 x), div_mul_cancel₀ _ (hψ0 x)]
  obtain ⟨W, hW, hOW, f, hf1, hf2⟩ := hP
  obtain ⟨f', a, b⟩ := glue_log (W₂ := O) ψ hW f (fun x => log (ψ x)) hf1
    (fun x hx => hψ.continuousAt.clog hx) hf2 (fun x _ => exp_log (hψ0 x))
  have huniv : ∀ x, x ∈ W ∪ O := fun x => by
    by_cases h : x ∈ O
    · exact Or.inr h
    · exact Or.inl (hOW h)
  have hf' : Continuous f' := continuous_iff_continuousAt.2 fun x => a x (huniv x)
  let g : ℂ → ℂ := fun z => if hz : z ∈ K then f' ⟨z, hz⟩ + G z else 0
  have hgK : ∀ z : K, g z = f' z + G z := fun z => by simp only [g, dif_pos z.2]
  obtain ⟨g', hg', hg''⟩ := ext_cont hK.isClosed g (by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict g = fun z : K => f' z + G z := funext hgK
    rw [this]; fun_prop)
  refine ⟨g', hg', fun z hz => ?_⟩
  rw [hg'' z hz, hgK ⟨z, hz⟩, Complex.exp_add, b _ (huniv _)]
  simp only [ψ]
  rw [mul_assoc, ← Complex.exp_add]; simp

lemma sphere_log {c p q : ℂ} {r : ℝ} (hp : p ∈ ball c r) (hq : q ∈ ball c r) :
    ∃ g : ℂ → ℂ, ContinuousOn g (sphere c r) ∧ ∀ z ∈ sphere c r, exp (g z) = (z - p) / (z - q) := by
  have key : ∀ p ∈ ball c r, ∀ z ∈ sphere c r, z - c ≠ 0 ∧ 1 - (p - c) / (z - c) ∈ slitPlane := by
    intro p hp z hz
    rw [mem_ball, dist_eq_norm] at hp
    rw [mem_sphere, dist_eq_norm] at hz
    have h0 : 0 < ‖z - c‖ := by rw [hz]; exact (norm_nonneg _).trans_lt hp
    refine ⟨norm_pos_iff.1 h0, ?_⟩
    have : ‖- ((p - c) / (z - c))‖ < 1 := by
      rw [norm_neg, norm_div, div_lt_one h0, hz]; exact hp
    rw [sub_eq_add_neg]
    exact mem_slitPlane_of_norm_lt_one this
  have hc : ∀ p ∈ ball c r, ContinuousOn (fun z => log (1 - (p - c) / (z - c))) (sphere c r) := by
    intro p hp
    refine ContinuousOn.clog ?_ fun z hz => (key p hp z hz).2
    refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun z hz => (key p hp z hz).1)
  refine ⟨fun z => log (1 - (p - c) / (z - c)) - log (1 - (q - c) / (z - c)), (hc p hp).sub (hc q hq), ?_⟩
  intro z hz
  have h1 := key p hp z hz
  have h2 := key q hq z hz
  have h3 : z - q ≠ 0 := by
    intro h
    rw [sub_eq_zero.1 h] at hz
    exact absurd (mem_sphere.1 hz) (mem_ball.1 hq).ne
  rw [Complex.exp_sub, exp_log (slitPlane_ne_zero h1.2), exp_log (slitPlane_ne_zero h2.2)]
  have h4 := h1.1
  have e1 : 1 - (p - c) / (z - c) = (z - p) / (z - c) := by field_simp; ring
  have e2 : 1 - (q - c) / (z - c) = (z - q) / (z - c) := by field_simp; ring
  rw [e1, e2]; field_simp

lemma ball_sep {M : Set ℂ} (hM : IsCompact M) (hd : IsTotallyDisconnected M) (c : ℂ) (r : ℝ) :
    IsPreconnected (ball c r \ M) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hs huv
  by_contra hcon
  push Not at hcon
  obtain ⟨hcu, hcv⟩ := hcon
  obtain ⟨q, hqs, hqu⟩ := not_subset.1 hcu
  obtain ⟨p, hps, hpv⟩ := not_subset.1 hcv
  have hpu : p ∈ u := (hs hps).resolve_right hpv
  have hopen : IsOpen (ball c r \ M) := isOpen_ball.sdiff hM.isClosed
  let A := (ball c r \ M) ∩ u
  let K := sphere c r ∪ (M ∩ closedBall c r)
  have hK : IsCompact K := (isCompact_sphere c r).union (hM.inter_right isClosed_closedBall)
  have hcl : closure A ⊆ A ∪ K := by
    intro z hz
    have hz1 : z ∈ closedBall c r :=
      closure_minimal (fun y hy => ball_subset_closedBall hy.1.1) isClosed_closedBall hz
    by_cases hzK : z ∈ K
    · exact Or.inr hzK
    left
    have hzs : z ∈ ball c r \ M := by
      refine ⟨?_, fun h => hzK (Or.inr ⟨h, hz1⟩)⟩
      rcases (mem_closedBall.1 hz1).lt_or_eq with h | h
      · exact h
      · exact absurd (Or.inl h) hzK
    refine ⟨hzs, ?_⟩
    rcases hs hzs with h | h
    · exact h
    · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hz _ (hopen.inter hv) ⟨hzs, h⟩
      have : y ∈ (ball c r \ M) ∩ (u ∩ v) := ⟨hy2.1, hy2.2, hy1.2⟩
      rw [huv] at this; exact absurd this (notMem_empty _)
  have hne : ∀ x ∈ ball c r \ M, ∀ z ∈ K, z - x ≠ 0 := by
    intro x hx z hz h
    rw [sub_eq_zero] at h
    subst h
    rcases hz with hz | hz
    · exact absurd (mem_sphere.1 hz) (mem_ball.1 hx.1).ne
    · exact hx.2 hz.1
  obtain ⟨g₀, h1, h2⟩ := sphere_log hps.1 hqs.1
  obtain ⟨g, hg, hg'⟩ := log_ext hK isClosed_sphere subset_union_left hM hd
    (fun z hz => (hz.1.resolve_left hz.2).1) (fun z => (z - p) / (z - q))
    (ContinuousOn.div (by fun_prop) (by fun_prop) (hne q hqs))
    (fun z hz => div_ne_zero (hne p hps z hz) (hne q hqs z hz)) g₀ h1 h2
  refine eilenberg (K := K) (hopen.inter hu) (isBounded_ball.subset fun y hy => hy.1.1) hcl
    (p := p) (q := q) ⟨hps, hpu⟩ (fun h => hqu h.2) g hg fun z hz => ?_
  rw [hg' z hz, div_mul_cancel₀ _ (hne q hqs z hz)]

lemma ball_not_sub {M : Set ℂ} (hd : IsTotallyDisconnected M) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (ball c r \ M).Nonempty := by
  rw [sdiff_nonempty]
  intro h
  have := hd _ h (convex_ball c r).isPreconnected
  have h1 : c ∈ ball c r := mem_ball_self hr
  have h2 : c + (r / 2 : ℝ) ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h3 := this h1 h2
  have : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using h3
  rw [ofReal_eq_zero] at this
  linarith

theorem open_sep {M U : Set ℂ} (hM : IsCompact M) (hd : IsTotallyDisconnected M) (hU : IsOpen U)
    (hUc : IsPreconnected U) : IsPreconnected (U \ M) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hs huv
  let N : Set ℂ → Set ℂ := fun w => {x | ∃ r > 0, ball x r ⊆ U ∧ ball x r \ M ⊆ w}
  have hN : ∀ w, IsOpen (N w) := by
    intro w
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, h1, h2⟩
    refine ⟨r / 2, by positivity, fun y hy => ⟨r / 2, by positivity, ?_⟩⟩
    have : ball y (r / 2) ⊆ ball x r := ball_subset_ball' (by linarith [mem_ball.1 hy])
    exact ⟨this.trans h1, (sdiff_subset_sdiff_left this).trans h2⟩
  have hcov : U ⊆ N u ∪ N v := by
    intro x hx
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU x hx
    have h1 := isPreconnected_iff_subset_of_disjoint.1 (ball_sep hM hd x r) u v hu hv
      ((sdiff_subset_sdiff_left h).trans hs) (by
        refine subset_empty_iff.1 ?_
        rw [← huv]; exact inter_subset_inter_left _ (sdiff_subset_sdiff_left h))
    exact h1.imp (fun h2 => ⟨r, hr, h, h2⟩) (fun h2 => ⟨r, hr, h, h2⟩)
  have hdis : U ∩ (N u ∩ N v) = ∅ := by
    refine subset_empty_iff.1 ?_
    rintro x ⟨_, ⟨r, hr, h1, h2⟩, ⟨r', hr', h1', h2'⟩⟩
    obtain ⟨y, hy⟩ := ball_not_sub hd x (lt_min hr hr')
    have hy1 : y ∈ ball x r \ M := ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
    have hy2 : y ∈ ball x r' \ M := ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩
    exfalso
    have : y ∈ (U \ M) ∩ (u ∩ v) := ⟨⟨h1 hy1.1, hy.2⟩, h2 hy1, h2' hy2⟩
    rw [huv] at this; exact this
  rcases isPreconnected_iff_subset_of_disjoint.1 hUc _ _ (hN u) (hN v) hcov hdis with h | h
  · left; intro x hx
    obtain ⟨r, hr, _, h2⟩ := h hx.1
    exact h2 ⟨mem_ball_self hr, hx.2⟩
  · right; intro x hx
    obtain ⟨r, hr, _, h2⟩ := h hx.1
    exact h2 ⟨mem_ball_self hr, hx.2⟩

end MoiseSep

namespace MoiseDisc
open Set Metric Complex Topology MoiseKoebe MoiseGrid MoiseSep

lemma cdiff {X : Type*} [TopologicalSpace X] {s t : Set X} (hs : IsCompact s) (ht : IsOpen t) : IsCompact (s \ t) := by
  rw [sdiff_eq]; exact hs.inter_right ht.isClosed_compl

lemma td_mono {X : Type*} [TopologicalSpace X] {s t : Set X} (hs : IsTotallyDisconnected s) (h : t ⊆ s) :
    IsTotallyDisconnected t := fun u hu hc => hs u (hu.trans h) hc

lemma exists_continuum {C F : Set ℂ} (hC : IsCompact C) (hd : IsTotallyDisconnected C) (hF : IsClosed F)
    (hCF : Disjoint C F) {R : ℝ} (hR : (ball 0 R)ᶜ ⊆ F) (hR0 : 0 ≤ R) :
    ∃ Λ, IsClosed Λ ∧ IsPreconnected Λ ∧ F ⊆ Λ ∧ Disjoint C Λ := by
  have hΩo : IsOpen Cᶜ := hC.isClosed.isOpen_compl
  have hΩc : IsPreconnected Cᶜ := by
    have := open_sep hC hd isOpen_univ isPreconnected_univ
    rwa [← compl_eq_univ_sdiff] at this
  let b : ℂ := (R : ℂ)
  have hbs : b ∈ sphere (0 : ℂ) R := by
    rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg hR0]
  have hbΩ : b ∈ Cᶜ := fun h => disjoint_left.1 hCF h (hR (by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact (mem_sphere_zero_iff_norm.1 hbs).ge))
  have hpc : IsPathConnected Cᶜ := (hΩo.isConnected_iff_isPathConnected).1 ⟨⟨b, hbΩ⟩, hΩc⟩
  let K : Set ℂ := F ∩ closedBall 0 R
  have hK : IsCompact K := (isCompact_closedBall 0 R).inter_left hF
  have hKΩ : K ⊆ Cᶜ := fun x hx h => disjoint_left.1 hCF h hx.1
  let P : Set ℂ → Prop := fun s => ∃ Λ, IsClosed Λ ∧ IsPreconnected Λ ∧ b ∈ Λ ∧ s ⊆ Λ ∧ Λ ⊆ Cᶜ
  obtain ⟨Λ, h1, h2, h3, h4, h5⟩ : P K := by
    refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨{b}, isClosed_singleton, isPreconnected_singleton, rfl, empty_subset _, singleton_subset_iff.2 hbΩ⟩
    · rintro s t hst ⟨Λ, h1, h2, h3, h4, h5⟩; exact ⟨Λ, h1, h2, h3, hst.trans h4, h5⟩
    · rintro s t ⟨Λ, h1, h2, h3, h4, h5⟩ ⟨Λ', h1', h2', h3', h4', h5'⟩
      exact ⟨Λ ∪ Λ', h1.union h1', h2.union b h3 h3' h2', Or.inl h3, union_subset_union h4 h4', union_subset h5 h5'⟩
    · intro x hx
      obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩo.mem_nhds (hKΩ hx))
      obtain ⟨γ, hγ⟩ := hpc.joinedIn x (hKΩ hx) b hbΩ
      refine ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr), closedBall x r ∪ range γ,
        isClosed_closedBall.union (isCompact_range γ.continuous).isClosed, ?_, Or.inr ⟨1, γ.target⟩,
        subset_union_left, union_subset hrΩ ?_⟩
      · exact (convex_closedBall x r).isPreconnected.union x (mem_closedBall_self hr.le) ⟨0, γ.source⟩
          (isPreconnected_range γ.continuous)
      · rintro _ ⟨t, rfl⟩; exact hγ t
  refine ⟨Λ ∪ (ball 0 R)ᶜ, h1.union isOpen_ball.isClosed_compl, ?_, ?_, ?_⟩
  · refine isPreconnected_of_forall b ?_
    rintro y (hy | hy)
    · exact ⟨Λ, subset_union_left, h3, hy, h2⟩
    · rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hy
      rcases hR0.eq_or_lt with h0 | h0
      · -- everything
        refine ⟨univ, ?_, mem_univ _, mem_univ _, isPreconnected_univ⟩
        intro z _
        right
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt, ← h0]; exact norm_nonneg _
      have hy0 : 0 < ‖y‖ := h0.trans_le hy
      let w : ℂ := ((R / ‖y‖ : ℝ) : ℂ) * y
      have hwn : ‖w‖ = R := by
        simp only [w]
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
      have hw : w ∈ Λ := h4 ⟨hR (by rw [mem_compl_iff, mem_ball_zero_iff, not_lt, hwn]), by
        rw [mem_closedBall_zero_iff, hwn]⟩
      refine ⟨Λ ∪ segment ℝ w y, union_subset_union_right _ ?_, Or.inl h3, Or.inr (right_mem_segment _ _ _),
        h2.union w hw (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected⟩
      rintro z ⟨a, c, ha, hc, hac, rfl⟩
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      have : a • w + c • y = ((a * (R / ‖y‖) + c : ℝ) : ℂ) * y := by
        simp only [w, real_smul]; push_cast; ring
      rw [this, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), add_mul, mul_assoc, div_mul_cancel₀ _ hy0.ne']
      obtain rfl : c = 1 - a := by linarith
      nlinarith
  · intro x hx
    by_cases h : x ∈ closedBall (0 : ℂ) R
    · exact Or.inl (h4 ⟨hx, h⟩)
    · exact Or.inr fun h' => h (ball_subset_closedBall h')
  · rw [disjoint_union_right]
    exact ⟨disjoint_left.2 fun x hx hxΛ => h5 hxΛ hx, hCF.mono_right hR⟩

/-- families of small disjoint open topological disks covering a set -/
def Discs (M F : Set ℂ) (ε : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (e : ι → OpenPartialHomeomorph ℂ ℂ) (ρ : ι → ℝ),
    (∀ i, 0 < ρ i ∧ (e i).target = ball 0 (ρ i)) ∧ (∀ i j, i ≠ j → Disjoint (e i).source (e j).source) ∧
    M ⊆ ⋃ i, (e i).source ∧ (∀ i, Disjoint (e i).source F) ∧ (∀ i, ∀ x ∈ (e i).source, ∀ y ∈ (e i).source, dist x y < ε) ∧
    ∀ i, (M ∩ (e i).source).Nonempty

lemma hasSqrt_comp {V W : Set ℂ} (h : HasSqrt V) (hW : IsOpen W) (hWV : W ⊆ V) (hV : IsOpen (V \ W)) : HasSqrt W := by
  classical
  intro F hF h0
  obtain ⟨s, h1, h2⟩ := h (fun z => if z ∈ W then F z else 1) (by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hzW : z ∈ W
    · refine (hF.continuousAt (hW.mem_nhds hzW)).congr ?_
      filter_upwards [hW.mem_nhds hzW] with y hy
      rw [if_pos hy]
    · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      filter_upwards [hV.mem_nhds ⟨hz, hzW⟩] with y hy
      rw [if_neg hy.2]) (by
    intro z _
    split_ifs with h
    · exact h0 z h
    · exact one_ne_zero)
  exact ⟨s, h1.mono hWV, fun z hz => by rw [h2 z (hWV hz), if_pos hz]⟩

lemma discs_base {N F : Set ℂ} (hN : IsCompact N) (hd : IsTotallyDisconnected N) (hF : IsClosed F) (hNF : Disjoint N F)
    {x : ℂ} {ε : ℝ} (hε : 0 < ε) (hx : N ⊆ ball x (ε / 2)) : Discs N F ε := by
  classical
  obtain ⟨V, hVo, hVb, hVs, hNV, hVΛ⟩ : ∃ V, IsOpen V ∧ Bornology.IsBounded V ∧ HasSqrt V ∧ N ⊆ V ∧
      Disjoint V (F ∪ (ball x (ε / 2))ᶜ) := by
    have hR : (ball (0:ℂ) (‖x‖ + ε / 2))ᶜ ⊆ F ∪ (ball x (ε / 2))ᶜ := by
      intro z hz
      right
      intro h
      apply hz
      rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at h
      calc ‖z‖ = ‖x + (z - x)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
        _ < _ := by linarith
    obtain ⟨Λ, h1, h2, h3, h4⟩ := exists_continuum hN hd (hF.union isOpen_ball.isClosed_compl)
      (disjoint_union_right.2 ⟨hNF, disjoint_left.2 fun y hy h => h (hx hy)⟩) hR (by positivity)
    obtain ⟨V, a, b, c, d, e⟩ := region h1 h2 (hR.trans h3) hN h4
    exact ⟨V, a, b, c, d, e.mono_right h3⟩
  let cc : ℂ → Set ℂ := connectedComponentIn V
  have hcco : ∀ z, IsOpen (cc z) := fun z => hVo.connectedComponentIn
  have hccV : ∀ z, cc z ⊆ V := fun z => connectedComponentIn_subset _ _
  have hdisj : ∀ z w, cc z ≠ cc w → Disjoint (cc z) (cc w) := by
    intro z w h
    rw [disjoint_left]
    intro y hy hy'
    exact h ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm)
  have hdiff : ∀ z, V \ cc z = ⋃ w ∈ {w | w ∈ V ∧ cc w ≠ cc z}, cc w := by
    intro z
    ext y; simp only [mem_sdiff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hy, hyz⟩
      exact ⟨y, ⟨hy, fun h => hyz (h ▸ mem_connectedComponentIn hy)⟩, mem_connectedComponentIn hy⟩
    · rintro ⟨w, ⟨_, h⟩, hyw⟩
      exact ⟨hccV w hyw, fun h' => disjoint_left.1 (hdisj w z h) hyw h'⟩
  have hdo : ∀ z, IsOpen (V \ cc z) := fun z => by
    rw [hdiff]; exact isOpen_biUnion fun w _ => hcco w
  obtain ⟨t, ht⟩ := hN.elim_nhds_subcover' (fun z _ => cc z)
    (fun z hz => (hcco z).mem_nhds (mem_connectedComponentIn (hNV hz)))
  let S : Finset (Set ℂ) := t.image fun z : N => cc z
  have hS : ∀ W : S, ∃ z ∈ N, (W : Set ℂ) = cc z := fun W => by
    obtain ⟨z, hz, h⟩ := Finset.mem_image.1 W.2
    exact ⟨z, z.2, h.symm⟩
  choose z hzN hz using hS
  have hcomp : ∀ W : S, IsCompact (N ∩ cc (z W)) := fun W => by
    have : N ∩ cc (z W) = N \ (V \ cc (z W)) := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.2 h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by by_contra h; exact h2 ⟨hNV h1, h⟩⟩
    rw [this]; exact cdiff hN (hdo _)
  have hdisk := fun W : S => disk_engulf (hcco (z W)) isPreconnected_connectedComponentIn (hVb.subset (hccV _))
    (hasSqrt_comp hVs (hcco (z W)) (hccV _) (hdo _)) (hcomp W) inter_subset_right
    ⟨z W, hzN W, mem_connectedComponentIn (hNV (hzN W))⟩
  choose e he1 he2 ρ he3 he4 using hdisk
  have hsub : ∀ W, (e W).source ⊆ V := fun W => (he2 W).trans (hccV _)
  refine ⟨S, inferInstance, e, ρ, fun W => ⟨he3 W, he4 W⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro W W' h
    refine (hdisj (z W) (z W') fun h' => h ?_).mono (he2 W) (he2 W')
    exact Subtype.ext ((hz W).trans (h'.trans (hz W').symm))
  · intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 (ht hy)
    let W : S := ⟨cc w, Finset.mem_image_of_mem _ hw⟩
    refine mem_iUnion.2 ⟨W, he1 W ⟨hy, ?_⟩⟩
    rw [← hz W]; exact hyw
  · exact fun W => hVΛ.mono (hsub W) subset_union_left
  · intro W a ha b hb
    have key : ∀ a ∈ (e W).source, dist a x < ε / 2 := fun a ha => by
      by_contra h
      exact disjoint_left.1 hVΛ (hsub W ha) (Or.inr fun h' => h (mem_ball.1 h'))
    calc dist a b ≤ dist a x + dist b x := dist_triangle_right _ _ _
      _ < ε := by linarith [key a ha, key b hb]
  · exact fun W => ⟨z W, hzN W, he1 W ⟨hzN W, mem_connectedComponentIn (hNV (hzN W))⟩⟩

theorem discs {M : Set ℂ} (hM : IsCompact M) (hd : IsTotallyDisconnected M) {ε : ℝ} (hε : 0 < ε) :
    ∀ F, IsClosed F → Disjoint M F → Discs M F ε := by
  classical
  let Q : Set ℂ → Prop := fun N => ∀ N' ⊆ N, IsCompact N' → ∀ F, IsClosed F → Disjoint N' F → Discs N' F ε
  let P : Set ℂ → Prop := fun s => ∃ W, IsOpen W ∧ IsClosed (M ∩ W) ∧ s ⊆ W ∧ Q (M ∩ W)
  obtain ⟨W, _, _, h3, h4⟩ : P M := by
    refine hM.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, by simp, subset_rfl, ?_⟩
      intro N' hN' _ F _ _
      have : N' = ∅ := subset_empty_iff.1 (hN'.trans (by simp))
      subst this
      exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, by simp,
        fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
    · rintro s t hst ⟨W, h1, h2, h3, h4⟩; exact ⟨W, h1, h2, hst.trans h3, h4⟩
    · rintro s t ⟨W, h1, h2, h3, h4⟩ ⟨W', h1', h2', h3', h4'⟩
      refine ⟨W ∪ W', h1.union h1', by rw [inter_union_distrib_left]; exact h2.union h2', union_subset_union h3 h3', ?_⟩
      intro N' hN' hN'c F hF hNF
      have hN'M : N' ⊆ M := fun y hy => (hN' hy).1
      let N₁ := N' ∩ (M ∩ W)
      let N₂ := N' \ W
      have c1 : IsCompact N₁ := hN'c.inter_right h2
      have c2 : IsCompact N₂ := cdiff hN'c h1
      have hN12 : N' = N₁ ∪ N₂ := by
        ext y; constructor
        · intro hy
          by_cases h : y ∈ W
          · exact Or.inl ⟨hy, hN'M hy, h⟩
          · exact Or.inr ⟨hy, h⟩
        · rintro (hy | hy) <;> exact hy.1
      have hdis : Disjoint N₁ N₂ := disjoint_left.2 fun y hy hy' => hy'.2 hy.2.2
      obtain ⟨δ, hδ, hδd⟩ := hdis.exists_cthickenings c1 c2.isClosed
      obtain ⟨ι, _, e, ρ, a1, a2, a3, a4, a5, a6⟩ := h4 N₁ inter_subset_right c1 (F ∪ cthickening δ N₂)
        (hF.union isClosed_cthickening) (disjoint_union_right.2 ⟨hNF.mono_left inter_subset_left,
          hδd.mono_left (self_subset_cthickening _)⟩)
      let Z := closure (⋃ i, (e i).source)
      have hZ : Disjoint N₂ Z := by
        have : Disjoint (thickening δ N₂) Z := by
          refine Disjoint.closure_right ?_ isOpen_thickening
          rw [disjoint_iUnion_right]
          intro i
          exact ((disjoint_union_right.1 (a4 i)).2.mono_right (thickening_subset_cthickening _ _)).symm
        exact this.mono_left (self_subset_thickening hδ _)
      obtain ⟨ι', _, e', ρ', b1, b2, b3, b4, b5, b6⟩ := h4' N₂
        (fun y hy => ⟨hN'M hy.1, ((hN' hy.1).2.resolve_left hy.2)⟩) c2 (F ∪ Z)
        (hF.union isClosed_closure) (disjoint_union_right.2 ⟨hNF.mono_left sdiff_subset, hZ⟩)
      have hcross : ∀ i j, Disjoint (e i).source (e' j).source := fun i j =>
        ((disjoint_union_right.1 (b4 j)).2.mono_right ((subset_iUnion (fun i => (e i).source) i).trans subset_closure)).symm
      refine ⟨ι ⊕ ι', inferInstance, Sum.elim e e', Sum.elim ρ ρ', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (i | i); exacts [a1 i, b1 i]
      · rintro (i | i) (j | j) h
        · exact a2 i j fun h' => h (h' ▸ rfl)
        · exact hcross i j
        · exact (hcross j i).symm
        · exact b2 i j fun h' => h (h' ▸ rfl)
      · rw [hN12]
        rintro y (hy | hy)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (a3 hy); exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (b3 hy); exact mem_iUnion.2 ⟨Sum.inr i, hi⟩
      · rintro (i | i)
        · exact (disjoint_union_right.1 (a4 i)).1
        · exact (disjoint_union_right.1 (b4 i)).1
      · rintro (i | i); exacts [a5 i, b5 i]
      · rintro (i | i)
        · exact (a6 i).mono (inter_subset_inter_left _ inter_subset_left)
        · exact (b6 i).mono (inter_subset_inter_left _ sdiff_subset)
    · intro x hx
      obtain ⟨W, h1, h2, h3, h4⟩ := small_clopen hM hd hx (isOpen_ball (x := x) (ε := ε / 2)) (mem_ball_self (by positivity))
      refine ⟨W, mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2), W, h1, h4, subset_rfl, ?_⟩
      intro N' hN' hc F hF hNF
      exact discs_base hc (td_mono hd fun y hy => (hN' hy).1) hF hNF hε (hN'.trans h3)
  exact h4 M (fun y hy => ⟨hy, h3 hy⟩) hM

end MoiseDisc

namespace MoiseHomeo
open Set Metric Complex Topology MoiseDisc MoiseSep

/-- `h` is the identity outside `V` -/
def Supp (h : ℂ ≃ₜ ℂ) (V : Set ℂ) : Prop := ∀ z, z ∉ V → h z = z

lemma Supp.symm {h : ℂ ≃ₜ ℂ} {V : Set ℂ} (H : Supp h V) : Supp h.symm V := fun z hz => by
  rw [Homeomorph.symm_apply_eq, H z hz]

lemma Supp.mem {h : ℂ ≃ₜ ℂ} {V : Set ℂ} (H : Supp h V) {z : ℂ} (hz : z ∈ V) : h z ∈ V := by
  by_contra h1
  have := H _ h1
  rw [h.injective this] at h1
  exact h1 hz

lemma Supp.trans {h h' : ℂ ≃ₜ ℂ} {V : Set ℂ} (H : Supp h V) (H' : Supp h' V) : Supp (h.trans h') V := fun z hz => by
  rw [Homeomorph.trans_apply, H z hz, H' z hz]

lemma Supp.mono {h : ℂ ≃ₜ ℂ} {V V' : Set ℂ} (H : Supp h V) (hV : V ⊆ V') : Supp h V' := fun z hz => H z fun h => hz (hV h)

/-- pushing the centre of a disk -/
lemma push (x y : ℂ) (r : ℝ) (hy : y ∈ ball x r) : ∃ h : ℂ ≃ₜ ℂ, Supp h (ball x r) ∧ h x = y := by
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hy)
  let k : ℂ → ℝ := fun z => max 0 (1 - ‖z - x‖ / r)
  let f : ℂ → ℂ := fun z => z + (k z : ℂ) * (y - x)
  have hk : ∀ z w, |k z - k w| ≤ ‖z - w‖ / r := by
    intro z w
    have h1 : |k z - k w| ≤ |(1 - ‖z - x‖ / r) - (1 - ‖w - x‖ / r)| := by
      have := abs_max_sub_max_le_max 0 (1 - ‖z - x‖ / r) 0 (1 - ‖w - x‖ / r)
      simpa using this
    refine h1.trans ?_
    rw [show (1 - ‖z - x‖ / r) - (1 - ‖w - x‖ / r) = (‖w - x‖ - ‖z - x‖) / r by ring, abs_div, abs_of_pos hr]
    gcongr
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show w - x - (z - x) = -(z - w) by ring, norm_neg]
  let c : NNReal := ⟨‖y - x‖ / r, by positivity⟩
  have hc : (c : ℝ) < 1 := by
    show ‖y - x‖ / r < 1
    rw [div_lt_one hr, ← dist_eq_norm]; exact mem_ball.1 hy
  have happ : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ c := by
    intro z _ w _
    have : f z - f w - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (z - w)
        = ((k z - k w : ℝ) : ℂ) * (y - x) := by
      simp [f]; ring
    rw [this, norm_mul, norm_real, Real.norm_eq_abs]
    calc _ ≤ ‖z - w‖ / r * ‖y - x‖ := by gcongr; exact hk z w
      _ = _ := by show _ = ‖y - x‖ / r * _; ring
  refine ⟨happ.toHomeomorph f (Or.inr ?_), ?_, ?_⟩
  · have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      have := ContinuousLinearMap.nnnorm_id (𝕜 := ℝ) (E := ℂ)
      exact this
    rw [this, inv_one]
    exact_mod_cast hc
  · intro z hz
    show f z = z
    have : k z = 0 := by
      rw [mem_ball, dist_eq_norm, not_lt] at hz
      refine max_eq_left ?_
      have : 1 ≤ ‖z - x‖ / r := by rwa [one_le_div hr]
      linarith
    simp only [f, this]; simp
  · show f x = y
    simp [f, k]

lemma move_one {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) {p q : ℂ} (hp : p ∈ V) (hq : q ∈ V) :
    ∃ h : ℂ ≃ₜ ℂ, Supp h V ∧ h p = q := by
  let O : Set ℂ := {x | x ∈ V ∧ ∃ h : ℂ ≃ₜ ℂ, Supp h V ∧ h p = x}
  let O' : Set ℂ := {x | x ∈ V ∧ ¬ ∃ h : ℂ ≃ₜ ℂ, Supp h V ∧ h p = x}
  have hO : IsOpen O := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, h, h1, h2⟩
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
    refine ⟨r, hr, fun y hy => ⟨hrV hy, ?_⟩⟩
    obtain ⟨g, g1, g2⟩ := push x y r hy
    exact ⟨h.trans g, h1.trans (g1.mono hrV), by rw [Homeomorph.trans_apply, h2, g2]⟩
  have hO' : IsOpen O' := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, hn⟩
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
    refine ⟨r, hr, fun y hy => ⟨hrV hy, ?_⟩⟩
    rintro ⟨h, h1, h2⟩
    obtain ⟨g, g1, g2⟩ := push x y r hy
    refine hn ⟨h.trans g.symm, h1.trans (g1.mono hrV).symm, ?_⟩
    rw [Homeomorph.trans_apply, h2, Homeomorph.symm_apply_eq, g2]
  by_contra hcon
  obtain ⟨x, _, hx, hx'⟩ := hc O O' hO hO' (fun x hx => by
    by_cases h : ∃ h : ℂ ≃ₜ ℂ, Supp h V ∧ h p = x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩) ⟨p, hp, hp, Homeomorph.refl _, fun _ _ => rfl, rfl⟩ ⟨q, hq, hq, hcon⟩
  exact hx'.2 hx.2

lemma move_many {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) {ι : Type} [Finite ι] (p q : ι → ℂ)
    (hp : ∀ i, p i ∈ V) (hq : ∀ i, q i ∈ V) (hpi : Function.Injective p) (hqi : Function.Injective q) :
    ∃ h : ℂ ≃ₜ ℂ, Supp h V ∧ ∀ i, h (p i) = q i := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ h : ℂ ≃ₜ ℂ, Supp h V ∧ ∀ i ∈ s, h (p i) = q i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _, fun _ _ => rfl, by simp⟩
    | insert a s ha ih =>
      obtain ⟨h, h1, h2⟩ := ih
      let K : Set ℂ := q '' (s : Set ι)
      have hK : K.Finite := s.finite_toSet.image q
      have hVK : IsPreconnected (V \ K) := open_sep hK.isCompact hK.countable.isTotallyDisconnected hV hc
      obtain ⟨g, g1, g2⟩ := move_one (hV.sdiff hK.isClosed) hVK (p := h (p a)) (q := q a)
        ⟨h1.mem (hp a), by
          rintro ⟨i, hi, h3⟩
          rw [← h2 i hi] at h3
          exact ha (hpi (h.injective h3) ▸ hi)⟩
        ⟨hq a, by rintro ⟨i, hi, h3⟩; exact ha (hqi h3 ▸ hi)⟩
      refine ⟨h.trans g, h1.trans (g1.mono sdiff_subset), fun i hi => ?_⟩
      rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact g2
      · rw [h2 i hi]; exact g1 _ fun h => h.2 ⟨i, hi, rfl⟩
  obtain ⟨h, h1, h2⟩ := key Finset.univ
  exact ⟨h, h1, fun i => h2 i (Finset.mem_univ _)⟩

/-- combining homeomorphisms with disjoint supports -/
lemma combine {ι : Type} [Finite ι] (V : ι → Set ℂ) (hd : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (h : ι → (ℂ ≃ₜ ℂ))
    (hs : ∀ i, Supp (h i) (V i)) : ∃ H : ℂ ≃ₜ ℂ, (∀ i, ∀ z ∈ V i, H z = h i z) ∧ ∀ z, (∀ i, z ∉ V i) → H z = z := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ H : ℂ ≃ₜ ℂ, (∀ i ∈ s, ∀ z ∈ V i, H z = h i z) ∧ ∀ z, (∀ i ∈ s, z ∉ V i) → H z = z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _, by simp, fun _ _ => rfl⟩
    | insert a s ha ih =>
      obtain ⟨H, h1, h2⟩ := ih
      refine ⟨H.trans (h a), fun i hi z hz => ?_, fun z hz => ?_⟩
      · rw [Homeomorph.trans_apply]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [h2 z fun j hj hzj => disjoint_left.1 (hd i j (by rintro rfl; exact ha hj)) hz hzj]
        · rw [h1 i hi z hz]
          exact hs a _ fun h' => disjoint_left.1 (hd i a (ne_of_mem_of_not_mem hi ha)) ((hs i).mem hz) h'
      · rw [Homeomorph.trans_apply, h2 z fun i hi => hz i (Finset.mem_insert_of_mem hi),
          hs a z (hz a (Finset.mem_insert_self _ _))]
  obtain ⟨H, h1, h2⟩ := key Finset.univ
  exact ⟨H, fun i => h1 i (Finset.mem_univ _), fun z hz => h2 z fun i _ => hz i⟩

/-- radial maps -/
noncomputable def rad (φ : ℝ → ℝ) (z : ℂ) : ℂ := ((φ ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

lemma rad_norm {φ : ℝ → ℝ} (h0 : φ 0 = 0) (hpos : ∀ t, 0 ≤ t → 0 ≤ φ t) (z : ℂ) : ‖rad φ z‖ = φ ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, rad, h0]
  · have : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [rad, norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg (hpos _ this.le) this.le), div_mul_cancel₀ _ this.ne']

lemma rad_cont {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : φ 0 = 0) (hpos : ∀ t, 0 ≤ t → 0 ≤ φ t) : Continuous (rad φ) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h1 : rad φ 0 = 0 := by simp [rad]
    rw [ContinuousAt, h1, tendsto_zero_iff_norm_tendsto_zero]
    simp only [rad_norm h0 hpos]
    have : Filter.Tendsto (fun z : ℂ => φ ‖z‖) (𝓝 0) (𝓝 (φ ‖(0:ℂ)‖)) := (hφ.comp continuous_norm).tendsto 0
    simpa [h0] using this
  · have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    exact (continuous_ofReal.continuousAt.comp (((hφ.comp continuous_norm).continuousAt).div continuous_norm.continuousAt this)).mul continuousAt_id

lemma rad_rad {φ ψ : ℝ → ℝ} (h0 : φ 0 = 0) (hpos : ∀ t, 0 ≤ t → 0 ≤ φ t) (hinv : ∀ t, ψ (φ t) = t)
    (z : ℂ) : rad ψ (rad φ z) = z := by
  by_cases hz : z = 0
  · simp [hz, rad]
  · have h1 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h2 : φ ‖z‖ ≠ 0 := fun h => h1.ne' (by
      have h2 := hinv ‖z‖
      rw [h, ← h0, hinv] at h2
      exact h2.symm)
    have h3 := rad_norm h0 hpos z
    rw [rad, h3, hinv, rad, ← mul_assoc, ← ofReal_mul]
    rw [show ‖z‖ / φ ‖z‖ * (φ ‖z‖ / ‖z‖) = 1 by field_simp]
    simp

lemma radial_shrink {r' r₁ r₂ : ℝ} (h0 : 0 < r') (h1 : r' < r₁) (h2 : r₁ < r₂) :
    ∃ T : ℂ ≃ₜ ℂ, Supp T (closedBall 0 r₂) ∧ T 0 = 0 ∧ ∀ z ∈ closedBall (0:ℂ) r₁, T z ∈ closedBall (0:ℂ) r' := by
  have hr1 : 0 < r₁ := h0.trans h1
  let a := r' / r₁
  let s := (r₂ - r') / (r₂ - r₁)
  have ha : 0 < a := by positivity
  have ha1 : a < 1 := by simp only [a]; rwa [div_lt_one hr1]
  have hd : 0 < r₂ - r₁ := by linarith
  have hs1 : 1 < s := by simp only [s]; rw [one_lt_div hd]; linarith
  have har : a * r₁ = r' := by simp only [a]; field_simp
  have hsr : s * (r₂ - r₁) = r₂ - r' := by simp only [s]; field_simp
  let φ : ℝ → ℝ := fun t => max (a * t) (min t (r₂ + s * (t - r₂)))
  have hφc : Continuous φ := by fun_prop
  have hφm : StrictMono φ := by
    intro x y hxy
    refine max_lt_max ?_ (min_lt_min hxy ?_) <;> nlinarith
  have hneg : ∀ t ≤ r₁, φ t = a * t := by
    intro t ht
    refine max_eq_left ?_
    refine (min_le_right _ _).trans ?_
    have : 0 ≤ (s - a) * (r₁ - t) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hbig : ∀ t, r₂ ≤ t → φ t = t := by
    intro t ht
    have h3 : t ≤ r₂ + s * (t - r₂) := by nlinarith
    simp only [φ]
    rw [min_eq_left h3, max_eq_right]; nlinarith
  have hsurj : Function.Surjective φ := by
    refine hφc.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono (fun t => le_max_left _ _) ?_
      exact Filter.tendsto_id.const_mul_atTop ha
    · refine (Filter.tendsto_id.const_mul_atBot ha).congr' ?_
      filter_upwards [Filter.eventually_le_atBot r₁] with t ht using (hneg t ht).symm
  let o : ℝ ≃o ℝ := hφm.orderIsoOfSurjective φ hsurj
  have ho : ∀ t, o t = φ t := fun t => rfl
  have h00 : φ 0 = 0 := by rw [hneg 0 hr1.le, mul_zero]
  have hψ0 : o.symm 0 = 0 := by rw [OrderIso.symm_apply_eq, ho, h00]
  have hpos : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => by rw [← h00]; exact hφm.monotone ht
  have hpos' : ∀ t, 0 ≤ t → 0 ≤ o.symm t := fun t ht => by rw [← hψ0]; exact o.symm.monotone ht
  let T : ℂ ≃ₜ ℂ :=
    { toFun := rad φ
      invFun := rad o.symm
      left_inv := rad_rad h00 hpos fun t => o.symm_apply_apply t
      right_inv := rad_rad hψ0 hpos' fun t => o.apply_symm_apply t
      continuous_toFun := rad_cont hφc h00 hpos
      continuous_invFun := rad_cont o.symm.continuous hψ0 hpos' }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_closedBall_zero_iff, not_le] at hz
    show rad φ z = z
    have : ‖z‖ ≠ 0 := by linarith
    rw [rad, hbig _ hz.le, div_self this]; simp
  · show rad φ 0 = 0
    simp [rad]
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    show ‖rad φ z‖ ≤ r'
    rw [rad_norm h00 hpos, hneg _ hz, ← har]; gcongr

/-- transport of a compactly supported homeomorphism of a disk to the plane -/
lemma transport (e : OpenPartialHomeomorph ℂ ℂ) {ρ r : ℝ} (hr : r < ρ) (he : e.target = ball 0 ρ) (T : ℂ ≃ₜ ℂ)
    (hT : Supp T (closedBall 0 r)) :
    ∃ h : ℂ ≃ₜ ℂ, Supp h e.source ∧ ∀ z ∈ e.source, h z = e.symm (T (e z)) := by
  classical
  have hsub : closedBall (0:ℂ) r ⊆ e.target := by rw [he]; exact closedBall_subset_ball hr
  have hTt : ∀ T : ℂ ≃ₜ ℂ, Supp T (closedBall 0 r) → ∀ w ∈ e.target, T w ∈ e.target := fun T hT w hw =>
    (hT.mono hsub).mem hw
  let f : (ℂ ≃ₜ ℂ) → ℂ → ℂ := fun T z => if z ∈ e.source then e.symm (T (e z)) else z
  have hmem : ∀ T : ℂ ≃ₜ ℂ, Supp T (closedBall 0 r) → ∀ z ∈ e.source, f T z ∈ e.source := by
    intro T hT z hz
    simp only [f, if_pos hz]
    exact e.map_target (hTt T hT _ (e.map_source hz))
  have hinv : ∀ T T' : ℂ ≃ₜ ℂ, Supp T (closedBall 0 r) → (∀ w, T' (T w) = w) → ∀ z, f T' (f T z) = z := by
    intro T T' hT hTT z
    by_cases hz : z ∈ e.source
    · have h1 := hmem T hT z hz
      have h2 : f T' (f T z) = e.symm (T' (e (f T z))) := if_pos h1
      rw [h2]
      simp only [f, if_pos hz]
      rw [e.right_inv (hTt T hT _ (e.map_source hz)), hTT, e.left_inv hz]
    · simp only [f, if_neg hz]
  have hcont : ∀ T : ℂ ≃ₜ ℂ, Supp T (closedBall 0 r) → Continuous (f T) := by
    intro T hT
    let K := e.symm '' closedBall (0:ℂ) r
    have hK : IsClosed K := ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn (e.continuousOn_symm.mono hsub)).isClosed
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ e.source
    · have h1 : ContinuousAt (fun z => e.symm (T (e z))) z := by
        refine ContinuousAt.comp (f := fun z => T (e z)) ?_ (T.continuous.continuousAt.comp (e.continuousAt hz))
        exact e.continuousAt_symm (hTt T hT _ (e.map_source hz))
      refine h1.congr ?_
      filter_upwards [e.open_source.mem_nhds hz] with y hy
      simp only [f, if_pos hy]
    · have hzK : z ∉ K := by
        rintro ⟨w, hw, rfl⟩; exact hz (e.map_target (hsub hw))
      refine continuousAt_id.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hzK] with y hy
      by_cases hys : y ∈ e.source
      · simp only [f, if_pos hys]
        rw [hT (e y) fun h => hy ⟨e y, h, e.left_inv hys⟩, e.left_inv hys]; rfl
      · simp only [f, if_neg hys]; rfl
  refine ⟨⟨⟨f T, f T.symm, hinv T T.symm hT T.symm_apply_apply, hinv T.symm T hT.symm T.apply_symm_apply⟩,
    hcont T hT, hcont T.symm hT.symm⟩, ?_, ?_⟩
  · intro z hz; exact if_neg hz
  · intro z hz; exact if_pos hz

/-- a stage of the construction: a finite family of regions -/
structure Stage (M : Set ℂ) (G : ℂ ≃ₜ ℂ) (δ : ℝ) (ι : Type) (V : ι → Set ℂ) : Prop where
  fin : Finite ι
  op : ∀ i, IsOpen (V i)
  conn : ∀ i, IsPreconnected (V i)
  disj : ∀ i j, i ≠ j → Disjoint (V i) (V j)
  cover : M ⊆ ⋃ i, V i
  small : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, dist x y < δ
  small' : ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, dist (G x) (G y) < δ
  meets : ∀ i, (M ∩ V i).Nonempty

lemma one_region {M V : Set ℂ} (hM : IsCompact M) (hd : IsTotallyDisconnected M) (hV : IsOpen V) (hVc : IsPreconnected V)
    (hMV : M ⊆ V) (G : ℂ ≃ₜ ℂ) (T : ℂ → Set ℂ) (hT : ∀ x ∈ M, ∃ r > 0, ∀ y ∈ M, dist y x < r → T y = T x)
    (hTi : ∀ x ∈ M, (G '' V ∩ T x).Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : ℂ ≃ₜ ℂ) (ι : Type) (W : ι → Set ℂ), Supp H V ∧ Stage M (H.trans G) ε ι W ∧ (∀ i, W i ⊆ V) ∧
      ∀ i, ∀ x ∈ M ∩ W i, (G '' (H '' W i) ∩ T x).Nonempty := by
  classical
  obtain ⟨δ, hδ, hTδ⟩ : ∃ δ > 0, ∀ x ∈ M, ∀ y ∈ M, dist y x < δ → T y = T x := by
    have hT' : ∀ x : M, ∃ r > 0, ∀ y ∈ M, dist y x < r → T y = T x := fun x => hT x x.2
    choose r hr hrT using hT'
    obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun x : M => ball (x : ℂ) (r x)) hM
      (fun _ => isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩)
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    obtain ⟨z, hz⟩ := h x hx
    rw [hrT z y hy (hz hxy), hrT z x hx (hz (mem_ball_self hδ))]
  obtain ⟨ι, hfin, e, ρ, a1, a2, a3, a4, a5, a6⟩ := discs hM hd (lt_min hε hδ) Vᶜ hV.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hMV)
  have hsV : ∀ i, (e i).source ⊆ V := fun i => disjoint_compl_right_iff_subset.1 (a4 i)
  choose x hxM using a6
  -- compact pieces
  have hCc : ∀ i, IsCompact (M ∩ (e i).source) := fun i => by
    have : M ∩ (e i).source = M \ ⋃ j ∈ {j | j ≠ i}, (e j).source := by
      ext y; simp only [mem_inter_iff, mem_sdiff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj h => disjoint_left.1 (a2 j i hj) h h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (a3 h1)
        by_cases hji : j = i
        · exact ⟨h1, hji ▸ hj⟩
        · exact absurd hj (h2 j hji)
    rw [this]; exact cdiff hM (isOpen_biUnion fun j _ => (e j).open_source)
  have hr1 : ∀ i, ∃ r, 0 < r ∧ r < ρ i ∧ (e i) '' (M ∩ (e i).source) ⊆ ball 0 r := by
    intro i
    have hc : IsCompact ((e i) '' (M ∩ (e i).source)) := (hCc i).image_of_continuousOn ((e i).continuousOn.mono inter_subset_right)
    have hs : (e i) '' (M ∩ (e i).source) ⊆ ball 0 (ρ i) := by
      rw [← (a1 i).2]; rintro _ ⟨y, hy, rfl⟩; exact (e i).map_source hy.2
    obtain ⟨r, hr, h⟩ := exists_pos_lt_subset_ball (a1 i).1 hc.isClosed hs
    exact ⟨r, hr.1, hr.2, h⟩
  choose r₁ hr0 hr1 hr2 using hr1
  let W : ι → Set ℂ := fun i => (e i).symm '' ball 0 (r₁ i)
  have hbt : ∀ i, ball 0 (r₁ i) ⊆ (e i).target := fun i => by rw [(a1 i).2]; exact ball_subset_ball (hr1 i).le
  have hWs : ∀ i, W i ⊆ (e i).source := fun i => by
    rintro _ ⟨w, hw, rfl⟩; exact (e i).map_target (hbt i hw)
  have hMW : ∀ i, M ∩ (e i).source ⊆ W i := fun i y hy =>
    ⟨e i y, hr2 i (mem_image_of_mem _ hy), (e i).left_inv hy.2⟩
  let p : ι → ℂ := fun i => (e i).symm 0
  have hp0 : ∀ i, (0:ℂ) ∈ ball (0:ℂ) (r₁ i) := fun i => mem_ball_self (hr0 i)
  have hpW : ∀ i, p i ∈ W i := fun i => ⟨0, hp0 i, rfl⟩
  -- targets
  have hq : ∃ q : ι → ℂ, Function.Injective q ∧ ∀ i, q i ∈ G '' V ∩ T (x i) := by
    have := Fintype.ofFinite ι
    have key : ∀ s : Finset ι, ∃ q : ι → ℂ, InjOn q s ∧ ∀ i ∈ s, q i ∈ G '' V ∩ T (x i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp, by simp⟩
      | insert a s ha ih =>
        obtain ⟨q, h1, h2⟩ := ih
        obtain ⟨y, hy, hyn⟩ := (hTi (x a) (hxM a).1).exists_notMem_finset (s.image q)
        refine ⟨Function.update q a y, ?_, ?_⟩
        · rw [Finset.coe_insert, injOn_insert (by exact_mod_cast ha)]
          refine ⟨?_, ?_⟩
          · intro i hi j hj hij
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha), Function.update_of_ne (ne_of_mem_of_not_mem hj ha)] at hij
            exact h1 hi hj hij
          · rintro ⟨i, hi, h⟩
            rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hi ha)] at h
            exact hyn (h ▸ Finset.mem_image_of_mem q hi)
        · intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rwa [Function.update_self]
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]; exact h2 i hi
    obtain ⟨q, h1, h2⟩ := key Finset.univ
    exact ⟨q, fun i j h => h1 (by simp) (by simp) h, fun i => h2 i (Finset.mem_univ _)⟩
  obtain ⟨q, hqi, hq⟩ := hq
  obtain ⟨H₀, hH1, hH2⟩ := move_many hV hVc p (fun i => G.symm (q i)) (fun i => hsV i (hWs i (hpW i)))
    (fun i => by obtain ⟨y, hy, h⟩ := (hq i).1; rw [← h, G.symm_apply_apply]; exact hy)
    (fun i j h => by
      by_contra hij
      have h : p i = p j := h
      exact disjoint_left.1 (a2 i j hij) (hWs i (hpW i)) (h ▸ hWs j (hpW j)))
    (fun i j h => hqi (G.symm.injective h))
  -- shrinking maps
  have hS : ∀ i, ∃ S : ℂ ≃ₜ ℂ, Supp S (e i).source ∧ S (p i) = p i ∧ ∀ z ∈ W i, dist (G (H₀ (S z))) (q i) < ε / 2 := by
    intro i
    have hc : ContinuousAt (fun w => G (H₀ ((e i).symm w))) 0 :=
      (G.continuous.comp H₀.continuous).continuousAt.comp ((e i).continuousAt_symm (hbt i (hp0 i)))
    have hv : G (H₀ ((e i).symm 0)) = q i := by
      show G (H₀ (p i)) = q i
      rw [hH2 i, G.apply_symm_apply]
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
    rw [hv] at hη'
    let r' := min (η / 2) (r₁ i / 2)
    have hr' : 0 < r' := lt_min (by positivity) (by have := hr0 i; positivity)
    have hr'1 : r' < r₁ i := (min_le_right _ _).trans_lt (by have := hr0 i; linarith)
    have hr'η : r' < η := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨T', t1, t2, t3⟩ := radial_shrink hr' hr'1 (r₂ := (r₁ i + ρ i) / 2) (by linarith [hr1 i])
    obtain ⟨S, s1, s2⟩ := transport (e i) (r := (r₁ i + ρ i) / 2) (by linarith [hr1 i]) (a1 i).2 T' t1
    refine ⟨S, s1, ?_, ?_⟩
    · rw [s2 _ (hWs i (hpW i)), (e i).right_inv (hbt i (hp0 i)), t2]
    · rintro _ ⟨w, hw, rfl⟩
      rw [s2 _ ((e i).map_target (hbt i hw)), (e i).right_inv (hbt i hw)]
      refine hη' ?_
      have := t3 w (ball_subset_closedBall hw)
      rw [mem_closedBall_zero_iff] at this
      rw [dist_zero_right]; exact this.trans_lt hr'η
  choose S hS1 hS2 hS3 using hS
  obtain ⟨S', hS'1, hS'2⟩ := combine (fun i => (e i).source) a2 S hS1
  have hS'V : Supp S' V := fun z hz => hS'2 z fun i hi => hz (hsV i hi)
  have hHz : ∀ i, ∀ z ∈ W i, dist (G (S'.trans H₀ z)) (q i) < ε / 2 := fun i z hz => by
    rw [Homeomorph.trans_apply, hS'1 i z (hWs i hz)]; exact hS3 i z hz
  refine ⟨S'.trans H₀, ι, W, hS'V.trans hH1, ?_, fun i => (hWs i).trans (hsV i), ?_⟩
  · refine ⟨hfin, ?_, ?_, fun i j h => (a2 i j h).mono (hWs i) (hWs j), ?_, ?_, ?_, ?_⟩
    · intro i
      exact (e i).symm.isOpen_image_of_subset_source isOpen_ball (hbt i)
    · intro i
      exact (convex_ball _ _).isPreconnected.image _ ((e i).continuousOn_symm.mono (hbt i))
    · intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 (a3 hy)
      exact mem_iUnion.2 ⟨i, hMW i ⟨hy, hi⟩⟩
    · intro i y hy z hz
      exact (a5 i y (hWs i hy) z (hWs i hz)).trans_le (min_le_left _ _)
    · intro i y hy z hz
      calc _ ≤ _ := dist_triangle_right _ _ (q i)
        _ < ε := by have := hHz i y hy; have := hHz i z hz; simp only [Homeomorph.trans_apply] at *; linarith
    · exact fun i => ⟨x i, (hxM i).1, hMW i (hxM i)⟩
  · rintro i y ⟨hyM, hyW⟩
    refine ⟨q i, ⟨_, ⟨p i, hpW i, rfl⟩, ?_⟩, ?_⟩
    · rw [Homeomorph.trans_apply, hS'1 i _ (hWs i (hpW i)), hS2 i, hH2 i, G.apply_symm_apply]
    · have : T y = T (x i) := hTδ _ (hxM i).1 y hyM ((a5 i y (hWs i hyW) (x i) (hxM i).2).trans_le (min_le_right _ _))
      rw [this]; exact (hq i).2

end MoiseHomeo

namespace MoiseFinal
open Set Metric Complex Topology MoiseHomeo MoiseDisc

lemma piece {M : Set ℂ} (hM : IsCompact M) {ι : Type} (V : ι → Set ℂ) (hV : ∀ i, IsOpen (V i))
    (hd : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (hc : M ⊆ ⋃ i, V i) (i : ι) : IsCompact (M ∩ V i) := by
  have : M ∩ V i = M \ ⋃ j ∈ {j | j ≠ i}, V j := by
    ext y; simp only [mem_inter_iff, mem_sdiff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj h => disjoint_left.1 (hd j i hj) h h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hc h1)
      by_cases hji : j = i
      · exact ⟨h1, hji ▸ hj⟩
      · exact absurd hj (h2 j hji)
  rw [this]; exact cdiff hM (isOpen_biUnion fun j _ => hV j)

lemma stage_step {M : Set ℂ} (hM : IsCompact M) (hd : IsTotallyDisconnected M) {G : ℂ ≃ₜ ℂ} {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} {V : ι → Set ℂ} (hS : Stage M G δ ι V) (T : ℂ → Set ℂ)
    (hT : ∀ x ∈ M, ∃ r > 0, ∀ y ∈ M, dist y x < r → T y = T x)
    (hTi : ∀ i, ∀ x ∈ M ∩ V i, (G '' V i ∩ T x).Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G' : ℂ ≃ₜ ℂ) (ι' : Type) (V' : ι' → Set ℂ), Stage M G' ε ι' V' ∧ (∀ z, dist (G z) (G' z) ≤ δ) ∧
      (∀ z, dist (G.symm z) (G'.symm z) ≤ δ) ∧ ∀ i, ∀ x ∈ M ∩ V' i, (G' '' V' i ∩ T x).Nonempty := by
  have hfin := hS.fin
  have h := fun i => one_region (piece hM V hS.op hS.disj hS.cover i) (td_mono hd inter_subset_left) (hS.op i) (hS.conn i)
    inter_subset_right G T (fun x hx => by
      obtain ⟨r, hr, h⟩ := hT x hx.1
      exact ⟨r, hr, fun y hy => h y hy.1⟩) (hTi i) hε
  choose H κ W h1 h2 h3 h4 using h
  obtain ⟨K, k1, k2⟩ := combine V hS.disj H h1
  have hKV : ∀ i, ∀ z ∈ V i, K z ∈ V i := fun i z hz => by rw [k1 i z hz]; exact (h1 i).mem hz
  have hKV' : ∀ i, ∀ z, K z ∈ V i → z ∈ V i := fun i z hz => by
    by_cases h : ∃ j, z ∈ V j
    · obtain ⟨j, hj⟩ := h
      by_cases hij : i = j
      · exact hij ▸ hj
      · exact absurd (hKV j z hj) (disjoint_left.1 (hS.disj i j hij) hz)
    · push Not at h
      rwa [k2 z h] at hz
  have hWK : ∀ i j, ∀ z ∈ W i j, G (K z) = (H i).trans G z := fun i j z hz => by
    rw [k1 i z (h3 i j hz)]; rfl
  refine ⟨K.trans G, Σ i, κ i, fun p => W p.1 p.2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have := fun i => (h2 i).fin
    infer_instance
  · exact fun p => (h2 p.1).op p.2
  · exact fun p => (h2 p.1).conn p.2
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    by_cases hi : i = i'
    · subst hi
      exact (h2 i).disj j j' fun h => hne (by rw [h])
    · exact (hS.disj i i' hi).mono (h3 i j) (h3 i' j')
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hS.cover hx)
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((h2 i).cover ⟨hx, hi⟩)
    exact mem_iUnion.2 ⟨⟨i, j⟩, hj⟩
  · exact fun p => (h2 p.1).small p.2
  · intro p x hx y hy
    have := (h2 p.1).small' p.2 x hx y hy
    rw [← hWK _ _ x hx, ← hWK _ _ y hy] at this
    exact this
  · intro p
    obtain ⟨x, hx, hx'⟩ := (h2 p.1).meets p.2
    exact ⟨x, hx.1, hx'⟩
  · intro z
    show dist (G z) (G (K z)) ≤ δ
    by_cases h : ∃ i, z ∈ V i
    · obtain ⟨i, hi⟩ := h
      exact (hS.small' i z hi _ (hKV i z hi)).le
    · push Not at h
      rw [k2 z h, dist_self]; exact hδ.le
  · intro z
    show dist (G.symm z) (K.symm (G.symm z)) ≤ δ
    obtain ⟨w, hw⟩ := K.surjective (G.symm z)
    rw [← hw, K.symm_apply_apply]
    by_cases h : ∃ i, w ∈ V i
    · obtain ⟨i, hi⟩ := h
      exact (hS.small i _ (hKV i w hi) w hi).le
    · push Not at h
      rw [k2 w h, dist_self]; exact hδ.le
  · rintro ⟨i, j⟩ x ⟨hxM, hx⟩
    obtain ⟨w, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hw⟩ := h4 i j x ⟨⟨hxM, h3 i j hx⟩, hx⟩
    refine ⟨_, ⟨y, hy, ?_⟩, hw⟩
    exact hWK i j y hy

lemma limit_homeo (G : ℕ → (ℂ ≃ₜ ℂ)) (C : ℝ) (h1 : ∀ n z, dist (G n z) (G (n+1) z) ≤ C / 2 / 2 ^ n)
    (h2 : ∀ n z, dist ((G n).symm z) ((G (n+1)).symm z) ≤ C / 2 / 2 ^ n) :
    ∃ g : ℂ ≃ₜ ℂ, ∀ z, Filter.Tendsto (fun n => G n z) Filter.atTop (𝓝 (g z)) := by
  have hC : Filter.Tendsto (fun n : ℕ => C / 2 ^ n) Filter.atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).const_mul C
    simpa [div_eq_mul_inv] using this
  have key : ∀ F : ℕ → ℂ → ℂ, (∀ n, Continuous (F n)) → (∀ n z, dist (F n z) (F (n+1) z) ≤ C / 2 / 2 ^ n) →
      ∃ f : ℂ → ℂ, Continuous f ∧ (∀ z, Filter.Tendsto (fun n => F n z) Filter.atTop (𝓝 (f z))) ∧
        ∀ n z, dist (F n z) (f z) ≤ C / 2 ^ n := by
    intro F hF h
    have hc := fun z => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two fun n => h n z)
    choose f hf using hc
    have hd : ∀ n z, dist (F n z) (f z) ≤ C / 2 ^ n := fun n z =>
      dist_le_of_le_geometric_two_of_tendsto (fun n => h n z) (hf z) n
    refine ⟨f, ?_, hf, hd⟩
    have hu : TendstoUniformly F f Filter.atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [hC.eventually (gt_mem_nhds hε)] with n hn z
      rw [dist_comm]; exact (hd n z).trans_lt hn
    exact hu.continuous (Filter.Eventually.of_forall hF).frequently
  obtain ⟨g, g1, g2, g3⟩ := key (fun n => G n) (fun n => (G n).continuous) h1
  obtain ⟨k, k1, k2, k3⟩ := key (fun n => (G n).symm) (fun n => (G n).symm.continuous) h2
  have aux : ∀ (F F' : ℕ → ℂ → ℂ) (f f' : ℂ → ℂ), Continuous f → (∀ n z, dist (F n z) (f z) ≤ C / 2 ^ n) →
      (∀ z, Filter.Tendsto (fun n => F' n z) Filter.atTop (𝓝 (f' z))) → (∀ n z, F n (F' n z) = z) → ∀ z, f (f' z) = z := by
    intro F F' f f' hf hF hF' hinv z
    have t1 : Filter.Tendsto (fun n => f (F' n z)) Filter.atTop (𝓝 (f (f' z))) := (hf.tendsto _).comp (hF' z)
    have t2 : Filter.Tendsto (fun n => f (F' n z)) Filter.atTop (𝓝 z) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hC
      have := hF n (F' n z)
      rwa [hinv, dist_comm] at this
    exact tendsto_nhds_unique t1 t2
  refine ⟨⟨⟨g, k, ?_, ?_⟩, g1, k1⟩, g2⟩
  · exact aux (fun n => (G n).symm) (fun n => G n) k g k1 k3 g2 fun n z => (G n).symm_apply_apply z
  · exact aux (fun n => G n) (fun n => (G n).symm) g k g1 g3 k2 fun n z => (G n).apply_symm_apply z

lemma stage_zero {M : Set ℂ} (hne : M.Nonempty) {R : ℝ} (hR : M ⊆ ball 0 R) :
    Stage M (Homeomorph.refl ℂ) (2 * R) Unit (fun _ => ball 0 R) := by
  have hs : ∀ x ∈ ball (0:ℂ) R, ∀ y ∈ ball (0:ℂ) R, dist x y < 2 * R := fun x hx y hy => by
    calc dist x y ≤ dist x 0 + dist y 0 := dist_triangle_right _ _ _
      _ < _ := by linarith [mem_ball.1 hx, mem_ball.1 hy]
  refine ⟨inferInstance, fun _ => isOpen_ball, fun _ => (convex_ball _ _).isPreconnected, fun i j h => absurd rfl h,
    fun x hx => mem_iUnion.2 ⟨(), hR hx⟩, fun _ => hs, fun _ => hs, fun _ => ?_⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, hR hx⟩

lemma open_inf {U : Set ℂ} (hU : IsOpen U) (h : U.Nonempty) : U.Infinite := by
  obtain ⟨x, hx⟩ := h
  exact infinite_of_mem_nhds x (hU.mem_nhds hx)

lemma axis_inf {U : Set ℂ} (hU : IsOpen U) (h : (U ∩ {z | z.im = 0}).Nonempty) : (U ∩ {z | z.im = 0}).Infinite := by
  obtain ⟨x, hx, hx0⟩ := h
  have hx0 : x.im = 0 := hx0
  have h1 : ((fun t : ℝ => (t : ℂ)) ⁻¹' U) ∈ 𝓝 x.re := by
    refine (hU.preimage continuous_ofReal).mem_nhds ?_
    show ((x.re : ℝ) : ℂ) ∈ U
    rwa [show ((x.re : ℝ) : ℂ) = x from Complex.ext (by simp) (by simp [hx0])]
  refine ((infinite_of_mem_nhds _ h1).image ofReal_injective.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨ht, by simp⟩

theorem tame {M : Set ℂ} (hM : IsCompact M) (hd : IsTotallyDisconnected M) : ∃ g : ℂ ≃ₜ ℂ, ∀ x ∈ M, (g x).im = 0 := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Homeomorph.refl _, by simp⟩
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, M ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hM.isBounded.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  let C := 4 * R
  let δ : ℕ → ℝ := fun n => C / 2 / 2 ^ n
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  let P : ℕ → (ℂ ≃ₜ ℂ) → Prop := fun n G => ∃ (ι : Type) (V : ι → Set ℂ), Stage M G (δ n) ι V ∧
    ∀ i, (G '' V i ∩ {z | z.im = 0}).Nonempty
  have h0 : P 0 (Homeomorph.refl ℂ) := by
    refine ⟨Unit, fun _ => ball 0 R, ?_, fun _ => ⟨0, ⟨0, mem_ball_self hR0, rfl⟩, by simp⟩⟩
    have : δ 0 = 2 * R := by simp only [δ, C]; ring
    rw [this]; exact stage_zero hne hR
  have hstep : ∀ n G, P n G → ∃ G', P (n+1) G' ∧ (∀ z, dist (G z) (G' z) ≤ δ n) ∧ ∀ z, dist (G.symm z) (G'.symm z) ≤ δ n := by
    rintro n G ⟨ι, V, h1, h2⟩
    obtain ⟨G', ι', V', a1, a2, a3, a4⟩ := stage_step hM hd (hδ n) h1 (fun _ => {z | z.im = 0})
      (fun x _ => ⟨1, one_pos, fun _ _ _ => rfl⟩) (fun i x _ => axis_inf (G.isOpenMap _ (h1.op i)) (h2 i)) (hδ (n+1))
    refine ⟨G', ⟨ι', V', a1, fun i => ?_⟩, a2, a3⟩
    obtain ⟨x, hx⟩ := a1.meets i
    exact a4 i x hx
  choose! nx n1 n2 n3 using hstep
  let G : ℕ → (ℂ ≃ₜ ℂ) := fun n => Nat.rec (Homeomorph.refl ℂ) (fun n G => nx n G) n
  have hP : ∀ n, P n (G n) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact n1 n _ ih
  obtain ⟨g, hg⟩ := limit_homeo G C (fun n => n2 n _ (hP n)) (fun n => n3 n _ (hP n))
  refine ⟨g, fun x hx => ?_⟩
  have h1 : Filter.Tendsto (fun n => (G n x).im) Filter.atTop (𝓝 (g x).im) := (continuous_im.tendsto _).comp (hg x)
  have h2 : Filter.Tendsto (fun n => (G n x).im) Filter.atTop (𝓝 0) := by
    have hC : Filter.Tendsto δ Filter.atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).const_mul (C/2)
      simp only [mul_zero] at this
      refine this.congr fun n => ?_
      simp only [δ, one_div, inv_pow]; ring
    refine squeeze_zero_norm (fun n => ?_) hC
    obtain ⟨ι, V, a1, a2⟩ := hP n
    obtain ⟨i, hi⟩ := mem_iUnion.1 (a1.cover hx)
    obtain ⟨_, ⟨y, hy, rfl⟩, hy0⟩ := a2 i
    have h3 := a1.small' i x hi y hy
    have hy0 : (G n y).im = 0 := hy0
    rw [dist_eq_norm] at h3
    have h4 := abs_im_le_norm (G n x - G n y)
    rw [sub_im, hy0, sub_zero] at h4
    exact h4.trans h3.le
  exact tendsto_nhds_unique h1 h2

/-- matched regions have intersecting images -/
def Rel {M M' : Set ℂ} (f : M ≃ₜ M') (G G' : ℂ ≃ₜ ℂ) {ι ι' : Type} (V : ι → Set ℂ) (V' : ι' → Set ℂ) : Prop :=
  ∀ (x : M) (i : ι) (i' : ι'), (x : ℂ) ∈ V i → (f x : ℂ) ∈ V' i' → (G '' V i ∩ G' '' V' i').Nonempty

lemma Rel.symm {M M' : Set ℂ} {f : M ≃ₜ M'} {G G' : ℂ ≃ₜ ℂ} {ι ι' : Type} {V : ι → Set ℂ} {V' : ι' → Set ℂ}
    (h : Rel f G G' V V') : Rel f.symm G' G V' V := fun y i' i hy hx => by
  rw [inter_comm]
  exact h (f.symm y) i i' hx (by rwa [f.apply_symm_apply])

lemma half_step {M M' : Set ℂ} (hM : IsCompact M) (hd : IsTotallyDisconnected M) (f : M ≃ₜ M') {G G' : ℂ ≃ₜ ℂ} {δ δ' : ℝ}
    (hδ : 0 < δ) {ι ι' : Type} {V : ι → Set ℂ} {V' : ι' → Set ℂ} (hS : Stage M G δ ι V) (hS' : Stage M' G' δ' ι' V')
    (hR : Rel f G G' V V') {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ : ℂ ≃ₜ ℂ) (ι₁ : Type) (V₁ : ι₁ → Set ℂ), Stage M G₁ ε ι₁ V₁ ∧ (∀ z, dist (G z) (G₁ z) ≤ δ) ∧
      (∀ z, dist (G.symm z) (G₁.symm z) ≤ δ) ∧ Rel f G₁ G' V₁ V' := by
  let T : ℂ → Set ℂ := fun x => {w | ∃ i', ∃ hx : x ∈ M, (f ⟨x, hx⟩ : ℂ) ∈ V' i' ∧ w ∈ G' '' V' i'}
  have hTe : ∀ x (hx : x ∈ M) i', (f ⟨x, hx⟩ : ℂ) ∈ V' i' → T x = G' '' V' i' := by
    intro x hx i' h
    ext w; constructor
    · rintro ⟨j, _, h1, h2⟩
      by_cases hij : i' = j
      · exact hij ▸ h2
      · exact absurd h1 (disjoint_left.1 (hS'.disj i' j hij) h)
    · exact fun hw => ⟨i', hx, h, hw⟩
  obtain ⟨G₁, ι₁, V₁, a1, a2, a3, a4⟩ := stage_step hM hd hδ hS T (by
    intro x hx
    obtain ⟨i', hi'⟩ := mem_iUnion.1 (hS'.cover (f ⟨x, hx⟩).2)
    have hc : Continuous fun y : M => (f y : ℂ) := continuous_subtype_val.comp f.continuous
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 ((hS'.op i').preimage hc) ⟨x, hx⟩ hi'
    refine ⟨r, hr, fun y hy hyx => ?_⟩
    have : (⟨y, hy⟩ : M) ∈ ball (⟨x, hx⟩ : M) r := hyx
    rw [hTe y hy i' (h this), hTe x hx i' hi']) (by
    rintro i x ⟨hx, hxi⟩
    obtain ⟨i', hi'⟩ := mem_iUnion.1 (hS'.cover (f ⟨x, hx⟩).2)
    rw [hTe x hx i' hi']
    exact open_inf ((G.isOpenMap _ (hS.op i)).inter (G'.isOpenMap _ (hS'.op i'))) (hR ⟨x, hx⟩ i i' hxi hi')) hε
  refine ⟨G₁, ι₁, V₁, a1, a2, a3, ?_⟩
  rintro ⟨x, hx⟩ i i' h1 h2
  have := a4 i x ⟨hx, h1⟩
  rwa [hTe x hx i' h2] at this

theorem extend {M M' : Set ℂ} (hM : IsCompact M) (hM' : IsCompact M') (hd : IsTotallyDisconnected M)
    (hd' : IsTotallyDisconnected M') (f : M ≃ₜ M') : ∃ F : ℂ ≃ₜ ℂ, ∀ x : M, F x = f x := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Homeomorph.refl _, fun x => absurd x.2 (notMem_empty _)⟩
  have hne' : M'.Nonempty := by obtain ⟨x, hx⟩ := hne; exact ⟨_, (f ⟨x, hx⟩).2⟩
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, M ∪ M' ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := (hM.union hM').isBounded.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  let C := 4 * R
  let δ : ℕ → ℝ := fun n => C / 2 / 2 ^ n
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  let P : ℕ → (ℂ ≃ₜ ℂ) × (ℂ ≃ₜ ℂ) → Prop := fun n G => ∃ (ι : Type) (V : ι → Set ℂ) (ι' : Type) (V' : ι' → Set ℂ),
    Stage M G.1 (δ n) ι V ∧ Stage M' G.2 (δ n) ι' V' ∧ Rel f G.1 G.2 V V'
  have h0 : P 0 (Homeomorph.refl ℂ, Homeomorph.refl ℂ) := by
    have : δ 0 = 2 * R := by simp only [δ, C]; ring
    refine ⟨Unit, fun _ => ball 0 R, Unit, fun _ => ball 0 R, ?_, ?_, fun _ _ _ _ _ => ⟨0, ⟨0, mem_ball_self hR0, rfl⟩, ⟨0, mem_ball_self hR0, rfl⟩⟩⟩
    · rw [this]; exact stage_zero hne (subset_union_left.trans hR)
    · rw [this]; exact stage_zero hne' (subset_union_right.trans hR)
  have hstep : ∀ n G, P n G → ∃ G', P (n+1) G' ∧ ((∀ z, dist (G.1 z) (G'.1 z) ≤ δ n) ∧ ∀ z, dist (G.1.symm z) (G'.1.symm z) ≤ δ n) ∧
      ((∀ z, dist (G.2 z) (G'.2 z) ≤ δ n) ∧ ∀ z, dist (G.2.symm z) (G'.2.symm z) ≤ δ n) := by
    rintro n ⟨G, G'⟩ ⟨ι, V, ι', V', h1, h2, h3⟩
    obtain ⟨G₁, ι₁, V₁, a1, a2, a3, a4⟩ := half_step hM hd f (hδ n) h1 h2 h3 (hδ (n+1))
    obtain ⟨G₂, ι₂, V₂, b1, b2, b3, b4⟩ := half_step hM' hd' f.symm (hδ n) h2 a1 a4.symm (hδ (n+1))
    exact ⟨(G₁, G₂), ⟨ι₁, V₁, ι₂, V₂, a1, b1, b4.symm⟩, ⟨a2, a3⟩, b2, b3⟩
  choose! nx n1 n2 n3 using hstep
  let G : ℕ → (ℂ ≃ₜ ℂ) × (ℂ ≃ₜ ℂ) := fun n => Nat.rec (Homeomorph.refl ℂ, Homeomorph.refl ℂ) (fun n G => nx n G) n
  have hP : ∀ n, P n (G n) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact n1 n _ ih
  obtain ⟨g, hg⟩ := limit_homeo (fun n => (G n).1) C (fun n => (n2 n _ (hP n)).1) (fun n => (n2 n _ (hP n)).2)
  obtain ⟨g', hg'⟩ := limit_homeo (fun n => (G n).2) C (fun n => (n3 n _ (hP n)).1) (fun n => (n3 n _ (hP n)).2)
  refine ⟨g.trans g'.symm, fun x => ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
  have hC : Filter.Tendsto (fun n => 2 * δ n) Filter.atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).const_mul (2 * (C/2))
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [δ, one_div, inv_pow]; ring
  have h1 : Filter.Tendsto (fun n => dist ((G n).1 x) ((G n).2 (f x))) Filter.atTop (𝓝 (dist (g x) (g' (f x)))) :=
    (hg x).dist (hg' (f x))
  have h2 : Filter.Tendsto (fun n => dist ((G n).1 x) ((G n).2 (f x))) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hC
    obtain ⟨ι, V, ι', V', a1, a2, a3⟩ := hP n
    obtain ⟨i, hi⟩ := mem_iUnion.1 (a1.cover x.2)
    obtain ⟨i', hi'⟩ := mem_iUnion.1 (a2.cover (f x).2)
    obtain ⟨w, ⟨y, hy, hyw⟩, ⟨y', hy', hyw'⟩⟩ := a3 x i i' hi hi'
    have e1 := a1.small' i x hi y hy
    have e2 := a2.small' i' (f x) hi' y' hy'
    rw [hyw] at e1; rw [hyw'] at e2
    calc _ ≤ _ := dist_triangle_right _ _ w
      _ ≤ _ := by linarith
  exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)

end MoiseFinal

theorem solution
    (M M' : Set (EuclideanSpace ℝ (Fin 2)))
    (hM_comp : IsCompact M) (hM'_comp : IsCompact M')
    (hM_disc : IsTotallyDisconnected M) (hM'_disc : IsTotallyDisconnected M')
    (f : M ≃ₜ M') :
    ∃ F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x : M, F x.1 = (f x).1 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  obtain ⟨F, hF⟩ := MoiseFinal.extend (hM_comp.image e.continuous) (hM'_comp.image e.continuous)
    (e.isEmbedding.isTotallyDisconnected_image.2 hM_disc) (e.isEmbedding.isTotallyDisconnected_image.2 hM'_disc)
    (((e.image M).symm.trans f).trans (e.image M'))
  refine ⟨(e.trans F).trans e.symm, fun x => ?_⟩
  have h1 := hF (e.image M x)
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at h1
  show e.symm (F (e x)) = _
  rw [Homeomorph.symm_apply_eq]
  exact h1
