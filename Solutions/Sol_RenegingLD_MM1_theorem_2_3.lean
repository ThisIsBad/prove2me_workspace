import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

open MeasureTheory Filter Topology
open scoped ENNReal
open RenegingLD.MM1

namespace Gb2D

/-- The cost functional is a nested integral (the body of each `∫⁻` extends to the right). -/
example (lam mu θ T : ℝ) (ξ : ℝ → ℝ) (ϕ : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :
    cost lam mu θ T ξ ϕ = ENNReal.ofReal lam * ∫⁻ s in Set.Icc 0 T,
      (ENNReal.ofReal (ell (ϕ.1 s)) + ENNReal.ofReal mu * ∫⁻ s' in Set.Icc 0 T,
        (ENNReal.ofReal (ell (ϕ.2.1 s')) + ENNReal.ofReal θ * ∫⁻ s'' in Set.Icc 0 T,
          ENNReal.ofReal (ξ s'' * ell (ϕ.2.2 s'')))) := rfl

lemma ell_zero : ell 0 = 1 := by simp [ell]

lemma ell_nonneg' (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ell x := by
  unfold ell
  rcases hx.lt_or_eq with hx | hx
  · have h := Real.one_sub_inv_le_log_of_pos hx
    have h2 : x * (1 - x⁻¹) = x - 1 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h hx.le
    linarith
  · subst hx; simp

lemma ell_ge_lin (y : ℝ) (hy : 0 ≤ y) : y ≤ ell y + (Real.exp 1 - 1) := by
  unfold ell
  rcases hy.lt_or_eq with hy | hy
  · have he : 0 < Real.exp 1 := Real.exp_pos 1
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hy he)
    rw [Real.log_div (ne_of_gt hy) he.ne', Real.log_exp, inv_div] at h
    have h2 : y * (1 - Real.exp 1 / y) = y - Real.exp 1 := by
      have : y ≠ 0 := ne_of_gt hy
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h hy.le
    nlinarith
  · subst hy
    have := Real.add_one_le_exp (1:ℝ)
    simp
    linarith

lemma skor_ge (ψ : ℝ → ℝ) (t : ℝ) : ψ t ≤ skorokhod ψ t := by
  unfold skorokhod
  have : (⨅ s : Set.Icc (0:ℝ) t, min (ψ s) 0) ≤ 0 :=
    Real.iInf_nonpos (fun s => min_le_right _ _)
  linarith

lemma cost_lb (T : ℝ) (hT : 8 ≤ T) (ξ ζ : ℝ → ℝ) (ϕ : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ))
    (hζ : ζ T = 0 * T) (hp : IsPath T ξ ζ) (hϕ : ϕ ∈ U 1 1 1 1 T ξ ζ) :
    ENNReal.ofReal (T / 4) ≤ cost 1 1 1 T ξ ϕ := by
  obtain ⟨_, _, _, hnn, _, hi2, hi3, heq⟩ := hϕ
  have hT0 : 0 < T := by linarith
  set τ : ℝ := 1 / T with hτ
  have hτ0 : 0 < τ := by positivity
  have hτT : τ ≤ T := by
    rw [hτ, div_le_iff₀ hT0]; nlinarith
  have hτ1 : T * τ = 1 := by rw [hτ]; field_simp
  have hsub : Set.Ioc 0 τ ⊆ Set.Icc 0 T := fun s hs => ⟨hs.1.le, hs.2.trans hτT⟩
  have hsubI : Set.uIcc 0 τ ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hτ0.le, Set.uIcc_of_le hT0.le]
    exact Set.Icc_subset_Icc le_rfl hτT
  -- two lower bounds coming from the nested structure of `cost`
  have hc2 : ENNReal.ofReal T * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s))) ≤
      cost 1 1 1 T ξ ϕ := by
    unfold cost
    simp only [ENNReal.ofReal_one, one_mul]
    calc ENNReal.ofReal T * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)))
        = ∫⁻ _ in Set.Icc 0 T, (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s))) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
      _ ≤ _ := by
          apply lintegral_mono
          intro s
          apply le_add_left
          apply lintegral_mono
          intro s'
          exact le_self_add
  have hc3 : ENNReal.ofReal T * (ENNReal.ofReal T *
      (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))) ≤ cost 1 1 1 T ξ ϕ := by
    unfold cost
    simp only [ENNReal.ofReal_one, one_mul]
    calc ENNReal.ofReal T * (ENNReal.ofReal T *
          (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s))))
        = ∫⁻ _ in Set.Icc 0 T, ∫⁻ _ in Set.Icc 0 T,
            (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s))) := by
          rw [setLIntegral_const, setLIntegral_const, Real.volume_Icc, sub_zero]
          ring
      _ ≤ _ := by
          apply lintegral_mono
          intro s
          apply le_add_left
          apply lintegral_mono
          intro s'
          exact le_add_self
  -- the reneging integral vanishes
  have hz0 : ∫ s in (0)..T, ϕ.2.2 s * ξ s = 0 := by
    have := (heq T ⟨hT0.le, le_rfl⟩).2
    rw [hζ] at this
    linarith
  have hnnae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] (fun s => ϕ.2.2 s * ξ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [Pi.zero_apply]
    exact mul_nonneg (hnn s ⟨hs.1.le, hs.2⟩).2.2 (hp.2.2 s ⟨hs.1.le, hs.2⟩).1
  by_cases hI : 1 / 2 ≤ ∫ s in (0)..τ, ϕ.2.1 s
  · -- service has to work hard on `[0, τ]`
    have hi2τ : IntervalIntegrable ϕ.2.1 volume 0 τ := hi2.mono_set hsubI
    have hnn2 : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 τ)] ϕ.2.1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hnn s (hsub hs)).2.1
    have hA : ENNReal.ofReal (1 / 2) ≤
        (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s))) +
          ENNReal.ofReal ((Real.exp 1 - 1) * τ) := by
      have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (∫ s in (0)..τ, ϕ.2.1 s) :=
            ENNReal.ofReal_le_ofReal hI
        _ = ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (ϕ.2.1 s) := by
            rw [intervalIntegral.integral_of_le hτ0.le]
            exact ofReal_integral_eq_lintegral_ofReal hi2τ.1 hnn2
        _ ≤ ∫⁻ s in Set.Ioc 0 τ, (ENNReal.ofReal (ell (ϕ.2.1 s)) +
              ENNReal.ofReal (Real.exp 1 - 1)) := by
            apply setLIntegral_mono' measurableSet_Ioc
            intro s hs
            rw [← ENNReal.ofReal_add (ell_nonneg' _ (hnn s (hsub hs)).2.1) he1]
            exact ENNReal.ofReal_le_ofReal (ell_ge_lin _ (hnn s (hsub hs)).2.1)
        _ = (∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (ell (ϕ.2.1 s))) +
              ENNReal.ofReal ((Real.exp 1 - 1) * τ) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
              sub_zero, ← ENNReal.ofReal_mul he1]
        _ ≤ _ := by
            gcongr
    have hfin : ENNReal.ofReal (T / 2) ≤ cost 1 1 1 T ξ ϕ + ENNReal.ofReal (Real.exp 1 - 1) := by
      calc ENNReal.ofReal (T / 2) = ENNReal.ofReal T * ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_mul hT0.le]; ring_nf
        _ ≤ ENNReal.ofReal T * ((∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s))) +
              ENNReal.ofReal ((Real.exp 1 - 1) * τ)) := by gcongr
        _ = ENNReal.ofReal T * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s))) +
              ENNReal.ofReal (Real.exp 1 - 1) := by
            rw [mul_add, ← ENNReal.ofReal_mul hT0.le]
            congr 2
            rw [mul_comm (Real.exp 1 - 1), ← mul_assoc, hτ1, one_mul]
        _ ≤ _ := by gcongr
    have he3 : Real.exp 1 - 1 ≤ T / 4 := by
      have := Real.exp_one_lt_d9
      linarith
    have hsplit : ENNReal.ofReal (T / 2) = ENNReal.ofReal (T / 4) + ENNReal.ofReal (T / 4) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    rw [hsplit] at hfin
    have h4 : ENNReal.ofReal (T / 4) + ENNReal.ofReal (Real.exp 1 - 1) ≤
        cost 1 1 1 T ξ ϕ + ENNReal.ofReal (Real.exp 1 - 1) :=
      le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal he3)) hfin
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h4
  · -- the queue stays above `1/2` on `[0, τ]` but may not renege
    push_neg at hI
    have hξ : ∀ t ∈ Set.Icc 0 τ, 1 / 2 ≤ ξ t := by
      intro t ht
      have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans hτT⟩
      rw [(heq t htT).1]
      refine le_trans ?_ (skor_ge _ t)
      have a1 : 0 ≤ ∫ s in (0)..t, ϕ.1 s :=
        intervalIntegral.integral_nonneg ht.1
          (fun s hs => (hnn s ⟨hs.1, hs.2.trans htT.2⟩).1)
      have a2 : ∫ s in (0)..t, ϕ.2.1 s ≤ ∫ s in (0)..τ, ϕ.2.1 s := by
        apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (hnn s (hsub hs)).2.1
        · exact hi2.mono_set hsubI
      have a3 : ∫ s in (0)..t, ϕ.2.2 s * ξ s ≤ 0 := by
        have := intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 htT.2 hnnae hi3
        linarith
      linarith
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ϕ.2.2 s * ξ s = 0 := by
      have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT0.le hnnae hi3).mp hz0
      filter_upwards [this] with s hs
      simpa using hs
    have hae' : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 τ)), ϕ.2.2 s * ξ s = 0 :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc le_rfl hτT) hae
    have hA3 : ENNReal.ofReal (τ / 2) ≤
        ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)) := by
      calc ENNReal.ofReal (τ / 2) = ∫⁻ _ in Set.Ioc 0 τ, ENNReal.ofReal (1 / 2) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
            ring_nf
        _ ≤ ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)) := by
            apply lintegral_mono_ae
            filter_upwards [hae', ae_restrict_mem measurableSet_Ioc] with s hs hsmem
            apply ENNReal.ofReal_le_ofReal
            have hξs := hξ s ⟨hsmem.1.le, hsmem.2⟩
            have hϕ0 : ϕ.2.2 s = 0 := by
              rcases mul_eq_zero.mp hs with h | h
              · exact h
              · linarith
            rw [hϕ0, ell_zero, mul_one]
            exact hξs
        _ ≤ _ := lintegral_mono_set hsub
    calc ENNReal.ofReal (T / 4) ≤ ENNReal.ofReal T * (ENNReal.ofReal T * ENNReal.ofReal (τ / 2)) := by
          rw [← ENNReal.ofReal_mul hT0.le, ← ENNReal.ofReal_mul hT0.le]
          apply ENNReal.ofReal_le_ofReal
          have : T * (T * (τ / 2)) = T / 2 := by
            calc T * (T * (τ / 2)) = T * (T * τ) / 2 := by ring
              _ = T / 2 := by rw [hτ1]; ring
          rw [this]
          linarith
      _ ≤ ENNReal.ofReal T * (ENNReal.ofReal T *
            (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))) := by gcongr
      _ ≤ _ := hc3

lemma Istar_lb (T : ℝ) (hT : 8 ≤ T) : ENNReal.ofReal (T / 4) ≤ Istar 1 1 1 1 0 T := by
  unfold Istar IT
  refine le_iInf fun ξ => le_iInf fun ζ => le_iInf fun hζ => le_iInf fun hp => ?_
  refine le_iInf₂ fun ϕ hϕ => ?_
  exact cost_lb T hT ξ ζ ϕ hζ hp hϕ

lemma ev_lb : ∀ᶠ T in atTop, ENNReal.ofReal (1 / 4) ≤ Istar 1 1 1 1 0 T / ENNReal.ofReal T := by
  filter_upwards [eventually_ge_atTop 8] with T hT
  have hT0 : 0 < T := by linarith
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hT0).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by norm_num)]
  have := Istar_lb T hT
  convert this using 2
  ring

lemma C_110 : C 1 1 0 = 0 := by
  have hz : z 1 1 0 = 1 := by
    unfold z
    rw [show (0:ℝ) ^ 2 + 4 * 1 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  unfold C
  rw [hz]
  simp

end Gb2D

open Gb2D in
theorem solution : ¬ (∀ (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (x0 : ℝ) (hx0 : 0 ≤ x0),
    (∀ γ : ℝ, 0 ≤ γ →
      Tendsto (fun T => Istar lam mu θ x0 γ T / ENNReal.ofReal T) atTop
        (𝓝 (ENNReal.ofReal (C lam mu γ)))) ∧
    (∀ γ : ℝ, lam - mu ≤ γ →
      Tendsto (fun T => Iup lam mu θ x0 γ T / ENNReal.ofReal T) atTop
        (𝓝 (ENNReal.ofReal (C lam mu γ)))) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ ≤ lam - mu →
      Tendsto (fun T => Idown lam mu θ x0 γ T / ENNReal.ofReal T) atTop
        (𝓝 (ENNReal.ofReal (C lam mu γ))))) := by
  intro H
  have h := (H 1 1 1 one_pos one_pos one_pos le_rfl 1 zero_le_one).1 0 le_rfl
  rw [C_110, ENNReal.ofReal_zero] at h
  have h' : ∀ᶠ T in atTop, Istar 1 1 1 1 0 T / ENNReal.ofReal T < ENNReal.ofReal (1 / 4) :=
    h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num)))
  obtain ⟨T, h1, h2⟩ := (ev_lb.and h').exists
  exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
