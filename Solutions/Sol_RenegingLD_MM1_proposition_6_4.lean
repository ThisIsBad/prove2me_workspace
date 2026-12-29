import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

open MeasureTheory Filter Topology
open scoped ENNReal
open RenegingLD.MM1

namespace Gb2E

lemma ell_zero : ell 0 = 1 := by simp [ell]

lemma ell_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ell x := by
  unfold ell
  rcases hx.lt_or_eq with hx | hx
  · have h := Real.one_sub_inv_le_log_of_pos hx
    have h2 : x * (1 - x⁻¹) = x - 1 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h hx.le
    linarith
  · subst hx; simp

/-- Convex-duality bound `s y + 1 - e^s ≤ ℓ(y)` for `y ≥ 0`. -/
lemma ell_dual (y s : ℝ) (hy : 0 ≤ y) : s * y + 1 - Real.exp s ≤ ell y := by
  unfold ell
  rcases hy.lt_or_eq with hy | hy
  · have he : 0 < Real.exp s := Real.exp_pos s
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hy he)
    rw [Real.log_div (ne_of_gt hy) he.ne', Real.log_exp, inv_div] at h
    have h2 : y * (1 - Real.exp s / y) = y - Real.exp s := by
      have : y ≠ 0 := ne_of_gt hy
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h hy.le
    nlinarith
  · subst hy
    simp [(Real.exp_pos s).le]

lemma skor_ge (ψ : ℝ → ℝ) (t : ℝ) : ψ t ≤ skorokhod ψ t := by
  unfold skorokhod
  have : (⨅ s : Set.Icc (0:ℝ) t, min (ψ s) 0) ≤ 0 :=
    Real.iInf_nonpos (fun s => min_le_right _ _)
  linarith

lemma cost_eq (lam mu θ T : ℝ) (hT : 0 ≤ T) (ξ : ℝ → ℝ) (ϕ : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :
    cost lam mu θ T ξ ϕ = ENNReal.ofReal lam * ((∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.1 s)))
      + ENNReal.ofReal mu * ((∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)))
        + ENNReal.ofReal θ * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))
          * ENNReal.ofReal T) * ENNReal.ofReal T) := by
  have inner : ∫⁻ s in Set.Icc 0 T, (ENNReal.ofReal (ell (ϕ.2.1 s)) + ENNReal.ofReal θ *
      ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s))) =
      (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)))
        + ENNReal.ofReal θ * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))
          * ENNReal.ofReal T := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero]
  have outer : ∫⁻ s in Set.Icc 0 T, (ENNReal.ofReal (ell (ϕ.1 s)) + ENNReal.ofReal mu *
      ((∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)))
        + ENNReal.ofReal θ * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))
          * ENNReal.ofReal T)) =
      (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.1 s))) + ENNReal.ofReal mu *
      ((∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)))
        + ENNReal.ofReal θ * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))
          * ENNReal.ofReal T) * ENNReal.ofReal T := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero]
  unfold cost
  rw [inner, outer]

/-- Lower bound with a nonnegative dual variable. -/
lemma lint_lb_pos (f : ℝ → ℝ) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hnn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x) (hfi : IntervalIntegrable f volume 0 t)
    (hfin : (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))) ≠ ⊤) :
    s * (∫ x in (0)..t, f x) ≤
      (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))).toReal + (Real.exp s - 1) * t := by
  have he : 0 ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have hI : 0 ≤ ∫ x in (0)..t, f x := intervalIntegral.integral_nonneg ht hnn
  have hnnae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] (fun x => s * f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg hs (hnn x ⟨hx.1.le, hx.2⟩)
  have key : ENNReal.ofReal (s * ∫ x in (0)..t, f x) ≤
      (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))) + ENNReal.ofReal ((Real.exp s - 1) * t) := by
    calc ENNReal.ofReal (s * ∫ x in (0)..t, f x)
        = ∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (s * f x) := by
          rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
          exact ofReal_integral_eq_lintegral_ofReal (hfi.1.const_mul s) hnnae
      _ ≤ ∫⁻ x in Set.Ioc 0 t, (ENNReal.ofReal (ell (f x)) + ENNReal.ofReal (Real.exp s - 1)) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro x hx
          have hfx := hnn x ⟨hx.1.le, hx.2⟩
          rw [← ENNReal.ofReal_add (ell_nonneg _ hfx) he]
          apply ENNReal.ofReal_le_ofReal
          linarith [ell_dual (f x) s hfx]
      _ = (∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (ell (f x))) +
            ENNReal.ofReal ((Real.exp s - 1) * t) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
            sub_zero, ← ENNReal.ofReal_mul he]
      _ ≤ _ := by
          gcongr
          exact Set.Ioc_subset_Icc_self
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) key
  rwa [ENNReal.toReal_ofReal (mul_nonneg hs hI), ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg he ht)] at h2

/-- Lower bound with a nonpositive dual variable `-b`. -/
lemma lint_lb_neg (f : ℝ → ℝ) (t b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) (hfm : Measurable f)
    (hnn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x) (hfi : IntervalIntegrable f volume 0 t)
    (hfin : (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))) ≠ ⊤) :
    (1 - Real.exp (-b)) * t ≤
      (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))).toReal + b * (∫ x in (0)..t, f x) := by
  have he : 0 ≤ 1 - Real.exp (-b) := by
    have : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hI : 0 ≤ ∫ x in (0)..t, f x := intervalIntegral.integral_nonneg ht hnn
  have hnnae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] (fun x => b * f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg hb (hnn x ⟨hx.1.le, hx.2⟩)
  have key : ENNReal.ofReal ((1 - Real.exp (-b)) * t) ≤
      (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))) + ENNReal.ofReal (b * ∫ x in (0)..t, f x) := by
    calc ENNReal.ofReal ((1 - Real.exp (-b)) * t)
        = ∫⁻ _ in Set.Ioc 0 t, ENNReal.ofReal (1 - Real.exp (-b)) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul he]
      _ ≤ ∫⁻ x in Set.Ioc 0 t, (ENNReal.ofReal (ell (f x)) + ENNReal.ofReal (b * f x)) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro x hx
          have hfx := hnn x ⟨hx.1.le, hx.2⟩
          rw [← ENNReal.ofReal_add (ell_nonneg _ hfx) (mul_nonneg hb hfx)]
          apply ENNReal.ofReal_le_ofReal
          have := ell_dual (f x) (-b) hfx
          linarith
      _ = (∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (ell (f x))) +
            ∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (b * f x) := by
          exact lintegral_add_right' _ ((hfm.const_mul b).ennreal_ofReal.aemeasurable)
      _ = (∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (ell (f x))) +
            ENNReal.ofReal (b * ∫ x in (0)..t, f x) := by
          rw [intervalIntegral.integral_of_le ht, ← integral_const_mul,
            ofReal_integral_eq_lintegral_ofReal (hfi.1.const_mul b) hnnae]
      _ ≤ _ := by
          gcongr
          exact Set.Ioc_subset_Icc_self
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) key
  rwa [ENNReal.toReal_ofReal (mul_nonneg he ht), ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hb hI)] at h2

lemma exp_sub_one_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Real.exp s - 1 ≤ s + s ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_nonneg hs0]; exact hs1)
  have := (abs_le.mp h).2
  linarith

lemma real_combine (lam mu θ T b s tm x₁ x₂ a₃ I₁ I₂ ξm y₁ y₂ : ℝ) (hlam : 0 < lam)
    (hmu : 0 < mu) (hθ : 0 < θ) (hT : 1 ≤ T) (hb : 0 ≤ b) (hs : s * (lam * T) = b)
    (hs0 : 0 ≤ s) (htm : T - 1 ≤ tm) (htm0 : 0 ≤ tm)
    (e1 : (1 - Real.exp (-b)) * tm ≤ y₁ + b * I₁)
    (e2 : s * I₂ ≤ y₂ + (Real.exp s - 1) * tm)
    (e3 : y₁ ≤ x₁) (e4 : y₂ ≤ x₂) (e5 : lam * I₁ - mu * I₂ ≤ ξm) (e6 : ξm ≤ a₃)
    (e7 : Real.exp s - 1 ≤ s + s ^ 2) (hξm : 0 ≤ ξm) (hbT : b ≤ lam * mu * θ * T ^ 2)
    (hK : 0 ≤ lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T)) :
    (T - 1) * (lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T)) ≤
      lam * (x₁ + mu * (x₂ + θ * a₃ * T) * T) := by
  have hT0 : 0 < T := by linarith
  have hlT : 0 < lam * T := by positivity
  have hsq : mu * b ^ 2 / (lam * T) = lam * mu * T * s ^ 2 := by
    rw [← hs]; field_simp
  have hmb : mu * b = lam * mu * T * s := by rw [← hs]; ring
  -- scaled inequalities
  have p1 : lam * ((1 - Real.exp (-b)) * tm) ≤ lam * x₁ + lam * b * I₁ := by
    have := mul_le_mul_of_nonneg_left (e1.trans (add_le_add e3 le_rfl)) hlam.le
    linarith
  have hLMT : 0 ≤ lam * mu * T := by positivity
  have p2 : lam * mu * T * (s * I₂) ≤ lam * mu * T * x₂ + lam * mu * T * ((s + s ^ 2) * tm) := by
    have h1 : s * I₂ ≤ x₂ + (s + s ^ 2) * tm := by
      have := mul_le_mul_of_nonneg_right e7 htm0
      linarith
    have := mul_le_mul_of_nonneg_left h1 hLMT
    linarith
  have p3 : b * (lam * I₁ - mu * I₂) ≤ lam * mu * θ * T ^ 2 * a₃ := by
    have h1 := mul_le_mul_of_nonneg_left e5 hb
    have h2 : b * ξm ≤ lam * mu * θ * T ^ 2 * ξm := mul_le_mul_of_nonneg_right hbT hξm
    have h3 : lam * mu * θ * T ^ 2 * ξm ≤ lam * mu * θ * T ^ 2 * a₃ :=
      mul_le_mul_of_nonneg_left e6 (by positivity)
    linarith
  have hbI : lam * b * I₁ - lam * mu * T * (s * I₂) = b * (lam * I₁ - mu * I₂) := by
    rw [← hs]; ring
  have main : tm * (lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T)) ≤
      lam * (x₁ + mu * (x₂ + θ * a₃ * T) * T) := by
    rw [hsq, hmb]
    have expand : lam * (x₁ + mu * (x₂ + θ * a₃ * T) * T) =
        lam * x₁ + lam * mu * T * x₂ + lam * mu * θ * T ^ 2 * a₃ := by ring
    rw [expand]
    nlinarith [p1, p2, p3, hbI]
  have := mul_le_mul_of_nonneg_right htm hK
  linarith

/-- Lower bound for the cost of any admissible pair with no reneging (`γ = 0`). -/
lemma cost_lb (lam mu θ x0 T b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ)
    (hx0 : 0 ≤ x0) (hT : 1 ≤ T) (hb : 0 ≤ b) (hs1 : b / (lam * T) ≤ 1)
    (hbT : b ≤ lam * mu * θ * T ^ 2) (ξ ζ : ℝ → ℝ) (ϕ : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ))
    (hζ : ζ T = 0 * T) (hp : IsPath T ξ ζ) (hϕ : ϕ ∈ U lam mu θ x0 T ξ ζ) :
    ENNReal.ofReal ((T - 1) * (lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T))) ≤
      cost lam mu θ T ξ ϕ := by
  obtain ⟨hm1, hm2, _, hnn, hi1, hi2, hi3, heq⟩ := hϕ
  have hT0 : 0 < T := by linarith
  by_cases hK : 0 ≤ lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T)
  swap
  · push_neg at hK
    rw [ENNReal.ofReal_of_nonpos (by nlinarith)]
    exact bot_le
  -- minimiser of `ξ` on `[T-1, T]`
  have hsubT : Set.Icc (T - 1) T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : T - 1 ≤ T)) (hp.1.mono hsubT)
  have htmT : tm ∈ Set.Icc 0 T := hsubT htm
  have hsubI : Set.uIcc 0 tm ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le htmT.1, Set.uIcc_of_le hT0.le]
    exact Set.Icc_subset_Icc le_rfl htmT.2
  have hsubIcc : Set.Icc 0 tm ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl htmT.2
  rw [cost_eq lam mu θ T hT0.le ξ ϕ]
  set X₁ := ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.1 s)) with hX₁
  set X₂ := ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)) with hX₂
  set A₃ := ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)) with hA₃
  have hlam' : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hmu' : ENNReal.ofReal mu ≠ 0 := (ENNReal.ofReal_pos.mpr hmu).ne'
  have hθ' : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
  have hT' : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT0).ne'
  by_cases hfin : X₁ ≠ ⊤ ∧ X₂ ≠ ⊤ ∧ A₃ ≠ ⊤
  swap
  · have htop : X₁ + ENNReal.ofReal mu * (X₂ + ENNReal.ofReal θ * A₃ * ENNReal.ofReal T) *
        ENNReal.ofReal T = ⊤ := by
      by_cases h1 : X₁ = ⊤
      · rw [h1, top_add]
      · have h23 : X₂ + ENNReal.ofReal θ * A₃ * ENNReal.ofReal T = ⊤ := by
          by_cases h2 : X₂ = ⊤
          · rw [h2, top_add]
          · have h3 : A₃ = ⊤ := by tauto
            rw [h3, ENNReal.mul_top hθ', ENNReal.top_mul hT', add_top]
        rw [h23, ENNReal.mul_top hmu', ENNReal.top_mul hT', add_top]
    rw [htop, ENNReal.mul_top hlam']
    exact le_top
  obtain ⟨hf1, hf2, hf3⟩ := hfin
  -- reneging vanishes
  have hz0 : ∫ s in (0)..T, ϕ.2.2 s * ξ s = 0 := by
    have := (heq T ⟨hT0.le, le_rfl⟩).2
    rw [hζ, zero_mul] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · linarith
    · exact h
  have hnnae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] (fun s => ϕ.2.2 s * ξ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [Pi.zero_apply]
    exact mul_nonneg (hnn s ⟨hs.1.le, hs.2⟩).2.2 (hp.2.2 s ⟨hs.1.le, hs.2⟩).1
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ϕ.2.2 s * ξ s = 0 := by
    have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT0.le hnnae hi3).mp hz0
    filter_upwards [this] with s hs
    simpa using hs
  -- the reneging cost dominates `ξ tm`
  have hξm0 : 0 ≤ ξ tm := (hp.2.2 tm htmT).1
  have hA3 : ENNReal.ofReal (ξ tm) ≤ A₃ := by
    have hsub2 : Set.Ioc (T - 1) T ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc (by linarith) le_rfl
    have hae2 := ae_restrict_of_ae_restrict_of_subset hsub2 hae
    calc ENNReal.ofReal (ξ tm) = ∫⁻ _ in Set.Ioc (T - 1) T, ENNReal.ofReal (ξ tm) := by
          rw [setLIntegral_const, Real.volume_Ioc, show T - (T - 1) = 1 by ring,
            ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ s in Set.Ioc (T - 1) T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)) := by
          apply lintegral_mono_ae
          filter_upwards [hae2, ae_restrict_mem measurableSet_Ioc] with s hs hsmem
          apply ENNReal.ofReal_le_ofReal
          have hle : ξ tm ≤ ξ s := hmin ⟨hsmem.1.le, hsmem.2⟩
          rcases mul_eq_zero.mp hs with h | h
          · rw [h, ell_zero, mul_one]; exact hle
          · rw [h] at hle ⊢; simp; linarith
      _ ≤ A₃ := lintegral_mono_set (fun s hs => ⟨by linarith [hs.1], hs.2⟩)
  have e6 : ξ tm ≤ A₃.toReal := by
    have := ENNReal.toReal_mono hf3 hA3
    rwa [ENNReal.toReal_ofReal hξm0] at this
  -- dynamics up to `tm`
  have e5 : lam * (∫ s in (0)..tm, ϕ.1 s) - mu * (∫ s in (0)..tm, ϕ.2.1 s) ≤ ξ tm := by
    have h1 := (heq tm htmT).1
    have h2 := skor_ge (fun r => x0 + lam * (∫ s in (0)..r, ϕ.1 s) - mu * (∫ s in (0)..r, ϕ.2.1 s)
      - θ * (∫ s in (0)..r, ϕ.2.2 s * ξ s)) tm
    rw [← h1] at h2
    have hJ : ∫ s in (0)..tm, ϕ.2.2 s * ξ s ≤ 0 := by
      have := intervalIntegral.integral_mono_interval (μ := volume) le_rfl htmT.1 htmT.2 hnnae hi3
      linarith
    have hJ0 : 0 ≤ ∫ s in (0)..tm, ϕ.2.2 s * ξ s :=
      intervalIntegral.integral_nonneg htmT.1 (fun s hs =>
        mul_nonneg (hnn s (hsubIcc hs)).2.2 (hp.2.2 s (hsubIcc hs)).1)
    have : θ * ∫ s in (0)..tm, ϕ.2.2 s * ξ s = 0 := by
      have : ∫ s in (0)..tm, ϕ.2.2 s * ξ s = 0 := le_antisymm hJ hJ0
      rw [this, mul_zero]
    linarith
  -- the two convex-duality estimates on `[0, tm]`
  have hY1 : (∫⁻ s in Set.Icc 0 tm, ENNReal.ofReal (ell (ϕ.1 s))) ≤ X₁ := lintegral_mono_set hsubIcc
  have hY2 : (∫⁻ s in Set.Icc 0 tm, ENNReal.ofReal (ell (ϕ.2.1 s))) ≤ X₂ := lintegral_mono_set hsubIcc
  have hY1f := ne_top_of_le_ne_top hf1 hY1
  have hY2f := ne_top_of_le_ne_top hf2 hY2
  set s := b / (lam * T) with hs_def
  have hs0 : 0 ≤ s := by positivity
  have hs : s * (lam * T) = b := by rw [hs_def]; field_simp
  have e1 := lint_lb_neg ϕ.1 tm b htmT.1 hb hm1 (fun x hx => (hnn x (hsubIcc hx)).1)
    (hi1.mono_set hsubI) hY1f
  have e2 := lint_lb_pos ϕ.2.1 tm s htmT.1 hs0 (fun x hx => (hnn x (hsubIcc hx)).2.1)
    (hi2.mono_set hsubI) hY2f
  have e3 := ENNReal.toReal_mono hf1 hY1
  have e4 := ENNReal.toReal_mono hf2 hY2
  have e7 := exp_sub_one_le s hs0 hs1
  have hreal := real_combine lam mu θ T b s tm X₁.toReal X₂.toReal A₃.toReal _ _ (ξ tm) _ _
    hlam hmu hθ hT hb hs hs0 htm.1 htmT.1 e1 e2 e3 e4 e5 e6 e7 hξm0 hbT hK
  -- convert back to `ℝ≥0∞`
  have hconv : ENNReal.ofReal lam * (X₁ + ENNReal.ofReal mu * (X₂ + ENNReal.ofReal θ * A₃ *
      ENNReal.ofReal T) * ENNReal.ofReal T) =
      ENNReal.ofReal (lam * (X₁.toReal + mu * (X₂.toReal + θ * A₃.toReal * T) * T)) := by
    rw [← ENNReal.ofReal_toReal hf1, ← ENNReal.ofReal_toReal hf2, ← ENNReal.ofReal_toReal hf3]
    have h1 := ENNReal.toReal_nonneg (a := X₁)
    have h2 := ENNReal.toReal_nonneg (a := X₂)
    have h3 := ENNReal.toReal_nonneg (a := A₃)
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add h2 (by positivity), ← ENNReal.ofReal_mul hmu.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h1 (by positivity),
      ← ENNReal.ofReal_mul hlam.le]
    simp only [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h3]
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal hreal

lemma Istar_lb (lam mu θ x0 T b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ)
    (hx0 : 0 ≤ x0) (hT : 1 ≤ T) (hb : 0 ≤ b) (hs1 : b / (lam * T) ≤ 1)
    (hbT : b ≤ lam * mu * θ * T ^ 2) :
    ENNReal.ofReal ((T - 1) * (lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T))) ≤
      Istar lam mu θ x0 0 T := by
  unfold Istar IT
  refine le_iInf fun ξ => le_iInf fun ζ => le_iInf fun hζ => le_iInf fun hp => ?_
  refine le_iInf₂ fun ϕ hϕ => ?_
  exact cost_lb lam mu θ x0 T b hlam hmu hθ hx0 hT hb hs1 hbT ξ ζ ϕ hζ hp hϕ

end Gb2E

open Gb2E in
theorem solution (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (x0 : ℝ) (hx0 : 0 ≤ x0) :
    ENNReal.ofReal (C lam mu 0) ≤
      Filter.liminf (fun T => Istar lam mu θ x0 0 T / ENNReal.ofReal T) atTop := by
  set z0 := z lam mu 0 with hz0
  have hz1 : 1 ≤ z0 := by
    rw [hz0]
    unfold z
    rw [le_div_iff₀ (by positivity), one_mul, sub_zero]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hz0pos : 0 < z0 := by linarith
  set b := Real.log z0 with hb_def
  have hb : 0 ≤ b := Real.log_nonneg hz1
  set L0 := lam * (1 - Real.exp (-b)) - mu * b with hL0
  have hC : C lam mu 0 ≤ L0 := by
    have he : Real.exp (-b) = z0⁻¹ := by
      rw [hb_def, Real.exp_neg, Real.exp_log hz0pos]
    unfold C
    rw [← hz0, hL0, he]
    have := Real.log_le_sub_one_of_pos hz0pos
    rw [← hb_def] at this
    nlinarith
  let g : ℝ → ℝ := fun T => (T - 1) * (lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T)) / T
  have hev : ∀ᶠ T in atTop, ENNReal.ofReal (g T) ≤
      Istar lam mu θ x0 0 T / ENNReal.ofReal T := by
    filter_upwards [eventually_ge_atTop (1 + b / lam + b / (lam * mu * θ))] with T hT
    have h1 : 0 ≤ b / lam := by positivity
    have h2 : 0 ≤ b / (lam * mu * θ) := by positivity
    have hT1 : 1 ≤ T := by linarith
    have hT0 : 0 < T := by linarith
    have hs1 : b / (lam * T) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : b / lam ≤ T := by linarith
      rw [div_le_iff₀ hlam] at this
      linarith
    have hbT : b ≤ lam * mu * θ * T ^ 2 := by
      have : b / (lam * mu * θ) ≤ T := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    have hI := Istar_lb lam mu θ x0 T b hlam hmu hθ hx0 hT1 hb hs1 hbT
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hT0).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    rcases le_or_gt (g T) 0 with hg | hg
    · rw [ENNReal.ofReal_of_nonpos hg, zero_mul]
      exact bot_le
    · rw [← ENNReal.ofReal_mul hg.le]
      convert hI using 2
      simp only [g]
      field_simp
  have hlim : Tendsto g atTop (𝓝 L0) := by
    have h1 : Tendsto (fun T : ℝ => (1 - T⁻¹) * (L0 - mu * b ^ 2 / lam * T⁻¹)) atTop
        (𝓝 ((1 - 0) * (L0 - mu * b ^ 2 / lam * 0))) := by
      apply Tendsto.mul
      · exact tendsto_const_nhds.sub tendsto_inv_atTop_zero
      · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simp only [sub_zero, mul_zero, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [g, hL0]
    field_simp
  calc ENNReal.ofReal (C lam mu 0) ≤ ENNReal.ofReal L0 := ENNReal.ofReal_le_ofReal hC
    _ = liminf (fun T => ENNReal.ofReal (g T)) atTop := ((ENNReal.tendsto_ofReal hlim).liminf_eq).symm
    _ ≤ _ := liminf_le_liminf hev
