import Mathlib
import Definitions.Def_FDivToolkit_IsAdmissibleH
import Definitions.Def_FDivToolkit_Fh
import Definitions.Def_FDivToolkit_Fstar
import Definitions.Def_FDivToolkit_IsRefModel
import Definitions.Def_FDivToolkit_Cond5
import Definitions.Def_FDivToolkit_Cond7
import Definitions.Def_FDivToolkit_gwc
import Definitions.Def_FDivToolkit_weibullH
import Definitions.Def_FDivToolkit_WeibullTail

namespace Mf4
open FDivToolkit Filter Set MeasureTheory
open scoped Topology ENNReal

/-- derivative of `weibullH` -/
noncomputable def dW (k θ y : ℝ) : ℝ := (max y 0 + 1) ^ (θ / k - 1)

variable {k θ : ℝ}

lemma p_gt (hk : 0 < k) (hθ : max k 1 < θ) : 1 < θ / k := by
  rw [one_lt_div hk]; exact lt_of_le_of_lt (le_max_left _ _) hθ

lemma wH_nonneg {y : ℝ} (hy : 0 ≤ y) :
    weibullH k θ y = k / θ * ((y + 1) ^ (θ / k) - 1) := by simp [weibullH, hy]

lemma wH_nonpos {y : ℝ} (hy : y ≤ 0) : weibullH k θ y = y := by
  rcases hy.eq_or_lt with h | h
  · subst h; simp [weibullH]
  · simp [weibullH, not_le.2 h]

lemma wH_deriv (hk : 0 < k) (hθ : max k 1 < θ) (y : ℝ) :
    HasDerivAt (weibullH k θ) (dW k θ y) y := by
  have hp := p_gt hk hθ
  have hθ0 : 0 < θ := hk.trans (lt_of_le_of_lt (le_max_left _ _) hθ)
  have hR : ∀ y : ℝ, 0 ≤ y → HasDerivWithinAt (weibullH k θ) (dW k θ y) (Ici 0) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => k / θ * ((y + 1) ^ (θ / k) - 1)) (dW k θ y) y := by
      have h2 := ((((hasDerivAt_id y).add_const 1).rpow_const (p := θ / k)
        (Or.inl (by show y + 1 ≠ 0; positivity))).sub_const 1).const_mul (k / θ)
      refine h2.congr_deriv ?_
      simp only [dW, max_eq_left hy, id]
      field_simp
    exact h1.hasDerivWithinAt.congr (fun z hz => wH_nonneg hz) (wH_nonneg hy)
  have hL : ∀ y : ℝ, y ≤ 0 → HasDerivWithinAt (weibullH k θ) (dW k θ y) (Iic 0) y := by
    intro y hy
    have : dW k θ y = 1 := by simp [dW, max_eq_right hy]
    rw [this]
    exact (hasDerivAt_id y).hasDerivWithinAt.congr (fun z hz => wH_nonpos hz) (wH_nonpos hy)
  rcases lt_trichotomy y 0 with h | h | h
  · exact (hL y h.le).hasDerivAt (Iic_mem_nhds h)
  · subst h
    have := (hL 0 le_rfl).union (hR 0 le_rfl)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · exact (hR y h.le).hasDerivAt (Ici_mem_nhds h)

lemma dW_cont (hk : 0 < k) (hθ : max k 1 < θ) : Continuous (dW k θ) := by
  have hp := p_gt hk hθ
  unfold dW
  exact (by fun_prop : Continuous fun y : ℝ => max y 0 + 1).rpow_const
    (fun y => Or.inr (by linarith))

lemma dW_ge (hk : 0 < k) (hθ : max k 1 < θ) (y : ℝ) : 1 ≤ dW k θ y := by
  have hp := p_gt hk hθ
  exact Real.one_le_rpow (by linarith [le_max_right y 0]) (by linarith)

lemma dW_mono (hk : 0 < k) (hθ : max k 1 < θ) : Monotone (dW k θ) := by
  have hp := p_gt hk hθ
  intro a b hab
  exact Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)

lemma wH_deriv_eq (hk : 0 < k) (hθ : max k 1 < θ) : deriv (weibullH k θ) = dW k θ :=
  funext fun y => (wH_deriv hk hθ y).deriv

lemma wH_ge (hk : 0 < k) (hθ : max k 1 < θ) {y : ℝ} (hy : 0 ≤ y) : y ≤ weibullH k θ y := by
  have hm : Monotone fun y => weibullH k θ y - y := by
    apply monotone_of_deriv_nonneg
    · exact fun y => ((wH_deriv hk hθ y).sub (hasDerivAt_id y)).differentiableAt
    · intro y
      have : deriv (fun y => weibullH k θ y - y) y = dW k θ y - 1 :=
        ((wH_deriv hk hθ y).sub (hasDerivAt_id y)).deriv
      rw [this]; linarith [dW_ge hk hθ y]
  have := hm hy
  simp only [wH_nonpos le_rfl] at this
  linarith

lemma wH_adm (hk : 0 < k) (hθ : max k 1 < θ) : IsAdmissibleH (weibullH k θ) where
  continuous := continuous_iff_continuousAt.2 fun y => (wH_deriv hk hθ y).continuousAt
  strictMono := strictMono_of_deriv_pos fun y => by
    rw [wH_deriv_eq hk hθ]; linarith [dW_ge hk hθ y]
  tendsto_atTop := tendsto_atTop_mono' _ (by
    filter_upwards [eventually_ge_atTop 0] with y hy using wH_ge hk hθ hy) tendsto_id
  map_zero := wH_nonpos le_rfl

lemma lemma3 (hk : 0 < k) (hθ : max k 1 < θ) :
    IsAdmissibleH (weibullH k θ) ∧
    Tendsto (weibullH k θ) atBot atBot ∧
    ConvexOn ℝ Set.univ (weibullH k θ) ∧
    ContDiff ℝ 1 (weibullH k θ) ∧
    deriv (weibullH k θ) 0 = 1 ∧
    ∀ θ' : ℝ, θ ≤ θ' → ∀ y : ℝ, weibullH k θ y ≤ weibullH k θ' y := by
  have hd : Differentiable ℝ (weibullH k θ) := fun y => (wH_deriv hk hθ y).differentiableAt
  refine ⟨wH_adm hk hθ, ?_, ?_, ?_, ?_, ?_⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot 0] with y hy using (wH_nonpos hy).symm
  · refine Monotone.convexOn_univ_of_deriv hd ?_
    rw [wH_deriv_eq hk hθ]; exact dW_mono hk hθ
  · rw [contDiff_one_iff_deriv, wH_deriv_eq hk hθ]
    exact ⟨hd, dW_cont hk hθ⟩
  · rw [wH_deriv_eq hk hθ]; simp [dW]
  · intro θ' hθ' y
    have hθ2 : max k 1 < θ' := lt_of_lt_of_le hθ hθ'
    rcases le_total y 0 with hy | hy
    · rw [wH_nonpos hy, wH_nonpos hy]
    have hm : Monotone fun y => weibullH k θ' y - weibullH k θ y := by
      apply monotone_of_deriv_nonneg
      · exact fun y => ((wH_deriv hk hθ2 y).sub (wH_deriv hk hθ y)).differentiableAt
      · intro y
        have : deriv (fun y => weibullH k θ' y - weibullH k θ y) y = dW k θ' y - dW k θ y :=
          ((wH_deriv hk hθ2 y).sub (wH_deriv hk hθ y)).deriv
        rw [this, sub_nonneg]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [le_max_right y 0]) (by gcongr)
    have := hm hy
    simp only [wH_nonpos le_rfl] at this
    linarith

end Mf4

open Filter

open FDivToolkit

theorem solution {k θ : ℝ} (hk : 0 < k) (hθ : max k 1 < θ) :
    IsAdmissibleH (weibullH k θ) ∧
    Tendsto (weibullH k θ) atBot atBot ∧
    ConvexOn ℝ Set.univ (weibullH k θ) ∧
    ContDiff ℝ 1 (weibullH k θ) ∧
    deriv (weibullH k θ) 0 = 1 ∧
    ∀ θ' : ℝ, θ ≤ θ' → ∀ y : ℝ, weibullH k θ y ≤ weibullH k θ' y := Mf4.lemma3 hk hθ
