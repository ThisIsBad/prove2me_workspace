import Mathlib
import Definitions.Def_StrategicObfuscation_IsDetection
import Definitions.Def_StrategicObfuscation_IsEffort
import Definitions.Def_StrategicObfuscation_IsEquilibrium
import Definitions.Def_StrategicObfuscation_sponsorPayoff
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffBad
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffGood
import Definitions.Def_StrategicObfuscation_Supplement_IsInvestmentEnvironment
import Definitions.Def_StrategicObfuscation_Supplement_IsInvestmentEquilibrium

open Set StrategicObfuscation StrategicObfuscation.Supplement

namespace Fa13Aux

theorem pi_nonneg {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {σ e : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) : 0 ≤ π σ e := (hπ.mem_Icc σ hσ e he).1

theorem pi_le_one {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {σ e : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) : π σ e ≤ 1 := (hπ.mem_Icc σ hσ e he).2

theorem pi_le_pi0 {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {σ e : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) : π σ e ≤ π σ 0 := hπ.anti_effort σ hσ 0 e le_rfl he

theorem pi0_lt_one {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
    (h1 : σ < 1) : π σ 0 < 1 := by
  have := hπ.strictMono_zero σ hσ 1 ⟨zero_le_one, le_rfl⟩ h1
  rwa [hπ.one_zero] at this

/-- Best responses written with a general multiplier `m`. -/
def BR (π : ℝ → ℝ → ℝ) (σ m e : ℝ) : Prop :=
  0 ≤ e ∧ ∀ x, 0 ≤ x → m * (1 - π σ x) - x ≤ m * (1 - π σ e) - e

theorem br_of_effort {π : ℝ → ℝ → ℝ} {g : ℝ} {E : ℝ → ℝ → ℝ} (hE : IsEffort π g E) {α σ : ℝ}
    (hα : α ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1) : BR π σ (α * g) (E α σ) :=
  hE α hα σ hσ

theorem br_of_eq {π : ℝ → ℝ → ℝ} {V c p g : ℝ} {E : ℝ → ℝ → ℝ} {σ e α Q : ℝ}
    (hE : IsEffort π g E) (hσ : σ ∈ Icc (0:ℝ) 1) (h : IsEquilibrium π V c p E σ e α Q) :
    BR π σ (α * g) e := by
  rw [h.effort]; exact br_of_effort hE h.mem_alpha hσ

theorem br_cross {π : ℝ → ℝ → ℝ} {σ m m' e e' : ℝ} (h : BR π σ m e) (h' : BR π σ m' e')
    (hm : m < m') : π σ e' ≤ π σ e := by
  have h1 := h.2 e' h'.1
  have h2 := h'.2 e h.1
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hm) (sub_pos.2 hc)]

theorem br_eq {π : ℝ → ℝ → ℝ} {σ m m' e e' : ℝ} (h : BR π σ m e) (h' : BR π σ m' e')
    (hp : π σ e = π σ e') : e = e' := by
  have h1 := h.2 e' h'.1
  have h2 := h'.2 e h.1
  rw [hp] at h1 h2
  linarith

theorem br_zero_bound {π : ℝ → ℝ → ℝ} {σ m e : ℝ} (h : BR π σ m e) :
    e ≤ m * (π σ 0 - π σ e) := by
  have := h.2 0 le_rfl
  linarith

theorem br_mono {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {σ m m' e e' : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
    (h : BR π σ m e) (h' : BR π σ m' e') (hm : m < m') : e ≤ e' := by
  by_contra hc
  push Not at hc
  have h1 := br_cross h h' hm
  have h2 := hπ.anti_effort σ hσ e' e h'.1 hc.le
  have := br_eq h h' (le_antisymm h2 h1)
  linarith

theorem effort_zero {π : ℝ → ℝ → ℝ} {g : ℝ} {E : ℝ → ℝ → ℝ} (hE : IsEffort π g E) {σ : ℝ}
    (hσ : σ ∈ Icc (0:ℝ) 1) : E 0 σ = 0 := by
  have h := br_of_effort hE ⟨le_rfl, zero_le_one⟩ hσ
  have := br_zero_bound h
  simp only [zero_mul] at this
  linarith [h.1]

theorem br_deriv_contra {π : ℝ → ℝ → ℝ} {σ m m' e : ℝ} (h : BR π σ m e) (h' : BR π σ m' e)
    (he : 0 < e) (hm : m ≠ m') (hd : DifferentiableAt ℝ (π σ) e) : False := by
  have key : ∀ k : ℝ, BR π σ k e → k * (-(deriv (π σ) e)) - 1 = 0 := by
    intro k hk
    have hloc : IsLocalMax (fun x => k * (1 - π σ x) - x) e := by
      filter_upwards [Ioi_mem_nhds he] with y hy
      exact hk.2 y (le_of_lt hy)
    have hder : HasDerivAt (fun x => k * (1 - π σ x) - x) (k * (-(deriv (π σ) e)) - 1) e :=
      ((hd.hasDerivAt.const_sub 1).const_mul k).sub (hasDerivAt_id' e)
    exact hloc.hasDerivAt_eq_zero hder
  have k1 := key m h
  have k2 := key m' h'
  have : (m - m') * deriv (π σ) e = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact hm (sub_eq_zero.1 h0)
  · rw [h0] at k1; linarith

/-- Denominator of Bayes' rule is nonnegative. -/
theorem den_nonneg {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {σ e p : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (1 - π σ 0) * p + (1 - π σ e) * (1 - p) := by
  have := pi_le_one hπ hσ (le_refl 0)
  have := pi_le_one hπ hσ he
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem eq_beta_pos {π : ℝ → ℝ → ℝ} {V c p : ℝ} {E : ℝ → ℝ → ℝ} {σ e α Q : ℝ}
    (h : IsEquilibrium π V c p E σ e α Q)
    (hden : 0 ≤ (1 - π σ 0) * p + (1 - π σ e) * (1 - p)) (hα : 0 < α) :
    (1 - p) * (1 - π σ e) * c ≤ p * (1 - π σ 0) * (V - c) := by
  have h0 := h.optimal 0 ⟨le_rfl, zero_le_one⟩
  have hQ : 0 ≤ Q * V - c := by
    by_contra hc; push Not at hc; nlinarith
  have key : p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ e) * c =
      ((1 - π σ 0) * p + (1 - π σ e) * (1 - p)) * (Q * V - c) := by
    linear_combination (-V) * h.bayes
  nlinarith [mul_nonneg hden hQ]

theorem eq_beta_neg {π : ℝ → ℝ → ℝ} {V c p : ℝ} {E : ℝ → ℝ → ℝ} {σ e α Q : ℝ}
    (h : IsEquilibrium π V c p E σ e α Q)
    (hden : 0 ≤ (1 - π σ 0) * p + (1 - π σ e) * (1 - p)) (hα : α < 1) :
    p * (1 - π σ 0) * (V - c) ≤ (1 - p) * (1 - π σ e) * c := by
  have h0 := h.optimal 1 ⟨zero_le_one, le_rfl⟩
  have hQ : Q * V - c ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  have key : p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ e) * c =
      ((1 - π σ 0) * p + (1 - π σ e) * (1 - p)) * (Q * V - c) := by
    linear_combination (-V) * h.bayes
  nlinarith [mul_nonneg hden (neg_nonneg.2 hQ)]

/-- `U_V - U_0`. -/
theorem dU_eq (π : ℝ → ℝ → ℝ) (g σ e α : ℝ) :
    applicantPayoffGood π g σ α - applicantPayoffBad π g σ e α =
      g * π σ 0 + g * α * (π σ e - π σ 0) + e := by
  unfold applicantPayoffGood applicantPayoffBad; ring

theorem dU_anti_alpha {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {g σ α1 α2 e1 e2 : ℝ}
    (hσ : σ ∈ Icc (0:ℝ) 1) (hg : 0 ≤ g) (h1 : BR π σ (α1 * g) e1) (h2 : BR π σ (α2 * g) e2)
    (h12 : α1 ≤ α2) :
    applicantPayoffGood π g σ α2 - applicantPayoffBad π g σ e2 α2 ≤
      applicantPayoffGood π g σ α1 - applicantPayoffBad π g σ e1 α1 := by
  rw [dU_eq, dU_eq]
  have t := h2.2 e1 h1.1
  have hle := pi_le_pi0 hπ hσ h1.1
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h12) hg) (sub_nonneg.2 hle)]

theorem dU_mono_sigma {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {g σ σ' α e e' : ℝ}
    (hσ : σ ∈ Icc (0:ℝ) 1) (hσ' : σ' ∈ Icc (0:ℝ) 1) (hss : σ ≤ σ') (hg : 0 ≤ g)
    (hα : α ∈ Icc (0:ℝ) 1) (h : BR π σ (α * g) e) (h' : BR π σ' (α * g) e') :
    applicantPayoffGood π g σ α - applicantPayoffBad π g σ e α ≤
      applicantPayoffGood π g σ' α - applicantPayoffBad π g σ' e' α := by
  unfold applicantPayoffGood applicantPayoffBad
  have t := h.2 e' h'.1
  have m0 := hπ.mono_sigma σ hσ σ' hσ' hss 0 le_rfl
  have m1 := hπ.mono_sigma σ hσ σ' hσ' hss e' h'.1
  nlinarith [mul_nonneg (mul_nonneg hg (sub_nonneg.2 hα.2)) (sub_nonneg.2 m0),
    mul_nonneg (mul_nonneg hα.1 hg) (sub_nonneg.2 m1)]

theorem dU_mono_g {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {g g' σ α e e' : ℝ}
    (hσ : σ ∈ Icc (0:ℝ) 1) (hgg : g ≤ g') (hα : α ∈ Icc (0:ℝ) 1)
    (h : BR π σ (α * g) e) (h' : BR π σ (α * g') e') :
    applicantPayoffGood π g σ α - applicantPayoffBad π g σ e α ≤
      applicantPayoffGood π g' σ α - applicantPayoffBad π g' σ e' α := by
  unfold applicantPayoffGood applicantPayoffBad
  have t := h.2 e' h'.1
  have a0 := pi_nonneg hπ hσ (le_refl 0)
  have a1 := pi_nonneg hπ hσ h'.1
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hgg) (sub_nonneg.2 hα.2)) a0,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hgg) hα.1) a1]

end Fa13Aux

namespace Fa13Aux

theorem p3_part1 {V c g : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g)
    (hπ : IsDetection π) (hE : IsEffort π g E) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    {p p' e α Q e' α' Q' : ℝ} (hp0 : 0 ≤ p) (hpp : p < p') (hp1 : p' ≤ 1)
    (h : IsEquilibrium π V c p E σ e α Q) (h' : IsEquilibrium π V c p' E σ e' α' Q') :
    applicantPayoffGood π g σ α' - applicantPayoffBad π g σ e' α' ≤
        applicantPayoffGood π g σ α - applicantPayoffBad π g σ e α := by
  have hb : BR π σ (α * g) e := br_of_eq hE hσ h
  have hb' : BR π σ (α' * g) e' := br_of_eq hE hσ h'
  rcases le_or_gt α α' with hle | hlt
  · exact dU_anti_alpha hπ hσ hg.le hb hb' hle
  · have hα0 : 0 < α := lt_of_le_of_lt h'.mem_alpha.1 hlt
    have hα1 : α' < 1 := lt_of_lt_of_le hlt h.mem_alpha.2
    have i1 := eq_beta_pos h (den_nonneg hπ hσ hb.1 hp0 (by linarith)) hα0
    have i2 := eq_beta_neg h' (den_nonneg hπ hσ hb'.1 (by linarith) hp1) hα1
    have hcr : π σ e ≤ π σ e' := br_cross hb' hb (mul_lt_mul_of_pos_right hlt hg)
    have A0 : 0 ≤ 1 - π σ 0 := by linarith [pi_le_one hπ hσ (le_refl (0:ℝ))]
    have B0 : 0 ≤ 1 - π σ e' := by linarith [pi_le_one hπ hσ hb'.1]
    have Be : π σ e ≤ 1 := pi_le_one hπ hσ hb.1
    have key : (p' - p) * ((1 - π σ 0) * (V - c) + (1 - π σ e') * c) ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hcr) (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - p) hc.le)]
    have hsum : (1 - π σ 0) * (V - c) + (1 - π σ e') * c ≤ 0 := by
      by_contra hcon; push Not at hcon
      have := mul_pos (sub_pos.2 hpp) hcon; linarith
    have hAV : (1 - π σ 0) * (V - c) ≤ 0 := by nlinarith [mul_nonneg B0 hc.le]
    have hA : 1 - π σ 0 ≤ 0 := by
      by_contra hcon; push Not at hcon; nlinarith [mul_pos hcon (sub_pos.2 hcV)]
    have hBc : (1 - π σ e') * c ≤ 0 := by nlinarith [mul_nonneg A0 (sub_nonneg.2 hcV.le)]
    have hB : 1 - π σ e' ≤ 0 := by
      by_contra hcon; push Not at hcon; nlinarith [mul_pos hcon hc]
    have hA' : π σ 0 = 1 := by linarith
    have hB' : π σ e' = 1 := by linarith
    have hE1 : (1 - p) * (1 - π σ e) * c ≤ 0 := by rw [hA'] at i1; linarith
    have hE2 : 1 - π σ e ≤ 0 := by
      by_contra hcon; push Not at hcon
      nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < 1 - p) hcon) hc]
    have hpe : π σ e = π σ e' := by linarith
    have heq := br_eq hb hb' hpe
    subst heq
    rw [dU_eq, dU_eq]
    have h3 : π σ e - π σ 0 = 0 := by linarith
    rw [h3]; simp

theorem p3_same_lt {V c g : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g)
    (hπ : IsDetection π) (hE : IsEffort π g E) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hσ1 : σ < 1) (hd : DifferentiableOn ℝ (π σ) (Ioi 0))
    {p e α Q e' α' Q' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : IsEquilibrium π V c p E σ e α Q) (h' : IsEquilibrium π V c p E σ e' α' Q')
    (hlt : α < α') :
    applicantPayoffGood π g σ α' - applicantPayoffBad π g σ e' α' =
        applicantPayoffGood π g σ α - applicantPayoffBad π g σ e α := by
  have hb : BR π σ (α * g) e := br_of_eq hE hσ h
  have hb' : BR π σ (α' * g) e' := br_of_eq hE hσ h'
  have hα'0 : 0 < α' := lt_of_le_of_lt h.mem_alpha.1 hlt
  have hα1 : α < 1 := lt_of_lt_of_le hlt h'.mem_alpha.2
  have i1 := eq_beta_pos h' (den_nonneg hπ hσ hb'.1 hp0 hp1) hα'0
  have i2 := eq_beta_neg h (den_nonneg hπ hσ hb.1 hp0 hp1) hα1
  have hcr : π σ e' ≤ π σ e := br_cross hb hb' (mul_lt_mul_of_pos_right hlt hg)
  have hpi1 := pi0_lt_one hπ hσ hσ1
  have hp1' : p < 1 := by
    by_contra hcon
    have : p = 1 := le_antisymm hp1 (not_lt.1 hcon)
    subst this
    nlinarith [mul_pos (sub_pos.2 hpi1) (sub_pos.2 hcV)]
  have hpe : π σ e = π σ e' := by
    by_contra hcon
    have hlt2 : π σ e' < π σ e := lt_of_le_of_ne hcr (Ne.symm hcon)
    nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < 1 - p) (sub_pos.2 hlt2)) hc]
  have heq := br_eq hb hb' hpe
  subst heq
  have he0 : e = 0 := by
    rcases lt_or_eq_of_le hb.1 with hpos | hz
    · exfalso
      refine br_deriv_contra hb hb' hpos ?_ (hd.differentiableAt (Ioi_mem_nhds hpos))
      intro hm
      have := mul_right_cancel₀ hg.ne' hm
      linarith
    · exact hz.symm
  subst he0
  rw [dU_eq, dU_eq]; simp

end Fa13Aux

namespace Fa13Aux

theorem F_nonneg {F : ℝ → ℝ} {A μ0 μS : ℝ} (hF : IsInvestmentEnvironment F A μ0 μS) (k : ℝ) :
    0 ≤ F k := by
  have := hF.monotone (min_le_left k 0)
  rwa [hF.eq_zero _ (min_le_right k 0)] at this

theorem F_le_one {F : ℝ → ℝ} {A μ0 μS : ℝ} (hF : IsInvestmentEnvironment F A μ0 μS) (k : ℝ) :
    F k ≤ 1 := by
  have := hF.monotone (le_max_left k A)
  rwa [hF.eq_one _ (le_max_right k A)] at this

theorem ie_p_mem {F : ℝ → ℝ} {A μ0 μS p k : ℝ} (hF : IsInvestmentEnvironment F A μ0 μS)
    (hp : p = F k * μS + (1 - F k) * μ0) : 0 ≤ p ∧ p ≤ 1 := by
  have h0 := F_nonneg hF k
  have h1 := F_le_one hF k
  have := hF.mu0_nonneg
  have := hF.mu0_lt_muS
  have := hF.muS_le_one
  constructor <;> nlinarith

theorem ie_p_le {F : ℝ → ℝ} {A μ0 μS p k p' k' : ℝ} (hF : IsInvestmentEnvironment F A μ0 μS)
    (hp : p = F k * μS + (1 - F k) * μ0) (hp' : p' = F k' * μS + (1 - F k') * μ0)
    (hk : k' ≤ k) : p' ≤ p := by
  have := hF.monotone hk
  have := hF.mu0_lt_muS
  rw [hp, hp']; nlinarith

theorem dU_nonneg {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {g σ α e : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
    (hg : 0 ≤ g) (hα : α ∈ Icc (0:ℝ) 1) (he : 0 ≤ e) :
    0 ≤ g * π σ 0 + g * α * (π σ e - π σ 0) + e := by
  have a0 := pi_nonneg hπ hσ he
  have a1 := pi_nonneg hπ hσ (le_refl (0:ℝ))
  nlinarith [mul_nonneg (mul_nonneg hg (sub_nonneg.2 hα.2)) a1, mul_nonneg (mul_nonneg hg hα.1) a0]

theorem exists_opt {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1)) :
    ∃ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, a * H α ≤ α * H α := by
  by_cases h1 : 0 ≤ H 1
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun a ha => by nlinarith [ha.2]⟩
  by_cases h0 : H 0 ≤ 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun a ha => by nlinarith [ha.1]⟩
  push Not at h1 h0
  obtain ⟨α, hα, hHα⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hH ⟨h1.le, h0.le⟩
  exact ⟨α, hα, fun a _ => by rw [hHα]; simp⟩

theorem sigma1_dU {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hπ : IsDetection π) (hE : IsEffort π g E)
    {e α Q : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (h : IsEquilibrium π V c p E 1 e α Q) :
    applicantPayoffGood π g 1 α - applicantPayoffBad π g 1 e α = g := by
  have hσ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb := br_of_eq hE hσ h
  have h10 := hπ.one_zero
  rw [dU_eq, h10]
  rcases lt_or_eq_of_le h.mem_alpha.1 with hpos | hz
  · have i1 := eq_beta_pos h (den_nonneg hπ hσ hb.1 hp0 hp1.le) hpos
    rw [h10] at i1
    have hle := pi_le_one hπ hσ hb.1
    have he1 : π 1 e = 1 := by
      by_contra hcon
      have : π 1 e < 1 := lt_of_le_of_ne hle hcon
      nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < 1 - p) (by linarith : (0:ℝ) < 1 - π 1 e)) hc]
    have hz := br_zero_bound hb
    rw [h10, he1] at hz
    have he0 : e = 0 := le_antisymm (by linarith) hb.1
    rw [he1, he0]; ring
  · have he0 : e = 0 := by rw [h.effort, ← hz]; exact effort_zero hE hσ
    rw [← hz, he0]; ring

end Fa13Aux

open Fa13Aux

theorem solution {V c g μ0 μS A : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g)
    (hπ : IsDetection π) (hE : IsEffort π g E)
    (hF : IsInvestmentEnvironment F A μ0 μS)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (ContinuousOn (fun α => E α σ) (Icc 0 1) → ContinuousOn (π σ) (Ici 0) →
      ∃ p k : ℝ, IsInvestmentEquilibrium π V c g E F μ0 μS σ p k) ∧
    (∀ p k p' k' : ℝ, IsInvestmentEquilibrium π V c g E F μ0 μS σ p k →
      IsInvestmentEquilibrium π V c g E F μ0 μS σ p' k' → p = p') ∧
    ((σ < 1 → DifferentiableOn ℝ (π σ) (Ioi 0)) →
      ∀ p k p' k' : ℝ, IsInvestmentEquilibrium π V c g E F μ0 μS σ p k →
      IsInvestmentEquilibrium π V c g E F μ0 μS σ p' k' → (σ < 1 ∨ p < 1) → k = k') := by
  have hmu := hF.mu0_lt_muS
  have part2 : ∀ p k p' k' : ℝ, IsInvestmentEquilibrium π V c g E F μ0 μS σ p k →
      IsInvestmentEquilibrium π V c g E F μ0 μS σ p' k' → p = p' := by
    have side : ∀ p k p' k' : ℝ, IsInvestmentEquilibrium π V c g E F μ0 μS σ p k →
        IsInvestmentEquilibrium π V c g E F μ0 μS σ p' k' → ¬ p < p' := by
      intro p k p' k' ⟨e, α, Q, h, hp, hk⟩ ⟨e', α', Q', h', hp', hk'⟩ hlt
      have m := ie_p_mem hF hp
      have m' := ie_p_mem hF hp'
      have hd := p3_part1 hc hcV hg hπ hE hσ m.1 hlt m'.2 h h'
      have hkk : k' ≤ k := by
        rw [hk, hk']; exact mul_le_mul_of_nonneg_left hd (by linarith)
      have := ie_p_le hF hp hp' hkk
      linarith
    intro p k p' k' h h'
    rcases lt_trichotomy p p' with hlt | heq | hgt
    · exact absurd hlt (side _ _ _ _ h h')
    · exact heq
    · exact absurd hgt (side _ _ _ _ h' h)
  refine ⟨?_, part2, ?_⟩
  · intro hEc hπc
    rcases lt_or_ge σ 1 with hσ1 | hσ1
    · have hpi1 := pi0_lt_one hπ hσ hσ1
      have hpi0n := pi_nonneg hπ hσ (le_refl (0:ℝ))
      have hEnn : ∀ α ∈ Icc (0:ℝ) 1, 0 ≤ E α σ := fun α hα => (hE α hα σ hσ).1
      obtain ⟨Ef, hEfdef⟩ : ∃ Ef : ℝ → ℝ, Ef = fun α => E α σ := ⟨_, rfl⟩
      have hEfc : ContinuousOn Ef (Icc 0 1) := by rw [hEfdef]; exact hEc
      obtain ⟨P, hPdef⟩ : ∃ P : ℝ → ℝ, P = fun α => π σ (E α σ) := ⟨_, rfl⟩
      have hPc : ContinuousOn P (Icc 0 1) := by
        rw [hPdef]; exact hπc.comp hEc (fun α hα => mem_Ici.2 (hEnn α hα))
      have hPv : ∀ α, P α = π σ (E α σ) := fun α => by rw [hPdef]
      have hEfv : ∀ α, Ef α = E α σ := fun α => by rw [hEfdef]
      obtain ⟨K, hKdef⟩ : ∃ K : ℝ → ℝ,
          K = fun α => (μS - μ0) * (g * π σ 0 + g * α * (P α - π σ 0) + Ef α) := ⟨_, rfl⟩
      have hKc : ContinuousOn K (Icc 0 1) := by rw [hKdef]; fun_prop
      have hKv : ∀ α, K α = (μS - μ0) * (g * π σ 0 + g * α * (P α - π σ 0) + Ef α) :=
        fun α => by rw [hKdef]
      have hKnn : ∀ α ∈ Icc (0:ℝ) 1, 0 ≤ K α := by
        intro α hα
        rw [hKv, hPv, hEfv]
        exact mul_nonneg (by linarith) (dU_nonneg hπ hσ hg.le hα (hEnn α hα))
      have hFKc : ContinuousOn (fun α => F (K α)) (Icc 0 1) := by
        have hFc : ContinuousOn F (Icc 0 A) := hF.contDiffOn.continuousOn
        have hm : ContinuousOn (fun α => min (K α) A) (Icc 0 1) := by fun_prop
        have h2 := hFc.comp hm (fun α hα => ⟨le_min (hKnn α hα) hF.pos.le, min_le_right _ _⟩)
        refine h2.congr (fun α _ => ?_)
        simp only [Function.comp]
        rcases le_total (K α) A with hle | hle
        · rw [min_eq_left hle]
        · rw [min_eq_right hle, hF.eq_one _ hle, hF.eq_one _ le_rfl]
      obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → ℝ, Φ = fun α => F (K α) * μS + (1 - F (K α)) * μ0 :=
        ⟨_, rfl⟩
      have hΦc : ContinuousOn Φ (Icc 0 1) := by
        rw [hΦdef]
        exact (hFKc.mul continuousOn_const).add ((continuousOn_const.sub hFKc).mul continuousOn_const)
      have hΦv : ∀ α, Φ α = F (K α) * μS + (1 - F (K α)) * μ0 := fun α => by rw [hΦdef]
      obtain ⟨Dn, hDndef⟩ : ∃ Dn : ℝ → ℝ,
          Dn = fun α => (1 - π σ 0) * Φ α + (1 - P α) * (1 - Φ α) := ⟨_, rfl⟩
      have hDnc : ContinuousOn Dn (Icc 0 1) := by rw [hDndef]; fun_prop
      have hDnv : ∀ α, Dn α = (1 - π σ 0) * Φ α + (1 - P α) * (1 - Φ α) :=
        fun α => by rw [hDndef]
      obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, H = fun α => (1 - π σ 0) * Φ α * V - c * Dn α :=
        ⟨_, rfl⟩
      have hHc : ContinuousOn H (Icc 0 1) := by rw [hHdef]; fun_prop
      have hHv : ∀ α, H α = (1 - π σ 0) * Φ α * V - c * Dn α := fun α => by rw [hHdef]
      obtain ⟨α, hα, hopt⟩ := exists_opt hHc
      have hΦm : 0 ≤ Φ α ∧ Φ α ≤ 1 := ie_p_mem hF (hΦv α)
      have hPle : P α ≤ π σ 0 := by rw [hPv]; exact pi_le_pi0 hπ hσ (hEnn α hα)
      have hDpos : 0 < Dn α := by
        rw [hDnv]
        nlinarith [mul_nonneg (sub_nonneg.2 hPle) (sub_nonneg.2 hΦm.2)]
      have hNle : (1 - π σ 0) * Φ α ≤ Dn α := by
        rw [hDnv]
        have : P α ≤ 1 := by linarith
        nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 hΦm.2)]
      refine ⟨Φ α, K α, E α σ, α, (1 - π σ 0) * Φ α / Dn α, ?_, hΦv α, ?_⟩
      · refine { effort := rfl, mem_alpha := hα, mem_belief := ⟨?_, ?_⟩, bayes := ?_,
                 optimal := ?_ }
        · exact div_nonneg (mul_nonneg (by linarith) hΦm.1) hDpos.le
        · exact (div_le_one hDpos).2 hNle
        · rw [← hPv, ← hDnv]
          exact div_mul_cancel₀ _ hDpos.ne'
        · intro a ha
          have hQV : (1 - π σ 0) * Φ α / Dn α * V - c = H α / Dn α := by
            rw [hHv]; field_simp
          rw [hQV, ← mul_div_assoc, ← mul_div_assoc]
          exact (div_le_div_iff_of_pos_right hDpos).2 (hopt a ha)
      · rw [dU_eq, hKv, hPv, hEfv]
    · have hs : σ = 1 := le_antisymm hσ.2 hσ1
      subst hs
      have h10 := hπ.one_zero
      have hE0 := effort_zero hE hσ
      refine ⟨F ((μS - μ0) * g) * μS + (1 - F ((μS - μ0) * g)) * μ0, (μS - μ0) * g, 0, 0, 0,
        ?_, rfl, ?_⟩
      · exact { effort := hE0.symm, mem_alpha := ⟨le_rfl, zero_le_one⟩,
                mem_belief := ⟨le_rfl, zero_le_one⟩,
                bayes := by rw [h10]; ring,
                optimal := fun a ha => by nlinarith [mul_nonneg ha.1 hc.le] }
      · rw [dU_eq, h10]; ring
  · intro hdiff p k p' k' H H' hcase
    have hpp := part2 _ _ _ _ H H'
    subst hpp
    obtain ⟨e, α, Q, h, hp, hk⟩ := H
    obtain ⟨e', α', Q', h', hp', hk'⟩ := H'
    have m := ie_p_mem hF hp
    rw [hk, hk']
    congr 1
    rcases lt_or_ge σ 1 with hσ1 | hσ1
    · have hd := hdiff hσ1
      rcases lt_trichotomy α α' with hlt | heq | hgt
      · exact (p3_same_lt hc hcV hg hπ hE hσ hσ1 hd m.1 m.2 h h' hlt).symm
      · subst heq
        have : e = e' := h.effort.trans h'.effort.symm
        rw [this]
      · exact p3_same_lt hc hcV hg hπ hE hσ hσ1 hd m.1 m.2 h' h hgt
    · have hs : σ = 1 := le_antisymm hσ.2 hσ1
      subst hs
      have hp1 : p < 1 := by
        rcases hcase with h1 | h1
        · exact absurd h1 (lt_irrefl _)
        · exact h1
      rw [sigma1_dU hc hπ hE m.1 hp1 h, sigma1_dU hc hπ hE m.1 hp1 h']
