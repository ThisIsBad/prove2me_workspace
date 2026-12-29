import Mathlib
import Definitions.Def_StrategicObfuscation_IsDetection
import Definitions.Def_StrategicObfuscation_IsEffort
import Definitions.Def_StrategicObfuscation_IsEquilibrium
import Definitions.Def_StrategicObfuscation_sponsorPayoff
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffBad
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffGood
import Definitions.Def_StrategicObfuscation_Supplement_eta
import Definitions.Def_StrategicObfuscation_Supplement_competitiveShare
import Definitions.Def_StrategicObfuscation_Supplement_IsCompetitiveEquilibrium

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

theorem den_ge {π : ℝ → ℝ → ℝ} (hπ : IsDetection π) {σ x p : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - π σ 0 ≤ 1 - p * π σ 0 - (1 - p) * π σ x := by
  have := pi_le_pi0 hπ hσ hx
  nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 this)]

theorem ceq_beta_pos {π : ℝ → ℝ → ℝ} {V c p : ℝ} {E : ℝ → ℝ → ℝ} {σ lam e α Q : ℝ}
    (h : IsCompetitiveEquilibrium π V c p E σ lam e α Q)
    (hden : 0 ≤ (1 - π σ 0) * p + (1 - π σ e) * (1 - p)) (hα : 0 < α) :
    (1 - p) * (1 - π σ e) * c ≤ p * (1 - π σ 0) * (V - c) := by
  have h0 := h.optimal 0 ⟨le_rfl, zero_le_one⟩
  have hQ : 0 ≤ Q * V - c := by
    by_contra hc; push Not at hc; nlinarith
  have key : p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ e) * c =
      ((1 - π σ 0) * p + (1 - π σ e) * (1 - p)) * (Q * V - c) := by
    linear_combination (-V) * h.bayes
  nlinarith [mul_nonneg hden hQ]

theorem ceq_beta_neg {π : ℝ → ℝ → ℝ} {V c p : ℝ} {E : ℝ → ℝ → ℝ} {σ lam e α Q : ℝ}
    (h : IsCompetitiveEquilibrium π V c p E σ lam e α Q)
    (hden : 0 ≤ (1 - π σ 0) * p + (1 - π σ e) * (1 - p)) (hα : α < 1) :
    p * (1 - π σ 0) * (V - c) ≤ (1 - p) * (1 - π σ e) * c := by
  have h0 := h.optimal 1 ⟨zero_le_one, le_rfl⟩
  have hQ : Q * V - c ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  have key : p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ e) * c =
      ((1 - π σ 0) * p + (1 - π σ e) * (1 - p)) * (Q * V - c) := by
    linear_combination (-V) * h.bayes
  nlinarith [mul_nonneg hden (neg_nonneg.2 hQ)]

theorem comp_facts {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} (hc : 0 < c) (hcV : c < V)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hπ : IsDetection π) (hE : IsEffort π g E) {σ : ℝ}
    (hσ : σ ∈ Icc (0:ℝ) 1) (hσ1 : σ < 1)
    {lam eC αC QC : ℝ} (hC : IsCompetitiveEquilibrium π V c p E σ lam eC αC QC)
    (hl : p * π σ 0 < lam) :
    0 ≤ eC ∧ competitiveShare π p σ lam eC = min (eta π p σ lam eC) 1 ∧
      0 < eta π p σ lam eC ∧ αC * min (eta π p σ lam eC) 1 ∈ Icc (0:ℝ) 1 := by
  have hx : 0 < 1 - π σ 0 := by linarith [pi0_lt_one hπ hσ hσ1]
  have hgen : ∀ γ ∈ Icc (0:ℝ) 1, 0 ≤ E γ σ := fun γ hγ => (hE γ hγ σ hσ).1
  have hmin : ∀ x : ℝ, 0 < x → αC * min x 1 ∈ Icc (0:ℝ) 1 := by
    intro x hx'
    have h1 : 0 < min x 1 := lt_min hx' one_pos
    have h2 : min x 1 ≤ 1 := min_le_right _ _
    exact ⟨mul_nonneg hC.mem_alpha.1 h1.le, by nlinarith [hC.mem_alpha.1, hC.mem_alpha.2]⟩
  have heC : 0 ≤ eC := by
    rcases lt_or_eq_of_le hC.mem_alpha.1 with hpos | hz
    · have h0 := hC.optimal 0 ⟨le_rfl, zero_le_one⟩
      have hQ : 0 ≤ QC * V - c := by
        by_contra hcc; push Not at hcc; nlinarith
      have hQpos : 0 < QC := by
        by_contra hcc; push Not at hcc
        nlinarith [mul_nonneg (neg_nonneg.2 hcc) (by linarith : (0:ℝ) ≤ V)]
      have hD : 0 ≤ 1 - p * π σ 0 - (1 - p) * π σ eC := by
        by_contra hcc; push Not at hcc
        have hb := hC.bayes
        nlinarith [mul_pos hQpos (neg_pos.2 hcc), mul_nonneg hx.le hp0]
      have he := hC.effort
      rcases lt_or_eq_of_le hD with hDpos | hD0
      · have hs : competitiveShare π p σ lam eC = min (eta π p σ lam eC) 1 := by
          unfold competitiveShare; rw [if_neg hDpos.ne']
        have hη : 0 < eta π p σ lam eC := by unfold eta; exact div_pos (by linarith) hDpos
        rw [hs] at he
        rw [he]; exact hgen _ (hmin _ hη)
      · have hs : competitiveShare π p σ lam eC = 1 := by
          unfold competitiveShare; rw [if_pos hD0.symm]
        rw [hs, mul_one] at he
        rw [he]; exact hgen _ hC.mem_alpha
    · have he := hC.effort
      rw [← hz, zero_mul] at he
      rw [he]; exact hgen 0 ⟨le_rfl, zero_le_one⟩
  have hDpos : 0 < 1 - p * π σ 0 - (1 - p) * π σ eC :=
    lt_of_lt_of_le hx (den_ge hπ hσ heC hp0 hp1)
  have hs : competitiveShare π p σ lam eC = min (eta π p σ lam eC) 1 := by
    unfold competitiveShare; rw [if_neg hDpos.ne']
  have hη : 0 < eta π p σ lam eC := by unfold eta; exact div_pos (by linarith) hDpos
  exact ⟨heC, hs, hη, hmin _ hη⟩

theorem beta_strict {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E) {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) (hσ1 : σ < 1)
    (hdiff : DifferentiableOn ℝ (π σ) (Ioi 0))
    (hpV : p * V ≠ c ∨ ∀ a ∈ Ioc (0 : ℝ) 1, 0 < E a σ) {γ1 γ2 : ℝ}
    (h1 : γ1 ∈ Icc (0:ℝ) 1) (h2 : γ2 ∈ Icc (0:ℝ) 1) (hlt : γ1 < γ2)
    (hz : p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ (E γ1 σ)) * c = 0) :
    p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ (E γ2 σ)) * c < 0 := by
  have b1 := br_of_effort hE h1 hσ
  have b2 := br_of_effort hE h2 hσ
  have cr : π σ (E γ2 σ) ≤ π σ (E γ1 σ) := br_cross b1 b2 (mul_lt_mul_of_pos_right hlt hg)
  have hx : 0 < 1 - π σ 0 := by linarith [pi0_lt_one hπ hσ hσ1]
  have hp1' : p < 1 := by
    by_contra hcon
    have : p = 1 := le_antisymm hp1 (not_lt.1 hcon)
    subst this
    nlinarith [mul_pos hx (sub_pos.2 hcV)]
  by_contra hcon
  push Not at hcon
  have heqπ : π σ (E γ1 σ) = π σ (E γ2 σ) := by
    refine le_antisymm ?_ cr
    by_contra hh; push Not at hh
    nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < 1 - p) (sub_pos.2 hh)) hc]
  have he := br_eq b1 b2 heqπ
  have b2' : BR π σ (γ2 * g) (E γ1 σ) := by rw [he]; exact b2
  have he0 : E γ1 σ = 0 := by
    rcases lt_or_eq_of_le b1.1 with hpos | hz'
    · exfalso
      exact br_deriv_contra b1 b2' hpos (mul_lt_mul_of_pos_right hlt hg).ne
        (hdiff.differentiableAt (Ioi_mem_nhds hpos))
    · exact hz'.symm
  rw [he0] at hz
  have hpVc : p * V = c := by
    have : (1 - π σ 0) * (p * V - c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  rcases hpV with h | h
  · exact h hpVc
  · have := h γ2 ⟨lt_of_le_of_lt h1.1 hlt, h2.2⟩
    rw [← he, he0] at this
    exact lt_irrefl _ this

end Fa13Aux

open Fa13Aux

theorem solution {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E)
    {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) (hdiff : DifferentiableOn ℝ (π σ) (Ioi 0))
    (hpV : p * V ≠ c ∨ ∀ a ∈ Ioc (0 : ℝ) 1, 0 < E a σ)
    {e α Q : ℝ} (hbase : IsEquilibrium π V c p E σ e α Q) {lam : ℝ} (hlam : lam ≤ 1) :
    (p * π σ 0 < lam →
      lam ≤ p * π σ 0 + α * (1 - p * π σ 0 - (1 - p) * π σ e) →
      ∀ eC αC QC : ℝ, IsCompetitiveEquilibrium π V c p E σ lam eC αC QC →
        αC = 1 ∧ eC = E (αC * competitiveShare π p σ lam eC) σ ∧
        QC * ((1 - π σ 0) * p + (1 - π σ eC) * (1 - p)) = (1 - π σ 0) * p ∧
        eC ≤ e ∧
        (lam < p * π σ 0 + α * (1 - p * π σ 0 - (1 - p) * π σ e) → 0 < e → eC < e)) ∧
    (p * π σ 0 + α * (1 - p * π σ 0 - (1 - p) * π σ e) < lam →
      lam < 1 - (1 - p) * π σ e →
      ∀ eC αC QC : ℝ, IsCompetitiveEquilibrium π V c p E σ lam eC αC QC →
        αC = α / eta π p σ lam e ∧ QC = Q ∧ eC = e) ∧
    (1 - (1 - p) * π σ e ≤ lam →
      ∀ eC αC QC : ℝ, IsCompetitiveEquilibrium π V c p E σ lam eC αC QC →
        eC = e ∧ αC = α ∧ QC = Q) := by
  have hσI : σ ∈ Icc (0:ℝ) 1 := ⟨hσ.1, hσ.2.le⟩
  have hσ1 : σ < 1 := hσ.2
  have hx : 0 < 1 - π σ 0 := by linarith [pi0_lt_one hπ hσI hσ1]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ,
      β = fun γ => p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ (E γ σ)) * c := ⟨_, rfl⟩
  have hβv : ∀ γ, β γ = p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ (E γ σ)) * c :=
    fun γ => by rw [hβ]
  have hpanti : ∀ γ1 ∈ Icc (0:ℝ) 1, ∀ γ2 ∈ Icc (0:ℝ) 1, γ1 ≤ γ2 →
      π σ (E γ2 σ) ≤ π σ (E γ1 σ) := by
    intro γ1 h1 γ2 h2 hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact br_cross (br_of_effort hE h1 hσI) (br_of_effort hE h2 hσI)
        (mul_lt_mul_of_pos_right hlt hg)
    · rw [heq]
  have hemono : ∀ γ1 ∈ Icc (0:ℝ) 1, ∀ γ2 ∈ Icc (0:ℝ) 1, γ1 ≤ γ2 → E γ1 σ ≤ E γ2 σ := by
    intro γ1 h1 γ2 h2 hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact br_mono hπ hσI (br_of_effort hE h1 hσI) (br_of_effort hE h2 hσI)
        (mul_lt_mul_of_pos_right hlt hg)
    · rw [heq]
  have hβmono : ∀ γ1 ∈ Icc (0:ℝ) 1, ∀ γ2 ∈ Icc (0:ℝ) 1, γ1 ≤ γ2 → β γ2 ≤ β γ1 := by
    intro γ1 h1 γ2 h2 hle
    rw [hβv, hβv]
    have cr := hpanti γ1 h1 γ2 h2 hle
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg (sub_nonneg.2 cr) hc.le)]
  have hU : ∀ γ1 ∈ Icc (0:ℝ) 1, ∀ γ2 ∈ Icc (0:ℝ) 1, γ1 < γ2 → β γ1 = 0 → β γ2 < 0 := by
    intro γ1 h1 γ2 h2 hlt hz
    rw [hβv] at hz ⊢
    exact beta_strict hc hcV hg hp0 hp1 hπ hE hσI hσ1 hdiff hpV h1 h2 hlt hz
  have hα := hbase.mem_alpha
  have hb := br_of_eq hE hσI hbase
  have hbe : E α σ = e := hbase.effort.symm
  have hden' : ∀ x, 0 ≤ x → 0 < 1 - p * π σ 0 - (1 - p) * π σ x :=
    fun x hx' => lt_of_lt_of_le hx (den_ge hπ hσI hx' hp0 hp1)
  have hden := hden' e hb.1
  have bden : ∀ x, 0 ≤ x → 0 ≤ (1 - π σ 0) * p + (1 - π σ x) * (1 - p) :=
    fun x hx' => den_nonneg hπ hσI hx' hp0 hp1
  have hαpos : 0 < α → 0 ≤ β α := fun h => by
    rw [hβv, hbe]; linarith [eq_beta_pos hbase (bden e hb.1) h]
  have hαlt : α < 1 → β α ≤ 0 := fun h => by
    rw [hβv, hbe]; linarith [eq_beta_neg hbase (bden e hb.1) h]
  have comp : ∀ eC αC QC, IsCompetitiveEquilibrium π V c p E σ lam eC αC QC →
      p * π σ 0 < lam →
      0 ≤ eC ∧ eC = E (αC * min (eta π p σ lam eC) 1) σ ∧
      αC * min (eta π p σ lam eC) 1 ∈ Icc (0:ℝ) 1 ∧ 0 < eta π p σ lam eC ∧
      (0 < αC → 0 ≤ β (αC * min (eta π p σ lam eC) 1)) ∧
      (αC < 1 → β (αC * min (eta π p σ lam eC) 1) ≤ 0) := by
    intro eC αC QC hC hl
    obtain ⟨heC, hsh, hη, hγ⟩ := comp_facts hc hcV hp0 hp1 hπ hE hσI hσ1 hC hl
    have he : eC = E (αC * min (eta π p σ lam eC) 1) σ := by
      have := hC.effort; rw [hsh] at this; exact this
    refine ⟨heC, he, hγ, hη, fun h => ?_, fun h => ?_⟩
    · rw [hβv, ← he]; linarith [ceq_beta_pos hC (bden eC heC) h]
    · rw [hβv, ← he]; linarith [ceq_beta_neg hC (bden eC heC) h]
  have hQeq : ∀ eC αC QC, IsCompetitiveEquilibrium π V c p E σ lam eC αC QC → eC = e →
      QC = Q := by
    intro eC αC QC hC he
    have h1 := hC.bayes
    have h2 := hbase.bayes
    rw [he] at h1
    have hD : 0 < (1 - π σ 0) * p + (1 - π σ e) * (1 - p) := by
      have := hden; linarith
    exact mul_right_cancel₀ hD.ne' (h1.trans h2.symm)
  have hηcmp : ∀ x, 0 ≤ x → π σ e ≤ π σ x → p * π σ 0 < lam →
      eta π p σ lam e ≤ eta π p σ lam x := by
    intro x hx0 hpx hl
    unfold eta
    apply div_le_div_of_nonneg_left (by linarith) (hden' x hx0)
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hpx)]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1
    intro hl0 hlM eC αC QC hC
    obtain ⟨heC, he, hγ, hη, hβ1, hβ2⟩ := comp eC αC QC hC hl0
    have hαden : 0 < α * (1 - p * π σ 0 - (1 - p) * π σ e) := by linarith
    have hαp : 0 < α := by
      by_contra h; push Not at h
      have : α = 0 := le_antisymm h hα.1
      rw [this, zero_mul] at hαden; exact lt_irrefl _ hαden
    have hηe_pos : 0 < eta π p σ lam e := by unfold eta; exact div_pos (by linarith) hden
    have hηe_le : eta π p σ lam e ≤ α := by unfold eta; rw [div_le_iff₀ hden]; linarith
    have hβα := hαpos hαp
    have hA : αC * min (eta π p σ lam eC) 1 ≤ α := by
      by_contra hcon; push Not at hcon
      have hαC : 0 < αC := by
        by_contra h; push Not at h
        have : αC = 0 := le_antisymm h hC.mem_alpha.1
        rw [this, zero_mul] at hcon; linarith [hα.1]
      have h1 := hβ1 hαC
      have hα1 : α < 1 := lt_of_lt_of_le hcon hγ.2
      have h2 := hαlt hα1
      have hz : β α = 0 := le_antisymm h2 hβα
      have := hU α hα _ hγ hcon hz
      linarith
    have hB : eC ≤ e := by rw [he, ← hbe]; exact hemono _ hγ α hα hA
    have hC1 : αC = 1 := by
      by_contra hne
      have hlt1 : αC < 1 := lt_of_le_of_ne hC.mem_alpha.2 hne
      have h2 := hβ2 hlt1
      have h3 := hβmono _ hγ α hα hA
      have hz : β (αC * min (eta π p σ lam eC) 1) = 0 := by linarith
      rcases lt_or_eq_of_le hA with hlt | heq
      · have := hU _ hγ α hα hlt hz; linarith
      · have heCe : eC = e := by rw [he, heq, hbe]
        have hmin : min (eta π p σ lam eC) 1 = eta π p σ lam e := by
          rw [heCe]; exact min_eq_left (le_trans hηe_le hα.2)
        rw [hmin] at heq
        have : αC * eta π p σ lam e < α := by
          calc αC * eta π p σ lam e < 1 * eta π p σ lam e :=
                mul_lt_mul_of_pos_right hlt1 hηe_pos
            _ = eta π p σ lam e := one_mul _
            _ ≤ α := hηe_le
        linarith
    refine ⟨hC1, hC.effort, hC.bayes, hB, fun hlt hepos => ?_⟩
    rcases lt_or_eq_of_le hB with h' | h'
    · exact h'
    · exfalso
      have hηlt : eta π p σ lam e < α := by unfold eta; rw [div_lt_iff₀ hden]; linarith
      have hmin : min (eta π p σ lam eC) 1 = eta π p σ lam e := by
        rw [h']; exact min_eq_left (le_trans hηlt.le hα.2)
      rw [hC1, one_mul, hmin] at he
      have hγI : eta π p σ lam e ∈ Icc (0:ℝ) 1 := ⟨hηe_pos.le, le_trans hηlt.le hα.2⟩
      have b1 := br_of_effort hE hγI hσI
      rw [← he, h'] at b1
      exact br_deriv_contra b1 hb hepos (mul_lt_mul_of_pos_right hηlt hg).ne
        (hdiff.differentiableAt (Ioi_mem_nhds hepos))
  · -- Part 2
    intro hl1 hl2 eC αC QC hC
    have hαden_nn : 0 ≤ α * (1 - p * π σ 0 - (1 - p) * π σ e) := mul_nonneg hα.1 hden.le
    have hl0 : p * π σ 0 < lam := by linarith
    obtain ⟨heC, he, hγ, hη, hβ1, hβ2⟩ := comp eC αC QC hC hl0
    have hηe : α < eta π p σ lam e := by unfold eta; rw [lt_div_iff₀ hden]; linarith
    have hηe1 : eta π p σ lam e < 1 := by unfold eta; rw [div_lt_one hden]; linarith
    have hα1 : α < 1 := lt_trans hηe hηe1
    have hβα := hαlt hα1
    have hγα : αC * min (eta π p σ lam eC) 1 = α := by
      rcases lt_trichotomy (αC * min (eta π p σ lam eC) 1) α with hlt | heq | hgt
      · exfalso
        have hαp : 0 < α := lt_of_le_of_lt hγ.1 hlt
        have hz : β α = 0 := le_antisymm hβα (hαpos hαp)
        have hpos : 0 < β (αC * min (eta π p σ lam eC) 1) := by
          by_contra hh; push Not at hh
          have h3 := hβmono _ hγ α hα hlt.le
          have hz' : β (αC * min (eta π p σ lam eC) 1) = 0 := by linarith
          have := hU _ hγ α hα hlt hz'; linarith
        have hC1 : αC = 1 := by
          by_contra hne
          have := hβ2 (lt_of_le_of_ne hC.mem_alpha.2 hne); linarith
        have hpx : π σ e ≤ π σ eC := by
          rw [he, ← hbe]; exact hpanti _ hγ α hα hlt.le
        have hcmp := hηcmp eC heC hpx hl0
        have : eta π p σ lam e ≤ min (eta π p σ lam eC) 1 := le_min hcmp hηe1.le
        rw [hC1, one_mul] at hlt
        linarith
      · exact heq
      · exfalso
        have hαC : 0 < αC := by
          by_contra h; push Not at h
          have : αC = 0 := le_antisymm h hC.mem_alpha.1
          rw [this, zero_mul] at hgt; linarith [hα.1]
        have h1 := hβ1 hαC
        have h3 := hβmono α hα _ hγ hgt.le
        have hz : β α = 0 := by linarith
        have := hU α hα _ hγ hgt hz; linarith
    have heCe : eC = e := by rw [he, hγα, hbe]
    have hmin : min (eta π p σ lam eC) 1 = eta π p σ lam e := by
      rw [heCe]; exact min_eq_left hηe1.le
    refine ⟨?_, hQeq eC αC QC hC heCe, heCe⟩
    rw [hmin] at hγα
    exact eq_div_of_mul_eq (ne_of_gt (lt_of_le_of_lt hα.1 hηe)) hγα
  · -- Part 3
    intro hl eC αC QC hC
    have hl0 : p * π σ 0 < lam := by linarith
    obtain ⟨heC, he, hγ, hη, hβ1, hβ2⟩ := comp eC αC QC hC hl0
    have hA : αC * min (eta π p σ lam eC) 1 ≤ α := by
      by_contra hcon; push Not at hcon
      have hαC : 0 < αC := by
        by_contra h; push Not at h
        have : αC = 0 := le_antisymm h hC.mem_alpha.1
        rw [this, zero_mul] at hcon; linarith [hα.1]
      have h1 := hβ1 hαC
      have hα1 : α < 1 := lt_of_lt_of_le hcon hγ.2
      have h2 := hαlt hα1
      have h3 := hβmono α hα _ hγ hcon.le
      have hz : β α = 0 := by linarith
      have := hU α hα _ hγ hcon hz; linarith
    have hpx : π σ e ≤ π σ eC := by rw [he, ← hbe]; exact hpanti _ hγ α hα hA
    have hη1 : 1 ≤ eta π p σ lam eC := by
      unfold eta; rw [le_div_iff₀ (hden' eC heC)]
      nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hpx)]
    have hmin : min (eta π p σ lam eC) 1 = 1 := min_eq_right hη1
    rw [hmin, mul_one] at hA hγ he hβ1 hβ2
    have hαCα : αC = α := by
      rcases lt_or_eq_of_le hA with hlt | heq
      · exfalso
        have hαp : 0 < α := lt_of_le_of_lt hC.mem_alpha.1 hlt
        have h1 := hαpos hαp
        have h2 := hβ2 (lt_of_lt_of_le hlt hα.2)
        have h3 := hβmono αC hγ α hα hlt.le
        have hz : β αC = 0 := by linarith
        have := hU αC hγ α hα hlt hz; linarith
      · exact heq
    have heCe : eC = e := by rw [he, hαCα, hbe]
    exact ⟨heCe, hαCα, hQeq eC αC QC hC heCe⟩
