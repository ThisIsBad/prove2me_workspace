import Mathlib
import Definitions.Def_StrategicObfuscation_IsDetection
import Definitions.Def_StrategicObfuscation_IsEffort
import Definitions.Def_StrategicObfuscation_IsEquilibrium
import Definitions.Def_StrategicObfuscation_sponsorPayoff
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffBad
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffGood
import Definitions.Def_StrategicObfuscation_Supplement_IsCommitmentOptimal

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

open Fa13Aux

theorem solution {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (p * V ≤ c →
      IsCommitmentOptimal π V c p E σ 0 ∧ IsEquilibrium π V c p E σ 0 0 p) ∧
    ((p * V < c ∧ σ < 1) ∨ (p * V ≤ c ∧ ∀ a ∈ Ioc (0 : ℝ) 1, 0 < E a σ) →
      (∀ αC : ℝ, IsCommitmentOptimal π V c p E σ αC → αC = 0) ∧
      (∀ e αbar Q : ℝ, IsEquilibrium π V c p E σ e αbar Q → αbar = 0)) ∧
    (c < p * V → σ < 1 →
      ∀ e αbar Q : ℝ, IsEquilibrium π V c p E σ e αbar Q → αbar < 1 →
      ∀ αC : ℝ, IsCommitmentOptimal π V c p E σ αC → αC < αbar) ∧
    (c < p * V →
      ∀ e αbar Q : ℝ, IsEquilibrium π V c p E σ e αbar Q → αbar = 1 →
      ∀ αC : ℝ, IsCommitmentOptimal π V c p E σ αC → αC ≤ αbar) := by
  have hE0 := effort_zero hE hσ
  have hpi0 := pi_le_one hπ hσ (le_refl (0:ℝ))
  have hpi0n := pi_nonneg hπ hσ (le_refl (0:ℝ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpV
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, fun a ha => ?_⟩, ?_⟩
    · unfold sponsorPayoff
      have hb := br_of_effort hE ha hσ
      have hle := pi_le_pi0 hπ hσ hb.1
      have hbeta : p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ (E a σ)) * c ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg (sub_nonneg.2 hle) hc.le),
          mul_nonneg (sub_nonneg.2 hpi0) (sub_nonneg.2 hpV)]
      nlinarith [mul_nonneg ha.1 (neg_nonneg.2 hbeta)]
    · exact { effort := hE0.symm, mem_alpha := ⟨le_rfl, zero_le_one⟩, mem_belief := ⟨hp0, hp1⟩,
              bayes := by ring,
              optimal := fun a ha => by nlinarith [mul_nonneg ha.1 (sub_nonneg.2 hpV)] }
  · intro hyp
    have hneg : ∀ a ∈ Ioc (0:ℝ) 1,
        p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ (E a σ)) * c < 0 := by
      intro a ha
      have hb := br_of_effort hE ⟨ha.1.le, ha.2⟩ hσ
      have hle := pi_le_pi0 hπ hσ hb.1
      rcases hyp with ⟨hpV, hσ1⟩ | ⟨hpV, hpos⟩
      · have h1 := pi0_lt_one hπ hσ hσ1
        nlinarith [mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg (sub_nonneg.2 hle) hc.le),
          mul_pos (sub_pos.2 h1) (sub_pos.2 hpV)]
      · have hp1' : p < 1 := by
          by_contra hcon; push Not at hcon
          nlinarith [mul_nonneg (sub_nonneg.2 hcon) (by linarith : (0:ℝ) ≤ V)]
        have hlt : π σ (E a σ) < π σ 0 := by
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · have := br_zero_bound hb
            rw [h] at this; simp at this; linarith [hpos a ha]
        nlinarith [mul_pos (sub_pos.2 hp1') (mul_pos (sub_pos.2 hlt) hc),
          mul_nonneg (sub_nonneg.2 hpi0) (sub_nonneg.2 hpV)]
    refine ⟨fun αC hC => ?_, fun e αbar Q h => ?_⟩
    · by_contra hne
      have hpos : 0 < αC := lt_of_le_of_ne hC.1.1 (Ne.symm hne)
      have h0 := hC.2 0 ⟨le_rfl, zero_le_one⟩
      unfold sponsorPayoff at h0
      have := hneg αC ⟨hpos, hC.1.2⟩
      nlinarith [mul_pos hpos (neg_pos.2 this)]
    · by_contra hne
      have hpos : 0 < αbar := lt_of_le_of_ne h.mem_alpha.1 (Ne.symm hne)
      have hb := br_of_eq hE hσ h
      have i1 := eq_beta_pos h (den_nonneg hπ hσ hb.1 hp0 hp1) hpos
      have := hneg αbar ⟨hpos, h.mem_alpha.2⟩
      rw [← h.effort] at this
      linarith
  · intro hpV hσ1 e αbar Q h hlt1 αC hC
    have hpi1 := pi0_lt_one hπ hσ hσ1
    have hb := br_of_eq hE hσ h
    have hden := den_nonneg hπ hσ hb.1 hp0 hp1
    have i2 := eq_beta_neg h hden hlt1
    have hp1' : p < 1 := by
      by_contra hcon
      have : p = 1 := le_antisymm hp1 (not_lt.1 hcon)
      subst this
      nlinarith [mul_pos (sub_pos.2 hpi1) (sub_pos.2 hcV)]
    have hαpos : 0 < αbar := by
      by_contra hcon
      have h0 : αbar = 0 := le_antisymm (not_lt.1 hcon) h.mem_alpha.1
      have he0 : e = 0 := by rw [h.effort, h0, hE0]
      rw [he0] at i2
      nlinarith [mul_pos (sub_pos.2 hpi1) (sub_pos.2 hpV)]
    have i1 := eq_beta_pos h hden hαpos
    have hlt : π σ e < π σ 0 := by
      by_contra hcon; push Not at hcon
      nlinarith [mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg (sub_nonneg.2 hcon) hc.le),
        mul_pos (sub_pos.2 hpi1) (sub_pos.2 hpV)]
    have hepos : 0 < e := by
      rcases lt_or_eq_of_le hb.1 with h' | h'
      · exact h'
      · rw [← h'] at hlt; exact absurd hlt (lt_irrefl _)
    by_contra hcon
    push Not at hcon
    have hbC := br_of_effort hE hC.1 hσ
    have hcrC : π σ (E αC σ) ≤ π σ e := by
      rcases lt_or_eq_of_le hcon with h' | h'
      · exact br_cross hb hbC (mul_lt_mul_of_pos_right h' hg)
      · rw [← h', ← h.effort]
    obtain ⟨a, ha0, ha1, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ αbar / 2 ∧ a * (2 * g) ≤ e := by
      refine ⟨min (αbar / 2) (e / (2 * g)), lt_min (by linarith) (div_pos hepos (by linarith)),
        min_le_left _ _, ?_⟩
      have := min_le_right (αbar / 2) (e / (2 * g))
      exact (le_div_iff₀ (by linarith)).1 this
    have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha0.le, by linarith [h.mem_alpha.2]⟩
    have hba := br_of_effort hE haI hσ
    have hopt := hC.2 a haI
    unfold sponsorPayoff at hopt
    have hβC : p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ (E αC σ)) * c ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg (sub_nonneg.2 hcrC) hc.le)]
    have hβa : p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ (E a σ)) * c ≤ 0 := by
      have := mul_nonneg hC.1.1 (neg_nonneg.2 hβC)
      by_contra hh; push Not at hh
      nlinarith [mul_pos ha0 hh]
    have hpa : π σ (E a σ) ≤ π σ e := by
      by_contra hh; push Not at hh
      nlinarith [mul_pos (sub_pos.2 hp1') (mul_pos (sub_pos.2 hh) hc)]
    have z1 := br_zero_bound hba
    have hpa0 := pi_nonneg hπ hσ hba.1
    have z2 := hb.2 (E a σ) hba.1
    have z3 : E a σ ≤ a * g := by
      nlinarith [mul_nonneg (mul_nonneg ha0.le hg.le) hpa0,
        mul_nonneg (mul_nonneg ha0.le hg.le) (sub_nonneg.2 hpi0)]
    have z4 : e ≤ E a σ := by
      nlinarith [mul_nonneg (mul_nonneg h.mem_alpha.1 hg.le) (sub_nonneg.2 hpa)]
    linarith
  · intro _ e αbar Q _ h1 αC hC
    rw [h1]; exact hC.1.2
