import Mathlib
import Definitions.Def_AdDataSharing_Base_Model

open AdDataSharing.Base

/-- An equilibrium with both advertisers on ADX1 forces both no-deviation conditions. -/
lemma ads_full_conds (P : Params) (σ : Plan × Plan) (hσ : IsSPE P true σ)
    (h1 : σ.1.ex = .adx1) (h2 : σ.2.ex = .adx1) : NoLeaveSnipe P ∧ NoLeave P := by
  obtain ⟨⟨e1, s1⟩, ⟨e2, s2⟩⟩ := σ
  simp only at h1 h2
  subst h1 h2
  obtain ⟨ho, hd, -⟩ := hσ
  have ho1 := (ho rfl).1 ⟨.adx1, true⟩ rfl
  have hd1 := hd .adx2
  unfold NoLeaveSnipe NoLeave
  cases s1 <;> simp [payoff, payoffOpen] at ho1 hd1 <;> constructor <;> nlinarith

/-- An equilibrium with exactly one advertiser on ADX1 needs a weakly profitable deviation. -/
lemma ads_asym (P : Params) (p q : Plan) (hs : SnipeOptimal P q)
    (hd : payoff P true ⟨.adx1, q.snipe⟩ p ≤ payoff P true q p)
    (h1 : p.ex = .adx1) (h2 : q.ex = .adx2) (hk : NoKnifeEdge P) :
    ¬ (NoLeaveSnipe P ∧ NoLeave P) := by
  obtain ⟨e1, s1⟩ := p
  obtain ⟨e2, s2⟩ := q
  simp only at h1 h2
  subst h1 h2
  rintro ⟨a, b⟩
  have a' := lt_of_le_of_ne a hk.2
  have b' := lt_of_le_of_ne b hk.1
  cases s2 <;> simp [payoff, payoffOpen] at hd <;> nlinarith

lemma ads_lemma3 (P : Params) (hk : NoKnifeEdge P) (hc : NoLeaveSnipe P ∧ NoLeave P)
    (σ : Plan × Plan) (hσ : IsSPE P true σ) (hone : σ.1.ex = .adx1 ∨ σ.2.ex = .adx1) :
    σ.1.ex = .adx1 ∧ σ.2.ex = .adx1 := by
  obtain ⟨ho, hd1, hd2⟩ := hσ
  rcases h1 : σ.1.ex with _ | _ <;> rcases h2 : σ.2.ex with _ | _
  · exact ⟨rfl, rfl⟩
  · exact absurd hc (ads_asym P σ.1 σ.2 (ho rfl).2 (hd2 _) h1 h2 hk)
  · exact absurd hc (ads_asym P σ.2 σ.1 (ho rfl).1 (hd1 _) h2 h1 hk)
  · simp [h1, h2] at hone

/-- When ADX1 is closed, both advertisers share data with ADX1 in every equilibrium. -/
lemma ads_closed (P : Params) (hP : P.Standing) (σ : Plan × Plan) (hσ : IsSPE P false σ) :
    σ.1.ex = .adx1 ∧ σ.2.ex = .adx1 := by
  obtain ⟨-, hd1, hd2⟩ := hσ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hP
  obtain ⟨⟨e1, s1⟩, ⟨e2, s2⟩⟩ := σ
  have a := hd1 .adx1
  have b := hd2 .adx1
  have k1 : 0 < (P.η₂ - P.η₁) * (P.C - P.w) := mul_pos (by linarith) (by linarith)
  have k2 : 0 < P.η₁ * (P.C - P.w) := mul_pos (by linarith) (by linarith)
  cases e1 <;> cases e2 <;> simp [payoff, payoffClosed, lookAlike] at a b ⊢ <;> nlinarith

lemma ads_closed_spe (P : Params) (hP : P.Standing) :
    IsSPE P false (⟨.adx1, false⟩, ⟨.adx1, false⟩) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hP
  have k1 : 0 < (P.η₂ - P.η₁) * (P.C - P.w) := mul_pos (by linarith) (by linarith)
  refine ⟨by simp, ?_, ?_⟩ <;> intro e <;> cases e <;>
    simp [payoff, payoffClosed, lookAlike] <;> nlinarith

instance ads_finite : Finite Plan := by
  refine Finite.of_injective (fun p : Plan => (decide (p.ex = .adx1), p.snipe)) ?_
  rintro ⟨e1, s1⟩ ⟨e2, s2⟩ h
  cases e1 <;> cases e2 <;> simp_all

/-- Any subgame with an equilibrium has one surviving Assumption 1. -/
lemma ads_selected (P : Params) (b : Bool) (h : ∃ σ, IsSPE P b σ) : ∃ σ, IsSelected P b σ := by
  obtain ⟨σ, h1, h2⟩ := Set.exists_max_image {σ | IsSPE P b σ}
    (fun σ => payoff P b σ.1 σ.2 + payoff P b σ.2 σ.1) (Set.toFinite _) h
  refine ⟨σ, h1, ?_⟩
  rintro ⟨σ', h3, h4, h5⟩
  have := h2 σ' h3
  linarith

lemma ads_flag (P : Params) : ∃ s : Bool, ∀ e, SnipeOptimal P ⟨e, s⟩ := by
  by_cases h : payoffOpen P ⟨.adx2, false⟩ ⟨.adx1, false⟩ ≤
      payoffOpen P ⟨.adx2, true⟩ ⟨.adx1, false⟩
  · refine ⟨true, ?_⟩
    rintro e ⟨r, t⟩ hr
    simp only at hr
    subst hr
    simpa [payoffOpen] using h
  · refine ⟨false, ?_⟩
    rintro e ⟨r, t⟩ hr
    simp only at hr
    subst hr
    simpa [payoffOpen] using (not_le.mp h).le

lemma ads_open_spe (P : Params) (hP : P.Standing) : ∃ σ, IsSPE P true σ := by
  obtain ⟨s, hs⟩ := ads_flag P
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hP
  have k2 : 0 < P.η₁ * (P.C - P.w) := mul_pos (by linarith) (by linarith)
  by_cases hF : payoffOpen P ⟨.adx2, s⟩ ⟨.adx1, s⟩ ≤ payoffOpen P ⟨.adx1, s⟩ ⟨.adx1, s⟩
  · refine ⟨(⟨.adx1, s⟩, ⟨.adx1, s⟩), fun _ => ⟨hs _, hs _⟩, ?_, ?_⟩ <;> intro e <;> cases e <;>
      simpa [payoff] using hF
  · have hF := (not_le.mp hF).le
    by_cases hG : payoffOpen P ⟨.adx2, s⟩ ⟨.adx2, s⟩ ≤ payoffOpen P ⟨.adx1, s⟩ ⟨.adx2, s⟩
    · refine ⟨(⟨.adx1, s⟩, ⟨.adx2, s⟩), fun _ => ⟨hs _, hs _⟩, ?_, ?_⟩ <;> intro e <;> cases e <;>
        first | simpa [payoff] using hF | simpa [payoff] using hG
    · have hG := (not_le.mp hG).le
      refine ⟨(⟨.adx2, s⟩, ⟨.adx2, s⟩), fun _ => ⟨hs _, hs _⟩, ?_, ?_⟩ <;> intro e <;> cases e <;>
        simpa [payoff] using hG

/-- Full cross-targeting is an equilibrium when both conditions hold. -/
lemma ads_full_spe (P : Params) (hc : NoLeaveSnipe P ∧ NoLeave P) :
    ∃ s : Bool, IsSPE P true (⟨.adx1, s⟩, ⟨.adx1, s⟩) := by
  obtain ⟨s, hs⟩ := ads_flag P
  obtain ⟨a, b⟩ := hc
  unfold NoLeaveSnipe at a
  unfold NoLeave at b
  have hF : payoffOpen P ⟨.adx2, s⟩ ⟨.adx1, s⟩ ≤ payoffOpen P ⟨.adx1, s⟩ ⟨.adx1, s⟩ := by
    cases s <;> simp [payoffOpen] <;> nlinarith
  refine ⟨s, fun _ => ⟨hs _, hs _⟩, ?_, ?_⟩ <;> intro e <;> cases e <;>
    simpa [payoff] using hF

/-- Off the knife edge, the selected open-ADX1 continuation is full cross-targeting. -/
lemma ads_open_full (P : Params) (hP : P.Standing) (hk : NoKnifeEdge P)
    (hc : NoLeaveSnipe P ∧ NoLeave P) (σ : Plan × Plan) (hσ : IsSelected P true σ) :
    σ.1.ex = .adx1 ∧ σ.2.ex = .adx1 := by
  by_cases hone : σ.1.ex = .adx1 ∨ σ.2.ex = .adx1
  · exact ads_lemma3 P hk hc σ hσ.1 hone
  · exfalso
    obtain ⟨s, hs⟩ := ads_full_spe P hc
    apply hσ.2
    refine ⟨_, hs, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hP
    have k2 : 0 < P.η₁ * (P.C - P.w) := mul_pos (by linarith) (by linarith)
    have b := hc.2
    unfold NoLeave at b
    obtain ⟨⟨e1, s1⟩, ⟨e2, s2⟩⟩ := σ
    cases e1 <;> cases e2 <;> simp at hone
    constructor <;> simp [payoff, payoffOpen] <;> nlinarith

lemma ads_rev_closed (P : Params) (σ : Plan × Plan) (h1 : σ.1.ex = .adx1) (h2 : σ.2.ex = .adx1) :
    revenue P false σ = P.φ * P.w * (2 * (1 - P.α + P.η₂)) := by
  simp [revenue, adsOnADX1, h1, h2]

lemma ads_rev_full (P : Params) (σ : Plan × Plan) (h1 : σ.1.ex = .adx1) (h2 : σ.2.ex = .adx1) :
    revenue P true σ = P.φ * P.w * (2 * (1 + P.η₂)) := by
  simp [revenue, adsOnADX1, h1, h2]

/-- An open ADX1 that earns at least the closed revenue has both advertisers. -/
lemma ads_rev_open (P : Params) (hP : P.Standing) (σ : Plan × Plan)
    (h : P.φ * P.w * (2 * (1 - P.α + P.η₂)) ≤ revenue P true σ) :
    σ.1.ex = .adx1 ∧ σ.2.ex = .adx1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hP
  have hpos : 0 < P.φ * P.w := mul_pos h7 h3
  have h := le_of_mul_le_mul_left h hpos
  obtain ⟨⟨e1, s1⟩, ⟨e2, s2⟩⟩ := σ
  cases e1 <;> cases e2 <;> cases s1 <;> cases s2 <;> simp [adsOnADX1] at h ⊢ <;> linarith

theorem solution (P : Params) (hP : P.Standing) :
    (∃ x : Outcome, IsEquilibrium P x) ∧
      ∀ x : Outcome, IsEquilibrium P x →
        (x.isOpen = true → NoLeaveSnipe P ∧ NoLeave P) ∧
        (NoLeaveSnipe P ∧ NoLeave P → NoKnifeEdge P → x.isOpen = true) ∧
        x.path.1.ex = .adx1 ∧ x.path.2.ex = .adx1 ∧
        lookAlike P x.path.1 x.path.2 = P.η₂ := by
  constructor
  · obtain ⟨a, ha⟩ := ads_selected P true (ads_open_spe P hP)
    obtain ⟨b, hb⟩ := ads_selected P false ⟨_, ads_closed_spe P hP⟩
    rcases le_total (revenue P false b) (revenue P true a) with h | h
    · exact ⟨⟨true, a, b⟩, ha, hb, le_refl _, h⟩
    · exact ⟨⟨false, a, b⟩, ha, hb, h, le_refl _⟩
  · rintro ⟨o, a, b⟩ ⟨ha, hb, hr1, hr2⟩
    simp only at ha hb hr1 hr2
    obtain ⟨b1, b2⟩ := ads_closed P hP b hb.1
    have hrb := ads_rev_closed P b b1 b2
    cases o
    · refine ⟨by simp, ?_, b1, b2, ?_⟩
      · intro hc hk
        exfalso
        obtain ⟨a1, a2⟩ := ads_open_full P hP hk hc a ha
        have hra := ads_rev_full P a a1 a2
        change revenue P true a ≤ revenue P false b at hr1
        rw [hra, hrb] at hr1
        have h := le_of_mul_le_mul_left hr1 (mul_pos hP.2.2.2.2.2.2.1 hP.2.2.1)
        have := hP.1
        linarith
      · change lookAlike P b.1 b.2 = _
        simp [lookAlike, b1, b2]
    · change revenue P false b ≤ revenue P true a at hr2
      rw [hrb] at hr2
      obtain ⟨a1, a2⟩ := ads_rev_open P hP a hr2
      refine ⟨fun _ => ads_full_conds P a ha.1 a1 a2, fun _ _ => rfl, a1, a2, ?_⟩
      change lookAlike P a.1 a.2 = _
      simp [lookAlike, a1, a2]
