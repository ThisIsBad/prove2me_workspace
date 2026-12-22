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

theorem solution (P : Params) (hP : P.Standing) (hk : NoKnifeEdge P)
    (hfull : ∃ σ₀ : Plan × Plan, IsSPE P true σ₀ ∧ σ₀.1.ex = .adx1 ∧ σ₀.2.ex = .adx1)
    (σ : Plan × Plan) (hσ : IsSPE P true σ) (hone : σ.1.ex = .adx1 ∨ σ.2.ex = .adx1) :
    σ.1.ex = .adx1 ∧ σ.2.ex = .adx1 := by
  obtain ⟨σ₀, h0, h1, h2⟩ := hfull
  exact ads_lemma3 P hk (ads_full_conds P σ₀ h0 h1 h2) σ hσ hone
