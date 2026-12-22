import Mathlib
import Definitions.Def_DelegatedContracting_Procurement

set_option linter.all false
open MeasureTheory ProbabilityTheory DelegatedContracting

namespace DC1

/-- countable sets of reals -/
structure CS : Type where
  s : Set ℝ
  hc : s.Countable

def Big (A : Set CS) : Prop := ∃ D : Set ℝ, D.Countable ∧ ∀ x : CS, D ⊆ x.s → x ∈ A

theorem Big.not_compl {A : Set CS} (h : Big A) : ¬ Big Aᶜ := by
  rintro ⟨D', hD', h'⟩
  obtain ⟨D, hD, h⟩ := h
  exact h' ⟨_, hD.union hD'⟩ Set.subset_union_right (h ⟨_, hD.union hD'⟩ Set.subset_union_left)

theorem Big.mono {A B : Set CS} (h : Big A) (hAB : A ⊆ B) : Big B := by
  obtain ⟨D, hD, h⟩ := h
  exact ⟨D, hD, fun x hx => hAB (h x hx)⟩

theorem Big.iInter {A : ℕ → Set CS} (h : ∀ n, Big (A n)) : Big (⋂ n, A n) := by
  choose D hD h using h
  refine ⟨⋃ n, D n, Set.countable_iUnion hD, fun x hx => Set.mem_iInter.2 fun n => ?_⟩
  exact h n x ((Set.subset_iUnion D n).trans hx)

instance ms : MeasurableSpace CS where
  MeasurableSet' A := Big A ∨ Big Aᶜ
  measurableSet_empty := Or.inr ⟨∅, Set.countable_empty, by simp⟩
  measurableSet_compl A h := by
    rcases h with h | h
    · right; rwa [compl_compl]
    · left; exact h
  measurableSet_iUnion A h := by
    by_cases h2 : ∃ n, Big (A n)
    · obtain ⟨n, hn⟩ := h2
      exact Or.inl (hn.mono (Set.subset_iUnion A n))
    · push Not at h2
      right
      rw [Set.compl_iUnion]
      exact Big.iInter fun n => (h n).resolve_left (h2 n)

theorem ms_iff {A : Set CS} : MeasurableSet A ↔ Big A ∨ Big Aᶜ := Iff.rfl

open Classical in
noncomputable def m01 : Measure CS :=
  Measure.ofMeasurable (fun A _ => if Big A then 1 else 0)
    (by
      have : ¬ Big (∅ : Set CS) := by
        rintro ⟨D, hD, h⟩; exact h ⟨D, hD⟩ subset_rfl
      simp [this])
    (by
      intro A hA hd
      by_cases h : ∃ n, Big (A n)
      · obtain ⟨n, hn⟩ := h
        rw [if_pos (hn.mono (Set.subset_iUnion A n)), tsum_eq_single n, if_pos hn]
        intro m hm
        rw [if_neg]
        intro hm2
        exact hn.not_compl (hm2.mono (Set.subset_compl_iff_disjoint_right.2 (hd hm)))
      · push Not at h
        rw [if_neg]
        · simp [h]
        · intro h2
          refine h2.not_compl ?_
          rw [Set.compl_iUnion]
          exact Big.iInter fun n => ((ms_iff.1 (hA n)).resolve_left (h n)))

theorem m01_apply {A : Set CS} (hA : MeasurableSet A) [Decidable (Big A)] :
    m01 A = if Big A then 1 else 0 := by
  rw [m01, Measure.ofMeasurable_apply A hA]; congr

instance : IsProbabilityMeasure m01 := ⟨by
  classical
  rw [m01_apply MeasurableSet.univ, if_pos]
  exact ⟨∅, Set.countable_empty, by simp⟩⟩

theorem ae_big {p : CS → Prop} (h : Big {C | p C}) : ∀ᵐ C ∂m01, p C := by
  classical
  have hm : MeasurableSet {C | p C} := Or.inl h
  show m01 {C | p C}ᶜ = 0
  rw [m01_apply hm.compl, if_neg h.not_compl]

/-- measurable functions are a.e. constant -/
theorem ae_const (m : CS → ℝ × ℝ) (hm : Measurable m) : ∃ z, ∀ᵐ x ∂m01, m x = z := by
  have h := Filter.exists_eventuallyEq_const_of_forall_separating (l := ae m01) (f := m)
    (p := MeasurableSet) (fun U hU => by
      rcases ms_iff.1 (hm hU) with h | h
      · exact Or.inl (ae_big h)
      · exact Or.inr (ae_big h))
  exact h

open Classical in
noncomputable def c (x : CS) (q : ℝ) : ℝ := if q ∈ x.s ∧ q ≠ 0 then 2 else 0

theorem c_nonneg (x : CS) (q : ℝ) : 0 ≤ c x q := by unfold c; split_ifs <;> norm_num
theorem c_zero (x : CS) : c x 0 = 0 := by simp [c]

theorem mech {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) {m : CS → ℝ × ℝ}
    (hm : IsScreeningMechanism m01 c m) :
    ∫ s, (b * (m s).1 - (m s).2) ∂m01 ≤ 0 ∧
    (0 ≤ ∫ s, (b * (m s).1 - (m s).2) ∂m01 → ∀ᵐ x ∂m01, m x = (0, 0)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  obtain ⟨⟨q, t⟩, hz⟩ := ae_const m h1
  have hi : ∫ s, (b * (m s).1 - (m s).2) ∂m01 = b * q - t := by
    have : (fun s => b * (m s).1 - (m s).2) =ᵐ[m01] fun _ => b * q - t := by
      filter_upwards [hz] with s hs; rw [hs]
    rw [integral_congr_ae this]; simp
  obtain ⟨x, hx, hxq⟩ := (hz.and (ae_big (p := fun x => q ∈ x.s)
    ⟨{q}, Set.countable_singleton q, fun x hx => hx rfl⟩)).exists
  have h2' := h2 x
  have h4' := h4 x
  rw [hx] at h2' h4'
  simp only [Set.mem_Icc] at h2' h4'
  rw [hi]
  by_cases hq : q = 0
  · subst hq
    rw [c_zero] at h4'
    refine ⟨by linarith, fun h => ?_⟩
    have : t = 0 := by linarith
    subst this; exact hz
  · have : c x q = 2 := by simp [c, hxq, hq]
    rw [this] at h4'
    have : b * q ≤ 1 := by nlinarith [hb.1, hb.2]
    exact ⟨by linarith, fun h => absurd h (by linarith)⟩

def z0 : ℝ → CS → ℝ × ℝ := fun _ _ => (0, 0)

theorem z0_mech : IsScreeningMechanism m01 c (fun _ => (0, 0)) :=
  ⟨measurable_const, fun _ => by simp, fun _ _ => le_rfl, fun s => by simp [c_zero],
    integrable_const _⟩

theorem z0_sol {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : IsScreeningSolution m01 c b (fun _ => (0, 0)) :=
  ⟨z0_mech, fun m' h => by simpa using (mech hb h).1⟩

theorem uniq : ScreeningUniqueBounded m01 c := by
  intro b hb
  refine ⟨⟨_, z0_sol hb, 0, by simp⟩, ?_⟩
  have key : ∀ m, IsScreeningSolution m01 c b m → m =ᵐ[m01] fun _ => (0, 0) := by
    intro m hm
    refine (mech hb hm.1).2 ?_
    simpa using hm.2 _ z0_mech
  intro m m' h h'
  exact (key m h).trans (key m' h').symm

noncomputable abbrev νb : Measure unitInterval := volume

theorem cdf_vol {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : DelegatedContracting.cdf νb x = x := by
  unfold DelegatedContracting.cdf
  have : {θ : unitInterval | (θ:ℝ) ≤ x} = Set.Iic ⟨x, hx⟩ := by ext; simp [← Subtype.coe_le_coe]
  rw [this, unitInterval.volume_Iic]; simp [hx.1]

theorem mean_pos : 0 < ∫ b : unitInterval, (b:ℝ) ∂νb := by
  have h := integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Set.Icc (0:ℝ) 1)
    measurableSet_Icc (fun x => x)
  have h2 : ∫ b : unitInterval, (b:ℝ) ∂νb = 1 / 2 := by
    refine h.trans ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp [integral_id]
  rw [h2]; norm_num

theorem assum : ProcurementAssumptions νb (fun _ => 1) m01 c (fun b => b / 2) := by
  refine ⟨⟨fun _ _ => zero_le_one, fun x hx => ?_⟩, fun _ _ => one_pos, differentiableOn_const _,
    by fun_prop, fun b hb => ⟨by linarith [hb.1], by linarith [hb.1]⟩,
    ⟨1, by simp, by norm_num⟩, ?_, c_zero, uniq⟩
  · rw [cdf_vol hx]; simp
  · intro a _ b _ h; dsimp only; linarith

abbrev X2 : Type := ℝ × ℝ

noncomputable def lam : Measure X2 := (volume.restrict (Set.Icc (0:ℝ) 1)).map fun q => (q, 0)

theorem mq : Measurable (fun q : ℝ => ((q, 0) : X2)) := measurable_id.prodMk measurable_const

instance : IsProbabilityMeasure lam := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
  exact Measure.isProbabilityMeasure_map mq.aemeasurable

theorem lam_ae (x : CS) : ∀ᵐ z ∂lam, z.1 ∈ Set.Icc (0:ℝ) 1 ∧ z.1 ∉ x.s ∧ z.2 = 0 := by
  have hm : MeasurableSet {z : X2 | z.1 ∈ Set.Icc (0:ℝ) 1 ∧ z.1 ∉ x.s ∧ z.2 = 0} := by
    refine (measurable_fst measurableSet_Icc).inter ((measurable_fst x.hc.measurableSet.compl).inter
      (measurable_snd (measurableSet_singleton 0)))
  rw [lam, ae_map_iff mq.aemeasurable hm]
  have h1 : ∀ᵐ q ∂(volume.restrict (Set.Icc (0:ℝ) 1)), q ∉ x.s :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (x.hc.measure_zero _))
  filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with q h2 h3
  exact ⟨h3, h2, rfl⟩

theorem lam_int (a : ℝ) : Integrable (fun z : X2 => a * z.1 - z.2) lam ∧
    ∫ z, (a * z.1 - z.2) ∂lam = a / 2 := by
  have hms : Measurable (fun z : X2 => a * z.1 - z.2) := by fun_prop
  constructor
  · rw [lam, integrable_map_measure hms.aestronglyMeasurable mq.aemeasurable]
    exact (Continuous.integrableOn_Icc (by unfold Function.comp; fun_prop))
  · rw [lam, integral_map mq.aemeasurable hms.aestronglyMeasurable]
    simp only [sub_zero]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp [integral_id]; ring

def C0 : Menu X2 := Menu.ofSet {z | z.1 ∈ Set.Icc (0:ℝ) 1 ∧ z.2 = 0}

theorem C0_ne : C0 ≠ optOutMenu ((0, 0) : X2) := by
  intro h
  have h1 : ((1, 0) : X2) ∈ Menu.toSet C0 := ⟨by simp, rfl⟩
  rw [h] at h1
  have : ((1, 0) : X2) = (0, 0) := h1
  simp at this

local instance mtop : MeasurableSpace (Menu X2) := ⊤

theorem mtop_meas {β : Type*} [MeasurableSpace β] (f : Menu X2 → β) : Measurable f :=
  fun _ _ => trivial

open Classical in
noncomputable def σf (C : Menu X2) : Measure X2 := if C = C0 then lam else Measure.dirac (0, 0)

noncomputable def σ : Kernel (Menu X2 × CS) X2 :=
  ⟨fun p => σf p.1, Measurable.comp (g := σf) (mtop_meas _) measurable_fst⟩

theorem σ_eq (p : Menu X2 × CS) : σ p = σf p.1 := rfl
theorem σ0 (x : CS) : σ (C0, x) = lam := by
  rw [σ_eq]; simp [σf]
theorem σo (x : CS) : σ (optOutMenu (0, 0), x) = Measure.dirac (0, 0) := by
  rw [σ_eq]; simp [σf, C0_ne.symm]

noncomputable def Q : Profile unitInterval CS X2 :=
  ⟨fun _ => Measure.dirac C0, σ, fun _ _ => Measure.dirac 0⟩

theorem Q_out (θ : unitInterval × CS) : outcomeLaw Q θ = lam := by
  unfold outcomeLaw
  show (Measure.dirac C0).bind (fun C => σ (C, θ.2)) = _
  rw [Measure.dirac_bind (mtop_meas _)]
  exact σ0 _

theorem envκ (b : unitInterval) : (procurementEnv m01 c).κ b = m01 := Kernel.const_apply _ _

theorem Q_val0 (P : Profile unitInterval CS X2) (C : Menu X2) (x : CS) (z : X2)
    (hP : ∀ C x, IsProbabilityMeasure (P.μ C x)) :
    agentValue (procurementEnv m01 c) P C x z = z.2 - c x z.1 := by
  have := hP C x
  show ∫ _, (z.2 - c x z.1) ∂(P.μ C x) = _
  simp

theorem Q_pbe : IsPBE (procurementEnv m01 c) {C0} Q := by
  have hpr : ∀ C x, IsProbabilityMeasure (Q.μ C x) := fun C x => Measure.dirac.isProbabilityMeasure
  have hv0 : ∀ b : unitInterval, delegateValue (procurementEnv m01 c) Q b C0 = b / 2 := by
    intro b
    unfold delegateValue
    rw [envκ]
    have : ∀ x : CS, ∫ z, (procurementEnv m01 c).u₁ z b x ∂(Q.σ₂ (C0, x)) = (b:ℝ) / 2 := by
      intro x
      show ∫ z, ((b:ℝ) * z.1 - z.2) ∂(σ (C0, x)) = _
      rw [σ0]; exact (lam_int _).2
    simp only [this]; simp
  have hvo : ∀ b : unitInterval,
      delegateValue (procurementEnv m01 c) Q b (optOutMenu (0, 0)) = 0 := by
    intro b
    unfold delegateValue
    have : ∀ x : CS, ∫ z, (procurementEnv m01 c).u₁ z b x ∂(Q.σ₂ (optOutMenu (0,0), x)) = 0 := by
      intro x
      show ∫ z, ((b:ℝ) * z.1 - z.2) ∂(σ (optOutMenu (0,0), x)) = _
      rw [σo, integral_dirac]; simp
    simp only [this]; simp
  refine ⟨fun _ => Measure.dirac.isProbabilityMeasure, ⟨fun p => ?_⟩, hpr, ?_, ?_⟩
  · classical
    show IsProbabilityMeasure (σf p.1)
    unfold σf
    split_ifs <;> infer_instance
  · intro C hC x
    refine ⟨fun z _ => ?_, ?_⟩
    · have := hpr C x
      show Integrable (fun _ => z.2 - c x z.1) (Q.μ C x)
      exact integrable_const _
    · simp only [Q_val0 _ _ _ _ hpr]
      rcases hC with h | h
      · have h' : C = optOutMenu (0, 0) := h
        subst h'
        show ∀ᵐ z ∂(σ (optOutMenu (0, 0), x)), _
        rw [σo, ae_dirac_eq]
        simp only [Filter.eventually_pure]
        refine ⟨Or.inl rfl, ?_⟩
        rintro z (h | h)
        · rw [h]; exact le_rfl
        · rw [show z = (0, 0) from h]
      · have h' : C = C0 := h
        subst h'
        show ∀ᵐ z ∂(σ (C0, x)), _
        rw [σ0]
        filter_upwards [lam_ae x] with z hz
        refine ⟨Or.inr ⟨hz.1, hz.2.2⟩, ?_⟩
        have h0 : z.2 - c x z.1 = 0 := by rw [hz.2.2]; simp [c, hz.2.1]
        rw [h0]
        rintro w (h | h)
        · rw [h]; show (0:ℝ) - c x 0 ≤ 0; simp [c_zero]
        · rw [show w.2 = 0 from h.2]; linarith [c_nonneg x w.1]
  · intro b
    refine ⟨?_, ?_⟩
    · intro C hC
      have key : ∀ x, Integrable (fun z => (procurementEnv m01 c).u₁ z b x) (Q.σ₂ (C, x)) := by
        intro x
        show Integrable (fun z : X2 => (b:ℝ) * z.1 - z.2) (σ (C, x))
        rcases hC with h | h
        · have h' : C = optOutMenu (0, 0) := h
          rw [h', σo]; exact integrable_dirac (by simp)
        · have h' : C = C0 := h
          rw [h', σ0]; exact (lam_int _).1
      refine ⟨Filter.Eventually.of_forall key, ?_⟩
      rw [envκ]
      obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ x : CS,
          ∫ z, (procurementEnv m01 c).u₁ z b x ∂(Q.σ₂ (C, x)) = r :=
        ⟨∫ z, (procurementEnv m01 c).u₁ z b ⟨∅, Set.countable_empty⟩
          ∂(Q.σ₂ (C, ⟨∅, Set.countable_empty⟩)), fun x => rfl⟩
      simp only [hr]
      exact integrable_const r
    · show ∀ᵐ C ∂(Measure.dirac C0), _
      rw [ae_dirac_eq]
      simp only [Filter.eventually_pure]
      refine ⟨Or.inr rfl, ?_⟩
      rintro C (h | h)
      · have h' : C = optOutMenu (0, 0) := h
        rw [h', hvo, hv0]; linarith [b.2.1]
      · rw [show C = C0 from h]

theorem Q_pay (θ : unitInterval × CS) :
    ∫ z, principalPayoff (fun b => b / 2) z θ ∂(outcomeLaw Q θ) = (θ.1 : ℝ) / 4 := by
  rw [Q_out]
  show ∫ z : X2, ((θ.1:ℝ) / 2 * z.1 - z.2) ∂lam = _
  rw [(lam_int _).2]; ring

theorem Q_i : Integrable (fun θ : unitInterval × CS => (θ.1 : ℝ) / 4) (νb.prod m01) := by
  refine Integrable.mono' (integrable_const (1:ℝ))
    ((measurable_subtype_coe.comp measurable_fst).div_const _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [θ.1.2.1])]; linarith [θ.1.2.2]

theorem Q_wd : ExpectedPayoffWellDefined (νb.prod m01) Q (principalPayoff (fun b => b / 2)) := by
  refine ⟨Filter.Eventually.of_forall fun θ => ?_, ?_⟩
  · rw [Q_out]; exact (lam_int _).1
  · simp only [Q_pay]; exact Q_i

theorem Q_exp : 0 < expectedPayoff (νb.prod m01) Q (principalPayoff (fun b => b / 2)) := by
  unfold expectedPayoff
  simp only [Q_pay]
  rw [integral_prod _ Q_i]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [integral_div]
  have := mean_pos
  positivity

theorem triv_pay (bHat : ℝ) (P : Profile unitInterval CS X2)
    (hP : IsPBE (procurementEnv m01 c) (intervalDelegation z0 bHat) P) :
    expectedPayoff (νb.prod m01) P (principalPayoff (fun b => b / 2)) = 0 := by
  obtain ⟨h1, h2, h3, hA, hD⟩ := hP
  unfold expectedPayoff
  have key : ∀ θ, ∫ z, principalPayoff (fun b => b / 2) z θ ∂(outcomeLaw P θ) = 0 := by
    intro θ
    have hae : ∀ᵐ z ∂(outcomeLaw P θ), z = ((0, 0) : X2) := by
      show (outcomeLaw P θ) ({(0, 0)} : Set X2)ᶜ = 0
      unfold outcomeLaw
      rw [Measure.bind_apply (measurableSet_singleton _).compl (mtop_meas _).aemeasurable]
      rw [lintegral_eq_zero_iff (mtop_meas _)]
      filter_upwards [(hD θ.1).2] with C hC
      have hav : ∀ z ∈ available (procurementEnv m01 c).o C, z = ((0, 0) : X2) := by
        rintro z (h | h)
        · exact h
        · rcases hC.1 with h' | ⟨b, hb, h'⟩
          · rw [h'] at h; exact h
          · rw [h'] at h
            obtain ⟨s, hs⟩ := h
            exact hs.symm
      have : ∀ᵐ z ∂(P.σ₂ (C, θ.2)), z = ((0, 0) : X2) := by
        filter_upwards [(hA C hC.1 θ.2).2] with z hz
        exact hav z hz.1
      exact this
    have : (fun z => principalPayoff (fun b => b / 2) z θ) =ᵐ[outcomeLaw P θ] fun _ => 0 := by
      filter_upwards [hae] with z hz
      rw [hz]; simp [principalPayoff]
    rw [integral_congr_ae this]; simp
  simp only [key]; simp

end DC1

open DC1 in
theorem solution : ¬ (∀ {S : Type} [MeasurableSpace S] (νb : MeasureTheory.Measure unitInterval)
    [IsProbabilityMeasure νb] (f : ℝ → ℝ) (μ : MeasureTheory.Measure S) [IsProbabilityMeasure μ]
    (c : S → ℝ → ℝ) (v : ℝ → ℝ) (hA : ProcurementAssumptions νb f μ c v)
    (hMHR : AntitoneOn (fun b => (1 - DelegatedContracting.cdf νb b) / f b) (Set.Icc 0 1))
    (sol : ℝ → S → ℝ × ℝ) (hsol : ∀ b ∈ Set.Icc (0 : ℝ) 1, IsScreeningSolution μ c b (sol b)),
    ∃ bHat ∈ Set.Ico (0 : ℝ) 1, PrincipalOptimalRights νb μ c v (intervalDelegation sol bHat)) := by
  intro H
  obtain ⟨bHat, -, P, hP, -, hopt⟩ := H DC1.νb (fun _ => 1) m01 DC1.c (fun b => b / 2) assum
    (by
      intro a ha b hb hab
      dsimp only
      rw [DC1.cdf_vol ha, DC1.cdf_vol hb]; linarith)
    z0 (fun b hb => z0_sol hb)
  have h1 := hopt {C0} Q (by
      intro C hC
      rw [show C = C0 from hC]
      exact ⟨(0, 0), by simp, rfl⟩)
    (by
      intro C hC
      rw [show C = C0 from hC]
      intro z hz
      exact ⟨hz.1, trivial⟩) Q_pbe Q_wd
  have h2 := triv_pay bHat P hP
  have h3 := Q_exp
  rw [h2] at h1
  exact absurd h1 (not_le.2 h3)

