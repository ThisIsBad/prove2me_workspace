import Mathlib
import Definitions.Def_ScalarMultiRisk_StandingAssumptions
import Definitions.Def_ScalarMultiRisk_priceSet
import Definitions.Def_ScalarMultiRisk_NoArbitrage
import Definitions.Def_ScalarMultiRisk_piS
import Definitions.Def_ScalarMultiRisk_riskAcceptance
import Definitions.Def_ScalarMultiRisk_IsConditionalCone
import Definitions.Def_ScalarMultiRisk_InLinftyE
import Definitions.Def_ScalarMultiRisk_priceSetAt
import Definitions.Def_ScalarMultiRisk_phiReal
import Definitions.Def_ScalarMultiRisk_IsScalarRisk
import Definitions.Def_ScalarMultiRisk_IsCoherent
import Definitions.Def_ScalarMultiRisk_payoff
import Definitions.Def_ScalarMultiRisk_phiS
import Definitions.Def_ScalarMultiRisk_Api
import Definitions.Def_ScalarMultiRisk_payoffImage
import Definitions.Def_ScalarMultiRisk_IsEssInf
import Definitions.Def_ScalarMultiRisk_ApiStep
import Definitions.Def_ScalarMultiRisk_AphiStep
import Definitions.Def_ScalarMultiRisk_betaStep
import Definitions.Def_ScalarMultiRisk_priceSetStar
import Definitions.Def_ScalarMultiRisk_TimeConsistent
import Definitions.Def_ScalarMultiRisk_Gamma
import Definitions.Def_ScalarMultiRisk_QStar
import Definitions.Def_ScalarMultiRisk_condExpNonneg
import Definitions.Def_ScalarMultiRisk_IsSupermartingaleE

open MeasureTheory Filter Topology CondConvexRisk.Representation

namespace ScalarMultiRisk.Aux

/-! ### Essential suprema -/

noncomputable def phiX (x : EReal) : ENNReal :=
  (ENNReal.orderIsoIicOneBirational (EReal.exp x) : ENNReal)

lemma phiX_strictMono : StrictMono phiX :=
  (Subtype.strictMono_coe _).comp
    (ENNReal.orderIsoIicOneBirational.strictMono.comp EReal.exp_strictMono)

lemma phiX_le_one (x : EReal) : phiX x ≤ 1 :=
  (ENNReal.orderIsoIicOneBirational (EReal.exp x)).2

lemma phiX_measurable : Measurable phiX :=
  phiX_strictMono.monotone.measurable

lemma ess_countable {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Nonempty ι] (F : ι → Ω → EReal)
    (hF : ∀ i, AEMeasurable (F i) P) :
    ∃ t : ℕ → ι, ∀ i, F i ≤ᵐ[P] fun ω => ⨆ n, F (t n) ω := by
  classical
  set v : (ℕ → ι) → ENNReal := fun t => ∫⁻ ω, phiX (⨆ n, F (t n) ω) ∂P with hv
  have hmeas : ∀ t : ℕ → ι, AEMeasurable (fun ω => ⨆ n, F (t n) ω) P :=
    fun t => AEMeasurable.iSup (fun n => hF (t n))
  have hvle : ∀ t, v t ≤ 1 := by
    intro t
    calc v t ≤ ∫⁻ _ω, 1 ∂P := lintegral_mono (fun ω => phiX_le_one _)
      _ = 1 := by simp
  have hvmono : ∀ t t' : ℕ → ι, (∀ ω, (⨆ n, F (t n) ω) ≤ ⨆ n, F (t' n) ω) → v t ≤ v t' := by
    intro t t' h
    exact lintegral_mono (fun ω => phiX_strictMono.monotone (h ω))
  obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup (S := Set.range v)
    (Set.range_nonempty v) (OrderTop.bddAbove _)
  choose T hT using hu_mem
  let t : ℕ → ι := fun m => T m.unpair.1 m.unpair.2
  have ht_ge : ∀ k ω, (⨆ n, F (T k n) ω) ≤ ⨆ m, F (t m) ω := by
    intro k ω
    refine iSup_le fun n => ?_
    refine le_iSup_of_le (Nat.pair k n) ?_
    simp [t, Nat.unpair_pair]
  have hvt : sSup (Set.range v) ≤ v t := by
    refine le_of_tendsto' hu_tend fun k => ?_
    rw [← hT k]
    exact hvmono _ _ (ht_ge k)
  refine ⟨t, fun i => ?_⟩
  let t' : ℕ → ι := fun n => Nat.casesOn n i t
  have hsup' : ∀ ω, (⨆ n, F (t' n) ω) = F i ω ⊔ ⨆ n, F (t n) ω := by
    intro ω
    rw [← sup_iSup_nat_succ]
    rfl
  have hle : v t' ≤ v t := (le_sSup (Set.mem_range_self t')).trans hvt
  have hae : (fun ω => phiX (⨆ n, F (t n) ω)) =ᵐ[P]
      (fun ω => phiX (⨆ n, F (t' n) ω)) := by
    refine ae_eq_of_ae_le_of_lintegral_le ?_ ?_ ?_ hle
    · refine Eventually.of_forall fun ω => ?_
      refine phiX_strictMono.monotone ?_
      rw [hsup']
      exact le_sup_right
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (hvle t)
    · exact phiX_measurable.comp_aemeasurable (hmeas t')
  filter_upwards [hae] with ω hω
  have h := phiX_strictMono.injective hω
  rw [h, hsup']
  exact le_sup_left

lemma ess_unique {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : ι → Ω → EReal}
    {Z Z' : Ω → EReal} (hZ : IsEssSup P F Z) (hZ' : IsEssSup P F Z') : Z =ᵐ[P] Z' :=
  (hZ.2.2 Z' hZ'.1 hZ'.2.1).antisymm (hZ'.2.2 Z hZ.1 hZ.2.1)

/-- `f` agrees a.e. with an `m'`-measurable extended random variable. -/
def FM {Ω : Type*} (m' : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → EReal) : Prop := ∃ g : Ω → EReal, Measurable[m'] g ∧ f =ᵐ[P] g

lemma FM.aemeasurable {Ω : Type*} {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} (hm : m' ≤ m0) {f : Ω → EReal} (hf : FM m' P f) : AEMeasurable f P := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨g, hg.mono hm le_rfl, h⟩

lemma ess_spec {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ι → Ω → EReal} (hF : ∀ i, AEMeasurable (F i) P) : IsEssSup P F (essSupE P F) := by
  have hex : ∃ Z : Ω → EReal, IsEssSup P F Z := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨fun _ => ⊥, aemeasurable_const, fun i => isEmptyElim i, fun W _ _ =>
        Eventually.of_forall (fun ω => bot_le)⟩
    · obtain ⟨t, ht⟩ := ess_countable P F hF
      refine ⟨fun ω => ⨆ n, F (t n) ω, AEMeasurable.iSup (fun n => hF (t n)), ht,
        fun W _ hFW => ?_⟩
      filter_upwards [ae_all_iff.2 (fun n => hFW (t n))] with ω hω
      exact iSup_le hω
  unfold essSupE
  rw [dif_pos hex]
  exact hex.choose_spec

lemma ess_FM {Ω ι : Type*} {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m' ≤ m0)
    {F : ι → Ω → EReal} (hF : ∀ i, FM m' P (F i)) : FM m' P (essSupE P F) := by
  have hF' : ∀ i, AEMeasurable (F i) P := fun i => (hF i).aemeasurable hm
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ => ⊥, measurable_const, ?_⟩
    have := (ess_spec hF').2.2 (fun _ => ⊥) aemeasurable_const (fun i => isEmptyElim i)
    filter_upwards [this] with ω h using le_bot_iff.1 h
  · obtain ⟨t, ht⟩ := ess_countable P F hF'
    choose g hg hgF using hF
    refine ⟨fun ω => ⨆ n, g (t n) ω, Measurable.iSup (fun n => hg (t n)), ?_⟩
    have h1 : IsEssSup P F (fun ω => ⨆ n, F (t n) ω) := by
      refine ⟨AEMeasurable.iSup (fun n => hF' (t n)), ht, fun W _ hFW => ?_⟩
      filter_upwards [ae_all_iff.2 (fun n => hFW (t n))] with ω hω
      exact iSup_le hω
    refine (ess_unique (ess_spec hF') h1).trans ?_
    filter_upwards [ae_all_iff.2 (fun n => hgF (t n))] with ω hω
    simp only [hω]

/-- Increasing sequence attaining the essential supremum of a directed family, with a
prescribed starting index. -/
lemma ess_seq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ι → Ω → EReal} (hF : ∀ i, AEMeasurable (F i) P) (hdir : IsUpwardDirected P F) (i0 : ι)
    {Z : Ω → EReal} (hZ : IsEssSup P F Z) :
    ∃ s : ℕ → ι, ∀ᵐ ω ∂P, F i0 ω ≤ F (s 0) ω ∧ Monotone (fun n => F (s n) ω) ∧
      Tendsto (fun n => F (s n) ω) atTop (𝓝 (Z ω)) := by
  have : Nonempty ι := ⟨i0⟩
  obtain ⟨t, ht⟩ := ess_countable P F hF
  have h1 : IsEssSup P F (fun ω => ⨆ n, F (t n) ω) := by
    refine ⟨AEMeasurable.iSup (fun n => hF (t n)), ht, fun W _ hFW => ?_⟩
    filter_upwards [ae_all_iff.2 (fun n => hFW (t n))] with ω hω
    exact iSup_le hω
  have hZeq := ess_unique h1 hZ
  choose k hk1 hk2 using hdir
  let s : ℕ → ι := fun n => Nat.rec (k i0 (t 0)) (fun m sm => k sm (t (m + 1))) n
  have hs_succ : ∀ n, s (n + 1) = k (s n) (t (n + 1)) := fun n => rfl
  have h1 : ∀ᵐ ω ∂P, ∀ n, F (s n) ω ≤ F (s (n + 1)) ω := by
    rw [ae_all_iff]
    intro n
    rw [hs_succ]
    exact hk1 _ _
  have h2 : ∀ᵐ ω ∂P, ∀ n, F (t n) ω ≤ F (s n) ω := by
    rw [ae_all_iff]
    intro n
    cases n with
    | zero => exact hk2 _ _
    | succ m =>
      rw [hs_succ]
      exact hk2 _ _
  have h3 : ∀ᵐ ω ∂P, ∀ n, F (s n) ω ≤ Z ω := ae_all_iff.2 (fun n => hZ.2.1 (s n))
  refine ⟨s, ?_⟩
  filter_upwards [h1, h2, h3, hZeq, hk1 i0 (t 0)] with ω h1 h2 h3 hZω h0
  have hmono : Monotone (fun n => F (s n) ω) := monotone_nat_of_le_succ h1
  refine ⟨h0, hmono, ?_⟩
  have hsup : (⨆ n, F (s n) ω) = Z ω := by
    apply le_antisymm (iSup_le h3)
    rw [← hZω]
    exact iSup_mono h2
  rw [← hsup]
  exact tendsto_atTop_iSup hmono

/-! ### Bounded random variables -/

variable {Ω : Type*} {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {T d : ℕ}

lemma mem_full {E : Type*} [NormedAddCommGroup E] {B : FilteredSpace Ω T} {t : Fin (T + 1)}
    {X : Ω → E} : X ∈ LinftyFull B t ↔
      AEStronglyMeasurable[B.F t] X B.P ∧ ∃ C : ℝ, ∀ᵐ ω ∂B.P, ‖X ω‖ ≤ C := by
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ⟨h1, (eLpNormEssSup X B.P).toReal, ?_⟩
    have h3 : eLpNormEssSup X B.P ≠ ⊤ := by
      have := h2.2; rw [eLpNorm_exponent_top] at this; exact this.ne
    filter_upwards [enorm_ae_le_eLpNormEssSup X B.P] with ω hω
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono h3 hω
  · rintro ⟨h1, C, h2⟩
    exact ⟨h1, memLp_top_of_bound (h1.mono (B.F.le t)) C h2, Eventually.of_forall fun _ => trivial⟩

section full
variable {E : Type*} [NormedAddCommGroup E] {B : FilteredSpace Ω T} {t s : Fin (T + 1)}

lemma full_mono (hts : t ≤ s) {X : Ω → E} (h : X ∈ LinftyFull B t) : X ∈ LinftyFull B s := by
  rw [mem_full] at *
  exact ⟨h.1.mono (B.F.mono hts), h.2⟩

lemma full_last {X : Ω → E} (h : X ∈ LinftyFull B t) : X ∈ LinftyFull B (Fin.last T) :=
  full_mono (Fin.le_last t) h

lemma full_congr {X Y : Ω → E} (h : X ∈ LinftyFull B t) (hXY : X =ᵐ[B.P] Y) :
    Y ∈ LinftyFull B t := by
  rw [mem_full] at *
  obtain ⟨h1, C, h2⟩ := h
  refine ⟨h1.congr hXY, C, ?_⟩
  filter_upwards [h2, hXY] with ω h3 h4
  rwa [← h4]

lemma full_const (c : E) : (fun _ => c) ∈ LinftyFull B t :=
  mem_full.2 ⟨aestronglyMeasurable_const, ‖c‖, Eventually.of_forall fun _ => le_rfl⟩

lemma full_add {X Y : Ω → E} (h : X ∈ LinftyFull B t) (h' : Y ∈ LinftyFull B t) :
    (fun ω => X ω + Y ω) ∈ LinftyFull B t := by
  rw [mem_full] at *
  obtain ⟨h1, C, h2⟩ := h
  obtain ⟨h3, D, h4⟩ := h'
  refine ⟨h1.add h3, C + D, ?_⟩
  filter_upwards [h2, h4] with ω h5 h6
  exact (norm_add_le _ _).trans (add_le_add h5 h6)

lemma full_neg {X : Ω → E} (h : X ∈ LinftyFull B t) :
    (fun ω => -X ω) ∈ LinftyFull B t := by
  rw [mem_full] at *
  obtain ⟨h1, C, h2⟩ := h
  exact ⟨h1.neg, C, by simpa using h2⟩

lemma full_sub {X Y : Ω → E} (h : X ∈ LinftyFull B t) (h' : Y ∈ LinftyFull B t) :
    (fun ω => X ω - Y ω) ∈ LinftyFull B t := by
  simpa [sub_eq_add_neg] using full_add h (full_neg h')

lemma full_smul [NormedSpace ℝ E] {l : Ω → ℝ} {Y : Ω → E} (h : l ∈ LinftyFull B t)
    (h' : Y ∈ LinftyFull B t) : (fun ω => l ω • Y ω) ∈ LinftyFull B t := by
  rw [mem_full] at *
  obtain ⟨h1, C, h2⟩ := h
  obtain ⟨h3, D, h4⟩ := h'
  refine ⟨h1.smul h3, C * D, ?_⟩
  filter_upwards [h2, h4] with ω h5 h6
  rw [norm_smul]
  exact mul_le_mul h5 h6 (norm_nonneg _) ((norm_nonneg _).trans h5)

lemma full_ind {D : Set Ω} (hD : MeasurableSet[B.F t] D) {X Y : Ω → E}
    (h : X ∈ LinftyFull B t) (h' : Y ∈ LinftyFull B t) [DecidablePred (· ∈ D)] :
    (D.piecewise X Y) ∈ LinftyFull B t := by
  rw [mem_full] at *
  obtain ⟨h1, C, h2⟩ := h
  obtain ⟨h3, D', h4⟩ := h'
  refine ⟨?_, max C D', ?_⟩
  · obtain ⟨g, hg, hg'⟩ := h1
    obtain ⟨k, hk, hk'⟩ := h3
    refine ⟨D.piecewise g k, hg.piecewise hD hk, ?_⟩
    filter_upwards [hg', hk'] with ω h5 h6
    by_cases hω : ω ∈ D <;> simp [hω, h5, h6]
  · filter_upwards [h2, h4] with ω h5 h6
    by_cases hω : ω ∈ D <;> simp [hω, h5, h6]

lemma full_payoff {X Y : Ω → Fin d → ℝ} (h : X ∈ LinftyFull B t) (h' : Y ∈ LinftyFull B t) :
    payoff X Y ∈ LinftyFull B t := by
  rw [mem_full] at *
  obtain ⟨h1, C, h2⟩ := h
  obtain ⟨h3, D, h4⟩ := h'
  refine ⟨?_, ∑ _i : Fin d, C * D, ?_⟩
  · have hc : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => dotProduct p.1 p.2 := by
      unfold dotProduct; fun_prop
    exact hc.comp_aestronglyMeasurable (h1.prodMk h3)
  · filter_upwards [h2, h4] with ω h5 h6
    unfold payoff dotProduct
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm _ i).trans h5) ((norm_le_pi_norm _ i).trans h6)
      (norm_nonneg _) ((norm_nonneg _).trans h5)

lemma full_coord {X : Ω → Fin d → ℝ} (h : X ∈ LinftyFull B t) (i : Fin d) :
    (fun ω => X ω i) ∈ LinftyFull B t := by
  rw [mem_full] at *
  obtain ⟨h1, C, h2⟩ := h
  refine ⟨(continuous_apply i).comp_aestronglyMeasurable h1, C, ?_⟩
  filter_upwards [h2] with ω h5
  exact (norm_le_pi_norm _ i).trans h5

lemma full_integrable {X : Ω → E} (h : X ∈ LinftyFull B t) {Q : Measure Ω} [IsFiniteMeasure Q]
    (hQ : ae Q = ae B.P) : Integrable X Q := by
  rw [mem_full] at h
  obtain ⟨h1, C, h2⟩ := h
  have h3 : AEStronglyMeasurable X Q := (h1.mono (B.F.le t)).mono_ac (Measure.ae_le_iff_absolutelyContinuous.1 hQ.le)
  refine Integrable.of_bound h3 C ?_
  rw [hQ]; exact h2

lemma aesm_ac {P Q : Measure Ω} (hQ : ae Q = ae P) {X : Ω → E}
    (h : AEStronglyMeasurable[m'] X P) : AEStronglyMeasurable[m'] X Q := by
  obtain ⟨g, hg, h'⟩ := h
  refine ⟨g, hg, ?_⟩
  unfold Filter.EventuallyEq
  rw [hQ]; exact h'

lemma full_real {f : Ω → ℝ} (h : f ∈ LinftyFull B t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂B.P, -C ≤ f ω ∧ f ω ≤ C := by
  rw [mem_full] at h
  obtain ⟨-, C, h2⟩ := h
  refine ⟨|C|, abs_nonneg _, ?_⟩
  filter_upwards [h2] with ω h
  exact abs_le.1 ((Real.norm_eq_abs _ ▸ h).trans (le_abs_self C))

/-- Conditional expectation of a bounded variable is bounded. -/
lemma cE_mem {Q : Measure Ω} [IsProbabilityMeasure Q] (hQ : ae Q = ae B.P) {f : Ω → ℝ}
    (hf : f ∈ LinftyFull B s) (t : Fin (T + 1)) : Q[f | B.F t] ∈ LinftyFull B t := by
  obtain ⟨C, hC, h⟩ := full_real hf
  refine mem_full.2 ⟨stronglyMeasurable_condExp.aestronglyMeasurable, C, ?_⟩
  rw [← hQ] at h ⊢
  have := ae_bdd_abs_condExp_of_ae_bdd_abs (m := B.F t) (μ := Q) (R := C) (f := f) (by
    filter_upwards [h] with ω h; exact abs_le.2 h)
  filter_upwards [this] with ω h; exact h

end full

lemma FM_coe {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable[m'] f P) : FM m' P fun ω => (f ω : EReal) := by
  obtain ⟨g, hg, h⟩ := hf
  refine ⟨fun ω => (g ω : EReal), measurable_coe_real_ereal.comp hg.measurable, ?_⟩
  filter_upwards [h] with ω h; rw [h]

lemma FM.neg {P : Measure Ω} {f : Ω → EReal} (hf : FM m' P f) :
    FM m' P fun ω => -f ω := by
  obtain ⟨g, hg, h⟩ := hf
  refine ⟨fun ω => -g ω, hg.neg, ?_⟩
  filter_upwards [h] with ω h; rw [h]

lemma FM.add {P : Measure Ω} {f f' : Ω → EReal} (hf : FM m' P f)
    (hf' : FM m' P f') : FM m' P fun ω => f ω + f' ω := by
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨g', hg', h'⟩ := hf'
  refine ⟨fun ω => g ω + g' ω, hg.add hg', ?_⟩
  filter_upwards [h, h'] with ω h h'; rw [h, h']

lemma FM.sub {P : Measure Ω} {f f' : Ω → EReal} (hf : FM m' P f)
    (hf' : FM m' P f') : FM m' P fun ω => f ω - f' ω := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

lemma FM.congr {P : Measure Ω} {f f' : Ω → EReal} (hf : FM m' P f)
    (h : f =ᵐ[P] f') : FM m' P f' := by
  obtain ⟨g, hg, h'⟩ := hf
  exact ⟨g, hg, h.symm.trans h'⟩

lemma FM_bdd_mem {B : FilteredSpace Ω T} {t : Fin (T + 1)} {f : Ω → EReal} (hf : FM (B.F t) B.P f)
    {C : ℝ} (h : ∀ᵐ ω ∂B.P, ((-C : ℝ) : EReal) ≤ f ω ∧ f ω ≤ (C : ℝ)) :
    (fun ω => (f ω).toReal) ∈ LinftyFull B t ∧ f =ᵐ[B.P] fun ω => ((f ω).toReal : EReal) := by
  constructor
  · obtain ⟨g, hg, h'⟩ := hf
    refine mem_full.2 ⟨⟨fun ω => (g ω).toReal, ?_, ?_⟩, C, ?_⟩
    · exact (measurable_ereal_toReal.comp hg).stronglyMeasurable
    · filter_upwards [h'] with ω h'; rw [h']
    · filter_upwards [h] with ω h
      obtain ⟨h1, h2⟩ := h
      lift f ω to ℝ using ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) h2,
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1⟩ with r
      rw [EReal.toReal_coe, Real.norm_eq_abs, abs_le]
      exact ⟨EReal.coe_le_coe_iff.1 h1, EReal.coe_le_coe_iff.1 h2⟩
  · filter_upwards [h] with ω h
    rw [EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h.2)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h.1)]

/-! ### Conditional expectations under equivalent martingale measures -/

section Q
variable {A : Market Ω T d} {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q : Measure Ω}

abbrev LR (A : Market Ω T d) (t : Fin (T + 1)) : Set (Ω → ℝ) := LinftyFull A.toFilteredSpace t
abbrev LV (A : Market Ω T d) (t : Fin (T + 1)) : Set (Ω → Fin d → ℝ) :=
  LinftyFull A.toFilteredSpace t

lemma Qe_prob (hQ : Q ∈ Qe A S) : IsProbabilityMeasure Q := hQ.1

lemma Qe_ae (hQ : Q ∈ Qe A S) : ae Q = ae A.P :=
  le_antisymm (Measure.ae_le_iff_absolutelyContinuous.2 hQ.2.1)
    (Measure.ae_le_iff_absolutelyContinuous.2 hQ.2.2.1)

lemma ae_tr (h : ae Q = ae A.P) {α : Type*} {f g : Ω → α} : f =ᵐ[Q] g ↔ f =ᵐ[A.P] g := by
  unfold Filter.EventuallyEq; rw [h]

lemma cE_congr (h : ae Q = ae A.P) {f g : Ω → ℝ} (hfg : f =ᵐ[A.P] g) (t : Fin (T + 1)) :
    Q[f | A.F t] =ᵐ[A.P] Q[g | A.F t] :=
  (ae_tr h).1 (condExp_congr_ae ((ae_tr h).2 hfg))

variable [IsProbabilityMeasure Q] {t s u : Fin (T + 1)} {f g : Ω → ℝ}

lemma cE_add (h : ae Q = ae A.P) (hf : f ∈ LR A s) (hg : g ∈ LR A u) (t : Fin (T + 1)) :
    Q[fun ω => f ω + g ω | A.F t] =ᵐ[A.P] fun ω => (Q[f | A.F t]) ω + (Q[g | A.F t]) ω :=
  (ae_tr h).1 (condExp_add (full_integrable hf h) (full_integrable hg h) _)

lemma cE_neg (h : ae Q = ae A.P) (f : Ω → ℝ) (t : Fin (T + 1)) :
    Q[fun ω => -f ω | A.F t] =ᵐ[A.P] fun ω => -(Q[f | A.F t]) ω :=
  (ae_tr h).1 (condExp_neg f _)

lemma cE_sub (h : ae Q = ae A.P) (hf : f ∈ LR A s) (hg : g ∈ LR A u) (t : Fin (T + 1)) :
    Q[fun ω => f ω - g ω | A.F t] =ᵐ[A.P] fun ω => (Q[f | A.F t]) ω - (Q[g | A.F t]) ω :=
  (ae_tr h).1 (condExp_sub (full_integrable hf h) (full_integrable hg h) _)

lemma cE_self (h : ae Q = ae A.P) (hf : f ∈ LR A t) : Q[f | A.F t] =ᵐ[A.P] f :=
  (ae_tr h).1 (condExp_of_aestronglyMeasurable' (A.F.le t)
    (aesm_ac h (mem_full.1 hf).1) (full_integrable hf h))

lemma cE_mul (h : ae Q = ae A.P) (hf : f ∈ LR A t) (hg : g ∈ LR A s) :
    Q[fun ω => f ω * g ω | A.F t] =ᵐ[A.P] fun ω => f ω * (Q[g | A.F t]) ω := by
  have h1 : (fun ω => f ω * g ω) ∈ LR A (Fin.last T) := full_smul (full_last hf) (full_last hg)
  exact (ae_tr h).1 (condExp_mul_of_aestronglyMeasurable_left
    (aesm_ac h (mem_full.1 hf).1) (full_integrable h1 h) (full_integrable hg h))

lemma cE_tower (h : ae Q = ae A.P) (hts : t ≤ s) (f : Ω → ℝ) :
    Q[Q[f | A.F s] | A.F t] =ᵐ[A.P] Q[f | A.F t] :=
  (ae_tr h).1 (condExp_condExp_of_le (A.F.mono hts) (A.F.le s))

lemma cE_mono (h : ae Q = ae A.P) (hf : f ∈ LR A s) (hg : g ∈ LR A u)
    (hfg : f ≤ᵐ[A.P] g) (t : Fin (T + 1)) : Q[f | A.F t] ≤ᵐ[A.P] Q[g | A.F t] := by
  have := condExp_mono (m := A.F t) (μ := Q) (full_integrable hf h) (full_integrable hg h)
    (by unfold Filter.EventuallyLE; rw [h]; exact hfg)
  unfold Filter.EventuallyLE at this; rw [h] at this; exact this

omit [IsProbabilityMeasure Q] in
lemma S_mem [NeZero d] (hS : S ∈ priceSet A) (t : Fin (T + 1)) : S t ∈ LV A t := by
  have := (hS t).1
  exact ⟨this.1, this.2.1, Eventually.of_forall fun _ => trivial⟩

omit [IsProbabilityMeasure Q] in
lemma S_one [NeZero d] (hS : S ∈ priceSet A) (t : Fin (T + 1)) : ∀ᵐ ω ∂A.P, S t ω 0 = 1 :=
  (hS t).2.1

omit [IsProbabilityMeasure Q] in
lemma payoff_e1 [NeZero d] (hS : S ∈ priceSet A) (t : Fin (T + 1)) (Z : Ω → ℝ) :
    payoff (S t) (fun ω => Z ω • QKPSDP.e1 d) =ᵐ[A.P] Z := by
  filter_upwards [S_one hS t] with ω h
  simp [payoff, QKPSDP.e1, h]

omit [IsProbabilityMeasure Q] in
lemma full_e1 [NeZero d] {Z : Ω → ℝ} (hZ : Z ∈ LR A t) :
    (fun ω => Z ω • QKPSDP.e1 d) ∈ LV A t := full_smul hZ (full_const _)

/-- Martingale property against portfolios. -/
lemma mart0 [NeZero d] (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) {X : Ω → Fin d → ℝ}
    (hX : X ∈ LV A t) : Q[payoff (S (Fin.last T)) X | A.F t] =ᵐ[A.P] payoff (S t) X := by
  have h := Qe_ae hQ
  have hc := fun i => full_coord hX i
  have hsc := fun i => full_coord (S_mem hS (Fin.last T)) i
  have h1 : payoff (S (Fin.last T)) X = ∑ i, fun ω => X ω i * S (Fin.last T) ω i := by
    ext ω; simp [payoff, dotProduct, mul_comm]
  have h2 : ∀ i, Integrable (fun ω => X ω i * S (Fin.last T) ω i) Q := fun i =>
    full_integrable (B := A.toFilteredSpace) (t := Fin.last T)
      (full_smul (full_last (hc i)) (hsc i)) h
  rw [h1]
  refine ((ae_tr h).1 (condExp_finset_sum (fun i _ => h2 i) _)).trans ?_
  have h3 : ∀ᵐ ω ∂A.P, ∀ i, (Q[fun ω => X ω i * S (Fin.last T) ω i | A.F t]) ω
      = X ω i * S t ω i := by
    rw [ae_all_iff]; intro i
    filter_upwards [cE_mul h (hc i) (hsc i), hQ.2.2.2.1 t i] with ω h3 h4
    rw [h3, ← h4]
  filter_upwards [h3] with ω h3
  simp [payoff, dotProduct, h3, mul_comm]

lemma mart [NeZero d] (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) (hts : t ≤ s) {X : Ω → Fin d → ℝ}
    (hX : X ∈ LV A s) : Q[payoff (S (Fin.last T)) X | A.F t] =ᵐ[A.P]
      Q[payoff (S s) X | A.F t] :=
  (cE_tower (Qe_ae hQ) hts _).symm.trans (cE_congr (Qe_ae hQ) (mart0 hS hQ hX) t)

end Q

/-! ### The penalty and the univariate map -/

section Phi
variable [NeZero d] {A : Market Ω T d} {ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ}
  {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q : Measure Ω} {t s u : Fin (T + 1)} {Z Z' : Ω → ℝ}

lemma mem_acc {X : Ω → Fin d → ℝ} : X ∈ riskAcceptance A ρ t ↔
    X ∈ LV A (Fin.last T) ∧ ρ t X ≤ᵐ[A.P] 0 := by
  unfold riskAcceptance acceptanceSet
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h] with ω h; simpa using h
  · filter_upwards [h] with ω h; simpa using h

lemma acc_nonempty (hρ : StandingAssumptions A ρ) (t : Fin (T + 1)) :
    ∃ X, X ∈ riskAcceptance A ρ t := by
  have h0 : (fun _ => 0 : Ω → Fin d → ℝ) ∈ LV A (Fin.last T) := full_const _
  have h1 := (hρ.risk t).maps _ h0
  refine ⟨fun ω => 0 + ρ t (fun _ => 0) ω • QKPSDP.e1 d, mem_acc.2 ⟨?_, ?_⟩⟩
  · exact full_add h0 (full_e1 (full_last h1))
  · filter_upwards [(hρ.risk t).cash _ h0 _ h1] with ω h
    rw [h]; simp

lemma beta_mem_FM (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) {X : Ω → Fin d → ℝ}
    (hX : X ∈ LV A (Fin.last T)) (t : Fin (T + 1)) : FM (A.F t) A.P
      fun ω => ((-(Q[payoff (S (Fin.last T)) X | A.F t] ω) : ℝ) : EReal) := by
  have := Qe_prob hQ
  exact FM_coe (mem_full.1 (full_neg (cE_mem (Qe_ae hQ)
    (full_payoff (S_mem hS (Fin.last T)) hX) t))).1

lemma beta_spec (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) (t : Fin (T + 1)) :
    IsEssSup A.P (fun Z : riskAcceptance A ρ t =>
      fun ω => ((-(Q[payoff (S (Fin.last T)) Z.1 | A.F t] ω) : ℝ) : EReal)) (beta A ρ t Q S) :=
  ess_spec fun X => (beta_mem_FM hS hQ X.2.1 t).aemeasurable (A.F.le t)

lemma beta_FM (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) (t : Fin (T + 1)) :
    FM (A.F t) A.P (beta A ρ t Q S) :=
  ess_FM (A.F.le t) fun X => beta_mem_FM hS hQ X.2.1 t

lemma beta_ne_bot (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S)
    (t : Fin (T + 1)) : ∀ᵐ ω ∂A.P, beta A ρ t Q S ω ≠ ⊥ := by
  obtain ⟨X, hX⟩ := acc_nonempty hρ t
  filter_upwards [(beta_spec hS hQ t).2.1 ⟨X, hX⟩] with ω h
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h

/-- `φ^S_t` written directly on payoffs. -/
noncomputable def Phi (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) (t : Fin (T + 1)) (Z : Ω → ℝ) : Ω → EReal :=
  essSupE A.P fun Q : Qe A S => dualTerm A ρ S t Q.1 Z

lemma piS_eq (X : Ω → Fin d → ℝ) : piS A ρ S t X = Phi A ρ S t (payoff (S (Fin.last T)) X) := rfl

lemma dt_FM (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) (hZ : Z ∈ LR A u) (t : Fin (T + 1)) :
    FM (A.F t) A.P (dualTerm A ρ S t Q Z) := by
  have := Qe_prob hQ
  exact (beta_FM hS hQ t).neg.sub (FM_coe (mem_full.1 (cE_mem (Qe_ae hQ) hZ t)).1)

lemma Phi_spec (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) (t : Fin (T + 1)) :
    IsEssSup A.P (fun Q : Qe A S => dualTerm A ρ S t Q.1 Z) (Phi A ρ S t Z) :=
  ess_spec fun Q => (dt_FM hS Q.2 hZ t).aemeasurable (A.F.le t)

lemma Phi_FM (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) (t : Fin (T + 1)) :
    FM (A.F t) A.P (Phi A ρ S t Z) := ess_FM (A.F.le t) fun Q => dt_FM hS Q.2 hZ t

lemma Phi_ge (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) (t : Fin (T + 1)) (hQ : Q ∈ Qe A S) :
    dualTerm A ρ S t Q Z ≤ᵐ[A.P] Phi A ρ S t Z := (Phi_spec hS hZ t).2.1 ⟨Q, hQ⟩

lemma Phi_le (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) {W : Ω → EReal} (hW : AEMeasurable W A.P)
    (h : ∀ Q ∈ Qe A S, dualTerm A ρ S t Q Z ≤ᵐ[A.P] W) : Phi A ρ S t Z ≤ᵐ[A.P] W :=
  (Phi_spec hS hZ t).2.2 W hW fun Q => h Q.1 Q.2

lemma Phi_aem (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) (t : Fin (T + 1)) :
    AEMeasurable (Phi A ρ S t Z) A.P := (Phi_spec hS hZ t).1

lemma coe_aem {f : Ω → ℝ} {t : Fin (T + 1)} (hf : f ∈ LR A t) :
    AEMeasurable (fun ω => (f ω : EReal)) A.P :=
  (FM_coe (mem_full.1 hf).1).aemeasurable (A.F.le t)

/-- Two payoffs with the same conditional expectations have the same risk. -/
lemma Phi_eq_of_cE (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) (hZ' : Z' ∈ LR A s)
    (h : ∀ Q ∈ Qe A S, Q[Z | A.F t] =ᵐ[A.P] Q[Z' | A.F t]) :
    Phi A ρ S t Z =ᵐ[A.P] Phi A ρ S t Z' := by
  refine Filter.EventuallyLE.antisymm ?_ ?_
  · refine Phi_le hS hZ (Phi_aem hS hZ' t) fun Q hQ => ?_
    filter_upwards [h Q hQ, Phi_ge hS hZ' t hQ] with ω h1 h2
    simpa [dualTerm, h1] using h2
  · refine Phi_le hS hZ' (Phi_aem hS hZ t) fun Q hQ => ?_
    filter_upwards [h Q hQ, Phi_ge hS hZ t hQ] with ω h1 h2
    simpa [dualTerm, h1] using h2

lemma Phi_congr (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) (h : Z =ᵐ[A.P] Z') (t : Fin (T + 1)) :
    Phi A ρ S t Z =ᵐ[A.P] Phi A ρ S t Z' :=
  Phi_eq_of_cE hS hZ (full_congr hZ h) fun _ hQ => cE_congr (Qe_ae hQ) h t

lemma sub_add_real (a : EReal) (x m : ℝ) : a - ((x + m : ℝ) : EReal) = a - x - m := by
  induction a with
  | bot => simp
  | top => rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_sub_coe]
  | coe a => norm_cast; ring

lemma Phi_cash_le (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) {m : Ω → ℝ} (hm : m ∈ LR A t) :
    Phi A ρ S t (fun ω => Z ω + m ω) ≤ᵐ[A.P] fun ω => Phi A ρ S t Z ω - (m ω : EReal) := by
  have h1 : (fun ω => Z ω + m ω) ∈ LR A (Fin.last T) := full_add (full_last hZ) (full_last hm)
  refine Phi_le hS h1 (((Phi_FM hS hZ t).sub (FM_coe (mem_full.1 hm).1)).aemeasurable
    (A.F.le t)) fun Q hQ => ?_
  have := Qe_prob hQ
  have h := Qe_ae hQ
  filter_upwards [Phi_ge hS hZ t hQ, cE_add h hZ hm t, cE_self h hm] with ω h2 h3 h4
  simp only [dualTerm] at h2 ⊢
  rw [h3, h4, sub_add_real]
  exact EReal.sub_le_sub h2 le_rfl

lemma Phi_cash (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) {m : Ω → ℝ} (hm : m ∈ LR A t) :
    Phi A ρ S t (fun ω => Z ω + m ω) =ᵐ[A.P] fun ω => Phi A ρ S t Z ω - (m ω : EReal) := by
  refine (Phi_cash_le hS hZ hm).antisymm ?_
  have h1 : (fun ω => Z ω + m ω) ∈ LR A (Fin.last T) := full_add (full_last hZ) (full_last hm)
  filter_upwards [Phi_cash_le (ρ := ρ) hS h1 (full_neg hm)] with ω h2
  simp only [add_neg_cancel_right] at h2
  refine (EReal.sub_le_sub h2 le_rfl).trans (le_of_eq ?_)
  rw [← sub_add_real]; simp

lemma Phi_mono (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) (hZ' : Z' ∈ LR A s)
    (h : Z ≤ᵐ[A.P] Z') (t : Fin (T + 1)) : Phi A ρ S t Z' ≤ᵐ[A.P] Phi A ρ S t Z := by
  refine Phi_le hS hZ' (Phi_aem hS hZ t) fun Q hQ => ?_
  have := Qe_prob hQ
  filter_upwards [cE_mono (Qe_ae hQ) hZ hZ' h t, Phi_ge hS hZ t hQ] with ω h1 h2
  refine le_trans ?_ h2
  exact EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 h1)

lemma conv_ereal {a b : EReal} (hb : b ≠ ⊥) {l x y : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) {c e : EReal}
    (hc : -b - (x : EReal) ≤ c) (he : -b - (y : EReal) ≤ e)
    (ha : a = ((l * x + (1 - l) * y : ℝ) : EReal)) :
    -b - a ≤ (l : EReal) * c + ((1 - l : ℝ) : EReal) * e := by
  subst ha
  induction b with
  | bot => exact absurd rfl hb
  | top => simp
  | coe b =>
    have h2 : (l : EReal) * (-(b : EReal) - x) ≤ l * c :=
      mul_le_mul_of_nonneg_left hc (by exact_mod_cast h0)
    have h3 : ((1 - l : ℝ) : EReal) * (-(b : EReal) - y) ≤ ((1 - l : ℝ) : EReal) * e :=
      mul_le_mul_of_nonneg_left he (by exact_mod_cast sub_nonneg.2 h1)
    refine le_trans (le_of_eq ?_) (add_le_add h2 h3)
    norm_cast; ring

lemma Phi_convex (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u)
    (hZ' : Z' ∈ LR A s) {l : Ω → ℝ}
    (hl : l ∈ LR A t) (h01 : ∀ᵐ ω ∂A.P, 0 ≤ l ω ∧ l ω ≤ 1) :
    Phi A ρ S t (fun ω => l ω * Z ω + (1 - l ω) * Z' ω) ≤ᵐ[A.P]
      fun ω => (l ω : EReal) * Phi A ρ S t Z ω + ((1 - l ω : ℝ) : EReal) * Phi A ρ S t Z' ω := by
  have hl' : (fun ω => 1 - l ω) ∈ LR A t := full_sub (full_const _) hl
  have h1 : (fun ω => l ω * Z ω) ∈ LR A (Fin.last T) := full_smul (full_last hl) (full_last hZ)
  have h2 : (fun ω => (1 - l ω) * Z' ω) ∈ LR A (Fin.last T) :=
    full_smul (full_last hl') (full_last hZ')
  refine Phi_le hS (full_add h1 h2) (((coe_aem hl).mul (Phi_aem hS hZ t)).add
    ((coe_aem hl').mul (Phi_aem hS hZ' t))) fun Q hQ => ?_
  have := Qe_prob hQ
  have h := Qe_ae hQ
  filter_upwards [h01, beta_ne_bot hρ hS hQ t, Phi_ge hS hZ t hQ, Phi_ge hS hZ' t hQ,
    cE_add h h1 h2 t, cE_mul h hl hZ, cE_mul h hl' hZ'] with ω h3 h4 h5 h6 h7 h8 h9
  refine conv_ereal h4 h3.1 h3.2 h5 h6 ?_
  rw [h7, h8, h9]

lemma phiS_eq (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) (t : Fin (T + 1)) :
    phiS A ρ S t Z =ᵐ[A.P] Phi A ρ S t Z := by
  exact (Phi_congr hS hZ (payoff_e1 hS _ Z).symm t).symm

/-- A bound for differences. -/
lemma Phi_lip (hS : S ∈ priceSet A) (hZ : Z ∈ LR A u) (hZ' : Z' ∈ LR A s) (t : Fin (T + 1)) :
    ∃ C : ℝ, ∀ᵐ ω ∂A.P, Phi A ρ S t Z ω ≤ Phi A ρ S t Z' ω + (C : EReal) := by
  obtain ⟨C, hC, h1⟩ := full_real hZ
  obtain ⟨D, hD, h2⟩ := full_real hZ'
  refine ⟨C + D, ?_⟩
  have hc : (fun _ => (-(C + D)) : Ω → ℝ) ∈ LR A t := full_const _
  have h3 : (fun ω => Z' ω + -(C + D)) ∈ LR A (Fin.last T) :=
    full_add (full_last hZ') (full_last hc)
  have h4 : (fun ω => Z' ω + -(C + D)) ≤ᵐ[A.P] Z := by
    filter_upwards [h1, h2] with ω h1 h2; linarith [h1.1, h2.2]
  filter_upwards [Phi_mono (ρ := ρ) hS h3 hZ h4 t, Phi_cash (ρ := ρ) hS hZ' hc] with ω h5 h6
  rw [h6] at h5
  refine h5.trans (le_of_eq ?_)
  rw [sub_eq_add_neg, ← EReal.coe_neg, neg_neg]

lemma Phi_real' (hS : S ∈ priceSet A) (h0 : Z' ∈ LR A s)
    (hf : InLinftyE A.toFilteredSpace t (Phi A ρ S t Z')) (hZ : Z ∈ LR A u) :
    (fun ω => (Phi A ρ S t Z ω).toReal) ∈ LR A t ∧
      Phi A ρ S t Z =ᵐ[A.P] fun ω => ((Phi A ρ S t Z ω).toReal : EReal) := by
  obtain ⟨g, hg, hgP⟩ := hf
  obtain ⟨C, hC, hg'⟩ := full_real hg
  obtain ⟨D, hD⟩ := Phi_lip (ρ := ρ) hS hZ h0 t
  obtain ⟨D', hD'⟩ := Phi_lip (ρ := ρ) hS h0 hZ t
  refine FM_bdd_mem (C := C + |D| + |D'|) (Phi_FM hS hZ t) ?_
  filter_upwards [hD, hD', hgP, hg'] with ω h1 h2 h3 h4
  rw [h3] at h1 h2
  have h5 := le_abs_self D
  have h6 := le_abs_self D'
  have h7 := abs_nonneg D
  have h8 := abs_nonneg D'
  constructor
  · generalize Phi A ρ S t Z ω = a at h1 h2 ⊢
    induction a with
    | bot => simp at h2
    | top => exact le_top
    | coe a =>
      norm_cast at h1 h2 ⊢
      linarith
  · refine h1.trans ?_
    norm_cast
    linarith

lemma Phi_real (hS : S ∈ priceSetAt A ρ t) (hZ : Z ∈ LR A u) :
    (fun ω => (Phi A ρ S t Z ω).toReal) ∈ LR A t ∧
      Phi A ρ S t Z =ᵐ[A.P] fun ω => ((Phi A ρ S t Z ω).toReal : EReal) :=
  Phi_real' hS.1 (full_payoff (S_mem hS.1 _) (full_const (t := Fin.last T) 0)) hS.2 hZ

end Phi

section Props
variable [NeZero d] {A : Market Ω T d} {ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ}
  {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q : Measure Ω} {t s u : Fin (T + 1)} {Z Z' : Ω → ℝ}

lemma payoff_smul (S X : Ω → Fin d → ℝ) (l : Ω → ℝ) :
    payoff S (fun ω => l ω • X ω) = fun ω => l ω * payoff S X ω := by
  ext ω; simp [payoff]

lemma payoff_add (S X Y : Ω → Fin d → ℝ) :
    payoff S (fun ω => X ω + Y ω) = fun ω => payoff S X ω + payoff S Y ω := by
  ext ω; simp [payoff]

lemma payoff_sub (S X Y : Ω → Fin d → ℝ) :
    payoff S (fun ω => X ω - Y ω) = fun ω => payoff S X ω - payoff S Y ω := by
  ext ω; simp [payoff]

lemma payoff_zero (S : Ω → Fin d → ℝ) :
    payoff S 0 = fun _ => 0 := by
  ext ω; simp [payoff]

lemma pay_mem (hS : S ∈ priceSet A) {X : Ω → Fin d → ℝ} (hts : t ≤ s) (hX : X ∈ LV A s) :
    payoff (S t) X ∈ LR A s := full_payoff (full_mono hts (S_mem hS t)) hX

lemma pay_memT (hS : S ∈ priceSet A) {X : Ω → Fin d → ℝ} (hX : X ∈ LV A s) :
    payoff (S (Fin.last T)) X ∈ LR A (Fin.last T) := full_payoff (S_mem hS _) (full_last hX)

/-- Tower form of the time-`t` risk of a time-`s` portfolio. -/
lemma Phi_step (hS : S ∈ priceSet A) {X : Ω → Fin d → ℝ} (hts : t ≤ s) (hX : X ∈ LV A s) :
    Phi A ρ S t (payoff (S (Fin.last T)) X) =ᵐ[A.P] Phi A ρ S t (payoff (S s) X) := by
  refine Phi_eq_of_cE hS (pay_memT hS hX) (pay_mem hS le_rfl hX) fun Q hQ => ?_
  have := Qe_prob hQ
  exact mart hS hQ hts hX

lemma Phi_cash_payoff (hS : S ∈ priceSet A) {X m : Ω → Fin d → ℝ} (hX : X ∈ LV A s)
    (hm : m ∈ LV A t) :
    Phi A ρ S t (payoff (S (Fin.last T)) (fun ω => X ω + m ω)) =ᵐ[A.P]
      fun ω => Phi A ρ S t (payoff (S (Fin.last T)) X) ω - ((payoff (S t) m ω : ℝ) : EReal) := by
  rw [payoff_add]
  refine Filter.EventuallyEq.trans ?_ (Phi_cash hS (pay_memT hS hX) (pay_mem hS le_rfl hm))
  refine Phi_eq_of_cE hS (full_add (pay_memT hS hX) (pay_memT hS hm))
    (full_add (pay_memT hS hX) (full_last (pay_mem hS le_rfl hm))) fun Q hQ => ?_
  have := Qe_prob hQ
  have h := Qe_ae hQ
  filter_upwards [cE_add h (pay_memT hS hX) (pay_memT hS hm) t,
    cE_add h (pay_memT hS hX) (pay_mem hS le_rfl hm) t, mart hS hQ le_rfl hm] with ω h1 h2 h3
  rw [h1, h2, h3]

/-! Positive homogeneity. -/

lemma beta_cone (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A)
    (hc : IsConditionalCone A.toFilteredSpace t (riskAcceptance A ρ t)) (hQ : Q ∈ Qe A S) :
    ∀ᵐ ω ∂A.P, beta A ρ t Q S ω = 0 ∨ beta A ρ t Q S ω = ⊤ := by
  have := Qe_prob hQ
  have h := Qe_ae hQ
  have hsp := beta_spec (ρ := ρ) hS hQ t
  have key : ∀ X ∈ riskAcceptance A ρ t, ∀ n : ℕ, ∀ᵐ ω ∂A.P,
      ((-(n * (Q[payoff (S (Fin.last T)) X | A.F t] ω)) : ℝ) : EReal) ≤ beta A ρ t Q S ω := by
    intro X hX n
    have hn : (fun _ => (n : ℝ)) ∈ Linfty A.toFilteredSpace t (fun _ => Set.Ici (0 : ℝ)) := by
      have := full_const (B := A.toFilteredSpace) (t := t) (n : ℝ)
      exact ⟨this.1, this.2.1, Eventually.of_forall fun _ => Set.mem_Ici.2 (Nat.cast_nonneg n)⟩
    filter_upwards [hsp.2.1 ⟨_, hc X hX _ hn⟩, cE_mul h (full_const (t := t) (n : ℝ))
      (pay_memT hS hX.1)] with ω h1 h2
    rw [← h2]
    simp only [payoff_smul] at h1
    exact h1
  obtain ⟨X0, hX0⟩ := acc_nonempty hρ t
  have hW : AEMeasurable (fun ω => if beta A ρ t Q S ω = ⊤ then (⊤ : EReal) else 0) A.P := by
    have : Measurable fun x : EReal => if x = ⊤ then (⊤ : EReal) else 0 :=
      Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
    exact this.comp_aemeasurable hsp.1
  have h2 := hsp.2.2 _ hW fun X => by
    filter_upwards [ae_all_iff.2 (key X.1 X.2)] with ω h1
    split_ifs with h3
    · exact le_top
    · generalize beta A ρ t Q S ω = b at h1 h3
      generalize (Q[payoff (S (Fin.last T)) X.1 | A.F t]) ω = x at h1 ⊢
      induction b with
      | top => exact absurd rfl h3
      | bot => simpa using h1 0
      | coe b =>
        norm_cast at h1 ⊢
        by_contra hx
        push Not at hx
        obtain ⟨n, hn⟩ := exists_nat_gt (b / (-x))
        rw [div_lt_iff₀ hx] at hn
        have := h1 n
        linarith
  filter_upwards [h2, key X0 hX0 0] with ω h3 h4
  by_cases h5 : beta A ρ t Q S ω = ⊤
  · exact Or.inr h5
  · rw [if_neg h5] at h3
    exact Or.inl (le_antisymm h3 (by simpa using h4))

lemma Phi_hom (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A)
    (hc : IsConditionalCone A.toFilteredSpace t (riskAcceptance A ρ t)) (hZ : Z ∈ LR A u)
    {l : Ω → ℝ} (hl : l ∈ LR A t) (hl0 : ∀ᵐ ω ∂A.P, 0 ≤ l ω) :
    ∀ᵐ ω ∂A.P, (0 < l ω ∨ ⊥ < Phi A ρ S t (fun _ => 0) ω) →
      Phi A ρ S t (fun ω => l ω * Z ω) ω = (l ω : EReal) * Phi A ρ S t Z ω := by
  have hlZ : (fun ω => l ω * Z ω) ∈ LR A (Fin.last T) := full_smul (full_last hl) (full_last hZ)
  have h0 : (fun _ => 0 : Ω → ℝ) ∈ LR A t := full_const _
  have hlm : AEMeasurable l A.P := ((mem_full.1 (full_last hl)).1.mono (A.F.le _)).aemeasurable
  -- pointwise formula
  have hf : ∀ Q ∈ Qe A S, ∀ᵐ ω ∂A.P, ∃ z : ℝ,
      (dualTerm A ρ S t Q Z ω = ((-z : ℝ) : EReal) ∧
        dualTerm A ρ S t Q (fun ω => l ω * Z ω) ω = ((-(l ω * z) : ℝ) : EReal) ∧
        dualTerm A ρ S t Q (fun _ => 0) ω = 0) ∨
      (dualTerm A ρ S t Q Z ω = ⊥ ∧
        dualTerm A ρ S t Q (fun ω => l ω * Z ω) ω = ⊥ ∧
        dualTerm A ρ S t Q (fun _ => 0) ω = ⊥) := by
    intro Q hQ
    have := Qe_prob hQ
    have h := Qe_ae hQ
    filter_upwards [beta_cone hρ hS hc hQ, cE_mul h hl hZ, cE_self h h0] with ω h1 h2 h3
    refine ⟨(Q[Z | A.F t]) ω, ?_⟩
    simp only [dualTerm, h2, h3]
    rcases h1 with h1 | h1 <;> simp [h1]
  have hA : Phi A ρ S t (fun ω => l ω * Z ω) ≤ᵐ[A.P]
      fun ω => (l ω : EReal) * Phi A ρ S t Z ω := by
    refine Phi_le hS hlZ ((coe_aem hl).mul (Phi_aem hS hZ t)) fun Q hQ => ?_
    filter_upwards [hf Q hQ, Phi_ge hS hZ t hQ, hl0] with ω ⟨z, h1⟩ h2 h3
    rcases h1 with h1 | h1
    · rw [h1.2.1]
      rw [h1.1] at h2
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by exact_mod_cast h3))
      norm_cast; ring
    · rw [h1.2.1]; exact bot_le
  have hB : ∀ᵐ ω ∂A.P, 0 < l ω →
      Phi A ρ S t Z ω ≤ ((l ω)⁻¹ : ℝ) * Phi A ρ S t (fun ω => l ω * Z ω) ω := by
    have hW : AEMeasurable (fun ω => if 0 < l ω then
        (((l ω)⁻¹ : ℝ) : EReal) * Phi A ρ S t (fun ω => l ω * Z ω) ω else ⊤) A.P := by
      have hm : Measurable fun p : ℝ × EReal => if 0 < p.1 then
        ((p.1⁻¹ : ℝ) : EReal) * p.2 else ⊤ :=
        Measurable.ite (measurableSet_lt measurable_const measurable_fst)
          ((measurable_coe_real_ereal.comp measurable_fst.inv).mul measurable_snd)
          measurable_const
      exact hm.comp_aemeasurable (hlm.prodMk (Phi_aem hS hlZ t))
    have := Phi_le (ρ := ρ) (t := t) hS hZ hW fun Q hQ => by
      filter_upwards [hf Q hQ, Phi_ge hS hlZ t hQ] with ω ⟨z, h1⟩ h2
      split_ifs with h3
      · rcases h1 with h1 | h1
        · rw [h1.1]
          rw [h1.2.1] at h2
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2
            (by exact_mod_cast (inv_pos.2 h3).le))
          norm_cast; field_simp
        · rw [h1.1]; exact bot_le
      · exact le_top
    filter_upwards [this] with ω h1 h2
    rwa [if_pos h2] at h1
  have hC : ∀ᵐ ω ∂A.P, l ω = 0 →
      Phi A ρ S t (fun _ => 0) ω ≤ Phi A ρ S t (fun ω => l ω * Z ω) ω := by
    have hW : AEMeasurable (fun ω => if l ω = 0 then
        Phi A ρ S t (fun ω => l ω * Z ω) ω else ⊤) A.P := by
      have hm : Measurable fun p : ℝ × EReal => if p.1 = 0 then p.2 else ⊤ :=
        Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_snd
          measurable_const
      exact hm.comp_aemeasurable (hlm.prodMk (Phi_aem hS hlZ t))
    have := Phi_le (ρ := ρ) (t := t) hS h0 hW fun Q hQ => by
      filter_upwards [hf Q hQ, Phi_ge hS hlZ t hQ] with ω ⟨z, h1⟩ h2
      split_ifs with h3
      · rcases h1 with h1 | h1
        · rw [h1.2.2]
          rw [h1.2.1] at h2
          simpa [h3] using h2
        · rw [h1.2.2]; exact bot_le
      · exact le_top
    filter_upwards [this] with ω h1 h2
    rwa [if_pos h2] at h1
  have hD : ∀ᵐ ω ∂A.P, ⊥ < Phi A ρ S t (fun _ => 0) ω → 0 ≤ Phi A ρ S t (fun _ => 0) ω := by
    have hW : AEMeasurable (fun ω => if 0 ≤ Phi A ρ S t (fun _ => 0) ω then
        (⊤ : EReal) else ⊥) A.P := by
      have hm : Measurable fun p : EReal => if 0 ≤ p then (⊤ : EReal) else ⊥ :=
        Measurable.ite measurableSet_Ici measurable_const measurable_const
      exact hm.comp_aemeasurable (Phi_aem hS h0 t)
    have := Phi_le (ρ := ρ) (t := t) hS h0 hW fun Q hQ => by
      filter_upwards [hf Q hQ, Phi_ge hS h0 t hQ] with ω ⟨z, h1⟩ h2
      rcases h1 with h1 | h1
      · rw [h1.2.2] at h2
        rw [if_pos h2]; exact le_top
      · rw [h1.2.2]; exact bot_le
    filter_upwards [this] with ω h1 h2
    by_contra h3
    rw [if_neg h3] at h1
    exact absurd (le_bot_iff.1 h1) h2.ne'
  filter_upwards [hA, hB, hC, hD, hl0] with ω hA hB hC hD hl0 hor
  refine le_antisymm hA ?_
  rcases hl0.lt_or_eq with h1 | h1
  · refine (mul_le_mul_of_nonneg_left (hB h1) (by exact_mod_cast hl0)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ h1.ne', EReal.coe_one, one_mul]
  · rcases hor with h2 | h2
    · exact absurd h1 h2.ne
    · rw [← h1]
      simpa using (hD h2).trans (hC h1.symm)

/-! Acceptance sets. -/

lemma mem_Api (hS : S ∈ priceSet A) {X : Ω → Fin d → ℝ} : X ∈ Api A ρ S t ↔
    X ∈ LV A (Fin.last T) ∧ Phi A ρ S t (payoff (S (Fin.last T)) X) ≤ᵐ[A.P] 0 := Iff.rfl

lemma mem_ApiStep (hS : S ∈ priceSet A) (hts : t ≤ s) {X : Ω → Fin d → ℝ} :
    X ∈ ApiStep A ρ S t s ↔ X ∈ LV A s ∧ Phi A ρ S t (payoff (S s) X) ≤ᵐ[A.P] 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (Phi_step hS hts h2).symm.trans_le h1.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨full_last h1, (Phi_step hS hts h1).trans_le h2⟩, h1⟩

lemma mem_Aphi (hS : S ∈ priceSet A) : Z ∈ Aphi A ρ S t ↔
    Z ∈ LR A (Fin.last T) ∧ Phi A ρ S t Z ≤ᵐ[A.P] 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (phiS_eq hS h1 t).symm.trans_le h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (phiS_eq hS h1 t).trans_le h2⟩

lemma mem_AphiStep (hS : S ∈ priceSet A) : Z ∈ AphiStep A ρ S t s ↔
    Z ∈ LR A s ∧ Phi A ρ S t Z ≤ᵐ[A.P] 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, ((mem_Aphi hS).1 h1).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_Aphi hS).2 ⟨full_last h1, h2⟩, h1⟩

lemma mem_image (hS : S ∈ priceSet A) (hts : t ≤ s) (hZ : Z ∈ LR A s) :
    Z ∈ payoffImage A.P (S s) (ApiStep A ρ S t s) ↔ Phi A ρ S t Z ≤ᵐ[A.P] 0 := by
  constructor
  · rintro ⟨X, hX, h⟩
    exact (Phi_congr hS hZ h t).trans_le ((mem_ApiStep hS hts).1 hX).2
  · intro h
    refine ⟨fun ω => Z ω • QKPSDP.e1 d, (mem_ApiStep hS hts).2 ⟨full_e1 hZ, ?_⟩,
      (payoff_e1 hS s Z).symm⟩
    exact (Phi_congr hS hZ (payoff_e1 hS s Z).symm t).symm.trans_le h

lemma AphiStep_eq (hS : S ∈ priceSet A) (hts : t ≤ s) :
    AphiStep A ρ S t s = payoffImage A.P (S s) (ApiStep A ρ S t s) := by
  ext Z
  rw [mem_AphiStep hS]
  constructor
  · rintro ⟨h1, h2⟩; exact (mem_image hS hts h1).2 h2
  · intro h
    have h1 : Z ∈ LR A s := by
      obtain ⟨X, hX, h⟩ := h
      exact full_congr (pay_mem hS le_rfl ((mem_ApiStep hS hts).1 hX).1) h.symm
    exact ⟨h1, (mem_image hS hts h1).1 h⟩

lemma ApiStep_last : ApiStep A ρ S t (Fin.last T) = Api A ρ S t :=
  Set.inter_eq_left.2 fun _ h => h.1

lemma essInf_rep (hS : S ∈ priceSetAt A ρ t) (hts : t ≤ s) (hZ : Z ∈ LR A s) :
    IsEssInf A.P
      (fun m : {m : Ω → ℝ // m ∈ LinftyFull A.toFilteredSpace t ∧
          Z + m ∈ payoffImage A.P (S s) (ApiStep A ρ S t s)} =>
        fun ω => (m.1 ω : EReal))
      (phiS A ρ S t Z) := by
  have hS' := hS.1
  obtain ⟨hr, hr'⟩ := Phi_real hS hZ
  have hph := phiS_eq (ρ := ρ) hS' hZ t
  refine ⟨((Phi_FM hS' hZ t).congr hph.symm).neg.aemeasurable (A.F.le t), ?_, ?_⟩
  · rintro ⟨m, hm, hmem⟩
    have h1 := (mem_image hS' hts (full_add hZ (full_mono hts hm))).1 hmem
    filter_upwards [h1, Phi_cash (ρ := ρ) hS' hZ hm, hph, hr'] with ω h1 h2 h3 h4
    rw [h2, h4] at h1
    simp only [h3]
    rw [h4]
    have h1 : ((Phi A ρ S t Z ω).toReal : EReal) - (m ω : EReal) ≤ ((0 : ℝ) : EReal) := h1
    norm_cast at h1 ⊢
    linarith
  · intro W _ hW
    have hmem : Z + (fun ω => (Phi A ρ S t Z ω).toReal) ∈
        payoffImage A.P (S s) (ApiStep A ρ S t s) := by
      refine (mem_image hS' hts (full_add hZ (full_mono hts hr))).2 ?_
      filter_upwards [Phi_cash (ρ := ρ) hS' hZ hr, hr'] with ω h2 h4
      refine (le_of_eq h2).trans ?_
      nth_rewrite 1 [h4]
      norm_cast
      simp
    filter_upwards [hW ⟨_, hr, hmem⟩, hph, hr'] with ω h1 h3 h4
    rw [h3, h4]; exact h1

lemma betaStep_spec (hS : S ∈ priceSet A) (hts : t ≤ s) (hQ : Q ∈ Qe A S) :
    IsEssSup A.P
      (fun Z : AphiStep A ρ S t s => fun ω => ((-(Q[Z.1 | A.F t] ω) : ℝ) : EReal))
      (betaStep A ρ S t s Q) := by
  have := Qe_prob hQ
  have h := Qe_ae hQ
  have h1 : IsEssSup A.P (fun X : ApiStep A ρ S t s =>
      fun ω => ((-(Q[payoff (S s) X.1 | A.F t] ω) : ℝ) : EReal)) (betaStep A ρ S t s Q) :=
    ess_spec fun X => coe_aem (full_neg (cE_mem h (pay_mem hS le_rfl X.2.2) t))
  refine ⟨h1.1, ?_, ?_⟩
  · rintro ⟨Z, hZ⟩
    have hZ' := hZ
    rw [AphiStep_eq hS hts] at hZ'
    obtain ⟨X, hX, hZX⟩ := hZ'
    filter_upwards [h1.2.1 ⟨X, hX⟩, cE_congr h hZX t] with ω h2 h3
    rw [h3]; exact h2
  · intro W hW h2
    refine h1.2.2 W hW fun X => ?_
    exact h2 ⟨payoff (S s) X.1, (mem_AphiStep hS).2 ⟨pay_mem hS le_rfl X.2.2,
      ((mem_ApiStep hS hts).1 X.2).2⟩⟩

end Props

end ScalarMultiRisk.Aux

open MeasureTheory Pointwise ScalarMultiRisk ScalarMultiRisk.Aux

theorem solution {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSetStar A ρ)
    {t s : Fin (T + 1)} (hts : t ≤ s) :
    (∀ D : Set (Ω → Fin d → ℝ), D ⊆ LinftyFull A.toFilteredSpace s →
      D + Gamma A.toFilteredSpace S s ⊆ D →
      ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        (X ∈ D + Api A ρ S s ↔
          ∃ Y ∈ D, (fun ω => ((payoff (S s) Y ω : ℝ) : EReal)) =ᵐ[A.P]
            fun ω => -piS A ρ S s X ω)) ∧
    AphiStep A ρ S t s + Aphi A ρ S s =
      payoffImage A.P (S (Fin.last T)) (ApiStep A ρ S t s + Api A ρ S s) := by
  have hS1 : S ∈ priceSet A := (Set.mem_iInter.1 hS 0).1
  have hSs : S ∈ priceSetAt A ρ s := Set.mem_iInter.1 hS s
  constructor
  · intro D hD hG X hX
    constructor
    · rintro ⟨Y, hY, V, hV, rfl⟩
      have hYs := hD hY
      have hV' := (mem_Api hS1).1 hV
      obtain ⟨hr, hr'⟩ := Phi_real hSs (pay_memT hS1 hV'.1)
      refine ⟨Y + fun ω => (-(Phi A ρ S s (payoff (S (Fin.last T)) V) ω).toReal) • QKPSDP.e1 d,
        hG (Set.add_mem_add hY ⟨full_e1 (full_neg hr), ?_⟩), ?_⟩
      · filter_upwards [payoff_e1 hS1 s
          (fun ω => -(Phi A ρ S s (payoff (S (Fin.last T)) V) ω).toReal), hr', hV'.2]
          with ω h1 h2 h3
        rw [h1]
        rw [h2] at h3
        have h3 : ((Phi A ρ S s (payoff (S (Fin.last T)) V) ω).toReal : EReal) ≤ ((0 : ℝ) : EReal)
          := h3
        have := EReal.coe_le_coe_iff.1 h3
        linarith
      · have h4 := Phi_cash_payoff (ρ := ρ) hS1 hV'.1 hYs
        have h5 : (Y + V) = fun ω => V ω + Y ω := add_comm _ _
        change _ =ᵐ[A.P] fun ω => -Phi A ρ S s (payoff (S (Fin.last T)) (Y + V)) ω
        rw [h5]
        filter_upwards [payoff_e1 hS1 s
          (fun ω => -(Phi A ρ S s (payoff (S (Fin.last T)) V) ω).toReal), hr', h4] with ω h1 h2 h3
        rw [h3, h2]
        have h6 : payoff (S s) (Y + fun ω => (-(Phi A ρ S s (payoff (S (Fin.last T)) V)
            ω).toReal) • QKPSDP.e1 d) ω = payoff (S s) Y ω +
            payoff (S s) (fun ω => (-(Phi A ρ S s (payoff (S (Fin.last T)) V)
            ω).toReal) • QKPSDP.e1 d) ω := congrFun (payoff_add _ _ _) ω
        rw [h6, h1]
        norm_cast; ring
    · rintro ⟨Y, hY, h⟩
      have hYs := hD hY
      refine ⟨Y, hY, fun ω => X ω + -Y ω, (mem_Api hS1).2
        ⟨full_add hX (full_last (full_neg hYs)), ?_⟩, ?_⟩
      · filter_upwards [Phi_cash_payoff (ρ := ρ) hS1 hX (full_neg hYs), h,
          (Phi_real hSs (pay_memT hS1 hX)).2] with ω h1 h2 h3
        rw [h1]
        rw [piS_eq, h3] at h2
        rw [h3]
        have h4 : payoff (S s) (fun ω => -Y ω) ω = -payoff (S s) Y ω := by simp [payoff]
        rw [h4]
        have h5 : payoff (S s) Y ω = -(Phi A ρ S s (payoff (S (Fin.last T)) X) ω).toReal := by
          exact_mod_cast h2
        rw [h5]
        norm_cast
        simp
      · ext ω i; simp
  · ext W
    constructor
    · rintro ⟨Z1, hZ1, Z2, hZ2, rfl⟩
      have h1 := (mem_AphiStep hS1).1 hZ1
      have h2 := (mem_Aphi hS1).1 hZ2
      refine ⟨(fun ω => Z1 ω • QKPSDP.e1 d) + fun ω => Z2 ω • QKPSDP.e1 d,
        Set.add_mem_add ((mem_ApiStep hS1 hts).2 ⟨full_e1 h1.1, ?_⟩)
          ((mem_Api hS1).2 ⟨full_e1 h2.1, ?_⟩), ?_⟩
      · exact (Phi_congr hS1 h1.1 (payoff_e1 hS1 s Z1).symm t).symm.trans_le h1.2
      · exact (Phi_congr hS1 h2.1 (payoff_e1 hS1 _ Z2).symm s).symm.trans_le h2.2
      · filter_upwards [payoff_e1 hS1 (Fin.last T) Z1, payoff_e1 hS1 (Fin.last T) Z2]
          with ω h3 h4
        refine Eq.trans ?_ (congrFun (payoff_add _ _ _) ω).symm
        rw [h3, h4]; rfl
    · rintro ⟨_, ⟨X1, hX1, X2, hX2, rfl⟩, hW⟩
      have h1 := (mem_ApiStep hS1 hts).1 hX1
      have h2 := (mem_Api hS1).1 hX2
      have p1 := pay_mem hS1 le_rfl h1.1
      have p1' := pay_memT hS1 h1.1
      have p2 := pay_memT hS1 h2.1
      have h3 : (fun ω => payoff (S (Fin.last T)) X1 ω + payoff (S (Fin.last T)) X2 ω)
        ∈ LR A (Fin.last T) := full_add p1' p2
      have hW' : (fun ω => payoff (S (Fin.last T)) X1 ω + payoff (S (Fin.last T)) X2 ω)
          =ᵐ[A.P] W := by
        filter_upwards [hW] with ω h
        rw [h]; exact (congrFun (payoff_add _ _ _) ω).symm
      have hd : (fun ω => W ω - payoff (S s) X1 ω) ∈ LR A (Fin.last T) :=
        full_sub (full_congr h3 hW') (full_last p1)
      refine ⟨payoff (S s) X1, (mem_AphiStep hS1).2 ⟨p1, h1.2⟩,
        fun ω => W ω - payoff (S s) X1 ω, (mem_Aphi hS1).2 ⟨hd, ?_⟩, ?_⟩
      · refine Filter.EventuallyEq.trans_le (Phi_eq_of_cE hS1 hd p2 fun Q hQ => ?_) h2.2
        have := Qe_prob hQ
        have h := Qe_ae hQ
        filter_upwards [cE_sub h (full_congr h3 hW') p1 s, cE_congr h hW' s,
          cE_add h p1' p2 s, mart hS1 hQ le_rfl h1.1] with ω h4 h5 h6 h7
        rw [h4, ← h5, h6, h7]; ring
      · ext ω; simp
