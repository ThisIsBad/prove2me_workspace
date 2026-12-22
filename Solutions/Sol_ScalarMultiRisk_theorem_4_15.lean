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

/-! ### Pasting of equivalent martingale measures -/

section Paste
variable {A : Market Ω T d} {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q V Q' : Measure Ω}
  {t s u : Fin (T + 1)} {D : Set Ω}

/-- `Q'` is `Q` on `F_s`, and after `s` it is `V` on `D` and `Q` off `D`. -/
structure IsPaste (A : Market Ω T d) (Q V Q' : Measure Ω) (s : Fin (T + 1)) (D : Set Ω) :
    Prop where
  prob : IsProbabilityMeasure Q'
  ae_eq : ae Q' = ae A.P
  low : ∀ B, MeasurableSet[A.F s] B → Q' B = Q B
  high : ∀ t, s ≤ t → ∀ f ∈ LR A (Fin.last T), ∀ᵐ ω ∂A.P,
    (ω ∈ D → (Q'[f | A.F t]) ω = (V[f | A.F t]) ω) ∧
    (ω ∉ D → (Q'[f | A.F t]) ω = (Q[f | A.F t]) ω)

lemma exists_paste [IsProbabilityMeasure Q] [IsProbabilityMeasure V] (hQ : ae Q = ae A.P)
    (hR : ae V = ae A.P) (hD : MeasurableSet[A.F s] D) : ∃ Q', IsPaste A Q V Q' s D := by
  classical
  have hm : A.F s ≤ m0 := A.F.le s
  have hQR : Q ≪ V := Measure.ae_le_iff_absolutelyContinuous.1 (hQ.trans hR.symm).le
  have hRQ : V ≪ Q := Measure.ae_le_iff_absolutelyContinuous.1 (hR.trans hQ.symm).le
  have hac : Q.trim hm ≪ V.trim hm := hQR.trim hm
  have hac' : V.trim hm ≪ Q.trim hm := hRQ.trim hm
  set k : Ω → ENNReal := (Q.trim hm).rnDeriv (V.trim hm) with hkdef
  have hk : Measurable[A.F s] k := Measure.measurable_rnDeriv _ _
  have hk0 : Measurable k := hk.mono hm le_rfl
  have hkB : ∀ B, MeasurableSet[A.F s] B → ∫⁻ ω in B, k ω ∂V = Q B := by
    intro B hB
    rw [← setLIntegral_trim hm hk hB, Measure.setLIntegral_rnDeriv hac,
      trim_measurableSet_eq hm hB]
  have hkpos : ∀ᵐ ω ∂V, k ω ≠ 0 := by
    have h1 := Measure.rnDeriv_pos hac
    have h2 : ∀ᵐ ω ∂(V.trim hm), 0 < k ω := hac'.ae_le h1
    filter_upwards [ae_of_ae_trim hm h2] with ω h using h.ne'
  have hkint : ∫⁻ ω, k ω ∂V ≠ ⊤ := by
    rw [← setLIntegral_univ, hkB _ MeasurableSet.univ]
    exact measure_ne_top _ _
  have hkfin : ∀ᵐ ω ∂V, k ω < ⊤ := ae_lt_top hk0 hkint
  set N : Measure Ω := V.withDensity k with hN
  have hNB : ∀ B, MeasurableSet[A.F s] B → N B = Q B := fun B hB => by
    rw [hN, withDensity_apply _ (hm _ hB), hkB B hB]
  have hNfin : IsFiniteMeasure N := ⟨by
    rw [hNB _ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have hNR : N ≪ V := withDensity_absolutelyContinuous _ _
  have hRN : V ≪ N := withDensity_absolutelyContinuous' hk0.aemeasurable hkpos
  have hD0 : MeasurableSet D := hm _ hD
  set Q' : Measure Ω := N.restrict D + Q.restrict Dᶜ with hQ'
  have hlow : ∀ B, MeasurableSet[A.F s] B → Q' B = Q B := by
    intro B hB
    rw [hQ', Measure.add_apply, Measure.restrict_apply (hm _ hB), Measure.restrict_apply (hm _ hB),
      hNB _ (hB.inter hD), ← Set.sdiff_eq, measure_inter_add_sdiff _ hD0]
  have hprob : IsProbabilityMeasure Q' := ⟨by
    rw [hlow _ MeasurableSet.univ]; exact measure_univ⟩
  have hQ'P : Q' ≪ Q := by
    refine Measure.AbsolutelyContinuous.add_left ?_ ?_
    · exact Measure.restrict_le_self.absolutelyContinuous.trans (hNR.trans hRQ)
    · exact Measure.restrict_le_self.absolutelyContinuous
  have hPQ' : Q ≪ Q' := by
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    rw [hQ', Measure.add_apply, add_eq_zero, Measure.restrict_apply hB,
      Measure.restrict_apply hB] at h0
    have h1 := (hQR.trans hRN) h0.1
    rw [← measure_inter_add_sdiff B hD0, h1, Set.sdiff_eq, h0.2, add_zero]
  have hae : ae Q' = ae A.P := by
    rw [← hQ]
    exact le_antisymm (Measure.ae_le_iff_absolutelyContinuous.2 hQ'P)
      (Measure.ae_le_iff_absolutelyContinuous.2 hPQ')
  refine ⟨Q', hprob, hae, hlow, fun t hst f hf => ?_⟩
  have hmt : A.F t ≤ m0 := A.F.le t
  have hDt : MeasurableSet[A.F t] D := A.F.mono hst _ hD
  set g : Ω → ℝ := D.piecewise (V[f | A.F t]) (Q[f | A.F t]) with hg
  have hgm : g ∈ LR A t := full_ind hDt (cE_mem hR hf t) (cE_mem hQ hf t)
  have split : ∀ h ∈ LR A (Fin.last T), ∀ B, MeasurableSet B → ∫ ω in B, h ω ∂Q' =
      ∫ ω in B ∩ D, h ω ∂N + ∫ ω in B ∩ Dᶜ, h ω ∂Q := by
    intro h hh B hB
    have h1 : Q'.restrict B = N.restrict (B ∩ D) + Q.restrict (B ∩ Dᶜ) := by
      rw [hQ', Measure.restrict_add, Measure.restrict_restrict hB, Measure.restrict_restrict hB]
    have h2 : Integrable h (Q'.restrict B) := (full_integrable hh hae).restrict
    rw [h1] at h2 ⊢
    exact integral_add_measure (integrable_add_measure.1 h2).1 (integrable_add_measure.1 h2).2
  have hkr : StronglyMeasurable[A.F t] fun ω => (k ω).toReal :=
    ((hk.mono (A.F.mono hst) le_rfl).ennreal_toReal).stronglyMeasurable
  have hkri : Integrable (fun ω => (k ω).toReal) V :=
    integrable_toReal_of_lintegral_ne_top hk0.aemeasurable hkint
  have hkf : Integrable (fun ω => (k ω).toReal * f ω) V := by
    obtain ⟨h1, C, h2⟩ := mem_full.1 hf
    refine Integrable.mul_bdd (c := C) hkri ((aesm_ac hR h1).mono (A.F.le _)) ?_
    rw [hR]; exact h2
  have conv : ∀ C, MeasurableSet C → ∀ h : Ω → ℝ, ∫ ω in C, h ω ∂N =
      ∫ ω in C, (k ω).toReal * h ω ∂V := by
    intro C hC h
    rw [hN, setIntegral_withDensity_eq_setIntegral_toReal_smul hk0
      (ae_restrict_of_ae hkfin) _ hC]
    rfl
  have keyR : ∀ C, MeasurableSet[A.F t] C → ∫ ω in C, (V[f | A.F t]) ω ∂N =
      ∫ ω in C, f ω ∂N := by
    intro C hC
    rw [conv C (hmt _ hC), conv C (hmt _ hC), ← setIntegral_condExp hmt hkf hC]
    refine setIntegral_congr_ae (hmt _ hC) ?_
    have := condExp_mul_of_stronglyMeasurable_left (μ := V) hkr hkf (full_integrable hf hR)
    filter_upwards [this] with ω h _
    exact h.symm
  have hfinal : g =ᵐ[Q'] Q'[f | A.F t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmt (full_integrable hf hae)
      (fun B hB _ => (full_integrable hgm hae).integrableOn) (fun B hB _ => ?_)
      (aesm_ac hae (mem_full.1 hgm).1)
    rw [split g (full_last hgm) B (hmt _ hB), split f hf B (hmt _ hB)]
    congr 1
    · rw [← keyR _ (hB.inter hDt)]
      refine setIntegral_congr_fun (hmt _ (hB.inter hDt)) fun ω hω => ?_
      simp [hg, hω.2]
    · rw [← setIntegral_condExp hmt (full_integrable hf hQ) (hB.inter hDt.compl)]
      refine setIntegral_congr_fun (hmt _ (hB.inter hDt.compl)) fun ω hω => ?_
      exact Set.piecewise_eq_of_notMem _ _ _ hω.2
  filter_upwards [(ae_tr hae).1 hfinal] with ω h
  rw [← h]
  exact ⟨fun h1 => by simp [hg, h1], fun h1 => by simp [hg, h1]⟩

lemma IsPaste.trim (h : IsPaste A Q V Q' s D) : Q'.trim (A.F.le s) = Q.trim (A.F.le s) := by
  refine @Measure.ext _ (A.F s) _ _ fun B hB => ?_
  rw [trim_measurableSet_eq _ hB, trim_measurableSet_eq _ hB, h.low B hB]

lemma IsPaste.setIntegral (h : IsPaste A Q V Q' s D) {f : Ω → ℝ} (hf : StronglyMeasurable[A.F s] f)
    {B : Set Ω} (hB : MeasurableSet[A.F s] B) : ∫ ω in B, f ω ∂Q' = ∫ ω in B, f ω ∂Q := by
  rw [setIntegral_trim (A.F.le s) hf hB, h.trim, ← setIntegral_trim (A.F.le s) hf hB]

lemma IsPaste.integrable (h : IsPaste A Q V Q' s D) {f : Ω → ℝ}
    (hf : StronglyMeasurable[A.F s] f) (hi : Integrable f Q) : Integrable f Q' := by
  have h1 := hi.trim (A.F.le s) hf
  rw [← h.trim] at h1
  exact integrable_of_integrable_trim _ h1

lemma IsPaste.cE_low (h : IsPaste A Q V Q' s D) [IsProbabilityMeasure Q] (hQ : ae Q = ae A.P)
    (hts : t ≤ s) {f : Ω → ℝ} (hf : f ∈ LR A s) : Q'[f | A.F t] =ᵐ[A.P] Q[f | A.F t] := by
  have := h.prob
  obtain ⟨f', hf', hff⟩ := (mem_full.1 hf).1
  have h1 := cE_congr h.ae_eq hff t
  have h2 := cE_congr hQ hff t
  refine h1.trans (Filter.EventuallyEq.trans ?_ h2.symm)
  have hi : Integrable f' Q := (full_integrable (full_congr hf hff) hQ)
  refine (ae_tr h.ae_eq).1 (ae_eq_condExp_of_forall_setIntegral_eq (A.F.le t)
    (h.integrable hf' hi) (fun B hB _ => ?_) (fun B hB _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  · exact (h.integrable (stronglyMeasurable_condExp.mono (A.F.mono hts))
      integrable_condExp).integrableOn
  · rw [h.setIntegral (stronglyMeasurable_condExp.mono (A.F.mono hts)) (A.F.mono hts _ hB),
      h.setIntegral hf' (A.F.mono hts _ hB), setIntegral_condExp (A.F.le t) hi hB]

lemma IsPaste.condLExp_low (h : IsPaste A Q V Q' s D) [IsProbabilityMeasure Q]
    (hQ : ae Q = ae A.P) (hts : t ≤ s) {f f' : Ω → ENNReal} (hf' : Measurable[A.F s] f')
    (hff : f =ᵐ[A.P] f') : condLExp (A.F t) Q' f =ᵐ[A.P] condLExp (A.F t) Q f := by
  have := h.prob
  have h1 := (ae_tr h.ae_eq).1 (condLExp_congr_ae (mΩ := A.F t) ((ae_tr h.ae_eq).2 hff))
  have h2 := (ae_tr hQ).1 (condLExp_congr_ae (mΩ := A.F t) ((ae_tr hQ).2 hff))
  refine h1.trans (Filter.EventuallyEq.trans ?_ h2.symm)
  have key : ∀ g : Ω → ENNReal, Measurable[A.F s] g → ∀ B, MeasurableSet[A.F s] B →
      ∫⁻ ω in B, g ω ∂Q' = ∫⁻ ω in B, g ω ∂Q := by
    intro g hg B hB
    rw [← setLIntegral_trim (A.F.le s) hg hB, h.trim, setLIntegral_trim (A.F.le s) hg hB]
  refine (ae_tr h.ae_eq).1 (ae_eq_condLExp (A.F.le t) Q' f' (measurable_condLExp _ _ _)
    fun B hB => ?_).symm
  rw [key _ ((measurable_condLExp _ _ _).mono (A.F.mono hts) le_rfl) B (A.F.mono hts _ hB),
    key _ hf' B (A.F.mono hts _ hB), setLIntegral_condLExp (A.F.le t) _ _ hB]

lemma IsPaste.mem_Qe [NeZero d] (h : IsPaste A Q V Q' s D) (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S)
    (hR : V ∈ Qe A S) : Q' ∈ Qe A S := by
  have := h.prob
  have := Qe_prob hQ
  have hf := fun i => full_coord (S_mem hS (Fin.last T)) i
  have hhigh : ∀ t, s ≤ t → ∀ i, (fun ω => S t ω i) =ᵐ[A.P]
      Q'[fun ω => S (Fin.last T) ω i | A.F t] := by
    intro t hst i
    filter_upwards [h.high t hst _ (hf i), hQ.2.2.2.1 t i, hR.2.2.2.1 t i] with ω h1 h2 h3
    by_cases hω : ω ∈ D
    · rw [h1.1 hω, ← h3]
    · rw [h1.2 hω, ← h2]
  refine ⟨h.prob, Measure.ae_le_iff_absolutelyContinuous.1 h.ae_eq.le,
    Measure.ae_le_iff_absolutelyContinuous.1 h.ae_eq.ge, fun t i => ?_, ?_, ?_⟩
  · rcases le_total s t with hst | hts
    · exact hhigh t hst i
    · calc (fun ω => S t ω i) =ᵐ[A.P] Q[fun ω => S (Fin.last T) ω i | A.F t] := hQ.2.2.2.1 t i
        _ =ᵐ[A.P] Q[Q[fun ω => S (Fin.last T) ω i | A.F s] | A.F t] :=
          (cE_tower (Qe_ae hQ) hts _).symm
        _ =ᵐ[A.P] Q[fun ω => S s ω i | A.F t] :=
          cE_congr (Qe_ae hQ) (hQ.2.2.2.1 s i).symm t
        _ =ᵐ[A.P] Q'[fun ω => S s ω i | A.F t] :=
          (h.cE_low (Qe_ae hQ) hts (full_coord (S_mem hS s) i)).symm
        _ =ᵐ[A.P] Q'[Q'[fun ω => S (Fin.last T) ω i | A.F s] | A.F t] :=
          cE_congr h.ae_eq (hhigh s le_rfl i) t
        _ =ᵐ[A.P] _ := cE_tower h.ae_eq hts _
  · obtain ⟨h1, C, h2⟩ := mem_full.1 (S_mem hS (Fin.last T))
    refine Integrable.smul_bdd (C := C) Measure.integrable_toReal_rnDeriv
      (h1.mono (A.F.le _)) h2
  · intro u hu
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu.2.2, (hS (Fin.last T)).1.2.2] with ω h1 h2
    have := h2 _ h1
    simp only [Pi.zero_apply, smul_dotProduct]
    exact mul_nonneg ENNReal.toReal_nonneg this

end Paste

/-! ### Conditional Lebesgue expectation -/

section CL
variable {A : Market Ω T d} {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q : Measure Ω}
  {t s u : Fin (T + 1)} {f g : Ω → ℝ} {b c : Ω → ENNReal}

lemma le_tr (h : ae Q = ae A.P) {α : Type*} [LE α] {f g : Ω → α} :
    f ≤ᵐ[Q] g ↔ f ≤ᵐ[A.P] g := by
  unfold Filter.EventuallyLE; rw [h]

lemma cL_congr (h : ae Q = ae A.P) (hb : b =ᵐ[A.P] c) (t : Fin (T + 1)) :
    condLExp (A.F t) Q b =ᵐ[A.P] condLExp (A.F t) Q c :=
  (ae_tr h).1 (condLExp_congr_ae ((ae_tr h).2 hb))

lemma cL_mono (h : ae Q = ae A.P) (hb : b ≤ᵐ[A.P] c) (t : Fin (T + 1)) :
    condLExp (A.F t) Q b ≤ᵐ[A.P] condLExp (A.F t) Q c :=
  (le_tr h).1 (condLExp_mono ((le_tr h).2 hb))

lemma aem_tr (h : ae Q = ae A.P) {α : Type*} [MeasurableSpace α] {f : Ω → α}
    (hf : AEMeasurable f A.P) : AEMeasurable f Q := by
  obtain ⟨g, hg, h'⟩ := hf
  exact ⟨g, hg, (ae_tr h).2 h'⟩

lemma full_max (hf : f ∈ LR A s) : (fun ω => max (f ω) 0) ∈ LR A s := by
  obtain ⟨h1, C, h2⟩ := mem_full.1 hf
  refine mem_full.2 ⟨(continuous_id.max continuous_const).comp_aestronglyMeasurable h1, C, ?_⟩
  filter_upwards [h2] with ω h
  rw [Real.norm_eq_abs] at h ⊢
  have := abs_le.1 h
  rw [abs_le]
  exact ⟨by linarith [le_max_right (f ω) 0, abs_nonneg (f ω)], max_le this.2
    ((abs_nonneg _).trans h)⟩

variable [IsProbabilityMeasure Q]

lemma cL_add (h : ae Q = ae A.P) (hb : AEMeasurable b A.P) (c : Ω → ENNReal) (t : Fin (T + 1)) :
    condLExp (A.F t) Q (fun ω => b ω + c ω) =ᵐ[A.P]
      fun ω => condLExp (A.F t) Q b ω + condLExp (A.F t) Q c ω :=
  (ae_tr h).1 (condLExp_add_left c (aem_tr h hb))

lemma cL_ofReal (h : ae Q = ae A.P) (hf : f ∈ LR A s) (h0 : ∀ᵐ ω ∂A.P, 0 ≤ f ω)
    (t : Fin (T + 1)) : condLExp (A.F t) Q (fun ω => ENNReal.ofReal (f ω)) =ᵐ[A.P]
      fun ω => ENNReal.ofReal ((Q[f | A.F t]) ω) :=
  (ae_tr h).1 (condLExp_ofReal _ (full_integrable hf h)
    (by unfold Filter.EventuallyLE; rw [h]; exact h0))

lemma cL_ge (h : ae Q = ae A.P) (hf : f ∈ LR A s)
    (hb : ∀ᵐ ω ∂A.P, (f ω : EReal) ≤ (b ω : EReal)) (t : Fin (T + 1)) :
    ∀ᵐ ω ∂A.P, (((Q[f | A.F t]) ω : ℝ) : EReal) ≤ (condLExp (A.F t) Q b ω : EReal) := by
  have h1 : (fun ω => ENNReal.ofReal (max (f ω) 0)) ≤ᵐ[A.P] b := by
    filter_upwards [hb] with ω hb
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
      max_eq_left (le_max_right _ _)]
    rcases le_total (f ω) 0 with h2 | h2
    · rw [max_eq_right h2]; exact EReal.coe_ennreal_nonneg _
    · rw [max_eq_left h2]; exact hb
  filter_upwards [cL_mono h h1 t, cL_ofReal h (full_max hf)
    (Eventually.of_forall fun _ => le_max_right _ _) t,
    cE_mono h hf (full_max hf) (Eventually.of_forall fun _ => le_max_left _ _) t] with ω h2 h3 h4
  rw [h3, ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal] at h2
  refine le_trans ?_ h2
  exact EReal.coe_le_coe_iff.2 (h4.trans (le_max_left _ _))

lemma cL_iSup (h : ae Q = ae A.P) {b : ℕ → Ω → ENNReal} (hm : ∀ n, AEMeasurable (b n) A.P)
    (hmono : ∀ᵐ ω ∂A.P, Monotone fun n => b n ω) (t : Fin (T + 1)) :
    (fun ω => ⨆ n, condLExp (A.F t) Q (b n) ω) =ᵐ[A.P]
      condLExp (A.F t) Q (fun ω => ⨆ n, b n ω) := by
  refine (ae_tr h).1 (ae_eq_condLExp (A.F.le t) Q _
    (Measurable.iSup fun n => measurable_condLExp _ _ _) fun B hB => ?_)
  have h1 : ∀ᵐ ω ∂Q, Monotone fun n => condLExp (A.F t) Q (b n) ω := by
    have : ∀ n, condLExp (A.F t) Q (b n) ≤ᵐ[Q] condLExp (A.F t) Q (b (n + 1)) := fun n => by
      refine condLExp_mono ((le_tr h).2 ?_)
      filter_upwards [hmono] with ω h using h n.le_succ
    filter_upwards [ae_all_iff.2 this] with ω h using monotone_nat_of_le_succ h
  have h2 : ∀ᵐ ω ∂Q, Monotone fun n => b n ω := by rw [h]; exact hmono
  rw [lintegral_iSup' (fun n => (measurable_condLExp' _ _ _).aemeasurable) (ae_restrict_of_ae h1),
    lintegral_iSup' (fun n => (aem_tr h (hm n)).restrict) (ae_restrict_of_ae h2)]
  exact iSup_congr fun n => setLIntegral_condLExp (A.F.le t) Q (b n) hB

end CL

/-! ### The penalty under normalization -/

section Pen
variable [NeZero d] {A : Market Ω T d} {ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ}
  {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q : Measure Ω} {t s u : Fin (T + 1)} {Z Z' : Ω → ℝ}

/-- Acceptable payoffs at time `s`. -/
abbrev Acc (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) (s : Fin (T + 1)) : Set (Ω → ℝ) :=
  {Z | Z ∈ LR A (Fin.last T) ∧ Phi A ρ S s Z ≤ᵐ[A.P] 0}

lemma beta_ge (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S)
    (hZ : Z ∈ Acc A ρ S s) :
    ∀ᵐ ω ∂A.P, ((-(Q[Z | A.F s] ω) : ℝ) : EReal) ≤ beta A ρ s Q S ω := by
  filter_upwards [Phi_ge hS hZ.1 s hQ, hZ.2, beta_ne_bot hρ hS hQ s] with ω h1 h2 h3
  have h4 := h1.trans h2
  simp only [dualTerm, Pi.zero_apply] at h4
  generalize beta A ρ s Q S ω = b at h3 h4 ⊢
  induction b with
  | bot => exact absurd rfl h3
  | top => exact le_top
  | coe b => 
    have h4 : -(b : EReal) - ((Q[Z | A.F s] ω : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := h4
    norm_cast at h4 ⊢
    linarith

lemma beta_spec' (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S)
    (s : Fin (T + 1)) : IsEssSup A.P (fun Z : Acc A ρ S s =>
      fun ω => ((-(Q[Z.1 | A.F s] ω) : ℝ) : EReal)) (beta A ρ s Q S) := by
  have h := beta_spec (ρ := ρ) hS hQ s
  refine ⟨h.1, fun Z => beta_ge hρ hS hQ Z.2, fun W hW h1 => h.2.2 W hW fun X => ?_⟩
  have hX := pay_memT hS X.2.1
  refine h1 ⟨payoff (S (Fin.last T)) X.1, hX, ?_⟩
  refine Phi_le hS hX aemeasurable_const fun R hR => ?_
  filter_upwards [(beta_spec (ρ := ρ) hS hR s).2.1 X] with ω h2
  simp only [dualTerm, Pi.zero_apply]
  generalize beta A ρ s R S ω = b at h2 ⊢
  induction b with
  | bot => simp at h2
  | top => simp
  | coe b =>
    change -(b : EReal) - ((R[payoff (S (Fin.last T)) X.1 | A.F s] ω : ℝ) : EReal)
      ≤ ((0 : ℝ) : EReal)
    norm_cast at h2 ⊢
    linarith

lemma zero_acc (hn : Phi A ρ S s (fun _ => 0) =ᵐ[A.P] 0) : (fun _ => 0) ∈ Acc A ρ S s :=
  ⟨full_const _, hn.le⟩

lemma beta_nonneg (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S)
    (hn : Phi A ρ S s (fun _ => 0) =ᵐ[A.P] 0) : ∀ᵐ ω ∂A.P, 0 ≤ beta A ρ s Q S ω := by
  have := Qe_prob hQ
  filter_upwards [beta_ge hρ hS hQ (zero_acc hn),
    cE_self (Qe_ae hQ) (full_const (t := s) (0 : ℝ))] with ω h1 h2
  rw [h2] at h1
  simpa using h1

/-- The penalty as a nonnegative extended function. -/
noncomputable def bE (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) (s : Fin (T + 1)) (Q : Measure Ω) : Ω → ENNReal :=
  fun ω => (beta A ρ s Q S ω).toENNReal

lemma bE_coe (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S)
    (hn : Phi A ρ S s (fun _ => 0) =ᵐ[A.P] 0) :
    ∀ᵐ ω ∂A.P, (bE A ρ S s Q ω : EReal) = beta A ρ s Q S ω := by
  filter_upwards [beta_nonneg hρ hS hQ hn] with ω h
  exact EReal.coe_toENNReal h

/-- `bE` has an `F_s`-measurable version. -/
lemma bE_ver (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) (s : Fin (T + 1)) :
    ∃ b : Ω → ENNReal, Measurable[A.F s] b ∧ bE A ρ S s Q =ᵐ[A.P] b := by
  obtain ⟨g, hg, h⟩ := beta_FM (ρ := ρ) hS hQ s
  refine ⟨fun ω => (g ω).toENNReal, measurable_ereal_toENNReal.comp hg, ?_⟩
  filter_upwards [h] with ω h
  simp [bE, h]

lemma bE_aem (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) (s : Fin (T + 1)) :
    AEMeasurable (bE A ρ S s Q) A.P := by
  obtain ⟨b, hb, h⟩ := bE_ver (ρ := ρ) hS hQ s
  exact ⟨b, hb.mono (A.F.le s) le_rfl, h⟩

lemma acc_pw (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A) {D : Set Ω}
    [DecidablePred (· ∈ D)] (hD : MeasurableSet[A.F s] D) (hZ : Z ∈ Acc A ρ S s)
    (hZ' : Z' ∈ Acc A ρ S s) : D.piecewise Z Z' ∈ Acc A ρ S s := by
  have hl : D.piecewise (fun _ => (1 : ℝ)) (fun _ => 0) ∈ LR A s :=
    full_ind hD (full_const _) (full_const _)
  have h1 := Phi_convex hρ hS hZ.1 hZ'.1 hl (Eventually.of_forall fun ω => by
    by_cases h : ω ∈ D <;> simp [h])
  have h2 : (fun ω => D.piecewise (fun _ => (1 : ℝ)) (fun _ => 0) ω * Z ω +
      (1 - D.piecewise (fun _ => (1 : ℝ)) (fun _ => 0) ω) * Z' ω) = D.piecewise Z Z' := by
    ext ω; by_cases h : ω ∈ D <;> simp [h]
  rw [h2] at h1
  refine ⟨full_ind (A.F.mono (Fin.le_last s) _ hD) hZ.1 hZ'.1, ?_⟩
  filter_upwards [h1, hZ.2, hZ'.2] with ω h1 h3 h4
  refine h1.trans ?_
  by_cases h : ω ∈ D
  · simpa [h] using h3
  · simpa [h] using h4

/-- Two real `F_s`-measurable functions are compared on an `F_s`-set. -/
lemma exists_cmp {f g : Ω → EReal} (hf : FM (A.F s) A.P f) (hg : FM (A.F s) A.P g) :
    ∃ D, MeasurableSet[A.F s] D ∧ ∀ᵐ ω ∂A.P, ω ∈ D ↔ g ω ≤ f ω := by
  obtain ⟨f', hf', h1⟩ := hf
  obtain ⟨g', hg', h2⟩ := hg
  refine ⟨{ω | g' ω ≤ f' ω}, measurableSet_le hg' hf', ?_⟩
  filter_upwards [h1, h2] with ω h1 h2
  rw [h1, h2]

/-- The penalty is an increasing limit of nonnegative bounded terms. -/
lemma beta_seq (hρ : StandingAssumptions A ρ) (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S)
    (hn : Phi A ρ S s (fun _ => 0) =ᵐ[A.P] 0) : ∃ V : ℕ → Ω → ℝ, (∀ n, V n ∈ Acc A ρ S s) ∧
      ∀ᵐ ω ∂A.P, (∀ n, 0 ≤ -(Q[V n | A.F s] ω)) ∧
        (Monotone fun n => ENNReal.ofReal (-(Q[V n | A.F s] ω))) ∧
        ⨆ n, ENNReal.ofReal (-(Q[V n | A.F s] ω)) = bE A ρ S s Q ω := by
  classical
  have := Qe_prob hQ
  have h := Qe_ae hQ
  have hF : ∀ Z : Acc A ρ S s, FM (A.F s) A.P fun ω => ((-(Q[Z.1 | A.F s] ω) : ℝ) : EReal) :=
    fun Z => FM_coe (mem_full.1 (full_neg (cE_mem h Z.2.1 s))).1
  have hdir : IsUpwardDirected A.P (fun Z : Acc A ρ S s =>
      fun ω => ((-(Q[Z.1 | A.F s] ω) : ℝ) : EReal)) := by
    intro Z Z'
    obtain ⟨D, hD, hD'⟩ := exists_cmp (hF Z) (hF Z')
    refine ⟨⟨D.piecewise Z.1 Z'.1, acc_pw hρ hS hD Z.2 Z'.2⟩, ?_⟩
    have h1 := cE_mem h Z.2.1 s
    have h2 : Q[D.piecewise Z.1 Z'.1 | A.F s] =ᵐ[A.P]
        D.piecewise (Q[Z.1 | A.F s]) (Q[Z'.1 | A.F s]) := by
      have hl : D.piecewise (fun _ => (1 : ℝ)) (fun _ => 0) ∈ LR A s :=
        full_ind hD (full_const _) (full_const _)
      have hl' := full_sub (full_const (B := A.toFilteredSpace) (t := s) (1 : ℝ)) hl
      have h2 : D.piecewise Z.1 Z'.1 = (fun ω => D.piecewise (fun _ => (1 : ℝ)) (fun _ => 0) ω *
          Z.1 ω + (1 - D.piecewise (fun _ => (1 : ℝ)) (fun _ => 0) ω) * Z'.1 ω) := by
        ext ω; by_cases h : ω ∈ D <;> simp [h]
      rw [h2]
      filter_upwards [cE_add h (s := Fin.last T) (u := Fin.last T) (full_smul (full_last hl) Z.2.1)
        (full_smul (full_last hl') Z'.2.1) s, cE_mul h hl Z.2.1, cE_mul h hl' Z'.2.1] with ω a b c
      refine a.trans ?_
      refine (congrArg₂ (· + ·) b c).trans ?_
      by_cases h : ω ∈ D <;> simp [h]
    constructor
    · filter_upwards [h2, hD'] with ω h2 h3
      rw [h2]
      by_cases h4 : ω ∈ D
      · simp [h4]
      · have := lt_of_not_ge (fun h5 => h4 (h3.2 h5))
        simpa [h4] using this.le
    · filter_upwards [h2, hD'] with ω h2 h3
      rw [h2]
      by_cases h4 : ω ∈ D
      · simpa [h4] using h3.1 h4
      · simp [h4]
  obtain ⟨V, hV⟩ := ess_seq (fun Z => (hF Z).aemeasurable (A.F.le s)) hdir
    ⟨_, zero_acc hn⟩ (beta_spec' hρ hS hQ s)
  refine ⟨fun n => (V n).1, fun n => (V n).2, ?_⟩
  filter_upwards [hV, cE_self h (full_const (t := s) (0 : ℝ))] with ω ⟨h1, h2, h3⟩ h4
  rw [h4] at h1
  have h5 : ∀ n, 0 ≤ -(Q[(V n).1 | A.F s] ω) := fun n => by
    have := h1.trans (h2 (Nat.zero_le n))
    simpa using this
  have h6 : Monotone fun n => ENNReal.ofReal (-(Q[(V n).1 | A.F s] ω)) := fun m n hmn =>
    ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.1 (h2 hmn))
  refine ⟨h5, h6, ?_⟩
  have h7 := iSup_eq_of_tendsto h2 h3
  apply le_antisymm
  · refine iSup_le fun n => ?_
    rw [bE, ← h7]
    have := le_iSup (fun n => ((-(Q[(V n).1 | A.F s] ω) : ℝ) : EReal)) n
    simpa using EReal.toENNReal_le_toENNReal this
  · have h8 : beta A ρ s Q S ω ≤ ((⨆ n, ENNReal.ofReal (-(Q[(V n).1 | A.F s] ω)) : ENNReal) : EReal)
      := by
      rw [← h7]
      refine iSup_le fun n => ?_
      refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iSup _ n))
      rw [EReal.coe_ennreal_ofReal, max_eq_left (h5 n)]
    simpa [bE] using EReal.toENNReal_le_toENNReal h8

end Pen

/-! ### Pointwise inequalities -/

lemma pt_sum {β : EReal} {y : ℝ} {v : ℕ → ℝ} {L : ENNReal} (hL : ⨆ n, ENNReal.ofReal (v n) = L)
    (h : ∀ n, ((y + v n : ℝ) : EReal) ≤ β) (h0 : (y : EReal) ≤ β) : (y : EReal) + L ≤ β := by
  induction β with
  | bot => simp at h0
  | top => exact le_top
  | coe b =>
    norm_cast at h0
    have h1 : L ≤ ENNReal.ofReal (b - y) := by
      rw [← hL]
      refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      have := EReal.coe_le_coe_iff.1 (h n)
      linarith
    have h2 := EReal.coe_ennreal_le_coe_ennreal_iff.2 h1
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith)] at h2
    refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
    norm_cast; ring

lemma pt_a {bs L : EReal} {e m z : ℝ} (h1 : ((e - m : ℝ) : EReal) ≤ bs)
    (h2 : ((-e - z : ℝ) : EReal) ≤ L) : -(bs + L) - (z : EReal) ≤ (m : EReal) := by
  induction bs with
  | bot => exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  | top =>
    induction L with
    | bot => exact absurd (le_bot_iff.1 h2) (EReal.coe_ne_bot _)
    | top => simp
    | coe l => simp
  | coe b =>
    induction L with
    | bot => exact absurd (le_bot_iff.1 h2) (EReal.coe_ne_bot _)
    | top => simp
    | coe l =>
      norm_cast at h1 h2 ⊢
      linarith

lemma pt_b {bs : EReal} {p e ε C : ℝ} (hC : 0 ≤ C) {L Lw : ENNReal} {Ln δ M : ℕ → ENNReal}
    {en : ℕ → ℝ} (h0 : bs ≠ ⊥) (h1 : ∀ n, -(bs + (Ln n : EReal)) - (en n : EReal) ≤ (p : EReal))
    (h2 : ∀ n, Ln n + ENNReal.ofReal (2 * C) ≤ ENNReal.ofReal (-e + (ε + 2 * C) - en n) + δ n)
    (h2' : ∀ n, 0 ≤ -e + (ε + 2 * C) - en n) (h3 : Lw = L + ENNReal.ofReal (2 * C))
    (h4 : ∀ n, M n + δ n = Lw) (h5 : ⨆ n, M n = Lw) :
    -(bs + (L : EReal)) - ((-e : ℝ) : EReal) ≤ ((p + ε : ℝ) : EReal) := by
  induction bs with
  | bot => exact absurd rfl h0
  | top => simp
  | coe b =>
    by_cases hL : L = ⊤
    · subst hL; simp
    by_contra hcon
    push Not at hcon
    lift L to NNReal using hL
    have hcon' : p + ε < -(b + (L : ℝ)) - (-e) := by
      have : ((L : NNReal) : ENNReal) = ENNReal.ofReal (L : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      rw [this, EReal.coe_ennreal_ofReal, max_eq_left (NNReal.coe_nonneg L)] at hcon
      exact_mod_cast hcon
    set η : ℝ := -(b + (L : ℝ)) - (-e) - (p + ε) with hη
    have hηpos : 0 < η := by linarith
    have hδ : ∀ n, ENNReal.ofReal η ≤ δ n := by
      intro n
      have a1 := h1 n
      have a2 := h2 n
      by_cases hd : δ n = ⊤
      · rw [hd]; exact le_top
      lift δ n to NNReal using hd with dn
      have hl : Ln n ≠ ⊤ := by
        intro h
        rw [h, top_add, top_le_iff] at a2
        exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩ a2
      lift Ln n to NNReal using hl with l
      have e1 : ((l : NNReal) : ENNReal) = ENNReal.ofReal (l : ℝ) :=
        (ENNReal.ofReal_coe_nnreal).symm
      have e2 : ((dn : NNReal) : ENNReal) = ENNReal.ofReal (dn : ℝ) :=
        (ENNReal.ofReal_coe_nnreal).symm
      rw [e1, e2, ← ENNReal.ofReal_add (NNReal.coe_nonneg l) (by positivity), ← ENNReal.ofReal_add (h2' n) (NNReal.coe_nonneg dn),
        ENNReal.ofReal_le_ofReal_iff (add_nonneg (h2' n) (NNReal.coe_nonneg dn))] at a2
      rw [e1, EReal.coe_ennreal_ofReal, max_eq_left (NNReal.coe_nonneg l)] at a1
      have a1 : -(b + (l : ℝ)) - en n ≤ p := by exact_mod_cast a1
      rw [e2]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [show (0 : ℝ) ≤ (L : ℝ) from L.2]
    have h6 : Lw + ENNReal.ofReal η ≤ Lw := by
      nth_rewrite 1 [← h5]
      rw [ENNReal.iSup_add]
      exact iSup_le fun n => (add_le_add le_rfl (hδ n)).trans (h4 n).le
    have h7 : Lw ≠ ⊤ := by
      rw [h3]; exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩
    have h8 := (ENNReal.lt_add_right h7 (ENNReal.ofReal_pos.2 hηpos).ne')
    exact absurd h6 (not_le.2 h8)

lemma ess_local {ι : Type*} {P : Measure Ω} {F G : ι → Ω → EReal} {Z Z' : Ω → EReal}
    (hZ : IsEssSup P F Z) (hZ' : IsEssSup P G Z') {D : Set Ω} (hD : MeasurableSet D)
    (h : ∀ i, ∀ᵐ ω ∂P, ω ∈ D → F i ω = G i ω) : ∀ᵐ ω ∂P, ω ∈ D → Z ω ≤ Z' ω := by
  classical
  have hW : AEMeasurable (D.piecewise Z' fun _ => ⊤) P := by
    obtain ⟨g, hg, h'⟩ := hZ'.1
    refine ⟨D.piecewise g fun _ => ⊤, hg.piecewise hD measurable_const, ?_⟩
    filter_upwards [h'] with ω h'
    by_cases hω : ω ∈ D <;> simp [hω, h']
  filter_upwards [hZ.2.2 _ hW fun i => by
    filter_upwards [h i, hZ'.2.1 i] with ω h1 h2
    by_cases hω : ω ∈ D
    · simpa [hω, h1 hω] using h2
    · simp [hω]] with ω h1 h2
  simpa [h2] using h1

section PastePen
variable [NeZero d] {A : Market Ω T d} {ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ}
  {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q V Q' : Measure Ω} {t s : Fin (T + 1)} {Z : Ω → ℝ}
  {D : Set Ω}

lemma IsPaste.beta (h : IsPaste A Q V Q' s D) (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S)
    (hV : V ∈ Qe A S) (hD : MeasurableSet[A.F s] D) (hst : s ≤ t) : ∀ᵐ ω ∂A.P,
      (ω ∈ D → ScalarMultiRisk.beta A ρ t Q' S ω = ScalarMultiRisk.beta A ρ t V S ω) ∧
      (ω ∉ D → ScalarMultiRisk.beta A ρ t Q' S ω = ScalarMultiRisk.beta A ρ t Q S ω) := by
  have hQ' := h.mem_Qe hS hQ hV
  have b' := beta_spec (ρ := ρ) hS hQ' t
  have bQ := beta_spec (ρ := ρ) hS hQ t
  have bV := beta_spec (ρ := ρ) hS hV t
  have hD0 := A.F.le s _ hD
  have hX : ∀ X : riskAcceptance A ρ t, _ := fun X =>
    h.high t hst _ (pay_memT hS X.2.1)
  filter_upwards [ess_local b' bV hD0 fun X => by
      filter_upwards [hX X] with ω h1 h2; rw [h1.1 h2],
    ess_local bV b' hD0 fun X => by
      filter_upwards [hX X] with ω h1 h2; rw [h1.1 h2],
    ess_local b' bQ hD0.compl fun X => by
      filter_upwards [hX X] with ω h1 h2; rw [h1.2 h2],
    ess_local bQ b' hD0.compl fun X => by
      filter_upwards [hX X] with ω h1 h2; rw [h1.2 h2]] with ω h1 h2 h3 h4
  exact ⟨fun h5 => (h1 h5).antisymm (h2 h5), fun h5 => (h3 h5).antisymm (h4 h5)⟩

lemma IsPaste.betaStep (h : IsPaste A Q V Q' s D) (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S)
    (hV : V ∈ Qe A S) (hts : t ≤ s) :
    betaStep A ρ S t s Q' =ᵐ[A.P] ScalarMultiRisk.betaStep A ρ S t s Q := by
  have := Qe_prob hQ
  have b' := betaStep_spec (ρ := ρ) hS hts (h.mem_Qe hS hQ hV)
  have bQ := betaStep_spec (ρ := ρ) hS hts hQ
  filter_upwards [ess_local b' bQ MeasurableSet.univ fun X => by
      filter_upwards [h.cE_low (Qe_ae hQ) hts X.2.2] with ω h1 _; rw [h1],
    ess_local bQ b' MeasurableSet.univ fun X => by
      filter_upwards [h.cE_low (Qe_ae hQ) hts X.2.2] with ω h1 _; rw [h1]] with ω h1 h2
  exact (h1 trivial).antisymm (h2 trivial)

/-- Conditional expectation at an earlier time under a pasted measure. -/
lemma IsPaste.cE_tower (h : IsPaste A Q V Q' s D) (hQ : Q ∈ Qe A S) (hts : t ≤ s)
    (hZ : Z ∈ LR A (Fin.last T)) : Q'[Z | A.F t] =ᵐ[A.P] Q[Q'[Z | A.F s] | A.F t] := by
  have := Qe_prob hQ
  have := h.prob
  exact (Aux.cE_tower h.ae_eq hts Z).symm.trans
    (h.cE_low (Qe_ae hQ) hts (cE_mem h.ae_eq hZ s))

end PastePen

/-! ### Recursion and the penalty decomposition -/

section Rec
variable [NeZero d] {A : Market Ω T d} {ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ}
  {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q : Measure Ω} {t s u : Fin (T + 1)} {Z Z' : Ω → ℝ}

/-- Standing hypotheses of the theorem. -/
structure Hyp (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) : Prop where
  hρ : StandingAssumptions A ρ
  hS : S ∈ priceSet A
  at' : ∀ t, S ∈ priceSetAt A ρ t
  norm : ∀ t, Phi A ρ S t (fun _ => 0) =ᵐ[A.P] 0

/-- Real version of the risk. -/
noncomputable abbrev RR (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) (t : Fin (T + 1)) (Z : Ω → ℝ) : Ω → ℝ :=
  fun ω => (Phi A ρ S t Z ω).toReal

def Recur (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) (t s : Fin (T + 1)) : Prop :=
  ∀ Z ∈ LR A (Fin.last T), Phi A ρ S t Z =ᵐ[A.P] Phi A ρ S t fun ω => -RR A ρ S s Z ω

def PenDec (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) (t s : Fin (T + 1)) : Prop :=
  ∀ Q ∈ Qe A S, beta A ρ t Q S =ᵐ[A.P] fun ω =>
    betaStep A ρ S t s Q ω + condExpNonneg A.toFilteredSpace Q t (beta A ρ s Q S) ω

lemma cN_eq : condExpNonneg A.toFilteredSpace Q t (beta A ρ s Q S) =
    fun ω => (condLExp (A.F t) Q (bE A ρ S s Q) ω : EReal) := rfl

lemma cL_aem (b : Ω → ENNReal) :
    AEMeasurable (fun ω => (condLExp (A.F t) Q b ω : EReal)) A.P :=
  (measurable_coe_ennreal_ereal.comp (measurable_condLExp' _ _ _)).aemeasurable

lemma bStep_ge (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) (hts : t ≤ s) (hZ : Z ∈ LR A s)
    (h : Phi A ρ S t Z ≤ᵐ[A.P] 0) :
    ∀ᵐ ω ∂A.P, ((-(Q[Z | A.F t] ω) : ℝ) : EReal) ≤ betaStep A ρ S t s Q ω :=
  (betaStep_spec hS hts hQ).2.1 ⟨Z, (mem_AphiStep hS).2 ⟨hZ, h⟩⟩

lemma add_RR_acc (H : Hyp A ρ S) (hZ : Z ∈ LR A u) :
    Phi A ρ S s (fun ω => Z ω + RR A ρ S s Z ω) =ᵐ[A.P] 0 := by
  obtain ⟨h1, h2⟩ := Phi_real (H.at' s) hZ
  filter_upwards [Phi_cash (ρ := ρ) H.hS hZ h1, h2] with ω h3 h4
  rw [h3]
  nth_rewrite 1 [h4]
  norm_cast; simp

lemma rec_pen (H : Hyp A ρ S) (hts : t ≤ s) (hR : Recur A ρ S t s) : PenDec A ρ S t s := by
  intro Q hQ
  have := Qe_prob hQ
  have h := Qe_ae hQ
  have hS := H.hS
  rw [cN_eq]
  have hbs := betaStep_spec (ρ := ρ) hS hts hQ
  refine Filter.EventuallyLE.antisymm ?_ ?_
  · refine (beta_spec' H.hρ hS hQ t).2.2 _ (hbs.1.add (cL_aem _)) ?_
    rintro ⟨Z, hZ, hZ'⟩
    obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hZ
    have hV : (fun ω => Z ω + RR A ρ S s Z ω) ∈ Acc A ρ S s :=
      ⟨full_add hZ (full_last hr), (add_RR_acc H hZ).le⟩
    have hE := full_neg (cE_mem h hV.1 s)
    have h1 := cL_ge h hE (b := bE A ρ S s Q) (by
      filter_upwards [beta_ge H.hρ hS hQ hV, bE_coe H.hρ hS hQ (H.norm s)] with ω h1 h2
      rw [h2]; exact h1) t
    filter_upwards [h1, bStep_ge hS hQ hts (full_neg hr) ((hR Z hZ).symm.trans_le hZ'),
      cE_neg h (Q[fun ω => Z ω + RR A ρ S s Z ω | A.F s]) t,
      cE_tower h hts (fun ω => Z ω + RR A ρ S s Z ω), cE_add h hZ hr t,
      cE_neg h (RR A ρ S s Z) t] with ω a1 a2 a3 a4 a5 a6
    refine le_trans (le_of_eq ?_) (add_le_add a2 a1)
    rw [a3, a4, a5, a6]
    norm_cast; ring
  · obtain ⟨V, hV, hV'⟩ := beta_seq H.hρ hS hQ (H.norm s)
    have hLs := cL_iSup h (b := fun n ω => ENNReal.ofReal (-(Q[V n | A.F s] ω)))
      (fun n => ((ENNReal.measurable_ofReal.comp
        (stronglyMeasurable_condExp.measurable.neg)).mono (A.F.le s) le_rfl).aemeasurable)
      (by filter_upwards [hV'] with ω h1 using h1.2.1) t
    have hLe := cL_congr h (b := fun ω => ⨆ n, ENNReal.ofReal (-(Q[V n | A.F s] ω)))
      (c := bE A ρ S s Q) (by filter_upwards [hV'] with ω h1 using h1.2.2) t
    have hLn : ∀ᵐ ω ∂A.P, ∀ n, condLExp (A.F t) Q
        (fun ω => ENNReal.ofReal (-(Q[V n | A.F s] ω))) ω =
          ENNReal.ofReal (-(Q[V n | A.F t] ω)) := by
      rw [ae_all_iff]; intro n
      filter_upwards [cL_ofReal h (full_neg (cE_mem h (hV n).1 s))
        (by filter_upwards [hV'] with ω h1 using h1.1 n) t,
        cE_neg h (Q[V n | A.F s]) t, cE_tower h hts (V n)] with ω a1 a2 a3
      rw [a1, a2, a3]
    have key : ∀ Y ∈ LR A s, Phi A ρ S t Y ≤ᵐ[A.P] 0 → ∀ᵐ ω ∂A.P,
        ((-(Q[Y | A.F t] ω) : ℝ) : EReal) + (condLExp (A.F t) Q (bE A ρ S s Q) ω : EReal) ≤
          beta A ρ t Q S ω := by
      intro Y hY hY'
      have hac : ∀ n, (fun ω => V n ω + Y ω) ∈ Acc A ρ S t := by
        intro n
        have hm := full_add (hV n).1 (full_last hY)
        refine ⟨hm, (hR _ hm).trans_le (Filter.EventuallyLE.trans ?_ hY')⟩
        obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hm
        refine Phi_mono hS hY (full_neg hr) ?_ t
        filter_upwards [hr', Phi_cash (ρ := ρ) hS (hV n).1 hY, (hV n).2,
          (Phi_real (H.at' s) (hV n).1).2] with ω b1 b2 b3 b4
        rw [b1, b4] at b2
        rw [b4] at b3
        have b2 : RR A ρ S s (fun ω => V n ω + Y ω) ω = (Phi A ρ S s (V n) ω).toReal - Y ω := by
          exact_mod_cast b2
        have b3 : (Phi A ρ S s (V n) ω).toReal ≤ 0 := EReal.coe_le_coe_iff.1 b3
        change Y ω ≤ -RR A ρ S s (fun ω => V n ω + Y ω) ω
        rw [b2]; linarith
      filter_upwards [hLs, hLe, hLn, ae_all_iff.2 fun n => beta_ge H.hρ hS hQ (hac n),
        ae_all_iff.2 fun n => cE_add h (hV n).1 hY t,
        beta_ge H.hρ hS hQ (s := t) ⟨full_last hY, hY'⟩] with ω c1 c2 c3 c4 c5 c6
      rw [← c2]
      refine pt_sum (v := fun n => -(Q[V n | A.F t] ω)) ?_ (fun n => ?_) c6
      · rw [← c1]; exact iSup_congr fun n => (c3 n).symm
      · refine le_trans (le_of_eq ?_) (c4 n)
        rw [c5 n]; congr 1; ring
    have hWm : AEMeasurable (fun ω => if condLExp (A.F t) Q (bE A ρ S s Q) ω = ⊤ then (⊤ : EReal)
        else beta A ρ t Q S ω - (condLExp (A.F t) Q (bE A ρ S s Q) ω : EReal)) A.P := by
      have hm : Measurable fun p : ENNReal × EReal => if p.1 = ⊤ then (⊤ : EReal)
          else p.2 - (p.1 : EReal) :=
        Measurable.ite (measurable_fst (measurableSet_singleton _)) measurable_const
          (measurable_snd.sub (measurable_coe_ennreal_ereal.comp measurable_fst))
      exact hm.comp_aemeasurable ((measurable_condLExp' _ _ _).aemeasurable.prodMk
        (beta_spec (ρ := ρ) hS hQ t).1)
    have h0 : (fun _ => 0 : Ω → ℝ) ∈ LR A s := full_const _
    filter_upwards [hbs.2.2 _ hWm fun Y => by
      have hY := (mem_AphiStep hS).1 Y.2
      filter_upwards [key Y.1 hY.1 hY.2] with ω h1
      split_ifs with h2
      · exact le_top
      · exact EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ennreal_ne_bot _))
          (Or.inl (by simpa using h2)) |>.2 h1, key _ h0 (H.norm t).le] with ω h1 h2
    by_cases h3 : condLExp (A.F t) Q (bE A ρ S s Q) ω = ⊤
    · rw [h3] at h2
      have : beta A ρ t Q S ω = ⊤ := by simpa using h2
      rw [this]; exact le_top
    · rw [if_neg h3] at h1
      exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ennreal_ne_bot _))
          (Or.inl (by simpa using h3))).1 h1

end Rec

/-! ### From the penalty decomposition to the recursion, by pasting -/

section PenRec
variable [NeZero d] {A : Market Ω T d} {ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ}
  {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q : Measure Ω} {t s u : Fin (T + 1)} {Z Z' : Ω → ℝ}

/-- The dual terms at time `s` are attained along an increasing sequence. -/
lemma dual_seq (hS : S ∈ priceSet A) (hQ : Q ∈ Qe A S) (hZ : Z ∈ LR A (Fin.last T))
    (s : Fin (T + 1)) : ∃ R : ℕ → Measure Ω, (∀ n, R n ∈ Qe A S) ∧ ∀ᵐ ω ∂A.P,
      (Monotone fun n => dualTerm A ρ S s (R n) Z ω) ∧
      Tendsto (fun n => dualTerm A ρ S s (R n) Z ω) atTop (𝓝 (Phi A ρ S s Z ω)) := by
  have hdir : IsUpwardDirected A.P (fun Q : Qe A S => dualTerm A ρ S s Q.1 Z) := by
    intro Q V
    have := Qe_prob Q.2
    have := Qe_prob V.2
    obtain ⟨D, hD, hD'⟩ := exists_cmp (dt_FM (ρ := ρ) hS V.2 hZ s) (dt_FM (ρ := ρ) hS Q.2 hZ s)
    obtain ⟨Q', hQ'⟩ := exists_paste (Qe_ae Q.2) (Qe_ae V.2) hD
    refine ⟨⟨Q', hQ'.mem_Qe hS Q.2 V.2⟩, ?_, ?_⟩
    · filter_upwards [hD', hQ'.beta (ρ := ρ) hS Q.2 V.2 hD le_rfl, hQ'.high s le_rfl Z hZ]
        with ω h1 h2 h3
      by_cases h : ω ∈ D
      · refine (h1.1 h).trans (le_of_eq ?_)
        simp only [dualTerm]; rw [h2.1 h, h3.1 h]
      · simp only [dualTerm]; rw [h2.2 h, h3.2 h]
    · filter_upwards [hD', hQ'.beta (ρ := ρ) hS Q.2 V.2 hD le_rfl, hQ'.high s le_rfl Z hZ]
        with ω h1 h2 h3
      by_cases h : ω ∈ D
      · simp only [dualTerm]; rw [h2.1 h, h3.1 h]
      · refine (lt_of_not_ge fun h5 => h (h1.2 h5)).le.trans (le_of_eq ?_)
        simp only [dualTerm]; rw [h2.2 h, h3.2 h]
  obtain ⟨R, hR⟩ := ess_seq (fun Q => (dt_FM (ρ := ρ) hS Q.2 hZ s).aemeasurable (A.F.le s)) hdir
    ⟨Q, hQ⟩ (Phi_spec hS hZ s)
  refine ⟨fun n => (R n).1, fun n => (R n).2, ?_⟩
  filter_upwards [hR] with ω h using h.2

lemma pt_low {b : EReal} {r z ε : ℝ} (h : ((r - ε : ℝ) : EReal) ≤ -b - (z : EReal))
    (hb : 0 ≤ b) : ∃ x : ℝ, 0 ≤ x ∧ b = (x : EReal) ∧ x ≤ -r + ε - z := by
  induction b with
  | bot => simp at hb
  | top =>
    rw [EReal.neg_top, EReal.bot_sub] at h
    exact absurd (le_bot_iff.1 h) (EReal.coe_ne_bot _)
  | coe b =>
    refine ⟨b, by exact_mod_cast hb, rfl, ?_⟩
    norm_cast at h
    linarith

lemma pen_rec_eps (H : Hyp A ρ S) (hts : t ≤ s) (hP : PenDec A ρ S t s)
    (hZ : Z ∈ LR A (Fin.last T)) (hQ : Q ∈ Qe A S) {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂A.P,
      dualTerm A ρ S t Q (fun ω => -RR A ρ S s Z ω) ω ≤ ((RR A ρ S t Z ω + ε : ℝ) : EReal) := by
  classical
  have := Qe_prob hQ
  have h := Qe_ae hQ
  have hS := H.hS
  obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hZ
  obtain ⟨hp, hp'⟩ := Phi_real (H.at' t) hZ
  obtain ⟨R, hR, hR'⟩ := dual_seq (ρ := ρ) hS hQ hZ s
  have hcmp := fun n => exists_cmp (dt_FM (ρ := ρ) hS (hR n) hZ s)
    (FM_coe (mem_full.1 (full_sub hr (full_const ε))).1)
  choose D hD hD' using hcmp
  have hex : ∀ n, ∃ Q', IsPaste A Q (R n) Q' s (D n) := fun n => by
    have := Qe_prob (hR n)
    exact exists_paste h (Qe_ae (hR n)) (hD n)
  choose P hP' using hex
  have hPQ : ∀ n, P n ∈ Qe A S := fun n => (hP' n).mem_Qe hS hQ (hR n)
  obtain ⟨C1, hC1, hz⟩ := full_real hZ
  obtain ⟨C2, hC2, hrb⟩ := full_real hr
  set C := max C1 C2 with hCdef
  have hC : 0 ≤ C := hC1.trans (le_max_left _ _)
  set w : Ω → ENNReal := fun ω => bE A ρ S s Q ω + ENNReal.ofReal (2 * C) with hw
  have hwm : AEMeasurable w A.P := (bE_aem hS hQ s).add_const _
  have hcst : ∀ c : ENNReal, condLExp (A.F t) Q (fun _ => c) = fun _ => c :=
    fun c => condLExp_const (A.F.le t) Q c
  have hE : ∀ n, (P n)[Z | A.F s] ∈ LR A s := fun n => by
    have := Qe_prob (hPQ n)
    exact cE_mem (Qe_ae (hPQ n)) hZ s
  -- bound of the conditional expectations
  have hEb : ∀ n, ∀ᵐ ω ∂A.P, ((P n)[Z | A.F s]) ω ≤ C := fun n => by
    have := Qe_prob (hPQ n)
    filter_upwards [cE_mono (Qe_ae (hPQ n)) hZ (full_const (t := s) C) (by
      filter_upwards [hz] with ω h1 using h1.2.trans (le_max_left _ _)) s,
      cE_self (Qe_ae (hPQ n)) (full_const (t := s) C)] with ω h1 h2
    rwa [h2] at h1
  set k : ℕ → Ω → ℝ := fun n ω => (-RR A ρ S s Z ω + (ε + 2 * C)) + -((P n)[Z | A.F s]) ω with hk
  have hkm : ∀ n, k n ∈ LR A s := fun n =>
    full_add (full_add (full_neg hr) (full_const _)) (full_neg (hE n))
  have hk0 : ∀ n, ∀ᵐ ω ∂A.P, 0 ≤ k n ω := fun n => by
    filter_upwards [hEb n, hrb] with ω h1 h2
    have : RR A ρ S s Z ω ≤ C := h2.2.trans (le_max_right _ _)
    simp only [hk]
    linarith
  have hkE : ∀ n, ∀ᵐ ω ∂A.P, (Q[k n | A.F t]) ω =
      -(Q[RR A ρ S s Z | A.F t]) ω + (ε + 2 * C) - ((P n)[Z | A.F t]) ω := fun n => by
    filter_upwards [cE_add h (full_add (full_neg hr) (full_const (t := s) (ε + 2 * C)))
      (full_neg (hE n)) t, cE_add h (full_neg hr) (full_const (t := t) (ε + 2 * C)) t,
      cE_neg h (RR A ρ S s Z) t, cE_neg h ((P n)[Z | A.F s]) t,
      (hP' n).cE_tower hQ hts hZ, cE_self h (full_const (t := t) (ε + 2 * C))]
      with ω a1 a2 a3 a4 a5 a6
    refine a1.trans ?_
    rw [a2, a3, a4, a5, a6]; ring
  have hkE0 : ∀ n, ∀ᵐ ω ∂A.P, 0 ≤ (Q[k n | A.F t]) ω := fun n => by
    filter_upwards [cE_mono h (full_const (t := s) (0 : ℝ)) (hkm n) (hk0 n) t,
      cE_self h (full_const (t := t) (0 : ℝ))] with ω a1 a2
    rwa [a2] at a1
  -- the pasted penalty
  have hdom : ∀ n, ∀ᵐ ω ∂A.P, bE A ρ S s (P n) ω + ENNReal.ofReal (2 * C) ≤
      ENNReal.ofReal (k n ω) + (D n)ᶜ.indicator w ω := fun n => by
    filter_upwards [hD' n, (hP' n).beta (ρ := ρ) hS hQ (hR n) (hD n) le_rfl,
      (hP' n).high s le_rfl Z hZ, beta_nonneg H.hρ hS (hR n) (H.norm s)] with ω a1 a2 a3 a4
    by_cases hω : ω ∈ D n
    · obtain ⟨x, hx0, hx, hx'⟩ := pt_low (a1.1 hω) a4
      have e1 : bE A ρ S s (P n) ω = ENNReal.ofReal x := by
        simp only [bE]; rw [a2.1 hω, hx, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _)]; rfl
      rw [e1, ← ENNReal.ofReal_add hx0 (by positivity)]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      simp only [hk]
      rw [a3.1 hω]
      linarith
    · have e1 : bE A ρ S s (P n) ω = bE A ρ S s Q ω := by
        simp only [bE]; rw [a2.2 hω]
      have : ω ∈ (D n)ᶜ := hω
      rw [e1, Set.indicator_of_mem this]
      exact le_add_left le_rfl
  have hL2 : ∀ n, ∀ᵐ ω ∂A.P, condLExp (A.F t) Q (bE A ρ S s (P n)) ω + ENNReal.ofReal (2 * C) ≤
      ENNReal.ofReal (-(Q[RR A ρ S s Z | A.F t]) ω + (ε + 2 * C) - ((P n)[Z | A.F t]) ω) +
        condLExp (A.F t) Q ((D n)ᶜ.indicator w) ω := fun n => by
    have hofm : AEMeasurable (fun ω => ENNReal.ofReal (k n ω)) A.P :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((mem_full.1 (hkm n)).1.mono (A.F.le _)).aemeasurable
    filter_upwards [cL_mono h (hdom n) t, cL_add h (bE_aem (ρ := ρ) hS (hPQ n) s)
      (fun _ => ENNReal.ofReal (2 * C)) t, cL_add h hofm ((D n)ᶜ.indicator w) t,
      cL_ofReal h (hkm n) (hk0 n) t, hkE n] with ω a1 a2 a3 a4 a5
    rw [a2, a3, a4, a5, hcst] at a1
    exact a1
  have hL1 : ∀ n, ∀ᵐ ω ∂A.P, -(betaStep A ρ S t s Q ω +
      (condLExp (A.F t) Q (bE A ρ S s (P n)) ω : EReal)) - (((P n)[Z | A.F t]) ω : EReal) ≤
        (RR A ρ S t Z ω : EReal) := fun n => by
    obtain ⟨b, hb, hb'⟩ := bE_ver (ρ := ρ) hS (hPQ n) s
    filter_upwards [Phi_ge (ρ := ρ) hS hZ t (hPQ n), hP _ (hPQ n),
      (hP' n).betaStep (ρ := ρ) hS hQ (hR n) hts, (hP' n).condLExp_low h hts hb hb', hp']
      with ω a1 a2 a3 a4 a5
    rw [a5] at a1
    refine le_trans (le_of_eq ?_) a1
    simp only [dualTerm]
    rw [a2, a3, cN_eq, ← a4]
  have hsum : ∀ n, ∀ᵐ ω ∂A.P, condLExp (A.F t) Q ((D n).indicator w) ω +
      condLExp (A.F t) Q ((D n)ᶜ.indicator w) ω = condLExp (A.F t) Q w ω := fun n => by
    have e : (fun ω => (D n).indicator w ω + (D n)ᶜ.indicator w ω) = w :=
      Set.indicator_self_add_compl (D n) w
    filter_upwards [cL_add h (hwm.indicator (A.F.le s _ (hD n))) ((D n)ᶜ.indicator w) t]
      with ω a1
    rw [e] at a1
    exact a1.symm
  have hDall : ∀ᵐ ω ∂A.P, (∀ n, ω ∈ D n ↔ ((RR A ρ S s Z ω - ε : ℝ) : EReal) ≤
      dualTerm A ρ S s (R n) Z ω) := ae_all_iff.2 hD'
  have hsup := cL_iSup h (b := fun n => (D n).indicator w)
    (fun n => hwm.indicator (A.F.le s _ (hD n))) (by
      filter_upwards [hDall, hR'] with ω a1 a2 m n hmn
      by_cases hω : ω ∈ D m
      · have : ω ∈ D n := (a1 n).2 (((a1 m).1 hω).trans (a2.1 hmn))
        simp [hω, this]
      · simp [hω]) t
  have hsup' := cL_congr h (b := fun ω => ⨆ n, (D n).indicator w ω) (c := w) (by
    filter_upwards [hDall, hR', hr'] with ω a1 a2 a3
    refine le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ _) ?_
    have : ∀ᶠ n in atTop, ((RR A ρ S s Z ω - ε : ℝ) : EReal) < dualTerm A ρ S s (R n) Z ω := by
      refine a2.2.eventually (lt_mem_nhds ?_)
      rw [a3]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨n, hn⟩ := this.exists
    refine le_iSup_of_le n ?_
    rw [Set.indicator_of_mem ((a1 n).2 hn.le)]) t
  have hbs0 := bStep_ge (ρ := ρ) hS hQ hts (full_const (t := s) (0 : ℝ)) (H.norm t).le
  filter_upwards [hP Q hQ, ae_all_iff.2 hL1, ae_all_iff.2 hL2, ae_all_iff.2 hkE,
    ae_all_iff.2 hkE0, cL_add h (bE_aem (ρ := ρ) hS hQ s) (fun _ => ENNReal.ofReal (2 * C)) t,
    ae_all_iff.2 hsum, hsup, hsup', hbs0, cE_neg h (RR A ρ S s Z) t]
    with ω a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  simp only [dualTerm]
  rw [a1, a11, cN_eq]
  refine pt_b (Lw := condLExp (A.F t) Q w ω) hC (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) a10)
    a2 a3 (fun n => ?_) ?_ a7 (a8.trans a9)
  · rw [← a4 n]; exact a5 n
  · rw [hcst] at a6; exact a6

lemma pen_rec (H : Hyp A ρ S) (hts : t ≤ s) (hP : PenDec A ρ S t s) : Recur A ρ S t s := by
  intro Z hZ
  have hS := H.hS
  obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hZ
  have hnr := full_neg hr
  obtain ⟨hm, hm'⟩ := Phi_real (H.at' t) hnr
  obtain ⟨hp, hp'⟩ := Phi_real (H.at' t) hZ
  refine Filter.EventuallyLE.antisymm ?_ ?_
  · refine Phi_le hS hZ (Phi_aem hS hnr t) fun Q hQ => ?_
    have := Qe_prob hQ
    have h := Qe_ae hQ
    have h1 := bStep_ge hS hQ hts (full_add hnr (full_mono hts hm)) (add_RR_acc H hnr).le
    have hEz := cE_mem h hZ s
    have h2 := cL_ge h (full_sub hnr hEz) (b := bE A ρ S s Q) (by
      filter_upwards [Phi_ge (ρ := ρ) hS hZ s hQ, bE_coe H.hρ hS hQ (H.norm s), hr',
        beta_nonneg H.hρ hS hQ (H.norm s)] with ω a1 a2 a3 a4
      rw [a2]
      rw [a3] at a1
      simp only [dualTerm] at a1
      change _ ≤ ((RR A ρ S s Z ω : ℝ) : EReal) at a1
      generalize beta A ρ s Q S ω = b at a1 a4 ⊢
      induction b with
      | bot => simp at a4
      | top => exact le_top
      | coe b => norm_cast at a1 ⊢; linarith) t
    filter_upwards [h1, h2, hP Q hQ, hm', cE_add h hnr hm t, cE_self h hm,
      cE_neg h (RR A ρ S s Z) t, cE_sub h hnr hEz t, cE_tower h hts Z]
      with ω a1 a2 a3 a4 a5 a6 a7 a8 a9
    simp only [dualTerm]
    rw [a3, a4, cN_eq]
    refine pt_a (e := (Q[RR A ρ S s Z | A.F t]) ω) (le_trans (le_of_eq ?_) a1)
      (le_trans (le_of_eq ?_) a2)
    · rw [a5, a6, a7]; norm_cast; ring
    · rw [a8, a7, a9]
  · refine Phi_le hS hnr (Phi_aem hS hZ t) fun Q hQ => ?_
    filter_upwards [ae_all_iff.2 fun k : ℕ => pen_rec_eps H hts hP hZ hQ
      (ε := 1 / ((k : ℝ) + 1)) (by positivity), hp'] with ω a1 a2
    rw [a2]
    refine ge_of_tendsto' (x := atTop)
      (f := fun k : ℕ => ((RR A ρ S t Z ω + 1 / ((k : ℝ) + 1) : ℝ) : EReal)) ?_ a1
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end PenRec

/-! ### Supermartingales and the set `Q*` -/

section Star
variable [NeZero d] {A : Market Ω T d} {ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ}
  {S : Fin (T + 1) → Ω → Fin d → ℝ} {Q V Q' : Measure Ω} {t s u : Fin (T + 1)} {Z Z' : Ω → ℝ}

omit [NeZero d] in
lemma triv_bdd {b : Ω → ENNReal} (hb : Measurable[A.F 0] b) (h : ∀ᵐ ω ∂A.P, b ω < ⊤) :
    ∃ N : ℕ, ∀ᵐ ω ∂A.P, b ω ≤ N := by
  by_contra hcon
  simp only [not_exists] at hcon
  have hm : ∀ N : ℕ, MeasurableSet[A.F 0] {ω | b ω ≤ N} := fun N =>
    measurableSet_le hb measurable_const
  have h0 : ∀ N : ℕ, A.P {ω | b ω ≤ N} = 0 := fun N => by
    refine (A.F_zero_trivial _ (hm N)).resolve_right fun h1 => hcon N ?_
    exact (mem_ae_iff_prob_eq_one (A.F.le 0 _ (hm N))).2 h1
  have h1 : ∀ᵐ ω ∂A.P, ∀ N : ℕ, ¬ b ω ≤ N := ae_all_iff.2 fun N => by
    rw [ae_iff]; simpa using h0 N
  obtain ⟨ω, h2, h3⟩ := (h.and h1).exists
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h2.ne
  exact h3 n hn.le

lemma mem_star : Q ∈ QStar A ρ S ↔ Q ∈ Qe A S ∧ ∀ᵐ ω ∂A.P, beta A ρ 0 Q S ω < ⊤ := Iff.rfl

lemma bE_lt {b : EReal} (h : b < ⊤) : b.toENNReal < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h1
  exact h.ne (EReal.toENNReal_eq_top_iff.1 h1)

/-- All penalties of a measure in `Q*` are integrable. -/
lemma star_int (H : Hyp A ρ S) (hP : ∀ t s : Fin (T + 1), t < s → PenDec A ρ S t s)
    (hQ : Q ∈ QStar A ρ S) (t : Fin (T + 1)) : ∫⁻ ω, bE A ρ S t Q ω ∂Q ≠ ⊤ := by
  have := Qe_prob hQ.1
  have h := Qe_ae hQ.1
  have hS := H.hS
  obtain ⟨b, hb, hb'⟩ := bE_ver (ρ := ρ) hS hQ.1 0
  obtain ⟨N, hN⟩ := triv_bdd hb (by
    filter_upwards [hQ.2, hb'] with ω h1 h2
    rw [← h2]; exact bE_lt h1)
  have key : ∀ f : Ω → ENNReal, (∀ᵐ ω ∂A.P, f ω ≤ N) → ∫⁻ ω, f ω ∂Q ≠ ⊤ := by
    intro f hf
    rw [← h] at hf
    refine ne_top_of_le_ne_top (b := (N : ENNReal)) (ENNReal.natCast_ne_top N) ?_
    refine (lintegral_mono_ae hf).trans (le_of_eq ?_)
    simp
  rcases (Fin.zero_le t).eq_or_lt with ht | ht
  · rw [← ht]
    refine key _ ?_
    filter_upwards [hN, hb'] with ω h1 h2
    rw [h2]; exact h1
  · rw [← lintegral_condLExp (A.F.le 0) Q (bE A ρ S t Q)]
    refine key _ ?_
    filter_upwards [hN, hb', hP 0 t ht Q hQ.1, bE_coe H.hρ hS hQ.1 (H.norm 0),
      bStep_ge (ρ := ρ) hS hQ.1 ht.le (full_const (t := t) (0 : ℝ)) (H.norm 0).le,
      cE_self h (full_const (t := (0 : Fin (T + 1))) (0 : ℝ))] with ω h1 h2 h3 h4 h5 h6
    refine le_trans ?_ h1
    rw [← h2, ← EReal.coe_ennreal_le_coe_ennreal_iff, h4, h3, cN_eq]
    rw [h6] at h5
    have h5 : (0 : EReal) ≤ betaStep A ρ S 0 t Q ω := by simpa using h5
    simpa using add_le_add h5 (le_refl ((condLExp (A.F 0) Q (bE A ρ S t Q) ω : ENNReal) : EReal))

/-- Item (5) on univariate payoffs. -/
def Sup5 (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) : Prop :=
  ∀ Q ∈ QStar A ρ S, ∀ Z ∈ LR A (Fin.last T), ∃ W : Fin (T + 1) → Ω → ℝ,
    Supermartingale W A.F Q ∧
      ∀ t, (fun ω => Phi A ρ S t Z ω + beta A ρ t Q S ω) =ᵐ[A.P] fun ω => (W t ω : EReal)

lemma pt_super {bs : EReal} {e p x : ℝ} {l b : ENNReal} (h1 : ((e - p : ℝ) : EReal) ≤ bs)
    (h2 : (b : EReal) = bs + l) (hb : b < ⊤) (hx : l.toReal = x) : e + x ≤ p + b.toReal := by
  lift b to NNReal using hb.ne
  have e0 : ∀ y : NNReal, ((y : ENNReal) : EReal) = ((y : ℝ) : EReal) := fun y => rfl
  have hl : l ≠ ⊤ := by
    rintro rfl
    induction bs with
    | bot => exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
    | top => rw [e0] at h2; simp at h2
    | coe c => rw [e0] at h2; simp at h2
  lift l to NNReal using hl
  rw [e0, e0] at h2
  induction bs with
  | bot => exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  | top => simp at h2
  | coe c =>
    have h1 := EReal.coe_le_coe_iff.1 h1
    have h2 : (b : ℝ) = c + l := by exact_mod_cast h2
    simp only [ENNReal.coe_toReal] at hx ⊢
    linarith

lemma pen_super (H : Hyp A ρ S) (hP : ∀ t s : Fin (T + 1), t < s → PenDec A ρ S t s) :
    Sup5 A ρ S := by
  intro Q hQ Z hZ
  have := Qe_prob hQ.1
  have h := Qe_ae hQ.1
  have hS := H.hS
  have hr := fun t => (Phi_real (H.at' t) hZ).1
  have hr' := fun t => (Phi_real (H.at' t) hZ).2
  choose b hb hb' using fun t => bE_ver (ρ := ρ) hS hQ.1 t
  choose g hg hg' using fun t => (mem_full.1 (hr t)).1
  have hint : ∀ t, ∫⁻ ω, b t ω ∂Q ≠ ⊤ := fun t => by
    rw [← lintegral_congr_ae ((ae_tr h).2 (hb' t))]
    exact star_int H hP hQ t
  have hfin : ∀ t, ∀ᵐ ω ∂A.P, b t ω < ⊤ := fun t => by
    rw [← h]; exact ae_lt_top ((hb t).mono (A.F.le t) le_rfl) (hint t)
  have hbi : ∀ t, Integrable (fun ω => (b t ω).toReal) Q := fun t =>
    integrable_toReal_of_lintegral_ne_top ((hb t).mono (A.F.le t) le_rfl).aemeasurable (hint t)
  have hgi : ∀ t, Integrable (g t) Q := fun t =>
    full_integrable (full_congr (hr t) (hg' t)) h
  have hWm : ∀ t, StronglyMeasurable[A.F t] fun ω => g t ω + (b t ω).toReal := fun t =>
    (hg t).add (hb t).ennreal_toReal.stronglyMeasurable
  have hWi : ∀ t, Integrable (fun ω => g t ω + (b t ω).toReal) Q := fun t =>
    (hgi t).add (hbi t)
  refine ⟨fun t ω => g t ω + (b t ω).toReal, ⟨hWm, fun t s hts => ?_, hWi⟩, fun t => ?_⟩
  · rcases hts.eq_or_lt with rfl | hlt
    · rw [condExp_of_stronglyMeasurable (A.F.le t) (hWm t) (hWi t)]
    · rw [le_tr h]
      have hnr := full_neg (hr s)
      obtain ⟨hm, hm'⟩ := Phi_real (H.at' t) hnr
      have hR := pen_rec H hts (hP t s hlt) Z hZ
      filter_upwards [(ae_tr h).1 (condExp_add (hgi s) (hbi s) (A.F t)),
        (ae_tr h).1 (toReal_condLExp (A.F t) (aem_tr h (bE_aem (ρ := ρ) hS hQ.1 s))
          (star_int H hP hQ s)),
        cE_congr h (hg' s) t, cE_congr h (f := fun ω => (bE A ρ S s Q ω).toReal)
          (g := fun ω => (b s ω).toReal) (by
            filter_upwards [hb' s] with ω h1; rw [h1]) t,
        bStep_ge hS hQ.1 hts (full_add hnr (full_mono hts hm)) (add_RR_acc H hnr).le,
        cE_add h hnr hm t, cE_self h hm, cE_neg h (RR A ρ S s Z) t, hR, hP t s hlt Q hQ.1,
        bE_coe H.hρ hS hQ.1 (H.norm t), hb' t, hfin t, hg' t]
        with ω a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
      refine (le_of_eq a1).trans ?_
      change (Q[g s | A.F t]) ω + (Q[fun ω => (b s ω).toReal | A.F t]) ω ≤ _
      have e1 : RR A ρ S t (fun ω => -RR A ρ S s Z ω) ω = g t ω := by
        rw [← a14]; change (Phi A ρ S t _ ω).toReal = _; rw [← a9]
      rw [← a3, ← a4]
      refine pt_super (bs := betaStep A ρ S t s Q ω)
        (l := condLExp (A.F t) Q (bE A ρ S s Q) ω) (le_trans (le_of_eq ?_) a5) ?_ a13 a2
      · rw [a6, a7, a8, show (Phi A ρ S t (fun ω => -(Phi A ρ S s Z ω).toReal) ω).toReal = g t ω
          from e1]
        norm_cast; ring
      · rw [← a12, a11, a10]; rfl
  · filter_upwards [hr' t, hg' t, hb' t, bE_coe H.hρ hS hQ.1 (H.norm t), hfin t]
      with ω a1 a2 a3 a4 a5
    rw [a1, a2, ← a4, a3]
    lift b t ω to NNReal using a5.ne with y
    rfl

lemma star_nonempty (H : Hyp A ρ S) : ∃ Q, Q ∈ QStar A ρ S := by
  by_contra hcon
  push Not at hcon
  have h1 : Phi A ρ S 0 (fun _ => 0) ≤ᵐ[A.P] fun _ => ⊥ := by
    refine Phi_le H.hS (full_const (t := (0 : Fin (T + 1))) (0 : ℝ)) aemeasurable_const
      fun Q hQ => ?_
    obtain ⟨g, hg, hg'⟩ := beta_FM (ρ := ρ) H.hS hQ 0
    have hm : MeasurableSet[A.F 0] {ω | g ω < ⊤} := measurableSet_lt hg measurable_const
    have h0 : A.P {ω | g ω < ⊤} = 0 := by
      refine (A.F_zero_trivial _ hm).resolve_right fun h2 => hcon Q ⟨hQ, ?_⟩
      filter_upwards [(mem_ae_iff_prob_eq_one (A.F.le 0 _ hm)).2 h2, hg'] with ω h3 h4
      rw [h4]; exact h3
    have h2 : ∀ᵐ ω ∂A.P, ¬ g ω < ⊤ := by
      rw [ae_iff]; simpa only [not_not] using h0
    filter_upwards [h2, hg'] with ω h3 h4
    simp only [dualTerm]
    rw [h4, not_lt_top_iff.1 h3]
    simp
  obtain ⟨ω, h2, h3⟩ := (h1.and (H.norm 0)).exists
  rw [h3] at h2
  simp at h2

/-- `-𝔼^Q[Z|F_t]` is below risk plus penalty. -/
lemma dual_bound (H : Hyp A ρ S) (hZ : Z ∈ LR A (Fin.last T)) (hQ : Q ∈ Qe A S)
    (t : Fin (T + 1)) : ∀ᵐ ω ∂A.P, ((-(Q[Z | A.F t] ω) : ℝ) : EReal) ≤
      Phi A ρ S t Z ω + beta A ρ t Q S ω := by
  filter_upwards [Phi_ge (ρ := ρ) H.hS hZ t hQ, (Phi_real (H.at' t) hZ).2,
    beta_nonneg H.hρ H.hS hQ (H.norm t)] with ω a1 a2 a3
  rw [a2] at a1 ⊢
  simp only [dualTerm] at a1
  generalize beta A ρ t Q S ω = b at a1 a3 ⊢
  induction b with
  | bot => simp at a3
  | top => simp
  | coe b => norm_cast at a1 ⊢; linarith

lemma star_paste (H : Hyp A ρ S) (h5 : Sup5 A ρ S) (hQ : Q ∈ QStar A ρ S) (hV : V ∈ Qe A S)
    {D : Set Ω} (hD : MeasurableSet[A.F t] D) {N : ℕ}
    (hN : ∀ᵐ ω ∂A.P, ω ∈ D → beta A ρ t V S ω ≤ ((N : ℝ) : EReal))
    (hp : IsPaste A Q V Q' t D) : Q' ∈ QStar A ρ S := by
  have := Qe_prob hQ.1
  have := Qe_prob hV
  have := hp.prob
  have h := Qe_ae hQ.1
  have hS := H.hS
  have hQ' := hp.mem_Qe hS hQ.1 hV
  refine ⟨hQ', ?_⟩
  have hle : beta A ρ 0 Q' S ≤ᵐ[A.P] fun ω => beta A ρ 0 Q S ω + ((N : ℝ) : EReal) := by
    refine (beta_spec' H.hρ hS hQ' 0).2.2 _
      ((beta_spec (ρ := ρ) hS hQ.1 0).1.add aemeasurable_const) ?_
    rintro ⟨Z, hZ, hZ'⟩
    obtain ⟨W, hW, hW'⟩ := h5 Q hQ Z hZ
    have hE := cE_mem hp.ae_eq hZ t
    have h1 : (fun ω => -(Q'[Z | A.F t]) ω) ≤ᵐ[Q] fun ω => W t ω + (N : ℝ) := by
      rw [le_tr h]
      filter_upwards [hp.high t le_rfl Z hZ, dual_bound H hZ hQ.1 t, dual_bound H hZ hV t, hN,
        hW' t, (Phi_real (H.at' t) hZ).2, beta_nonneg H.hρ hS hQ.1 (H.norm t)]
        with ω a1 a2 a3 a4 a5 a6 a7
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      by_cases hω : ω ∈ D
      · rw [a1.1 hω]
        have b1 := a3.trans (add_le_add le_rfl (a4 hω))
        have b2 := add_le_add (le_refl (Phi A ρ S t Z ω)) a7
        rw [a5, add_zero, a6] at b2
        rw [a6] at b1
        have b1 : -(V[Z | A.F t]) ω ≤ (Phi A ρ S t Z ω).toReal + N := by exact_mod_cast b1
        have b2 : (Phi A ρ S t Z ω).toReal ≤ W t ω := by exact_mod_cast b2
        linarith
      · rw [a1.2 hω]
        rw [a5] at a2
        have a2 := EReal.coe_le_coe_iff.1 a2
        linarith
    have hi := (hW.2.2 t).add (integrable_const (μ := Q) (N : ℝ))
    have h2 := condExp_mono (m := A.F 0) (full_integrable (full_neg hE) h) hi h1
    rw [le_tr h] at h2
    have h3 := hW.2.1 0 t (Fin.zero_le t)
    rw [le_tr h] at h3
    filter_upwards [h2, h3, (ae_tr h).1 (condExp_add (hW.2.2 t) (integrable_const (μ := Q) (N : ℝ))
      (A.F 0)), cE_self h (full_const (t := (0 : Fin (T + 1))) (N : ℝ)),
      cE_neg h (Q'[Z | A.F t]) 0, hp.cE_tower hQ.1 (Fin.zero_le t) hZ, hW' 0, hZ']
      with ω a1 a2 a3 a4 a5 a6 a7 a8
    have b1 : -(Q'[Z | A.F 0]) ω ≤ W 0 ω + N := by
      rw [a6, ← a5]
      refine a1.trans ((le_of_eq a3).trans ?_)
      refine add_le_add a2 (le_of_eq a4)
    have b2 : (W 0 ω : EReal) ≤ beta A ρ 0 Q S ω := by
      rw [← a7]
      simpa using add_le_add a8 (le_refl (beta A ρ 0 Q S ω))
    refine (EReal.coe_le_coe_iff.2 b1).trans ?_
    rw [EReal.coe_add]
    exact add_le_add b2 le_rfl
  filter_upwards [hle, hQ.2] with ω h1 h2
  exact h1.trans_lt (EReal.add_lt_top h2.ne (EReal.coe_ne_top _))

/-- Representation over `Q*`. -/
lemma star_rep (H : Hyp A ρ S) (h5 : Sup5 A ρ S) (hZ : Z ∈ LR A (Fin.last T))
    (t : Fin (T + 1)) : IsEssSup A.P (fun Q : QStar A ρ S => dualTerm A ρ S t Q.1 Z)
      (Phi A ρ S t Z) := by
  have hS := H.hS
  refine ⟨Phi_aem hS hZ t, fun Q => Phi_ge hS hZ t Q.2.1, fun U hU hb => ?_⟩
  obtain ⟨Q, hQ⟩ := star_nonempty H
  have := Qe_prob hQ.1
  refine Phi_le hS hZ hU fun V hV => ?_
  have := Qe_prob hV
  have key : ∀ N : ℕ, ∀ᵐ ω ∂A.P, beta A ρ t V S ω ≤ ((N : ℝ) : EReal) →
      dualTerm A ρ S t V Z ω ≤ U ω := by
    intro N
    obtain ⟨D, hD, hD'⟩ := exists_cmp (s := t) (f := fun _ => ((N : ℝ) : EReal))
      ⟨_, measurable_const, EventuallyEq.rfl⟩ (beta_FM (ρ := ρ) hS hV t)
    obtain ⟨Q', hQ'⟩ := exists_paste (Qe_ae hQ.1) (Qe_ae hV) hD
    have hst := star_paste H h5 hQ hV hD (N := N) (by
      filter_upwards [hD'] with ω h1 h2 using h1.1 h2) hQ'
    filter_upwards [hD', hb ⟨Q', hst⟩, hQ'.beta (ρ := ρ) hS hQ.1 hV hD le_rfl,
      hQ'.high t le_rfl Z hZ] with ω a1 a2 a3 a4 a5
    refine le_trans (le_of_eq ?_) a2
    simp only [dualTerm]
    rw [a3.1 (a1.2 a5), a4.1 (a1.2 a5)]
  filter_upwards [ae_all_iff.2 key] with ω h1
  by_cases h2 : beta A ρ t V S ω = ⊤
  · simp only [dualTerm]; rw [h2]; simp
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, beta A ρ t V S ω ≤ ((n : ℝ) : EReal) := by
      generalize beta A ρ t V S ω = b at h2 ⊢
      induction b with
      | bot => exact ⟨0, bot_le⟩
      | top => exact absurd rfl h2
      | coe b =>
        obtain ⟨n, hn⟩ := exists_nat_ge b
        exact ⟨n, EReal.coe_le_coe_iff.2 hn⟩
    exact h1 n hn

lemma super_tc (H : Hyp A ρ S) (h5 : Sup5 A ρ S) (hts : t ≤ s) (hZ : Z ∈ LR A (Fin.last T))
    (hZ' : Z' ∈ LR A (Fin.last T)) (hle : Phi A ρ S s Z ≤ᵐ[A.P] Phi A ρ S s Z') :
    Phi A ρ S t Z ≤ᵐ[A.P] Phi A ρ S t Z' := by
  have hS := H.hS
  refine (star_rep H h5 hZ t).2.2 _ (Phi_aem hS hZ' t) fun ⟨Q, hQ⟩ => ?_
  have := Qe_prob hQ.1
  have h := Qe_ae hQ.1
  obtain ⟨W, hW, hW'⟩ := h5 Q hQ Z' hZ'
  have h1 : (fun ω => -(Q[Z | A.F s]) ω) ≤ᵐ[Q] W s := by
    rw [le_tr h]
    filter_upwards [dual_bound H hZ hQ.1 s, hle, hW' s] with ω a1 a2 a3
    have := a1.trans (add_le_add a2 le_rfl)
    rw [a3] at this
    exact EReal.coe_le_coe_iff.1 this
  have h2 := condExp_mono (m := A.F t) (full_integrable (full_neg (cE_mem h hZ s)) h)
    (hW.2.2 s) h1
  rw [le_tr h] at h2
  have h3 := hW.2.1 t s hts
  rw [le_tr h] at h3
  filter_upwards [h2, h3, cE_neg h (Q[Z | A.F s]) t, cE_tower h hts Z, hW' t,
    (Phi_real (H.at' t) hZ').2, beta_nonneg H.hρ hS hQ.1 (H.norm t)] with ω a1 a2 a3 a4 a5 a6 a7
  have b1 : -(Q[Z | A.F t]) ω ≤ W t ω := by rw [← a4, ← a3]; exact a1.trans a2
  rw [a6] at a5 ⊢
  simp only [dualTerm]
  generalize beta A ρ t Q S ω = b at a5 a7 ⊢
  induction b with
  | bot => simp at a7
  | top => simp
  | coe b =>
    have a5 : (Phi A ρ S t Z' ω).toReal + b = W t ω := by exact_mod_cast a5
    norm_cast
    linarith

/-! ### Time consistency and the recursion -/

lemma tc_rec (H : Hyp A ρ S) (hT : ∀ Z ∈ LR A (Fin.last T), ∀ Z' ∈ LR A (Fin.last T),
    Phi A ρ S s Z ≤ᵐ[A.P] Phi A ρ S s Z' → Phi A ρ S t Z ≤ᵐ[A.P] Phi A ρ S t Z') :
    Recur A ρ S t s := by
  intro Z hZ
  obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hZ
  have hnr := full_neg hr
  have h1 : Phi A ρ S s Z =ᵐ[A.P] Phi A ρ S s fun ω => -RR A ρ S s Z ω := by
    have h2 := Phi_cash (ρ := ρ) H.hS (full_const (t := s) (0 : ℝ)) hnr
    simp only [zero_add] at h2
    filter_upwards [h2, H.norm s, hr'] with ω a1 a2 a3
    rw [a1, a2, a3]
    simp
  exact (hT _ hZ _ (full_last hnr) h1.le).antisymm (hT _ (full_last hnr) _ hZ h1.symm.le)

lemma rec_tc (H : Hyp A ρ S) (hR : Recur A ρ S t s) (hZ : Z ∈ LR A (Fin.last T))
    (hZ' : Z' ∈ LR A (Fin.last T)) (hle : Phi A ρ S s Z ≤ᵐ[A.P] Phi A ρ S s Z') :
    Phi A ρ S t Z ≤ᵐ[A.P] Phi A ρ S t Z' := by
  obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hZ
  obtain ⟨hs, hs'⟩ := Phi_real (H.at' s) hZ'
  refine (hR Z hZ).trans_le (Filter.EventuallyLE.trans ?_ (hR Z' hZ').symm.le)
  refine Phi_mono H.hS (full_neg hs) (full_neg hr) ?_ t
  filter_upwards [hle, hr', hs'] with ω a1 a2 a3
  rw [a2, a3] at a1
  exact neg_le_neg (EReal.coe_le_coe_iff.1 a1)

end Star

end ScalarMultiRisk.Aux

open MeasureTheory Pointwise ScalarMultiRisk ScalarMultiRisk.Aux

theorem solution {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSetStar A ρ)
    (hnorm : ∀ t, piS A ρ S t 0 =ᵐ[A.P] 0) :
    List.TFAE [
      TimeConsistent A.toFilteredSpace (fun t => piS A ρ S t),
      ∀ t s : Fin (T + 1), t < s → ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        piS A ρ S t X =ᵐ[A.P]
          piS A ρ S t fun ω => (-(piS A ρ S s X ω).toReal) • QKPSDP.e1 d,
      ∀ t s : Fin (T + 1), t < s → Api A ρ S t = ApiStep A ρ S t s + Api A ρ S s,
      ∀ t s : Fin (T + 1), t < s → ∀ Q ∈ Qe A S,
        beta A ρ t Q S =ᵐ[A.P] fun ω =>
          betaStep A ρ S t s Q ω + condExpNonneg A.toFilteredSpace Q t (beta A ρ s Q S) ω,
      ∀ Q ∈ QStar A ρ S, ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        IsSupermartingaleE A.toFilteredSpace Q
          fun t ω => piS A ρ S t X ω + beta A ρ t Q S ω] ∧
    (TimeConsistent A.toFilteredSpace (fun t => piS A ρ S t) →
      ∀ t, ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        CondConvexRisk.Representation.IsEssSup A.P
          (fun Q : QStar A ρ S => dualTerm A ρ S t Q.1 (payoff (S (Fin.last T)) X))
          (piS A ρ S t X)) := by
  have hS1 : S ∈ priceSet A := (Set.mem_iInter.1 hS 0).1
  have H : Hyp A ρ S := ⟨hρ, hS1, fun t => Set.mem_iInter.1 hS t, fun t => by
    have := hnorm t
    rwa [piS_eq, payoff_zero] at this⟩
  -- (1) → (2)
  have h12 : TimeConsistent A.toFilteredSpace (fun t => piS A ρ S t) →
      ∀ t s : Fin (T + 1), t < s → Recur A ρ S t s := by
    intro h t s hts
    refine tc_rec H fun Z hZ Z' hZ' hle => ?_
    have := h t s hts _ (full_e1 hZ) _ (full_e1 hZ')
      ((phiS_eq hS1 hZ s).trans_le (hle.trans (phiS_eq hS1 hZ' s).symm.le))
    exact (phiS_eq hS1 hZ t).symm.trans_le (this.trans (phiS_eq hS1 hZ' t).le)
  have h21 : (∀ t s : Fin (T + 1), t < s → Recur A ρ S t s) →
      TimeConsistent A.toFilteredSpace (fun t => piS A ρ S t) := by
    intro h t s hts X hX Y hY hXY
    exact rec_tc H (h t s hts) (pay_memT hS1 hX) (pay_memT hS1 hY) hXY
  have h2R : (∀ t s : Fin (T + 1), t < s → ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        piS A ρ S t X =ᵐ[A.P]
          piS A ρ S t fun ω => (-(piS A ρ S s X ω).toReal) • QKPSDP.e1 d) ↔
      ∀ t s : Fin (T + 1), t < s → Recur A ρ S t s := by
    constructor
    · intro h t s hts Z hZ
      obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hZ
      have hX := full_e1 hZ
      have h0 := phiS_eq (ρ := ρ) hS1 hZ s
      have hq : (fun ω => -(piS A ρ S s (fun ω => Z ω • QKPSDP.e1 d) ω).toReal) =ᵐ[A.P]
          fun ω => -RR A ρ S s Z ω := by
        filter_upwards [h0] with ω h1
        exact congrArg (fun x : EReal => -x.toReal) h1
      have hq' : (fun ω => -(piS A ρ S s (fun ω => Z ω • QKPSDP.e1 d) ω).toReal) ∈ LR A s :=
        full_congr (full_neg hr) hq.symm
      exact (phiS_eq hS1 hZ t).symm.trans ((h t s hts _ hX).trans
        ((phiS_eq hS1 hq' t).trans (Phi_congr hS1 hq' hq t)))
    · intro h t s hts X hX
      have hZ := pay_memT hS1 hX
      exact (h t s hts _ hZ).trans
        (phiS_eq hS1 (full_neg (Phi_real (H.at' s) hZ).1) t).symm
  -- (2) → (3)
  have h23 : (∀ t s : Fin (T + 1), t < s → Recur A ρ S t s) →
      ∀ t s : Fin (T + 1), t < s → Api A ρ S t = ApiStep A ρ S t s + Api A ρ S s := by
    intro h t s hts
    ext X
    constructor
    · intro hX
      have hX' := (mem_Api hS1).1 hX
      have hZ := pay_memT hS1 hX'.1
      obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hZ
      have hnr := full_neg hr
      refine ⟨fun ω => (-RR A ρ S s (payoff (S (Fin.last T)) X) ω) • QKPSDP.e1 d,
        (mem_ApiStep hS1 hts.le).2 ⟨full_e1 hnr, ?_⟩,
        fun ω => X ω + RR A ρ S s (payoff (S (Fin.last T)) X) ω • QKPSDP.e1 d,
        (mem_Api hS1).2 ⟨full_add hX'.1 (full_last (full_e1 hr)), ?_⟩, ?_⟩
      · exact (Phi_congr hS1 hnr (payoff_e1 hS1 s _).symm t).symm.trans_le
          ((h t s hts _ hZ).symm.trans_le hX'.2)
      · filter_upwards [Phi_cash_payoff (ρ := ρ) hS1 hX'.1 (full_e1 hr), payoff_e1 hS1 s
          (RR A ρ S s (payoff (S (Fin.last T)) X)), hr'] with ω h1 h2 h3
        rw [h1, h2, h3]
        change ((RR A ρ S s (payoff (S (Fin.last T)) X) ω : ℝ) : EReal) -
          ((RR A ρ S s (payoff (S (Fin.last T)) X) ω : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
        norm_cast; simp
      · ext ω i; simp
    · rintro ⟨Y, hY, V, hV, rfl⟩
      have hY' := (mem_ApiStep hS1 hts.le).1 hY
      have hV' := (mem_Api hS1).1 hV
      have e : Y + V = fun ω => V ω + Y ω := add_comm _ _
      have hX : (Y + V) ∈ LV A (Fin.last T) := by
        rw [e]; exact full_add hV'.1 (full_last hY'.1)
      have hZ := pay_memT hS1 hX
      refine (mem_Api hS1).2 ⟨hX, (h t s hts _ hZ).trans_le ?_⟩
      obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hZ
      refine Filter.EventuallyLE.trans
        (Phi_mono hS1 (pay_mem hS1 le_rfl hY'.1) (full_neg hr) ?_ t) hY'.2
      have h1 := Phi_cash_payoff (ρ := ρ) hS1 hV'.1 hY'.1
      rw [← e] at h1
      filter_upwards [h1, hr', hV'.2, (Phi_real (H.at' s) (pay_memT hS1 hV'.1)).2]
        with ω a1 a2 a3 a4
      rw [a2, a4] at a1
      rw [a4] at a3
      have a3 := EReal.coe_le_coe_iff.1 (show _ ≤ ((0 : ℝ) : EReal) from a3)
      have a1 : RR A ρ S s (payoff (S (Fin.last T)) (Y + V)) ω =
        (Phi A ρ S s (payoff (S (Fin.last T)) V) ω).toReal - payoff (S s) Y ω := by
        exact_mod_cast a1
      change payoff (S s) Y ω ≤ -RR A ρ S s (payoff (S (Fin.last T)) (Y + V)) ω
      rw [a1]; linarith
  -- (3) → (2)
  have h32 : (∀ t s : Fin (T + 1), t < s → Api A ρ S t = ApiStep A ρ S t s + Api A ρ S s) →
      ∀ t s : Fin (T + 1), t < s → Recur A ρ S t s := by
    intro h t s hts Z hZ
    obtain ⟨hr, hr'⟩ := Phi_real (H.at' s) hZ
    have hnr := full_neg hr
    obtain ⟨hp, hp'⟩ := Phi_real (H.at' t) hZ
    obtain ⟨hm, hm'⟩ := Phi_real (H.at' t) hnr
    have hTe : ∀ {U : Ω → ℝ}, U ∈ LR A (Fin.last T) → ∀ u, Phi A ρ S u
        (payoff (S (Fin.last T)) fun ω => U ω • QKPSDP.e1 d) =ᵐ[A.P] Phi A ρ S u U :=
      fun hU u => (Phi_congr hS1 hU (payoff_e1 hS1 _ _).symm u).symm
    refine Filter.EventuallyLE.antisymm ?_ ?_
    · -- the shifted decomposition is acceptable
      have hY : (fun ω => (-RR A ρ S s Z ω + RR A ρ S t (fun ω => -RR A ρ S s Z ω) ω) •
          QKPSDP.e1 d) ∈ ApiStep A ρ S t s := by
        have h1 := full_add hnr (full_mono hts.le hm)
        exact (mem_ApiStep hS1 hts.le).2 ⟨full_e1 h1,
          (Phi_congr hS1 h1 (payoff_e1 hS1 s _).symm t).symm.trans_le (add_RR_acc H hnr).le⟩
      have hV : (fun ω => (Z ω + RR A ρ S s Z ω) • QKPSDP.e1 d) ∈ Api A ρ S s := by
        have h1 := full_add hZ (full_last hr)
        exact (mem_Api hS1).2 ⟨full_e1 h1, (hTe h1 s).trans_le (add_RR_acc H hZ).le⟩
      have hX := Set.add_mem_add hY hV
      rw [← h t s hts] at hX
      have hU := full_add hZ (full_last hm)
      have e : (fun ω => (-RR A ρ S s Z ω + RR A ρ S t (fun ω => -RR A ρ S s Z ω) ω) •
          QKPSDP.e1 d) + (fun ω => (Z ω + RR A ρ S s Z ω) • QKPSDP.e1 d) =
          fun ω => (Z ω + RR A ρ S t (fun ω => -RR A ρ S s Z ω) ω) • QKPSDP.e1 d := by
        ext ω i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e] at hX
      filter_upwards [(hTe hU t).symm.trans_le ((mem_Api hS1).1 hX).2,
        Phi_cash (ρ := ρ) hS1 hZ hm, hp', hm'] with ω a1 a2 a3 a4
      rw [a2, a3] at a1
      rw [a3, a4]
      have a1 : (((Phi A ρ S t Z ω).toReal - RR A ρ S t (fun ω => -RR A ρ S s Z ω) ω : ℝ) : EReal)
        ≤ ((0 : ℝ) : EReal) := a1
      exact EReal.coe_le_coe_iff.2 (sub_nonpos.1 (EReal.coe_le_coe_iff.1 a1))
    · have hU := full_add hZ (full_last hp)
      have hX : (fun ω => (Z ω + RR A ρ S t Z ω) • QKPSDP.e1 d) ∈ Api A ρ S t :=
        (mem_Api hS1).2 ⟨full_e1 hU, (hTe hU t).trans_le (add_RR_acc H hZ).le⟩
      rw [h t s hts] at hX
      obtain ⟨Y, hY, V, hV, hYV⟩ := hX
      have hYV : Y + V = _ := hYV
      have hY' := (mem_ApiStep hS1 hts.le).1 hY
      have hV' := (mem_Api hS1).1 hV
      have e : Y + V = fun ω => V ω + Y ω := add_comm _ _
      have h1 := Phi_cash_payoff (ρ := ρ) hS1 hV'.1 hY'.1
      rw [← e, hYV] at h1
      have h2 := full_add hnr (full_mono hts.le hp)
      have h3 : payoff (S s) Y ≤ᵐ[A.P] fun ω => -RR A ρ S s Z ω + RR A ρ S t Z ω := by
        filter_upwards [h1, hTe hU s, Phi_cash (ρ := ρ) hS1 hZ (full_mono hts.le hp), hr', hV'.2,
          (Phi_real (H.at' s) (pay_memT hS1 hV'.1)).2] with ω a1 a2 a3 a4 a5 a6
        rw [a2, a3, a4, a6] at a1
        rw [a6] at a5
        have a5 := EReal.coe_le_coe_iff.1 (show _ ≤ ((0 : ℝ) : EReal) from a5)
        have a1 : RR A ρ S s Z ω - RR A ρ S t Z ω =
          (Phi A ρ S s (payoff (S (Fin.last T)) V) ω).toReal - payoff (S s) Y ω := by
          exact_mod_cast a1
        linarith
      filter_upwards [(Phi_mono (ρ := ρ) hS1 (pay_mem hS1 le_rfl hY'.1) h2 h3 t).trans hY'.2,
        Phi_cash (ρ := ρ) hS1 hnr hp, hp', hm'] with ω a1 a2 a3 a4
      rw [a2, a4] at a1
      rw [a3, a4]
      have a1 : (((Phi A ρ S t (fun ω => -RR A ρ S s Z ω) ω).toReal - RR A ρ S t Z ω : ℝ) : EReal)
        ≤ ((0 : ℝ) : EReal) := a1
      exact EReal.coe_le_coe_iff.2 (sub_nonpos.1 (EReal.coe_le_coe_iff.1 a1))
  -- (5) on univariate payoffs
  have h5S : (∀ Q ∈ QStar A ρ S, ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        IsSupermartingaleE A.toFilteredSpace Q
          fun t ω => piS A ρ S t X ω + beta A ρ t Q S ω) ↔ Sup5 A ρ S := by
    constructor
    · intro h Q hQ Z hZ
      obtain ⟨W, hW, hW'⟩ := h Q hQ _ (full_e1 hZ)
      refine ⟨W, hW, fun t => ?_⟩
      filter_upwards [(ae_tr (Qe_ae hQ.1)).1 (hW' t), phiS_eq (ρ := ρ) hS1 hZ t] with ω a1 a2
      rw [← a1, ← a2]; rfl
    · intro h Q hQ X hX
      obtain ⟨W, hW, hW'⟩ := h Q hQ _ (pay_memT hS1 hX)
      exact ⟨W, hW, fun t => (ae_tr (Qe_ae hQ.1)).2 (hW' t)⟩
  have hRP : (∀ t s : Fin (T + 1), t < s → Recur A ρ S t s) →
      ∀ t s : Fin (T + 1), t < s → PenDec A ρ S t s :=
    fun h t s hts => rec_pen H hts.le (h t s hts)
  have hPR : (∀ t s : Fin (T + 1), t < s → PenDec A ρ S t s) →
      ∀ t s : Fin (T + 1), t < s → Recur A ρ S t s :=
    fun h t s hts => pen_rec H hts.le (h t s hts)
  have h51 : Sup5 A ρ S → ∀ t s : Fin (T + 1), t < s → Recur A ρ S t s :=
    fun h t s hts => tc_rec H fun Z hZ Z' hZ' hle => super_tc H h hts.le hZ hZ' hle
  constructor
  · tfae_have 1 → 2 := fun h => h2R.2 (h12 h)
    tfae_have 2 → 3 := fun h => h23 (h2R.1 h)
    tfae_have 3 → 4 := fun h => hRP (h32 h)
    tfae_have 4 → 5 := fun h => h5S.2 (pen_super H h)
    tfae_have 5 → 1 := fun h => h21 (h51 (h5S.1 h))
    tfae_finish
  · intro h t X hX
    exact star_rep H (pen_super H (hRP (h12 h))) (pay_memT hS1 hX) t
