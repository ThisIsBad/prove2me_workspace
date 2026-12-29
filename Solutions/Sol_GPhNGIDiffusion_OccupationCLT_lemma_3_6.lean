import Mathlib
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Jacobian
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Ito
import Theorems.Thm_EthierKurtz_exists_isStandardBrownian
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

namespace GPhNGIDiffusion.OccupationCLT
namespace Cex

/-- The one-dimensional model `α = 1`, `β = 0`, `p = 1`, `v = 1`, `P = 0`, `σ = 1`
(drift `g(x) = -x`, an Ornstein–Uhlenbeck process). -/
noncomputable def M1 : Model 1 where
  α := 1
  β := 0
  p := fun _ => 1
  v := fun _ => 1
  P := 0
  σ := 1
  α_pos := one_pos
  p_nonneg := fun _ => zero_le_one
  p_sum := by simp
  v_pos := fun _ => one_pos
  P_nonneg := fun _ _ => le_rfl
  P_rowSum := fun _ => by simp
  P_diag := fun _ => rfl
  P_inv := by simp
  mean_one := by simp
  elliptic := ⟨1, one_pos, fun ξ => by simp⟩

@[simp] lemma M1_α : M1.α = 1 := rfl
@[simp] lemma M1_β : M1.β = 0 := rfl
@[simp] lemma M1_σ : M1.σ = 1 := rfl

lemma M1_R : M1.R = 1 := by
  simp [Model.R, M1]

lemma M1_Q : M1.Q = 0 := by
  simp [Model.Q, M1_R]

lemma mat_one1 : mat (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := map_one _
lemma mat_zero1 : mat (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := map_zero _

lemma M1_g (x : E 1) : M1.g x = -x := by
  simp [Model.g, M1_R, mat_one1, mat_zero1]

lemma M1_gEps (ε : ℝ) : M1.gEps ε = fun x => -x := by
  funext x
  simp [Model.gEps, M1_R, mat_one1, mat_zero1]

lemma M1_gradEps (ε : ℝ) (x : E 1) : M1.gradEps ε x = -1 := by
  simp only [Model.gradEps, M1_gEps]
  exact ((hasFDerivAt_id x).neg).fderiv

lemma M1_gradTilde (x : E 1) : M1.gradTilde x = -1 := by
  simp only [Model.gradTilde, M1_R, M1_Q, mat_one1, mat_zero1]
  split_ifs
  · simp
  · ext v
    simp

/-- The propagator of `J' = -J`. -/
noncomputable def Jc (s t : ℝ≥0) : E 1 →L[ℝ] E 1 :=
  Real.exp ((s : ℝ) - t) • (1 : E 1 →L[ℝ] E 1)

lemma isPropagator_Jc (A : ℝ≥0 → E 1 →L[ℝ] E 1) (hA : ∀ r, A r = -1) :
    IsPropagator A Jc := by
  intro s
  refine ⟨?_, ?_⟩
  · apply Continuous.continuousOn
    unfold Jc
    fun_prop
  · intro t hst
    have hst' : (s : ℝ) ≤ t := hst
    have h1 : (∫ r in (s : ℝ)..(t : ℝ), (A r.toNNReal).comp (Jc s r.toNNReal)) =
        ∫ r in (s : ℝ)..(t : ℝ), (-Real.exp ((s : ℝ) - r)) • (1 : E 1 →L[ℝ] E 1) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hst'] at hr
      have hr0 : 0 ≤ r := le_trans s.coe_nonneg hr.1
      simp only [hA, Jc, Real.coe_toNNReal r hr0]
      ext v
      simp
    have h2 : (∫ r in (s : ℝ)..(t : ℝ), -Real.exp ((s : ℝ) - r)) = Real.exp ((s : ℝ) - t) - 1 := by
      have hd : ∀ r ∈ Set.uIcc (s : ℝ) t,
          HasDerivAt (fun r : ℝ => Real.exp ((s : ℝ) - r)) (-Real.exp ((s : ℝ) - r)) r := by
        intro r _
        have := (((hasDerivAt_id' r).const_sub (s : ℝ))).exp
        simpa using this
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · simp
      · exact (by fun_prop : Continuous fun r : ℝ => -Real.exp ((s : ℝ) - r)).intervalIntegrable _ _
    rw [h1, intervalIntegral.integral_smul_const, h2, Jc, sub_smul, one_smul]
    abel

/-- The explicit Ornstein–Uhlenbeck solution `X_t = e^{-t}(x - ∫₀ᵗ eˢ B_s ds) + B_t`. -/
noncomputable def Xf {Ω : Type*} (B : ℝ≥0 → Ω → E 1) (x : E 1) (τ : ℝ) (ω : Ω) : E 1 :=
  Real.exp (-τ) • (x - ∫ s in (0 : ℝ)..τ, Real.exp s • B s.toNNReal ω) + B τ.toNNReal ω

lemma isSolution_Xf {Ω : Type*} (B : ℝ≥0 → Ω → E 1) (hB : ∀ ω, Continuous fun t => B t ω) :
    IsSolution M1.g M1.σ B (fun x t ω => Xf B x t ω) := by
  intro x ω
  set b : ℝ → E 1 := fun s => B s.toNNReal ω with hb_def
  have hb : Continuous b := (hB ω).comp continuous_real_toNNReal
  set h : ℝ → E 1 := fun s => Real.exp s • b s with hh_def
  have hh : Continuous h := by
    simp only [hh_def]
    exact Real.continuous_exp.smul hb
  set G : ℝ → E 1 := fun τ => Real.exp (-τ) • (x - ∫ s in (0 : ℝ)..τ, h s) with hG_def
  have hG : ∀ τ, HasDerivAt G (-(G τ + b τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-τ)) τ := by
      simpa using (hasDerivAt_neg τ).exp
    have h2 : HasDerivAt (fun τ => x - ∫ s in (0 : ℝ)..τ, h s) (-(h τ)) τ :=
      (hh.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_sub x
    refine (h1.smul h2).congr_deriv ?_
    simp only [hG_def, hh_def]
    rw [smul_neg, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, neg_smul]
    abel
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun τ => (hG τ).continuousAt
  have hXf : ∀ τ : ℝ, Xf B x τ ω = G τ + b τ := fun τ => rfl
  refine ⟨?_, ?_⟩
  · have : Continuous fun τ : ℝ => Xf B x τ ω := by
      simp only [hXf]; exact hGc.add hb
    exact this.comp NNReal.continuous_coe
  · intro t
    have hint : (∫ s in (0 : ℝ)..(t : ℝ), M1.g (Xf B x ((s.toNNReal : ℝ≥0) : ℝ) ω)) =
        ∫ s in (0 : ℝ)..(t : ℝ), -(G s + b s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      simp only [M1_g, Real.coe_toNNReal s hs.1, hXf]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hG τ)
      ((hGc.add hb).neg.intervalIntegrable 0 (t : ℝ))
    simp only
    rw [hint, hftc, hXf]
    have hG0 : G 0 = x := by simp [hG_def]
    have hbt : b t = B t ω := by simp [hb_def]
    rw [hG0, hbt, M1_σ, mat_one1]
    simp only [ContinuousLinearMap.one_apply]
    abel

/-! ### The sample space `Ω₀ × Bool` with the σ-algebra pulled back from `Ω₀`. -/

/-- The sample space `Ω₀ × Bool` (lifted to universe `u`). -/
def Ωc (Ω₀ : Type) : Type u := ULift.{u} (Ω₀ × Bool)

variable {Ω₀ : Type} [m₀ : MeasurableSpace Ω₀]

/-- First projection. -/
def pr (w : Ωc.{u} Ω₀) : Ω₀ := (ULift.down w).1

/-- Second projection. -/
def pr2 (w : Ωc.{u} Ω₀) : Bool := (ULift.down w).2

/-- Embedding as a fibre. -/
def emb (b : Bool) (ω : Ω₀) : Ωc.{u} Ω₀ := ULift.up (ω, b)

instance mΩc : MeasurableSpace (Ωc.{u} Ω₀) := MeasurableSpace.comap pr m₀

lemma measurable_pr : Measurable (pr.{u} (Ω₀ := Ω₀)) := fun s hs => ⟨s, hs, rfl⟩

lemma measurable_emb (b : Bool) : Measurable (emb.{u} (Ω₀ := Ω₀) b) := by
  rintro s ⟨A, hA, rfl⟩
  exact hA

lemma fiber_const {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {g : Ωc.{u} Ω₀ → β} (hg : Measurable g) (w w' : Ωc.{u} Ω₀) (h : pr w = pr w') :
    g w = g w' := by
  obtain ⟨A, _, hpre⟩ := hg (measurableSet_singleton (g w))
  have hw : w ∈ pr ⁻¹' A := by rw [hpre]; rfl
  have hw' : w' ∈ pr ⁻¹' A := by
    simp only [Set.mem_preimage] at hw ⊢
    rw [← h]; exact hw
  rw [hpre] at hw'
  exact hw'.symm

/-- A function vanishing on one fibre has zero (inner) Lebesgue integral. -/
lemma lintegral_eq_zero_of_fiber (P : Measure (Ωc.{u} Ω₀)) (f : Ωc.{u} Ω₀ → ℝ≥0∞) (b : Bool)
    (hf : ∀ ω, f (emb b ω) = 0) : ∫⁻ w, f w ∂P = 0 := by
  obtain ⟨g, hg, hgf, heq⟩ := exists_measurable_le_lintegral_eq (μ := P) f
  rw [heq]
  have : g = 0 := by
    funext w
    have h1 := fiber_const hg w (emb b (pr w)) rfl
    rw [h1]
    exact le_antisymm ((hgf _).trans (hf _).le) bot_le
  simp [this]

lemma isStandardBrownian_lift {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {W : ℝ≥0 → Ω₀ → E 1} (hW : EthierKurtz.IsStandardBrownian P₀ W) :
    EthierKurtz.IsStandardBrownian (P₀.map (emb.{u} true)) (fun t w => W t (pr w)) := by
  have : IsProbabilityMeasure (P₀.map (emb.{u} true)) :=
    Measure.isProbabilityMeasure_map (measurable_emb true).aemeasurable
  obtain ⟨hmeas, hcont, hbm, _⟩ := hW
  have hci : ∀ i : Fin 1, Continuous fun y : E 1 => y i := fun i => by fun_prop
  refine ⟨fun t => (hmeas t).comp measurable_pr, fun w => hcont (pr w), fun i => ?_,
    iIndepFun.of_subsingleton⟩
  have hb := hbm i
  refine { hasLaw := fun I => ?_, cont := ?_ }
  · have hl := hb.hasLaw I
    have hm : Measurable (fun ω => I.restrict (fun s => W s ω i)) := by
      apply measurable_pi_lambda
      intro s
      exact (hci i).measurable.comp (hmeas s)
    refine ⟨(hm.comp measurable_pr).aemeasurable, ?_⟩
    change Measure.map ((fun ω => I.restrict (fun s => W s ω i)) ∘ pr) _ = _
    rw [Measure.map_map (hm.comp measurable_pr) (measurable_emb true)]
    exact hl.map_eq
  · exact Filter.Eventually.of_forall (fun w => (hci i).comp (hcont (pr w)))


/-- Indicator of the `true` fibre. -/
def Itrue (w : Ωc.{u} Ω₀) : ℝ := if pr2 w then 1 else 0

/-- Indicator of the `false` fibre. -/
def Ifalse (w : Ωc.{u} Ω₀) : ℝ := if pr2 w then 0 else 1

lemma isItoIntegral_of_fiber {d : ℕ} (P : Measure (Ωc.{u} Ω₀)) (B : ℝ≥0 → Ωc.{u} Ω₀ → E d)
    (H : ℝ≥0 → Ωc.{u} Ω₀ → E d) (hH : ∀ r ω, H r ω = 0) (t : ℝ≥0) (I : Ωc.{u} Ω₀ → ℝ)
    (b : Bool) (hI : ∀ ω, I (emb b ω) = 0) : IsItoIntegral P B H t I := by
  unfold IsItoIntegral
  have : ∀ n, ∫⁻ ω, ‖riemannSum H B t n ω - I ω‖ₑ ^ 2 ∂P = 0 := by
    intro n
    apply lintegral_eq_zero_of_fiber P _ b
    intro ω
    simp [riemannSum, hH, hI]
  simp only [this]
  exact tendsto_const_nhds

/-- The common counterexample data on `Ωc Ω₀`. -/
lemma setup (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (W : ℝ≥0 → Ω₀ → E 1)
    (hW : EthierKurtz.IsStandardBrownian P₀ W) :
    IsDiffusion M1 (P₀.map (emb.{u} true)) (fun t w => W t (pr w))
      (fun x t w => Xf (fun t w => W t (pr w)) x t w) := by
  refine ⟨Measure.isProbabilityMeasure_map (measurable_emb true).aemeasurable,
    isStandardBrownian_lift hW, isSolution_Xf _ (fun w => hW.2.1 (pr w))⟩

lemma M1_gEps_eq (ε : ℝ) : M1.gEps ε = M1.g := by
  funext x; rw [M1_gEps, M1_g]

end Cex

open Cex in
theorem not_lemma_3_6 : ¬ (∀ {d : ℕ} (M : Model d) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (Xε : ℝ → E d → ℝ≥0 → Ω → E d)
    (hXε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsSolution (M.gEps ε) M.σ B (Xε ε))
    (Jε : ℝ → E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x ω,
      IsPropagator (fun r => M.gradEps ε (Xε ε x r ω)) (fun s t => Jε ε x s t ω))
    (J : E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJ : ∀ x ω, IsPropagator (fun r => M.gradTilde (X x r ω)) (fun s t => J x s t ω)),
    (∀ m : ℝ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ (x u : E d) (t : ℝ≥0), 0 < t →
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Ω → ℝ,
        IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (Jε ε x 0 r ω u)) t I →
        ∫⁻ ω, ‖(t : ℝ)⁻¹ * I ω‖ₑ ^ m ∂P
          ≤ ENNReal.ofReal (C * ‖u‖ ^ m / (t : ℝ) ^ (m / 2) * Real.exp (m * M.Cop * t))) ∧
      (∀ I : Ω → ℝ,
        IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (J x 0 r ω u)) t I →
        ∫⁻ ω, ‖(t : ℝ)⁻¹ * I ω‖ₑ ^ m ∂P
          ≤ ENNReal.ofReal (C * ‖u‖ ^ m / (t : ℝ) ^ (m / 2) * Real.exp (m * M.Cop * t)))) ∧
    (∀ m : ℝ, 2 ≤ m → ∀ (x u : E d) (t : ℝ≥0), 0 < t →
      ∀ (Iε : ℝ → Ω → ℝ) (I : Ω → ℝ),
        (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (Jε ε x 0 r ω u)) t (Iε ε)) →
        IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (J x 0 r ω u)) t I →
        Tendsto (fun ε : ℝ => ∫⁻ ω, ‖(t : ℝ)⁻¹ * Iε ε ω - (t : ℝ)⁻¹ * I ω‖ₑ ^ m ∂P)
          (𝓝[>] 0) (𝓝 0))) := by
  intro h
  obtain ⟨Ω₀, m₀, P₀, hP₀, W, hW⟩ := EthierKurtz.exists_isStandardBrownian 1
  have hdiff := setup.{u} P₀ W hW
  have hsol := hdiff.2.2
  have key := h M1 (P₀.map (emb.{u} true)) _ _ hdiff (fun _ => _)
    (fun ε _ => (M1_gEps_eq ε).symm ▸ hsol) (fun _ _ s t _ => Jc s t)
    (fun ε _ x ω => isPropagator_Jc _ (fun r => M1_gradEps ε _)) (fun _ s t _ => Jc s t)
    (fun x ω => isPropagator_Jc _ (fun r => M1_gradTilde _))
  have hIe : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsItoIntegral (P₀.map (emb.{u} true))
      (fun t w => W t (pr w)) (fun r ω => mat M1.σ⁻¹ (Jc 0 r 0)) 1 (fun w => Itrue w) :=
    fun ε _ => isItoIntegral_of_fiber _ _ _ (fun r ω => by simp) 1 _ false (fun ω => by
      simp [Itrue, pr2, emb])
  have hIf : IsItoIntegral (P₀.map (emb.{u} true))
      (fun t w => W t (pr w)) (fun r ω => mat M1.σ⁻¹ (Jc 0 r 0)) 1 (fun w => Ifalse w) :=
    isItoIntegral_of_fiber _ _ _ (fun r ω => by simp) 1 _ true (fun ω => by
      simp [Ifalse, pr2, emb])
  have h2 := key.2 2 le_rfl 0 0 1 one_pos (fun _ w => Itrue w) (fun w => Ifalse w) hIe hIf
  have : IsProbabilityMeasure (P₀.map (emb.{u} true)) :=
    Measure.isProbabilityMeasure_map (measurable_emb true).aemeasurable
  have hconst : ∀ ε : ℝ, ∫⁻ ω, ‖((1 : ℝ≥0) : ℝ)⁻¹ * Itrue ω - ((1 : ℝ≥0) : ℝ)⁻¹ * Ifalse ω‖ₑ
      ^ (2 : ℝ) ∂(P₀.map (emb.{u} true)) = 1 := by
    intro ε
    have hpt : ∀ ω : Ωc.{u} Ω₀,
        ‖((1 : ℝ≥0) : ℝ)⁻¹ * Itrue ω - ((1 : ℝ≥0) : ℝ)⁻¹ * Ifalse ω‖ₑ ^ (2 : ℝ) = 1 := by
      intro ω
      simp only [Itrue, Ifalse]
      split_ifs <;> simp
    simp only [hpt, lintegral_const, measure_univ, mul_one]
  have h3 : Tendsto (fun _ : ℝ => (1 : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := Tendsto.congr hconst h2
  exact one_ne_zero (tendsto_const_nhds_iff.1 h3)

end GPhNGIDiffusion.OccupationCLT

open GPhNGIDiffusion.OccupationCLT

theorem solution : ¬ (∀ {d : ℕ} (M : Model d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (Xε : ℝ → E d → ℝ≥0 → Ω → E d)
    (hXε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsSolution (M.gEps ε) M.σ B (Xε ε))
    (Jε : ℝ → E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x ω,
      IsPropagator (fun r => M.gradEps ε (Xε ε x r ω)) (fun s t => Jε ε x s t ω))
    (J : E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJ : ∀ x ω, IsPropagator (fun r => M.gradTilde (X x r ω)) (fun s t => J x s t ω)),
    (∀ m : ℝ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ (x u : E d) (t : ℝ≥0), 0 < t →
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Ω → ℝ,
        IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (Jε ε x 0 r ω u)) t I →
        ∫⁻ ω, ‖(t : ℝ)⁻¹ * I ω‖ₑ ^ m ∂P
          ≤ ENNReal.ofReal (C * ‖u‖ ^ m / (t : ℝ) ^ (m / 2) * Real.exp (m * M.Cop * t))) ∧
      (∀ I : Ω → ℝ,
        IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (J x 0 r ω u)) t I →
        ∫⁻ ω, ‖(t : ℝ)⁻¹ * I ω‖ₑ ^ m ∂P
          ≤ ENNReal.ofReal (C * ‖u‖ ^ m / (t : ℝ) ^ (m / 2) * Real.exp (m * M.Cop * t)))) ∧
    (∀ m : ℝ, 2 ≤ m → ∀ (x u : E d) (t : ℝ≥0), 0 < t →
      ∀ (Iε : ℝ → Ω → ℝ) (I : Ω → ℝ),
        (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (Jε ε x 0 r ω u)) t (Iε ε)) →
        IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (J x 0 r ω u)) t I →
        Tendsto (fun ε : ℝ => ∫⁻ ω, ‖(t : ℝ)⁻¹ * Iε ε ω - (t : ℝ)⁻¹ * I ω‖ₑ ^ m ∂P)
          (𝓝[>] 0) (𝓝 0))) :=
  GPhNGIDiffusion.OccupationCLT.not_lemma_3_6
