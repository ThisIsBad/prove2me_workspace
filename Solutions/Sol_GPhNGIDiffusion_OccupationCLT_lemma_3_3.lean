import Mathlib
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Jacobian
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Ito
import Theorems.Thm_EthierKurtz_exists_isStandardBrownian
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

namespace WienerAux

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w : ℝ≥0 → Ω → ℝ}

lemma memLp2 (hw : IsBrownianReal w P) (s : ℝ≥0) : MemLp (w s) 2 P :=
  (hw.isGaussianProcess.hasGaussianLaw_eval s).memLp_two

lemma int_mul (hw : IsBrownianReal w P) (a b : ℝ≥0) :
    ∫ ω, w a ω * w b ω ∂P = min (a : ℝ) b := by
  have hP : IsProbabilityMeasure P := hw.isGaussianProcess.isProbabilityMeasure
  have h := hw.covariance_eval a b
  rw [covariance_eq_sub (memLp2 hw a) (memLp2 hw b), hw.integral_eval, hw.integral_eval] at h
  simpa using h

lemma int_incr (hw : IsBrownianReal w P) (a b c d : ℝ≥0) :
    ∫ ω, (w b ω - w a ω) * (w d ω - w c ω) ∂P
      = min (b : ℝ) d - min (b : ℝ) c - min (a : ℝ) d + min (a : ℝ) c := by
  have hi : ∀ x y, Integrable (fun ω => w x ω * w y ω) P := fun x y =>
    (memLp2 hw x).integrable_mul (memLp2 hw y)
  have : (fun ω => (w b ω - w a ω) * (w d ω - w c ω)) = fun ω =>
      (w b ω * w d ω - w b ω * w c ω) - (w a ω * w d ω - w a ω * w c ω) := by
    funext ω; ring
  have h1 : Integrable (fun ω => w b ω * w d ω - w b ω * w c ω) P := (hi b d).sub (hi b c)
  have h2 : Integrable (fun ω => w a ω * w d ω - w a ω * w c ω) P := (hi a d).sub (hi a c)
  rw [this, integral_sub h1 h2, integral_sub (hi b d) (hi b c), integral_sub (hi a d) (hi a c)]
  simp only [int_mul hw]
  ring

lemma int_sq_sum (hw : IsBrownianReal w P) (N : ℕ) (dd : ℕ → ℝ) (a b : ℕ → ℝ≥0)
    (hab : ∀ k, a k ≤ b k) (hord : ∀ k l, k < l → b k ≤ a l) :
    ∫ ω, (∑ k ∈ Finset.range N, dd k * (w (b k) ω - w (a k) ω)) ^ 2 ∂P
      = ∑ k ∈ Finset.range N, dd k ^ 2 * ((b k : ℝ) - a k) := by
  have hX : ∀ k, MemLp (fun ω => dd k * (w (b k) ω - w (a k) ω)) 2 P := fun k =>
    ((memLp2 hw (b k)).sub (memLp2 hw (a k))).const_mul (dd k)
  have hcov : ∀ k l, ∫ ω, (dd k * (w (b k) ω - w (a k) ω)) * (dd l * (w (b l) ω - w (a l) ω)) ∂P
      = if k = l then dd k ^ 2 * ((b k : ℝ) - a k) else 0 := by
    intro k l
    have : (fun ω => (dd k * (w (b k) ω - w (a k) ω)) * (dd l * (w (b l) ω - w (a l) ω))) =
        fun ω => (dd k * dd l) * ((w (b k) ω - w (a k) ω) * (w (b l) ω - w (a l) ω)) := by
      funext ω; ring
    rw [this, integral_const_mul, int_incr hw]
    split_ifs with hkl
    · subst hkl
      have h1 : (a k : ℝ) ≤ b k := hab k
      rw [min_self, min_self, min_eq_right h1, min_eq_left h1]; ring
    · rcases lt_or_gt_of_ne hkl with h | h
      · have h1 : (b k : ℝ) ≤ a l := hord k l h
        have h2 : (a k : ℝ) ≤ b k := hab k
        have h3 : (a l : ℝ) ≤ b l := hab l
        rw [min_eq_left (h1.trans h3), min_eq_left h1, min_eq_left (h2.trans (h1.trans h3)),
          min_eq_left (h2.trans h1)]; ring
      · have h1 : (b l : ℝ) ≤ a k := hord l k h
        have h2 : (a k : ℝ) ≤ b k := hab k
        have h3 : (a l : ℝ) ≤ b l := hab l
        rw [min_eq_right (h1.trans h2), min_eq_right (h3.trans (h1.trans h2)), min_eq_right h1,
          min_eq_right (h3.trans h1)]; ring
  have hsq : (fun ω => (∑ k ∈ Finset.range N, dd k * (w (b k) ω - w (a k) ω)) ^ 2) =
      fun ω => ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (dd k * (w (b k) ω - w (a k) ω)) * (dd l * (w (b l) ω - w (a l) ω)) := by
    funext ω; rw [sq, Finset.sum_mul_sum]
  have hXX : ∀ k l, Integrable (fun ω => (dd k * (w (b k) ω - w (a k) ω)) *
      (dd l * (w (b l) ω - w (a l) ω))) P := fun k l => (hX k).integrable_mul (hX l)
  rw [hsq, integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hXX k l))]
  rw [Finset.sum_congr rfl (fun k _ => integral_finset_sum _ (fun l _ => hXX k l))]
  simp only [hcov, Finset.sum_ite_eq, Finset.mem_range]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [if_pos (Finset.mem_range.1 hk)]

/-- Dyadic time points `k t / 2^n`. -/
noncomputable def tt (n k : ℕ) (t : ℝ≥0) : ℝ≥0 := (k : ℝ≥0) * t / 2 ^ n

/-- Left-point Riemann sums of `∫₀ᵗ e^{-r} dw_r`. -/
noncomputable def S (w : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    Real.exp (-((tt n k t : ℝ≥0) : ℝ)) * (w (tt n (k + 1) t) ω - w (tt n k t) ω)

lemma sum_range_two_mul (g : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), g j = ∑ k ∈ Finset.range N, (g (2 * k) + g (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma coe_tt (n k : ℕ) (t : ℝ≥0) : ((tt n k t : ℝ≥0) : ℝ) = (k : ℝ) * t / 2 ^ n := by
  simp [tt]

lemma tt_two_mul (n k : ℕ) (t : ℝ≥0) : tt (n + 1) (2 * k) t = tt n k t := by
  apply NNReal.coe_injective
  rw [coe_tt, coe_tt]; push_cast; rw [pow_succ]; field_simp

lemma tt_two_mul_add_two (n k : ℕ) (t : ℝ≥0) : tt (n + 1) (2 * k + 1 + 1) t = tt n (k + 1) t := by
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, tt_two_mul]

lemma tt_mono (n : ℕ) {k k' : ℕ} (h : k ≤ k') (t : ℝ≥0) : tt n k t ≤ tt n k' t := by
  unfold tt; gcongr

lemma tt_succ_sub (n k : ℕ) (t : ℝ≥0) :
    ((tt n (k + 1) t : ℝ≥0) : ℝ) - tt n k t = t / 2 ^ n := by
  rw [coe_tt, coe_tt]; push_cast; ring

lemma S_succ_sub (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    S w t (n + 1) ω - S w t n ω = ∑ k ∈ Finset.range (2 ^ n),
      (Real.exp (-((tt (n + 1) (2 * k + 1) t : ℝ≥0) : ℝ)) - Real.exp (-((tt n k t : ℝ≥0) : ℝ))) *
        (w (tt n (k + 1) t) ω - w (tt (n + 1) (2 * k + 1) t) ω) := by
  unfold S
  rw [pow_succ, mul_comm (2 ^ n) 2, sum_range_two_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [tt_two_mul, tt_two_mul_add_two]
  ring

lemma abs_exp_neg_sub_le {a c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) :
    |Real.exp (-a) - Real.exp (-c)| ≤ a - c := by
  have h1 : Real.exp (-a) = Real.exp (-c) * Real.exp (-(a - c)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(a - c)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : -(a - c) + 1 ≤ Real.exp (-(a - c)) := Real.add_one_le_exp _
  have h4 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : 0 < Real.exp (-c) := Real.exp_pos _
  rw [abs_sub_comm, abs_of_nonneg (by rw [h1]; nlinarith), h1]
  nlinarith

lemma int_sq_S_succ_sub (hw : IsBrownianReal w P) (t : ℝ≥0) (n : ℕ) :
    ∫ ω, (S w t (n + 1) ω - S w t n ω) ^ 2 ∂P ≤ (t : ℝ) ^ 3 / ((2 : ℝ) ^ n) ^ 2 := by
  simp_rw [S_succ_sub]
  have hab : ∀ k, tt (n + 1) (2 * k + 1) t ≤ tt n (k + 1) t := fun k => by
    rw [← tt_two_mul_add_two n k t]; exact tt_mono _ (by omega) t
  have hord : ∀ k l, k < l → tt n (k + 1) t ≤ tt (n + 1) (2 * l + 1) t := fun k l hkl => by
    rw [← tt_two_mul_add_two n k t]; exact tt_mono _ (by omega) t
  rw [int_sq_sum hw (2 ^ n) _ (fun k => tt (n + 1) (2 * k + 1) t) (fun k => tt n (k + 1) t)
    hab hord]
  set δ : ℝ := (t : ℝ) / 2 ^ (n + 1) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hlen : ∀ k, ((tt n (k + 1) t : ℝ≥0) : ℝ) - tt (n + 1) (2 * k + 1) t = δ := fun k => by
    rw [← tt_two_mul_add_two n k t, tt_succ_sub]
  have hd : ∀ k, |Real.exp (-((tt (n + 1) (2 * k + 1) t : ℝ≥0) : ℝ)) -
      Real.exp (-((tt n k t : ℝ≥0) : ℝ))| ≤ δ := fun k => by
    have := abs_exp_neg_sub_le (a := ((tt (n + 1) (2 * k + 1) t : ℝ≥0) : ℝ))
      (c := ((tt n k t : ℝ≥0) : ℝ)) (NNReal.coe_nonneg _)
      (by rw [← tt_two_mul n k t]; exact_mod_cast tt_mono _ (by omega) t)
    have hc : ((tt (n + 1) (2 * k + 1) t : ℝ≥0) : ℝ) - tt n k t = δ := by
      rw [← tt_two_mul n k t, tt_succ_sub]
    rw [hc] at this
    exact this
  calc ∑ k ∈ Finset.range (2 ^ n), (Real.exp (-((tt (n + 1) (2 * k + 1) t : ℝ≥0) : ℝ)) -
        Real.exp (-((tt n k t : ℝ≥0) : ℝ))) ^ 2 *
        (((tt n (k + 1) t : ℝ≥0) : ℝ) - tt (n + 1) (2 * k + 1) t)
      ≤ ∑ k ∈ Finset.range (2 ^ n), δ ^ 2 * δ := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [hlen]
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd k) 2
    _ = (2 : ℝ) ^ n * δ ^ 3 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ = (t : ℝ) ^ 3 / (((2 : ℝ) ^ n) ^ 2 * 8) := by
        rw [hδ]; field_simp; ring
    _ ≤ (t : ℝ) ^ 3 / ((2 : ℝ) ^ n) ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]

lemma memLp_S (hw : IsBrownianReal w P) (t : ℝ≥0) (n : ℕ) : MemLp (S w t n) 2 P := by
  unfold S
  exact memLp_finsetSum _ (fun k _ =>
    ((memLp2 hw _).sub (memLp2 hw _)).const_mul _)

lemma eLpNorm_two_eq (f : Ω → ℝ) (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, f ω ^ 2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  congr 1
  rw [Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs, Real.rpow_two]

lemma exists_limit (hw : IsBrownianReal w P) (t : ℝ≥0) :
    ∃ I₀ : Ω → ℝ, Measurable I₀ ∧
      Tendsto (fun n => ∫⁻ ω, ‖S w t n ω - I₀ ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
  have hS := memLp_S hw t
  let F : ℕ → Lp ℝ 2 P := fun n => (hS n).toLp (S w t n)
  have hcau : CauchySeq F := by
    refine cauchySeq_of_edist_le_geometric_two (ENNReal.ofReal (Real.sqrt ((t : ℝ) ^ 3)))
      ENNReal.ofReal_ne_top (fun n => ?_)
    simp only [F]
    rw [Lp.edist_toLp_toLp, eLpNorm_sub_comm, eLpNorm_two_eq _ ((hS (n + 1)).sub (hS n))]
    have h1 := int_sq_S_succ_sub hw t n
    have h2 : Real.sqrt (∫ ω, ((S w t (n + 1) - S w t n) ω) ^ 2 ∂P)
        ≤ Real.sqrt ((t : ℝ) ^ 3) / 2 ^ n := by
      rw [show Real.sqrt ((t : ℝ) ^ 3) / 2 ^ n = Real.sqrt ((t : ℝ) ^ 3 / ((2 : ℝ) ^ n) ^ 2) by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by simpa using h1)
    calc ENNReal.ofReal (Real.sqrt (∫ ω, ((S w t (n + 1) - S w t n) ω) ^ 2 ∂P))
        ≤ ENNReal.ofReal (Real.sqrt ((t : ℝ) ^ 3) / 2 ^ n) := ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal (Real.sqrt ((t : ℝ) ^ 3)) / 2 ^ n := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
        simp
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, (Lp.stronglyMeasurable L).measurable, ?_⟩
  have h1 : Tendsto (fun n => eLpNorm (S w t n - ⇑L) 2 P) atTop (𝓝 0) := by
    rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hS _ (Lp.memLp L)]
    simpa [F, Lp.toLp_coeFn] using hL
  have h2 : ∀ n, ∫⁻ ω, ‖S w t n ω - L ω‖ₑ ^ 2 ∂P = eLpNorm (S w t n - ⇑L) 2 P ^ 2 := by
    intro n
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := S w t n - ⇑L) (p := 2) two_ne_zero
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two, Pi.sub_apply] at this
    exact this.symm
  simp_rw [h2]
  have := ((ENNReal.continuous_pow 2).tendsto 0).comp h1
  simpa [Function.comp_def] using this

end WienerAux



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

/-- The common counterexample data on `Ωc Ω₀`. -/
lemma setup (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (W : ℝ≥0 → Ω₀ → E 1)
    (hW : EthierKurtz.IsStandardBrownian P₀ W) :
    IsDiffusion M1 (P₀.map (emb.{u} true)) (fun t w => W t (pr w))
      (fun x t w => Xf (fun t w => W t (pr w)) x t w) := by
  refine ⟨Measure.isProbabilityMeasure_map (measurable_emb true).aemeasurable,
    isStandardBrownian_lift hW, isSolution_Xf _ (fun w => hW.2.1 (pr w))⟩

lemma lintegral_le_of_fiber (P₀ : Measure Ω₀) (f : Ωc.{u} Ω₀ → ℝ≥0∞) (F : Ω₀ → ℝ≥0∞)
    (hF : Measurable F) (b : Bool) (h : ∀ ω, f (emb b ω) ≤ F ω) :
    ∫⁻ w, f w ∂(P₀.map (emb.{u} true)) ≤ ∫⁻ ω, F ω ∂P₀ := by
  obtain ⟨g, hg, hgf, heq⟩ := exists_measurable_le_lintegral_eq (μ := P₀.map (emb.{u} true)) f
  rw [heq]
  calc ∫⁻ w, g w ∂(P₀.map (emb.{u} true)) ≤ ∫⁻ w, F (pr w) ∂(P₀.map (emb.{u} true)) := by
        refine lintegral_mono (fun w => ?_)
        rw [fiber_const hg w (emb b (pr w)) rfl]
        exact (hgf _).trans (h _)
    _ = ∫⁻ ω, F ω ∂P₀ := by
        exact lintegral_map (hF.comp measurable_pr) (measurable_emb true)

lemma measurable_Xf (W : ℝ≥0 → Ω₀ → E 1) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (y : E 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    Measurable (fun ω => Xf W y τ ω) := by
  have hj : Measurable (Function.uncurry fun (s : ℝ) (ω : Ω₀) => Real.exp s • W s.toNNReal ω) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => Real.continuous_exp.smul ((hcont ω).comp continuous_real_toNNReal))
      (fun s => (measurable_const (a := Real.exp s)).smul (hmeas s.toNNReal))
  have hj' : StronglyMeasurable (fun p : Ω₀ × ℝ => Real.exp p.2 • W p.2.toNNReal p.1) :=
    (hj.comp measurable_swap).stronglyMeasurable
  have hI : StronglyMeasurable
      (fun ω => ∫ s in Set.Ioc (0 : ℝ) τ, Real.exp s • W s.toNNReal ω) :=
    hj'.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) τ))
  have : (fun ω => Xf W y τ ω) = fun ω => Real.exp (-τ) •
      (y - ∫ s in Set.Ioc (0 : ℝ) τ, Real.exp s • W s.toNNReal ω) + W τ.toNNReal ω := by
    funext ω; simp only [Xf, intervalIntegral.integral_of_le hτ]
  rw [this]
  exact ((measurable_const.sub hI.measurable).const_smul (Real.exp (-τ))).add (hmeas _)

lemma Xf_eq_smul_add {Ω : Type*} (W : ℝ≥0 → Ω → E 1) (y : E 1) (τ : ℝ) (ω : Ω) :
    Xf W y τ ω = Real.exp (-τ) • y + Xf W 0 τ ω := by
  simp only [Xf, zero_sub, smul_sub, smul_neg]
  abel

end Cex

open Cex in
theorem not_lemma_3_3 : ¬ (∀ {d : ℕ} (M : Model d) {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (J : E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJ : ∀ x ω, IsPropagator (fun r => M.gradTilde (X x r ω)) (fun s t => J x s t ω))
    (ψ : E d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψ' : ∃ K : ℝ, ∀ y, ‖fderiv ℝ ψ y‖ ≤ K)
    (t : ℝ≥0) (ht : 0 < t) (x u : E d) (I : Ω → ℝ)
    (hI : IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (J x 0 r ω u)) t I),
    HasLineDerivAt ℝ (fun y => ∫ ω, ψ (X y t ω) ∂P)
      (∫ ω, ψ (X x t ω) * ((t : ℝ)⁻¹ * I ω) ∂P) x u) := by
  intro h
  obtain ⟨Ω₀, m₀, P₀, hP₀, W, hW⟩ := EthierKurtz.exists_isStandardBrownian 1
  have hdiff := setup.{u} P₀ W hW
  obtain ⟨hmeas, hcont, hbm, -⟩ := hW
  have hci : Continuous fun y : E 1 => y 0 := by fun_prop
  have hw : IsBrownianReal (fun s ω => W s ω 0) P₀ := hbm 0
  obtain ⟨I₀, hI₀m, hI₀⟩ := WienerAux.exists_limit hw 1
  have hSm : ∀ n, Measurable (WienerAux.S (fun s ω => W s ω 0) 1 n) := fun n => by
    unfold WienerAux.S
    exact Finset.measurable_sum _ (fun k _ =>
      ((hci.measurable.comp (hmeas _)).sub (hci.measurable.comp (hmeas _))).const_mul _)
  let u0 : E 1 := EuclideanSpace.single 0 1
  let pj : E 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let ψ0 : E 1 → ℝ := fun y => Real.arctan (pj y) + 2
  have hψc : ContDiff ℝ 1 ψ0 := (Real.contDiff_arctan.comp pj.contDiff).add contDiff_const
  have hψd : ∃ K : ℝ, ∀ y, ‖fderiv ℝ ψ0 y‖ ≤ K := by
    refine ⟨‖pj‖, fun y => ?_⟩
    have hd : HasFDerivAt ψ0 ((1 / (1 + (pj y) ^ 2)) • pj) y :=
      ((Real.hasDerivAt_arctan (pj y)).comp_hasFDerivAt y pj.hasFDerivAt).add_const 2
    rw [hd.fderiv, norm_smul]
    have h1 : ‖(1 / (1 + (pj y) ^ 2) : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (pj y)]
    calc ‖(1 / (1 + (pj y) ^ 2) : ℝ)‖ * ‖pj‖ ≤ 1 * ‖pj‖ := by gcongr
      _ = ‖pj‖ := one_mul _
  have hψpos : ∀ y, 0 < ψ0 y := fun y => by
    have := Real.neg_pi_div_two_lt_arctan (pj y)
    have := Real.pi_le_four
    show 0 < Real.arctan (pj y) + 2
    linarith
  let P : Measure (Ωc.{u} Ω₀) := P₀.map (emb.{u} true)
  let B : ℝ≥0 → Ωc.{u} Ω₀ → E 1 := fun t w => W t (pr w)
  let X : E 1 → ℝ≥0 → Ωc.{u} Ω₀ → E 1 := fun x t w => Xf B x t w
  let I : Ωc.{u} Ω₀ → ℝ := fun w => I₀ (pr w) + Itrue w
  have hrs : ∀ n w, riemannSum (fun r ω => mat M1.σ⁻¹ (Jc 0 r u0)) B 1 n w =
      WienerAux.S (fun s ω => W s ω 0) 1 n (pr w) := by
    intro n w
    unfold riemannSum WienerAux.S
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [Jc, mat_one1, WienerAux.tt, real_inner_smul_left, EuclideanSpace.inner_single_left, u0, B]
  have hIto : IsItoIntegral P B (fun r ω => mat M1.σ⁻¹ (Jc 0 r u0)) 1 I := by
    unfold IsItoIntegral
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hI₀ (fun n => bot_le)
      (fun n => ?_)
    simp only [hrs]
    refine lintegral_le_of_fiber P₀ _ _ (((hSm n).sub hI₀m).enorm.pow_const 2) false
      (fun ω => ?_)
    simp [I, Itrue, pr2, emb, pr]
  have key := h M1 P B X hdiff (fun _ s t _ => Jc s t)
    (fun x ω => isPropagator_Jc _ (fun r => M1_gradTilde _)) ψ0 hψc hψd 1 one_pos 0 u0 I hIto
  -- the claimed derivative is a Bochner integral of a non-measurable function, hence `0`
  have hclaim : ∫ w, ψ0 (X 0 1 w) * (((1 : ℝ≥0) : ℝ)⁻¹ * I w) ∂P = 0 := by
    apply integral_undef
    intro hint
    obtain ⟨g, hg, hfg⟩ := hint.aestronglyMeasurable
    have hnull := ae_iff.1 hfg
    obtain ⟨T, hsub, hTm, hT0⟩ := exists_measurable_superset_of_null hnull
    obtain ⟨A, hAm, hA⟩ := hTm
    subst hA
    have hA0 : P₀ A = 0 := by
      have := Measure.map_apply (μ := P₀) (measurable_emb.{u} true) ⟨A, hAm, rfl⟩
      rw [this] at hT0
      exact hT0
    have hne : ∃ ω, ω ∉ A := by
      by_contra hcon
      push_neg at hcon
      have : A = Set.univ := Set.eq_univ_of_forall hcon
      rw [this, measure_univ] at hA0
      exact one_ne_zero hA0
    obtain ⟨ω, hω⟩ := hne
    have h1 : ψ0 (X 0 1 (emb true ω)) * (((1 : ℝ≥0) : ℝ)⁻¹ * I (emb true ω)) =
        g (emb true ω) := by
      by_contra hc; exact hω (hsub hc)
    have h2 : ψ0 (X 0 1 (emb false ω)) * (((1 : ℝ≥0) : ℝ)⁻¹ * I (emb false ω)) =
        g (emb false ω) := by
      by_contra hc; exact hω (hsub hc)
    have h3 : g (emb true ω) = g (emb false ω) := fiber_const hg.measurable _ _ rfl
    have hφ : ∀ b : Bool, ψ0 (X 0 1 (emb b ω)) * (((1 : ℝ≥0) : ℝ)⁻¹ * I (emb b ω)) =
        ψ0 (Xf W 0 1 ω) * (I₀ ω + if b then 1 else 0) := by
      intro b
      simp only [NNReal.coe_one, inv_one, one_mul]
      rfl
    rw [h3, ← h2, hφ, hφ] at h1
    simp only [if_true, Bool.false_eq_true, if_false, add_zero] at h1
    have := hψpos (Xf W 0 1 ω)
    nlinarith
  rw [hclaim] at key
  -- compute the true derivative
  let c : ℝ := Real.exp (-1)
  let Z : Ω₀ → ℝ := fun ω => Xf W 0 1 ω 0
  have hZm : Measurable Z := hci.measurable.comp (measurable_Xf W hmeas hcont 0 zero_le_one)
  have hGeq : ∀ s : ℝ, ∫ w, ψ0 (X (0 + s • u0) 1 w) ∂P =
      ∫ ω, (Real.arctan (c * s + Z ω) + 2) ∂P₀ := by
    intro s
    have hm : Measurable (fun w => ψ0 (X (0 + s • u0) 1 w)) :=
      hψc.continuous.measurable.comp
        ((measurable_Xf W hmeas hcont _ (NNReal.coe_nonneg 1)).comp measurable_pr)
    rw [integral_map (measurable_emb true).aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ (fun ω => ?_))
    show Real.arctan (pj (Xf W (0 + s • u0) ((1 : ℝ≥0) : ℝ) ω)) + 2 = _
    rw [Xf_eq_smul_add]
    simp [pj, u0, c, Z]
  have hc0 : 0 < c := Real.exp_pos _
  have hG := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P₀) (x₀ := (0 : ℝ))
      (F := fun s ω => Real.arctan (c * s + Z ω) + 2)
      (F' := fun s ω => 1 / (1 + (c * s + Z ω) ^ 2) * c)
      (bound := fun _ => c) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall (fun s =>
        ((Real.continuous_arctan.measurable.comp (hZm.const_add (c * s))).add_const
          2).aestronglyMeasurable))
      ((integrable_const (Real.pi / 2 + 2)).mono'
        ((Real.continuous_arctan.measurable.comp (hZm.const_add (c * 0))).add_const
          2).aestronglyMeasurable
        (ae_of_all _ (fun ω => by
          have h1 := Real.neg_pi_div_two_lt_arctan (c * 0 + Z ω)
          have h2 := Real.arctan_lt_pi_div_two (c * 0 + Z ω)
          have h3 := Real.pi_le_four
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith)))
      ((((measurable_const.add ((hZm.const_add _).pow_const 2)).const_div 1).mul_const
        c).aestronglyMeasurable)
      (ae_of_all _ (fun ω s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have : 1 / (1 + (c * s + Z ω) ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (c * s + Z ω)]
        nlinarith))
      (integrable_const c)
      (ae_of_all _ (fun ω s _ => by
        have hd := ((((hasDerivAt_id' s).const_mul c).add_const (Z ω)).arctan).add_const 2
        exact hd.congr_deriv (by ring)))
  have key' : HasDerivAt (fun s : ℝ => ∫ ω, (Real.arctan (c * s + Z ω) + 2) ∂P₀) 0 0 := by
    have := key
    unfold HasLineDerivAt at this
    simp only [hGeq] at this
    exact this
  have heq := key'.unique hG.2
  have hpos : 0 < ∫ ω, 1 / (1 + (c * 0 + Z ω) ^ 2) * c ∂P₀ := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => by positivity) hG.1]
    have : Function.support (fun ω => 1 / (1 + (c * 0 + Z ω) ^ 2) * c) = Set.univ := by
      ext ω
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      positivity
    rw [this, measure_univ]
    exact one_pos
  linarith

end GPhNGIDiffusion.OccupationCLT

open GPhNGIDiffusion.OccupationCLT in
theorem solution : ¬ (∀ {d : ℕ} (M : Model d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (J : E d → ℝ≥0 → ℝ≥0 → Ω → (E d →L[ℝ] E d))
    (hJ : ∀ x ω, IsPropagator (fun r => M.gradTilde (X x r ω)) (fun s t => J x s t ω))
    (ψ : E d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψ' : ∃ K : ℝ, ∀ y, ‖fderiv ℝ ψ y‖ ≤ K)
    (t : ℝ≥0) (ht : 0 < t) (x u : E d) (I : Ω → ℝ)
    (hI : IsItoIntegral P B (fun r ω => mat M.σ⁻¹ (J x 0 r ω u)) t I),
    HasLineDerivAt ℝ (fun y => ∫ ω, ψ (X y t ω) ∂P)
      (∫ ω, ψ (X x t ω) * ((t : ℝ)⁻¹ * I ω) ∂P) x u) :=
  GPhNGIDiffusion.OccupationCLT.not_lemma_3_3
