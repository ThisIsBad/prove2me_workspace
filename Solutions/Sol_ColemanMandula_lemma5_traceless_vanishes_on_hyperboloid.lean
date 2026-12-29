import Definitions.Def_ColemanMandula_Scattering

open Matrix
open scoped Kronecker

namespace Gb12Aux
open ColemanMandula

lemma mdot_add_left (x y z : FourVec) : mdot (x + y) z = mdot x z + mdot y z := by
  simp only [mdot, Pi.add_apply]; ring
lemma mdot_add_right (x y z : FourVec) : mdot x (y + z) = mdot x y + mdot x z := by
  simp only [mdot, Pi.add_apply]; ring
lemma mdot_sub_left (x y z : FourVec) : mdot (x - y) z = mdot x z - mdot y z := by
  simp only [mdot, Pi.sub_apply]; ring
lemma mdot_sub_right (x y z : FourVec) : mdot x (y - z) = mdot x y - mdot x z := by
  simp only [mdot, Pi.sub_apply]; ring
lemma mdot_smul_left (c : ℝ) (x y : FourVec) : mdot (c • x) y = c * mdot x y := by
  simp only [mdot, Pi.smul_apply, smul_eq_mul]; ring
lemma mdot_smul_right (c : ℝ) (x y : FourVec) : mdot x (c • y) = c * mdot x y := by
  simp only [mdot, Pi.smul_apply, smul_eq_mul]; ring
lemma mdot_comm (x y : FourVec) : mdot x y = mdot y x := by
  simp only [mdot]; ring

/-- causal vector with positive product with a future timelike vector is future. -/
lemma pos_of_causal (x P : FourVec) (hx : 0 ≤ mdot x x) (hP0 : 0 < P 0) (hP : 0 < mdot P P)
    (hxP : 0 < mdot x P) : 0 < x 0 := by
  unfold mdot at *
  by_contra h
  push Not at h
  have cs : (x 1 * P 1 + x 2 * P 2 + x 3 * P 3) ^ 2 ≤
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2) := by
    nlinarith [sq_nonneg (x 1 * P 2 - x 2 * P 1), sq_nonneg (x 1 * P 3 - x 3 * P 1),
      sq_nonneg (x 2 * P 3 - x 3 * P 2)]
  have h1 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 := by nlinarith
  have h2 : P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2 ≤ P 0 ^ 2 := by nlinarith
  have h3 : (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2) ≤ x 0 ^ 2 * P 0 ^ 2 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have ha : x 1 * P 1 + x 2 * P 2 + x 3 * P 3 < x 0 * P 0 := by linarith
  have hx0P0 : x 0 * P 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hP0.le
  nlinarith [mul_pos (sub_pos.2 ha)
    (show 0 < -(x 1 * P 1 + x 2 * P 2 + x 3 * P 3) - x 0 * P 0 by linarith)]

lemma s_ge (mk ml : ℝ) (hk : 0 ≤ mk) (hl : 0 ≤ ml) (p q : FourVec) (hp : p ∈ massShell mk)
    (hq : q ∈ massShell ml) : (mk + ml) ^ 2 ≤ mdot (p + q) (p + q) := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  unfold mdot at *
  simp only [Pi.add_apply]
  have key : (p 0 * q 0) ^ 2 ≥ (mk * ml + (p 1 * q 1 + p 2 * q 2 + p 3 * q 3)) ^ 2 := by
    have e1 : p 0 ^ 2 = mk ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by nlinarith
    have e2 : q 0 ^ 2 = ml ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by nlinarith
    rw [mul_pow, e1, e2]
    nlinarith [sq_nonneg (mk * q 1 - ml * p 1), sq_nonneg (mk * q 2 - ml * p 2),
      sq_nonneg (mk * q 3 - ml * p 3), sq_nonneg (p 1 * q 2 - p 2 * q 1),
      sq_nonneg (p 1 * q 3 - p 3 * q 1), sq_nonneg (p 2 * q 3 - p 3 * q 2)]
  have hpq : 0 < p 0 * q 0 := mul_pos hp2 hq2
  have : mk * ml + (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ≤ p 0 * q 0 := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith

/-- the linear parametrisation of the orthogonal complement of `P`. -/
noncomputable def Lp (P : FourVec) (m : Fin 3 → ℝ) : FourVec :=
  ![(P 1 * m 0 + P 2 * m 1 + P 3 * m 2) / P 0, m 0, m 1, m 2]

noncomputable def Qf (P : FourVec) (m : Fin 3 → ℝ) : ℝ :=
  m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 - ((P 1 * m 0 + P 2 * m 1 + P 3 * m 2) / P 0) ^ 2

lemma Lp_cont (P : FourVec) : Continuous (Lp P) := by
  unfold Lp
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma Qf_cont (P : FourVec) : Continuous (Qf P) := by
  unfold Qf; fun_prop

lemma mdot_Lp_P (P : FourVec) (hP0 : 0 < P 0) (m : Fin 3 → ℝ) : mdot (Lp P m) P = 0 := by
  simp [mdot, Lp]
  field_simp
  ring

lemma mdot_Lp_self (P : FourVec) (m : Fin 3 → ℝ) : mdot (Lp P m) (Lp P m) = - Qf P m := by
  simp [mdot, Lp, Qf]
  ring

lemma Qf_smul (P : FourVec) (c : ℝ) (m : Fin 3 → ℝ) : Qf P (c • m) = c ^ 2 * Qf P m := by
  simp [Qf, Pi.smul_apply, smul_eq_mul]
  ring

lemma Qf_pos (P : FourVec) (hP0 : 0 < P 0) (hP : 0 < mdot P P) (m : Fin 3 → ℝ) (hm : m ≠ 0) :
    0 < Qf P m := by
  have hm2 : 0 < m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 := by
    by_contra hc
    apply hm
    funext i
    have h0 : m 0 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1), sq_nonneg (m 2)]
    have h1 : m 1 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1), sq_nonneg (m 2)]
    have h2 : m 2 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1), sq_nonneg (m 2)]
    fin_cases i <;> simp [h0, h1, h2]
  have cs : (P 1 * m 0 + P 2 * m 1 + P 3 * m 2) ^ 2 ≤
      (P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2) * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) := by
    nlinarith [sq_nonneg (P 1 * m 1 - P 2 * m 0), sq_nonneg (P 1 * m 2 - P 3 * m 0),
      sq_nonneg (P 2 * m 2 - P 3 * m 1)]
  unfold mdot at hP
  unfold Qf
  rw [div_pow, sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith

lemma Lp_of_perp (P : FourVec) (hP0 : 0 < P 0) (r : FourVec) (hr : mdot r P = 0) :
    r = Lp P ![r 1, r 2, r 3] := by
  funext i
  fin_cases i
  · simp [Lp]
    unfold mdot at hr
    field_simp
    linarith
  all_goals simp [Lp]



lemma sph_preconnected (mk ml : ℝ) (hk : 0 ≤ mk) (hl : 0 ≤ ml) (P : FourVec) (hP0 : 0 < P 0)
    (hs : (mk + ml) ^ 2 < mdot P P) :
    IsPreconnected {x : FourVec | x ∈ massShell mk ∧ P - x ∈ massShell ml} := by
  set s := mdot P P with hs_def
  have hspos : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  set α := (s + mk ^ 2 - ml ^ 2) / 2 with hα
  have hαpos : 0 < α := by rw [hα]; nlinarith
  have hsα : 0 < s - α := by rw [hα]; nlinarith
  set ρ2 := α ^ 2 / s - mk ^ 2 with hρ2
  have hρ2nn : 0 ≤ ρ2 := by
    have h1 : 0 ≤ (s - (mk + ml) ^ 2) * (s - (mk - ml) ^ 2) := by
      apply mul_nonneg <;> nlinarith
    have h2 : α ^ 2 - s * mk ^ 2 = (s - (mk + ml) ^ 2) * (s - (mk - ml) ^ 2) / 4 := by
      rw [hα]; ring
    have : ρ2 = (α ^ 2 - s * mk ^ 2) / s := by rw [hρ2]; field_simp
    rw [this]
    apply div_nonneg _ hspos.le
    rw [h2]; positivity
  set ρ := Real.sqrt ρ2 with hρ
  have hρsq : ρ ^ 2 = ρ2 := Real.sq_sqrt hρ2nn
  let Ψ : (Fin 3 → ℝ) → FourVec := fun m =>
    (α / s) • P + Lp P ((ρ / Real.sqrt (Qf P m)) • m)
  have hΨcont : ContinuousOn Ψ {0}ᶜ := by
    have : ContinuousOn (fun m : Fin 3 → ℝ => (ρ / Real.sqrt (Qf P m)) • m) {0}ᶜ := by
      have h1 : ContinuousOn (fun m : Fin 3 → ℝ => ρ / Real.sqrt (Qf P m)) {0}ᶜ := by
        apply ContinuousOn.div continuousOn_const
          (Real.continuous_sqrt.comp (Qf_cont P)).continuousOn
        intro m hm
        exact (Real.sqrt_pos.2 (Qf_pos P hP0 hspos m hm)).ne'
      exact h1.smul continuousOn_id
    exact continuousOn_const.add ((Lp_cont P).comp_continuousOn this)
  -- the key identities for points (α/s) P + Lp P u
  have hmem : ∀ u : Fin 3 → ℝ, Qf P u = ρ2 →
      (α / s) • P + Lp P u ∈ massShell mk ∧ P - ((α / s) • P + Lp P u) ∈ massShell ml := by
    intro u hu
    set x := (α / s) • P + Lp P u with hx
    have hxx : mdot x x = mk ^ 2 := by
      rw [hx, mdot_add_left, mdot_add_right, mdot_add_right, mdot_smul_left, mdot_smul_left,
        mdot_smul_right, mdot_smul_right, mdot_comm P (Lp P u), mdot_Lp_P P hP0, mdot_Lp_self, hu,
        hρ2]
      field_simp
      ring
    have hxP : mdot x P = α := by
      rw [hx, mdot_add_left, mdot_smul_left, mdot_Lp_P P hP0]
      field_simp
      ring
    have hPx : mdot (P - x) (P - x) = ml ^ 2 := by
      rw [mdot_sub_left, mdot_sub_right, mdot_sub_right, mdot_comm P x, hxP, hxx, ← hs_def, hα]
      ring
    have hPxP : mdot (P - x) P = s - α := by
      rw [mdot_sub_left, hxP]
    refine ⟨⟨hxx, ?_⟩, ⟨hPx, ?_⟩⟩
    · exact pos_of_causal x P (by rw [hxx]; positivity) hP0 hspos (by rw [hxP]; exact hαpos)
    · exact pos_of_causal (P - x) P (by rw [hPx]; positivity) hP0 hspos (by rw [hPxP]; exact hsα)
  have hset : {x : FourVec | x ∈ massShell mk ∧ P - x ∈ massShell ml} = Ψ '' {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨hxk, hxl⟩
      have hxx : mdot x x = mk ^ 2 := hxk.1
      have hPx : mdot (P - x) (P - x) = ml ^ 2 := hxl.1
      have hxP : mdot x P = α := by
        rw [mdot_sub_left, mdot_sub_right, mdot_sub_right, mdot_comm P x, hxx, ← hs_def] at hPx
        rw [hα]; linarith
      set r := x - (α / s) • P with hr
      have hrP : mdot r P = 0 := by
        rw [hr, mdot_sub_left, mdot_smul_left, hxP]; field_simp; ring
      have hrL := Lp_of_perp P hP0 r hrP
      set rv : Fin 3 → ℝ := ![r 1, r 2, r 3] with hrv
      have hQ : Qf P rv = ρ2 := by
        have : mdot r r = - Qf P rv := by rw [hrL]; exact mdot_Lp_self P rv
        have h2 : mdot r r = mk ^ 2 - α ^ 2 / s := by
          rw [hr, mdot_sub_left, mdot_sub_right, mdot_sub_right, mdot_smul_left, mdot_smul_left,
            mdot_smul_right, mdot_smul_right, mdot_comm P x, hxP, hxx]
          field_simp
          ring
        rw [hρ2]; linarith
      have hxeq : x = (α / s) • P + Lp P rv := by
        rw [← hrL, hr]; abel
      by_cases hrv0 : rv = 0
      · refine ⟨![1, 0, 0], by simp, ?_⟩
        have hρ0 : ρ = 0 := by
          rw [hρ, ← hQ, hrv0]; simp [Qf]
        simp only [Ψ, hρ0, zero_div, zero_smul]
        rw [hxeq, hrv0]
      · refine ⟨rv, hrv0, ?_⟩
        have hQpos := Qf_pos P hP0 hspos rv hrv0
        have hsq : Real.sqrt (Qf P rv) = ρ := by rw [hQ]
        have hρne : ρ ≠ 0 := by
          rw [← hsq]; exact (Real.sqrt_pos.2 hQpos).ne'
        simp only [Ψ, hsq, div_self hρne, one_smul]
        exact hxeq.symm
    · rintro ⟨m, hm, rfl⟩
      apply hmem
      have hQpos := Qf_pos P hP0 hspos m hm
      rw [Qf_smul, div_pow, Real.sq_sqrt hQpos.le, hρsq]
      field_simp
  rw [hset]
  exact ((isConnected_compl_singleton_of_one_lt_rank (by rw [rank_fin_fun]; norm_num) 0).image
    Ψ hΨcont).isPreconnected



lemma traceless_conj_iff {ι : Type} [Fintype ι] [DecidableEq ι] (M M' T : Matrix ι ι ℂ)
    (hT : T.det ≠ 0) (h : M' * T = T * M) :
    ScatteringData.tracelessPart M' = 0 ↔ ScatteringData.tracelessPart M = 0 := by
  have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr hT
  have hM' : M' = T * M * T⁻¹ := by
    calc M' = M' * T * T⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = T * M * T⁻¹ := by rw [h]
  have htr : M'.trace = M.trace := by
    rw [hM', Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mul]
  have hconj : ScatteringData.tracelessPart M' = T * ScatteringData.tracelessPart M * T⁻¹ := by
    unfold ScatteringData.tracelessPart
    rw [htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hu, ← hM']
  rw [hconj]
  constructor
  · intro h0
    have : ScatteringData.tracelessPart M =
        T⁻¹ * (T * ScatteringData.tracelessPart M * T⁻¹) * T := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    rw [this, h0, Matrix.mul_zero, Matrix.zero_mul]
  · intro h0
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]

lemma local_const (D : ScatteringData) (hana : D.ElasticAnalytic) (hscat : D.ScatteringOccurs)
    (k l : D.Shell) (B : D.Multiplier) (hB : D.IsSymMultiplier B) (P x₀ : FourVec)
    (hx₀ : x₀ ∈ massShell (D.mass k)) (hy₀ : P - x₀ ∈ massShell (D.mass l))
    (hnull : mdot P P ∉ D.nullS k l) (hthr : mdot P P ∉ D.thresholds) :
    ∀ᶠ x in nhds x₀, x ∈ massShell (D.mass k) → P - x ∈ massShell (D.mass l) →
      (ScatteringData.tracelessPart (ScatteringData.twoPart (B k x) (B l (P - x))) = 0 ↔
        ScatteringData.tracelessPart (ScatteringData.twoPart (B k x₀) (B l (P - x₀))) = 0) := by
  obtain ⟨U, _hUo, hsub, F, hF, hFT⟩ := hana k l
  have hsum : x₀ + (P - x₀) = P := add_sub_cancel x₀ P
  have hman : mandelstamS x₀ (P - x₀) = mdot P P := by
    unfold mandelstamS; rw [hsum]
  have hreg : (x₀, P - x₀, x₀) ∈ D.elasticRegion k l := by
    refine ⟨hx₀, hy₀, hx₀, ?_, ?_⟩
    · show x₀ + (P - x₀) - x₀ ∈ _
      rw [add_sub_cancel_left]; exact hy₀
    · show mandelstamS x₀ (P - x₀) ∉ _
      rw [hman]; exact hthr
  have hcont : ContinuousAt (fun x => F (x₀, P - x₀, x)) x₀ :=
    (hF _ (hsub hreg)).continuousAt.comp (f := fun x => (x₀, P - x₀, x))
      (Continuous.continuousAt (by fun_prop))
  have hdet0 : (D.T k l k l x₀ (P - x₀) x₀ (P - x₀)).det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hscat k l x₀ (P - x₀) hx₀ hy₀ (by rw [hman]; exact hnull) v hv
    rw [hTv]; simp
  have hFx₀ : F (x₀, P - x₀, x₀) = D.T k l k l x₀ (P - x₀) x₀ (P - x₀) := by
    have := hFT _ hreg
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have hdetcont : ContinuousAt (fun x => Matrix.det (F (x₀, P - x₀, x) : Matrix _ _ ℂ)) x₀ :=
    (continuous_id.matrix_det).continuousAt.comp hcont
  have hev := hdetcont.eventually_ne (by
    show Matrix.det (F (x₀, P - x₀, x₀) : Matrix _ _ ℂ) ≠ 0
    rw [hFx₀]; exact hdet0)
  filter_upwards [hev] with x hx hxk hxl
  have hreg' : (x₀, P - x₀, x) ∈ D.elasticRegion k l := by
    refine ⟨hx₀, hy₀, hxk, ?_, ?_⟩
    · show x₀ + (P - x₀) - x ∈ _
      rw [hsum]; exact hxl
    · show mandelstamS x₀ (P - x₀) ∉ _
      rw [hman]; exact hthr
  have hT : D.T k l k l x₀ (P - x₀) x (P - x) = F (x₀, P - x₀, x) := by
    have := hFT _ hreg'
    simp only [hsum] at this
    exact this
  have hcomm := hB.2.2 k l k l x₀ (P - x₀) x (P - x) hx₀ hy₀ hxk hxl
    (by rw [hsum, add_sub_cancel])
  apply traceless_conj_iff _ _ (D.T k l k l x₀ (P - x₀) x (P - x)) _ hcomm
  rw [hT]; exact hx

theorem lemma4 (D : ScatteringData)
    (hana : D.ElasticAnalytic) (hscat : D.ScatteringOccurs) (k l : D.Shell)
    (p q p' q' : FourVec) (hpq : D.GoodPair k l p q)
    (hp' : p' ∈ massShell (D.mass k)) (hq' : q' ∈ massShell (D.mass l))
    (hsum : p + q = p' + q') :
    D.Kset k l p q = D.Kset k l p' q' := by
  obtain ⟨hp, hq, hnull, hthr⟩ := hpq
  set P := p + q with hP
  have hnull' : mdot P P ∉ D.nullS k l := hnull
  have hthr' : mdot P P ∉ D.thresholds := hthr
  have hs : (D.mass k + D.mass l) ^ 2 < mdot P P :=
    lt_of_le_of_ne (s_ge _ _ (D.mass_nonneg k) (D.mass_nonneg l) p q hp hq)
      (fun h => hthr ⟨k, l, h.symm⟩)
  have hP0 : 0 < P 0 := by
    simp only [hP, Pi.add_apply]; linarith [hp.2, hq.2]
  have hconn := sph_preconnected (D.mass k) (D.mass l) (D.mass_nonneg k) (D.mass_nonneg l) P
    hP0 hs
  have hpS : p ∈ {x : FourVec | x ∈ massShell (D.mass k) ∧ P - x ∈ massShell (D.mass l)} := by
    refine ⟨hp, ?_⟩
    rw [hP, add_sub_cancel_left]; exact hq
  have hp'S : p' ∈ {x : FourVec | x ∈ massShell (D.mass k) ∧ P - x ∈ massShell (D.mass l)} := by
    refine ⟨hp', ?_⟩
    rw [hsum, add_sub_cancel_left]; exact hq'
  ext B
  simp only [ScatteringData.Kset, Set.mem_ofPred_eq]
  apply and_congr_right
  intro hB
  have key := hconn.induction₂'
    (fun x y => (ScatteringData.tracelessPart (ScatteringData.twoPart (B k x) (B l (P - x))) = 0 ↔
        ScatteringData.tracelessPart (ScatteringData.twoPart (B k y) (B l (P - y))) = 0))
    (by
      intro x hx
      rw [eventually_nhdsWithin_iff]
      filter_upwards [local_const D hana hscat k l B hB P x hx.1 hx.2 hnull' hthr'] with y hy hyS
      have := hy hyS.1 hyS.2
      exact ⟨this.symm, this⟩)
    (by
      intro x y z _ _ _ h1 h2
      exact h1.trans h2)
    hpS hp'S
  have e1 : P - p = q := by rw [hP, add_sub_cancel_left]
  have e2 : P - p' = q' := by rw [hsum, add_sub_cancel_left]
  simp only [e1, e2] at key
  exact key


lemma future_dot_pos (x P : FourVec) (hx0 : 0 < x 0) (hx : 0 ≤ mdot x x) (hP0 : 0 < P 0)
    (hP : 0 < mdot P P) : 0 < mdot x P := by
  unfold mdot at *
  have cs : (x 1 * P 1 + x 2 * P 2 + x 3 * P 3) ^ 2 ≤
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2) := by
    nlinarith [sq_nonneg (x 1 * P 2 - x 2 * P 1), sq_nonneg (x 1 * P 3 - x 3 * P 1),
      sq_nonneg (x 2 * P 3 - x 3 * P 2)]
  have h1 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 := by nlinarith
  have h2 : P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2 < P 0 ^ 2 := by nlinarith
  have h3 : (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2) < x 0 ^ 2 * P 0 ^ 2 := by
    calc (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2)
        ≤ x 0 ^ 2 * (P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ < x 0 ^ 2 * P 0 ^ 2 := mul_lt_mul_of_pos_left h2 (by positivity)
  have hpos : 0 < x 0 * P 0 := mul_pos hx0 hP0
  by_contra hc
  push Not at hc
  have ha : x 0 * P 0 ≤ x 1 * P 1 + x 2 * P 2 + x 3 * P 3 := by linarith
  nlinarith [mul_le_mul ha ha hpos.le (by linarith)]

lemma Lp_smul (P : FourVec) (c : ℝ) (u : Fin 3 → ℝ) : Lp P (c • u) = c • Lp P u := by
  funext i
  fin_cases i <;> simp [Lp] <;> ring

lemma Lp_zero (P : FourVec) : Lp P 0 = 0 := by
  have := Lp_smul P 0 0
  simpa using this

lemma level_mem (m : ℝ) (P : FourVec) (hP0 : 0 < P 0) (hs : 0 < mdot P P) (α : ℝ) (hα : 0 < α)
    (u : Fin 3 → ℝ) (hu : Qf P u = α ^ 2 / mdot P P - m ^ 2) :
    (α / mdot P P) • P + Lp P u ∈ massShell m ∧ mdot ((α / mdot P P) • P + Lp P u) P = α := by
  set s := mdot P P with hs_def
  set x := (α / s) • P + Lp P u with hx
  have hxx : mdot x x = m ^ 2 := by
    rw [hx, mdot_add_left, mdot_add_right, mdot_add_right, mdot_smul_left, mdot_smul_left,
      mdot_smul_right, mdot_smul_right, mdot_comm P (Lp P u), mdot_Lp_P P hP0, mdot_Lp_self, hu,
      ← hs_def]
    field_simp
    ring
  have hxP : mdot x P = α := by
    rw [hx, mdot_add_left, mdot_smul_left, mdot_Lp_P P hP0, ← hs_def]
    field_simp
    ring
  refine ⟨⟨hxx, ?_⟩, hxP⟩
  exact pos_of_causal x P (by rw [hxx]; positivity) hP0 hs (by rw [hxP]; exact hα)

lemma level_decomp (m : ℝ) (P : FourVec) (hP0 : 0 < P 0) (hs : 0 < mdot P P) (x : FourVec)
    (hx : mdot x x = m ^ 2) :
    ∃ rv : Fin 3 → ℝ, x = (mdot x P / mdot P P) • P + Lp P rv ∧
      Qf P rv = (mdot x P) ^ 2 / mdot P P - m ^ 2 := by
  set s := mdot P P with hs_def
  set e := mdot x P with he
  set r := x - (e / s) • P with hr
  have hrP : mdot r P = 0 := by
    rw [hr, mdot_sub_left, mdot_smul_left, ← he, ← hs_def]; field_simp; ring
  have hrL := Lp_of_perp P hP0 r hrP
  refine ⟨![r 1, r 2, r 3], ?_, ?_⟩
  · rw [← hrL, hr]; abel
  · have h1 : mdot r r = - Qf P ![r 1, r 2, r 3] := by rw [hrL]; exact mdot_Lp_self P _
    have h2 : mdot r r = m ^ 2 - e ^ 2 / s := by
      rw [hr, mdot_sub_left, mdot_sub_right, mdot_sub_right, mdot_smul_left, mdot_smul_left,
        mdot_smul_right, mdot_smul_right, mdot_comm P x, ← he, hx, ← hs_def]
      field_simp
      ring
    linarith

lemma level_preconnected (m : ℝ) (P : FourVec) (hP0 : 0 < P 0) (hs : 0 < mdot P P) (α : ℝ)
    (hα : 0 < α) (hαm : mdot P P * m ^ 2 ≤ α ^ 2) :
    IsPreconnected {x : FourVec | x ∈ massShell m ∧ mdot x P = α} := by
  set s := mdot P P with hs_def
  set ρ2 := α ^ 2 / s - m ^ 2 with hρ2
  have hρ2nn : 0 ≤ ρ2 := by
    rw [hρ2, sub_nonneg, le_div_iff₀ hs]; linarith
  set ρ := Real.sqrt ρ2 with hρ
  have hρsq : ρ ^ 2 = ρ2 := Real.sq_sqrt hρ2nn
  let Ψ : (Fin 3 → ℝ) → FourVec := fun u =>
    (α / s) • P + Lp P ((ρ / Real.sqrt (Qf P u)) • u)
  have hΨcont : ContinuousOn Ψ {0}ᶜ := by
    have : ContinuousOn (fun u : Fin 3 → ℝ => (ρ / Real.sqrt (Qf P u)) • u) {0}ᶜ := by
      have h1 : ContinuousOn (fun u : Fin 3 → ℝ => ρ / Real.sqrt (Qf P u)) {0}ᶜ := by
        apply ContinuousOn.div continuousOn_const
          (Real.continuous_sqrt.comp (Qf_cont P)).continuousOn
        intro u hu
        exact (Real.sqrt_pos.2 (Qf_pos P hP0 hs u hu)).ne'
      exact h1.smul continuousOn_id
    exact continuousOn_const.add ((Lp_cont P).comp_continuousOn this)
  have hset : {x : FourVec | x ∈ massShell m ∧ mdot x P = α} = Ψ '' {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨hxk, hxP⟩
      obtain ⟨rv, hxeq, hQ⟩ := level_decomp m P hP0 hs x hxk.1
      rw [hxP, ← hs_def] at hxeq hQ
      by_cases hrv0 : rv = 0
      · refine ⟨![1, 0, 0], by simp, ?_⟩
        have hρ0 : ρ = 0 := by
          rw [hρ, hρ2, ← hQ, hrv0]; simp [Qf]
        simp only [Ψ, hρ0, zero_div, zero_smul]
        rw [hxeq, hrv0]
      · refine ⟨rv, hrv0, ?_⟩
        have hQpos := Qf_pos P hP0 hs rv hrv0
        have hsq : Real.sqrt (Qf P rv) = ρ := by rw [hQ]
        have hρne : ρ ≠ 0 := by
          rw [← hsq]; exact (Real.sqrt_pos.2 hQpos).ne'
        simp only [Ψ, hsq, div_self hρne, one_smul]
        exact hxeq.symm
    · rintro ⟨u, hu, rfl⟩
      have hQpos := Qf_pos P hP0 hs u hu
      apply level_mem m P hP0 hs α hα
      rw [Qf_smul, div_pow, Real.sq_sqrt hQpos.le, hρsq]
      field_simp
      rw [hρ2, hs_def]
  rw [hset]
  exact ((isConnected_compl_singleton_of_one_lt_rank (by rw [rank_fin_fun]; norm_num) 0).image
    Ψ hΨcont).isPreconnected

lemma countable_isolated (N : Set ℝ) (h : ∀ s ∈ N, ∃ ε > 0, ∀ s' ∈ N, |s' - s| < ε → s' = s) :
    N.Countable := by
  have : DiscreteTopology N := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨s, hs⟩
    obtain ⟨ε, hε, h'⟩ := h s hs
    have : ({⟨s, hs⟩} : Set N) = Subtype.val ⁻¹' Metric.ball s ε := by
      ext ⟨t, ht⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, Real.dist_eq,
        Subtype.mk.injEq]
      constructor
      · rintro rfl; simpa using hε
      · intro h2; exact h' t ht h2
    rw [this]; exact Metric.isOpen_ball.preimage continuous_subtype_val
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

lemma countable_bad (D : ScatteringData) (hfin : D.ParticleFinite) (k l : D.Shell) :
    (D.nullS k l ∪ D.thresholds).Countable := by
  refine Set.Countable.union (countable_isolated _ (D.nullS_isolated k l)) ?_
  have hc : (Set.univ : Set D.Shell).Countable := by
    have : (Set.univ : Set D.Shell) = ⋃ n : ℕ, {k : D.Shell | D.mass k < n} := by
      ext k
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact exists_nat_gt _
    rw [this]
    exact Set.countable_iUnion fun n => (hfin n).countable
  have : Countable D.Shell := Set.countable_univ_iff.mp hc
  have he : D.thresholds = Set.range (fun ab : D.Shell × D.Shell => (D.mass ab.1 + D.mass ab.2) ^ 2) := by
    ext s
    simp only [ScatteringData.thresholds, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨a, b, rfl⟩; exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, rfl⟩; exact ⟨a, b, rfl⟩
  rw [he]
  exact Set.countable_range _

lemma trace_traceless {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℂ) :
    (ScatteringData.tracelessPart M).trace = 0 := by
  unfold ScatteringData.tracelessPart
  rw [trace_sub, trace_smul, trace_one, smul_eq_mul]
  have : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp
  ring

lemma traceless_twoPart {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin m) ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    ScatteringData.tracelessPart (ScatteringData.twoPart A C) =
      ScatteringData.twoPart (ScatteringData.tracelessPart A) (ScatteringData.tracelessPart C) := by
  unfold ScatteringData.tracelessPart ScatteringData.twoPart
  rw [trace_add, trace_kronecker, trace_kronecker, trace_one, trace_one]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have : (A.trace * n + m * C.trace) / ((m * n : ℕ) : ℂ) = A.trace / m + C.trace / n := by
    push_cast
    field_simp
  rw [this]
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  split_ifs <;> simp_all <;> ring

lemma F1 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin m) ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    ScatteringData.tracelessPart (ScatteringData.twoPart A C) = 0 ↔
      ScatteringData.tracelessPart A = 0 ∧ ScatteringData.tracelessPart C = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [traceless_twoPart hm hn]
  set A' := ScatteringData.tracelessPart A with hA'
  set C' := ScatteringData.tracelessPart C with hC'
  have htA : A'.trace = 0 := trace_traceless A
  have htC : C'.trace = 0 := trace_traceless C
  constructor
  · intro h
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    constructor
    · ext i i'
      have key : ∀ x : Fin n, (ScatteringData.twoPart A' C') (i, x) (i', x) =
          A' i i' + (1 : Matrix (Fin m) (Fin m) ℂ) i i' * C' x x := by
        intro x; simp [ScatteringData.twoPart, kroneckerMap_apply]
      have h1 : ∑ x : Fin n, (A' i i' + (1 : Matrix (Fin m) (Fin m) ℂ) i i' * C' x x) = 0 := by
        rw [← Finset.sum_congr rfl (fun x _ => key x), h]; simp
      have : ∑ j : Fin n, C' j j = 0 := htC
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum, this, mul_zero, add_zero, nsmul_eq_mul] at h1
      simpa [hn'] using h1
    · ext j j'
      have key : ∀ x : Fin m, (ScatteringData.twoPart A' C') (x, j) (x, j') =
          A' x x * (1 : Matrix (Fin n) (Fin n) ℂ) j j' + C' j j' := by
        intro x; simp [ScatteringData.twoPart, kroneckerMap_apply]
      have h1 : ∑ x : Fin m, (A' x x * (1 : Matrix (Fin n) (Fin n) ℂ) j j' + C' j j') = 0 := by
        rw [← Finset.sum_congr rfl (fun x _ => key x), h]; simp
      have : ∑ i : Fin m, A' i i = 0 := htA
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.sum_mul, this, zero_mul, zero_add, nsmul_eq_mul] at h1
      simpa [hm'] using h1
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp [ScatteringData.twoPart]



lemma step (D : ScatteringData) (hfin : D.ParticleFinite) (hana : D.ElasticAnalytic)
    (hscat : D.ScatteringOccurs) (k : D.Shell) (B : D.Multiplier) (hB : D.IsSymMultiplier B)
    (P : FourVec) (hP0 : 0 < P 0) (hs : 0 < mdot P P) (e : ℝ)
    (hL : ∀ x ∈ massShell (D.mass k), mdot x P = e →
      ScatteringData.tracelessPart (B k x) = 0)
    (z : FourVec) (hz : z ∈ massShell (D.mass k)) (c : ℝ) (hc : c = 2 * e - mdot z P)
    (hc0 : 0 < c) (hcm : mdot P P * D.mass k ^ 2 ≤ c ^ 2)
    (w₁ w₂ : FourVec) (hw₁ : w₁ ∈ massShell (D.mass k)) (hw₂ : w₂ ∈ massShell (D.mass k))
    (hw₁P : mdot w₁ P = c) (hw₂P : mdot w₂ P = c) (hne : mdot z w₁ ≠ mdot z w₂) :
    ScatteringData.tracelessPart (B k z) = 0 := by
  set m := D.mass k with hm
  have hW := level_preconnected m P hP0 hs c hc0 hcm
  have hfc : ContinuousOn (fun w => mdot z w)
      {x : FourVec | x ∈ massShell m ∧ mdot x P = c} := by
    apply Continuous.continuousOn
    unfold mdot; fun_prop
  obtain ⟨a, b, hab, hsub⟩ : ∃ a b, a < b ∧
      Set.Icc a b ⊆ (fun w => mdot z w) '' {x : FourVec | x ∈ massShell m ∧ mdot x P = c} := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, h, hW.intermediate_value ⟨hw₁, hw₁P⟩ ⟨hw₂, hw₂P⟩ hfc⟩
    · exact ⟨_, _, h, hW.intermediate_value ⟨hw₂, hw₂P⟩ ⟨hw₁, hw₁P⟩ hfc⟩
  have hbad := countable_bad D hfin k k
  obtain ⟨σ, hσbad, hσ⟩ := (hbad.dense_compl ℝ).exists_between
    (show 2 * m ^ 2 + 2 * a < 2 * m ^ 2 + 2 * b by linarith)
  have hσ' : σ ∉ D.nullS k k ∧ σ ∉ D.thresholds := by
    simpa [not_or] using hσbad
  set t := (σ - 2 * m ^ 2) / 2 with ht_def
  have ht : t ∈ Set.Icc a b := ⟨by rw [ht_def]; linarith [hσ.1], by rw [ht_def]; linarith [hσ.2]⟩
  obtain ⟨w, ⟨hw, hwP⟩, hzw⟩ := hsub ht
  simp only at hzw
  set K := z + w with hK_def
  have hKK : mdot K K = σ := by
    rw [hK_def, mdot_add_left, mdot_add_right, mdot_add_right, hz.1, hw.1, mdot_comm w z, hzw,
      ht_def]
    ring
  have hK : (m + m) ^ 2 < mdot K K := by
    refine lt_of_le_of_ne (s_ge m m (D.mass_nonneg k) (D.mass_nonneg k) z w hz hw) ?_
    intro h
    exact hσ'.2 ⟨k, k, by rw [← hKK, ← h]⟩
  have hK0 : 0 < K 0 := by
    simp only [hK_def, Pi.add_apply]; linarith [hz.2, hw.2]
  have hSph := sph_preconnected m m (D.mass_nonneg k) (D.mass_nonneg k) K hK0 hK
  have hzS : z ∈ {x : FourVec | x ∈ massShell m ∧ K - x ∈ massShell m} :=
    ⟨hz, by rw [hK_def, add_sub_cancel_left]; exact hw⟩
  have hwS : w ∈ {x : FourVec | x ∈ massShell m ∧ K - x ∈ massShell m} :=
    ⟨hw, by rw [hK_def, add_sub_cancel_right]; exact hz⟩
  have hgc : ContinuousOn (fun x => mdot x P)
      {x : FourVec | x ∈ massShell m ∧ K - x ∈ massShell m} := by
    apply Continuous.continuousOn
    unfold mdot; fun_prop
  obtain ⟨x, hxS, hxP⟩ : ∃ x ∈ {x : FourVec | x ∈ massShell m ∧ K - x ∈ massShell m},
      mdot x P = e := by
    rcases le_total (mdot z P) c with h | h
    · exact hSph.intermediate_value hzS hwS hgc
        ⟨by show mdot z P ≤ e; linarith, by show e ≤ mdot w P; linarith⟩
    · exact hSph.intermediate_value hwS hzS hgc
        ⟨by show mdot w P ≤ e; linarith, by show e ≤ mdot z P; linarith⟩
  set y := K - x with hy_def
  have hy : y ∈ massShell m := hxS.2
  have hyP : mdot y P = e := by
    rw [hy_def, mdot_sub_left, hK_def, mdot_add_left, hwP, hxP]; linarith
  have hZx := hL x hxS.1 hxP
  have hZy := hL y hy hyP
  have hxy : x + y = K := by rw [hy_def]; abel
  have hgood : D.GoodPair k k x y := by
    refine ⟨hxS.1, hy, ?_, ?_⟩
    · show mdot (x + y) (x + y) ∉ _
      rw [hxy, hKK]; exact hσ'.1
    · show mdot (x + y) (x + y) ∉ _
      rw [hxy, hKK]; exact hσ'.2
  have hKset := lemma4 D hana hscat k k x y z w hgood hz hw (by rw [hxy])
  have hBx : B ∈ D.Kset k k x y := ⟨hB, (F1 (D.mult_pos k) (D.mult_pos k) _ _).2 ⟨hZx, hZy⟩⟩
  rw [hKset] at hBx
  exact ((F1 (D.mult_pos k) (D.mult_pos k) _ _).1 hBx.2).1

lemma nondeg (m : ℝ) (hm : 0 ≤ m) (P : FourVec) (hP0 : 0 < P 0) (hs : 0 < mdot P P)
    (z : FourVec) (hz : z ∈ massShell m) (hzc : mdot P P * m ^ 2 < (mdot z P) ^ 2)
    (c : ℝ) (hc0 : 0 < c) (hcm : mdot P P * m ^ 2 < c ^ 2) :
    ∃ w₁ w₂, w₁ ∈ massShell m ∧ w₂ ∈ massShell m ∧ mdot w₁ P = c ∧ mdot w₂ P = c ∧
      mdot z w₁ ≠ mdot z w₂ := by
  set s := mdot P P with hs_def
  obtain ⟨rv, hzeq, hQ⟩ := level_decomp m P hP0 hs z hz.1
  rw [← hs_def] at hzeq hQ
  set e' := mdot z P with he'
  have hQpos : 0 < Qf P rv := by
    rw [hQ, sub_pos, lt_div_iff₀ hs]; linarith
  have hcpos : 0 < c ^ 2 / s - m ^ 2 := by
    rw [sub_pos, lt_div_iff₀ hs]; linarith
  set lam := Real.sqrt ((c ^ 2 / s - m ^ 2) / Qf P rv) with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.2 (div_pos hcpos hQpos)
  have hlamsq : lam ^ 2 = (c ^ 2 / s - m ^ 2) / Qf P rv := Real.sq_sqrt (div_pos hcpos hQpos).le
  set u := lam • rv with hu
  have hQu : Qf P u = c ^ 2 / s - m ^ 2 := by
    rw [hu, Qf_smul, hlamsq]; field_simp
  have hQu' : Qf P ((-1 : ℝ) • u) = c ^ 2 / s - m ^ 2 := by
    rw [Qf_smul, hQu]; ring
  obtain ⟨h1, h1P⟩ := level_mem m P hP0 hs c hc0 u hQu
  obtain ⟨h2, h2P⟩ := level_mem m P hP0 hs c hc0 _ hQu'
  refine ⟨_, _, h1, h2, h1P, h2P, ?_⟩
  have key : mdot z (Lp P u) = -(lam * Qf P rv) := by
    rw [hzeq, hu, Lp_smul, mdot_add_left, mdot_smul_left, mdot_smul_right, mdot_smul_right,
      mdot_comm P (Lp P rv), mdot_Lp_P P hP0, mdot_Lp_self]
    ring
  rw [mdot_add_right, mdot_add_right, Lp_smul P (-1) u, mdot_smul_right (-1) z (Lp P u), key]
  intro h
  have : lam * Qf P rv = 0 := by linarith
  exact (mul_pos hlam0 hQpos).ne' this

lemma iterate_levels (em D₀ : ℝ) (hD₀ : 0 < D₀) (S : ℝ → Prop) (h0 : S (em + D₀))
    (hstep : ∀ e e', S e → em < e → em < e' → em < 2 * e - e' → S e') :
    ∀ e', em < e' → S e' := by
  have claim : ∀ n : ℕ, ∀ e', em < e' → e' < em + 2 ^ (n + 1) * D₀ → S e' := by
    intro n
    induction n with
    | zero =>
      intro e' h1 h2
      exact hstep _ e' h0 (by linarith) h1 (by norm_num at h2; linarith)
    | succ n ih =>
      intro e' h1 h2
      set Dn := 2 ^ (n + 1) * D₀ with hDn
      have hDnpos : 0 < Dn := by positivity
      have h2' : e' < em + 2 * Dn := by
        rw [hDn]; calc e' < em + 2 ^ (n + 1 + 1) * D₀ := h2
          _ = em + 2 * (2 ^ (n + 1) * D₀) := by ring
      set e := ((e' + em) / 2 + em + Dn) / 2 with he
      have hSe : S e := ih e (by rw [he]; linarith) (by rw [he]; linarith)
      exact hstep e e' hSe (by rw [he]; linarith) h1 (by rw [he]; linarith)
  intro e' he'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((e' - em) / D₀) (one_lt_two : (1 : ℝ) < 2)
  apply claim n e' he'
  have : e' - em < 2 ^ n * D₀ := by rwa [div_lt_iff₀ hD₀] at hn
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  nlinarith


end Gb12Aux

open ColemanMandula Gb12Aux in
theorem solution (D : ScatteringData)
    (hfin : D.ParticleFinite) (hana : D.ElasticAnalytic) (hscat : D.ScatteringOccurs)
    (k : D.Shell) (p q : FourVec) (hpq : D.GoodPair k k p q)
    (B : D.Multiplier) (hB : D.IsSymMultiplier B)
    (h0 : ScatteringData.tracelessPart (ScatteringData.twoPart (B k p) (B k q)) = 0) :
    ∀ p' ∈ massShell (D.mass k), ScatteringData.tracelessPart (B k p') = 0 := by
  obtain ⟨hp, hq, hnull, hthr⟩ := hpq
  set m := D.mass k with hm_def
  have hm0 : 0 ≤ m := D.mass_nonneg k
  set P := p + q with hP
  set s := mdot P P with hs_def
  have hs4 : (m + m) ^ 2 < s :=
    lt_of_le_of_ne (s_ge m m hm0 hm0 p q hp hq) (fun h => hthr ⟨k, k, h.symm⟩)
  have hs : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs4
  have hP0 : 0 < P 0 := by simp only [hP, Pi.add_apply]; linarith [hp.2, hq.2]
  set em := Real.sqrt (s * m ^ 2) with hem
  have hem0 : 0 ≤ em := Real.sqrt_nonneg _
  have hemsq : em ^ 2 = s * m ^ 2 := Real.sq_sqrt (by positivity)
  let S : ℝ → Prop := fun e => ∀ x ∈ massShell m, mdot x P = e →
      ScatteringData.tracelessPart (B k x) = 0
  have hbase : S (s / 2) := by
    intro x hx hxP
    have hPx : P - x ∈ massShell m := by
      have hPxx : mdot (P - x) (P - x) = m ^ 2 := by
        rw [mdot_sub_left, mdot_sub_right, mdot_sub_right, mdot_comm P x, hxP, hx.1, ← hs_def]
        ring
      have hPxP : mdot (P - x) P = s / 2 := by rw [mdot_sub_left, hxP, ← hs_def]; ring
      exact ⟨hPxx, pos_of_causal _ P (by rw [hPxx]; positivity) hP0 hs
        (by rw [hPxP]; positivity)⟩
    have hK := lemma4 D hana hscat k k p q x (P - x) ⟨hp, hq, hnull, hthr⟩ hx hPx
      (by rw [hP]; abel)
    have hBK : B ∈ D.Kset k k p q := ⟨hB, h0⟩
    rw [hK] at hBK
    exact ((F1 (D.mult_pos k) (D.mult_pos k) _ _).1 hBK.2).1
  have hem_lt : em < s / 2 := by
    rw [hem, Real.sqrt_lt' (by positivity)]; nlinarith
  have hstep : ∀ e e', S e → em < e → em < e' → em < 2 * e - e' → S e' := by
    intro e e' hSe he he' hc z hz hzP
    have hzc : s * m ^ 2 < (mdot z P) ^ 2 := by
      rw [hzP, ← hemsq]; exact pow_lt_pow_left₀ he' hem0 (by norm_num)
    have hc0 : 0 < 2 * e - e' := lt_of_le_of_lt hem0 hc
    have hcm : s * m ^ 2 < (2 * e - e') ^ 2 := by
      rw [← hemsq]; exact pow_lt_pow_left₀ hc hem0 (by norm_num)
    obtain ⟨w₁, w₂, hw₁, hw₂, hw₁P, hw₂P, hne⟩ := nondeg m hm0 P hP0 hs z hz hzc _ hc0 hcm
    exact step D hfin hana hscat k B hB P hP0 hs e hSe z hz (2 * e - e') (by rw [hzP]) hc0
      hcm.le w₁ w₂ hw₁ hw₂ hw₁P hw₂P hne
  have hall := iterate_levels em (s / 2 - em) (by linarith) S (by simpa using hbase) hstep
  intro z hz
  have hzP_pos : 0 < mdot z P := future_dot_pos z P hz.2 (by rw [hz.1]; positivity) hP0 hs
  by_cases hgt : em < mdot z P
  · exact hall _ hgt z hz rfl
  · push Not at hgt
    obtain ⟨rv, hzeq, hQ⟩ := level_decomp m P hP0 hs z hz.1
    have hQnn : 0 ≤ Qf P rv := by
      by_cases h : rv = 0
      · rw [h]; simp [Qf]
      · exact (Qf_pos P hP0 hs rv h).le
    have hsq : s * m ^ 2 ≤ (mdot z P) ^ 2 := by
      rw [hQ, ← hs_def, sub_nonneg, le_div_iff₀ hs] at hQnn; linarith
    have hge : em ≤ mdot z P := by
      rw [hem]
      calc Real.sqrt (s * m ^ 2) ≤ Real.sqrt ((mdot z P) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = mdot z P := Real.sqrt_sq hzP_pos.le
    have heq : mdot z P = em := le_antisymm hgt hge
    have hrv : rv = 0 := by
      by_contra h
      have := Qf_pos P hP0 hs rv h
      rw [hQ, ← hs_def, heq, hemsq] at this
      field_simp at this
      linarith
    have hz' : z = (em / s) • P := by
      rw [hzeq, hrv, Lp_zero, add_zero, heq]
    have hmpos : 0 < s * m ^ 2 := by
      rw [← hemsq]; have : 0 < em := heq ▸ hzP_pos; positivity
    set u₀ : Fin 3 → ℝ := ![1, 0, 0] with hu₀
    have hu₀ne : u₀ ≠ 0 := by
      intro h; have := congrFun h 0; simp [hu₀] at this
    have hQ₀ : 0 < Qf P u₀ := Qf_pos P hP0 hs u₀ hu₀ne
    let eT : ℝ → ℝ := fun t => Real.sqrt (s * (m ^ 2 + t ^ 2 * Qf P u₀))
    let γ : ℝ → FourVec := fun t => (eT t / s) • P + Lp P (t • u₀)
    have heTpos : ∀ t, 0 < eT t := fun t => Real.sqrt_pos.2 (by
      have : 0 ≤ t ^ 2 * Qf P u₀ := by positivity
      nlinarith)
    have hγmem : ∀ t, γ t ∈ massShell m ∧ mdot (γ t) P = eT t := by
      intro t
      apply level_mem m P hP0 hs (eT t) (heTpos t) (t • u₀)
      rw [Qf_smul, ← hs_def]
      simp only [eT]
      rw [Real.sq_sqrt (mul_nonneg hs.le (add_nonneg (sq_nonneg m)
        (mul_nonneg (sq_nonneg t) hQ₀.le)))]
      field_simp
      ring
    have hγ0 : γ 0 = z := by
      simp only [γ, eT]
      rw [hz', zero_smul, Lp_zero, add_zero]
      simp [hem]
    have hgt' : ∀ t, t ≠ 0 → em < eT t := by
      intro t ht
      rw [hem]
      apply Real.sqrt_lt_sqrt (by positivity)
      have : 0 < t ^ 2 * Qf P u₀ := by positivity
      nlinarith
    have hγc : Continuous γ := by
      apply Continuous.add
      · exact ((Real.continuous_sqrt.comp (by fun_prop)).div_const s).smul continuous_const
      · exact (Lp_cont P).comp (continuous_id.smul continuous_const)
    obtain ⟨U, hUo, hsubU, hcd⟩ := hB.1 k
    have hBz : ContinuousAt (B k) z :=
      (hcd.continuousOn).continuousAt (hUo.mem_nhds (hsubU hz))
    have htc : Continuous (fun M : Matrix (Fin (D.mult k)) (Fin (D.mult k)) ℂ =>
        ScatteringData.tracelessPart M) := by
      unfold ScatteringData.tracelessPart
      exact continuous_id.sub ((continuous_id.matrix_trace.div_const _).smul continuous_const)
    have hgc : ContinuousAt (fun t => ScatteringData.tracelessPart (B k (γ t))) 0 :=
      htc.continuousAt.comp (ContinuousAt.comp_of_eq hBz hγc.continuousAt hγ0)
    have hg : ∀ t, t ≠ 0 → ScatteringData.tracelessPart (B k (γ t)) = 0 := fun t ht =>
      hall _ (hgt' t ht) (γ t) (hγmem t).1 (hγmem t).2
    have hlim : Filter.Tendsto (fun t => ScatteringData.tracelessPart (B k (γ t)))
        (nhdsWithin 0 {0}ᶜ) (nhds (ScatteringData.tracelessPart (B k (γ 0)))) :=
      hgc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Filter.Tendsto (fun t => ScatteringData.tracelessPart (B k (γ t)))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hg t ht).symm)
    have := tendsto_nhds_unique hlim hlim0
    rwa [hγ0] at this
