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

end Gb12Aux

open ColemanMandula Gb12Aux in
theorem solution (D : ScatteringData)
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
