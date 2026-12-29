import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

open MeasureTheory Filter Topology
open scoped ENNReal
open RenegingLD.MM1

namespace Gb2A

lemma log_le_aux (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    Real.log x ≤ 2 * (x - 1) / (x + 1) := by
  have hd : ∀ y ∈ Set.Ioi (0:ℝ), HasDerivAt (fun y : ℝ => 2 * (y - 1) / (y + 1) - Real.log y)
      (-(y - 1) ^ 2 / (y * (y + 1) ^ 2)) y := by
    intro y hy
    have hy0 : (0:ℝ) < y := hy
    have hc : HasDerivAt (fun y : ℝ => 2 * (y - 1)) 2 y := by
      simpa using ((hasDerivAt_id' y).sub_const 1).const_mul (2:ℝ)
    have hdd : HasDerivAt (fun y : ℝ => y + 1) 1 y := (hasDerivAt_id' y).add_const 1
    have hy1 : y + 1 ≠ 0 := by positivity
    have hq := hc.div hdd hy1
    have hl := Real.hasDerivAt_log (ne_of_gt hy0)
    have h := hq.sub hl
    have hy' : y ≠ 0 := ne_of_gt hy0
    have e : (2 * (y + 1) - 2 * (y - 1) * 1) / (y + 1) ^ 2 - y⁻¹ =
        -(y - 1) ^ 2 / (y * (y + 1) ^ 2) := by
      field_simp
      ring
    rw [e] at h
    exact h
  have hanti : AntitoneOn (fun y : ℝ => 2 * (y - 1) / (y + 1) - Real.log y) (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro y hy
      exact (hd y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      exact (hd y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      rw [(hd y hy).deriv]
      have hy0 : (0:ℝ) < y := hy
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [sq_nonneg (y - 1)]
      · positivity
  have h := hanti hx (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) hx1
  simp only [Real.log_one] at h
  norm_num at h
  linarith

lemma psi_hasDeriv (c u : ℝ) (hc : 0 < c) (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => u * (c + u) * Real.log (u / (c + u)) + c * u)
      ((c + 2 * u) * Real.log (u / (c + u)) + 2 * c) u := by
  have hcu : 0 < c + u := by linarith
  have hp : HasDerivAt (fun u : ℝ => u * (c + u)) (1 * (c + u) + u * 1) u :=
    (hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_add c)
  have hq : HasDerivAt (fun u : ℝ => u / (c + u)) ((1 * (c + u) - u * 1) / (c + u) ^ 2) u :=
    (hasDerivAt_id' u).div ((hasDerivAt_id' u).const_add c) (ne_of_gt hcu)
  have hl := hq.log (ne_of_gt (div_pos hu hcu))
  have hlin : HasDerivAt (fun u : ℝ => c * u) (c * 1) u := (hasDerivAt_id' u).const_mul c
  have h := (hp.mul hl).add hlin
  have hu' : u ≠ 0 := ne_of_gt hu
  have hcu' : c + u ≠ 0 := ne_of_gt hcu
  have e : (1 * (c + u) + u * 1) * Real.log (u / (c + u)) + u * (c + u) *
      ((1 * (c + u) - u * 1) / (c + u) ^ 2 / (u / (c + u))) + c * 1 =
      (c + 2 * u) * Real.log (u / (c + u)) + 2 * c := by
    field_simp
    ring
  rw [e] at h
  exact h

lemma psi_anti (c : ℝ) (hc : 0 < c) :
    AntitoneOn (fun u : ℝ => u * (c + u) * Real.log (u / (c + u)) + c * u) (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro y hy
    exact (psi_hasDeriv c y hc hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    exact (psi_hasDeriv c y hc hy).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    have hy0 : (0:ℝ) < y := hy
    rw [(psi_hasDeriv c y hc hy0).deriv]
    have hcy : 0 < c + y := by linarith
    have hx0 : 0 < y / (c + y) := div_pos hy0 hcy
    have hx1 : y / (c + y) ≤ 1 := by rw [div_le_one hcy]; linarith
    have hl := log_le_aux _ hx0 hx1
    have h2 : 0 < c + 2 * y := by linarith
    have heq : 2 * (y / (c + y) - 1) / (y / (c + y) + 1) = -2 * c / (c + 2 * y) := by
      have h3 : y / (c + y) + 1 ≠ 0 := by positivity
      rw [div_eq_div_iff h3 (ne_of_gt h2)]
      field_simp
      ring
    rw [heq] at hl
    have h4 : (c + 2 * y) * Real.log (y / (c + y)) ≤ (c + 2 * y) * (-2 * c / (c + 2 * y)) :=
      mul_le_mul_of_nonneg_left hl h2.le
    have h5 : (c + 2 * y) * (-2 * c / (c + 2 * y)) = -2 * c := by
      field_simp
    linarith

lemma psi_ge (c u : ℝ) (hc : 0 < c) (hu : 0 < u) :
    -c ^ 2 ≤ u * (c + u) * Real.log (u / (c + u)) + c * u := by
  have hcu : 0 < c + u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hu hcu)
  have h2 : u * (c + u) * (1 - (u / (c + u))⁻¹) = -c * (c + u) := by
    have hu' : u ≠ 0 := ne_of_gt hu
    have hcu' : c + u ≠ 0 := ne_of_gt hcu
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos hu hcu))
  nlinarith

lemma psi_le (c u : ℝ) (hc : 0 < c) (hu : 0 < u) :
    u * (c + u) * Real.log (u / (c + u)) + c * u ≤ 0 := by
  have hcu : 0 < c + u := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hu hcu)
  have h2 : u * (c + u) * (u / (c + u) - 1) = -c * u := by
    have hcu' : c + u ≠ 0 := ne_of_gt hcu
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos hu hcu))
  nlinarith

/-- The function whose zeros (in `u = e^{-θT} - A`) are exactly the solutions of (5.9). -/
noncomputable def G (lam mu θ γ x0 T a D u : ℝ) : ℝ :=
  lam * D * a * ((1 - a) + u) / u - θ * γ * T * ((1 - a) + u) + θ * x0 * (1 - a)
  + mu / a * (u * ((1 - a) + u) * Real.log (u / ((1 - a) + u)) + (1 - a) * u)

lemma G_eq (lam mu θ γ x0 T a D u : ℝ) (hu : 0 < u) :
    G lam mu θ γ x0 T a D u = lam * D * a * (1 - a) / u + lam * D * a
      - θ * γ * T * ((1 - a) + u) + θ * x0 * (1 - a)
      + mu / a * (u * ((1 - a) + u) * Real.log (u / ((1 - a) + u)) + (1 - a) * u) := by
  unfold G
  have hu' : u ≠ 0 := ne_of_gt hu
  have : lam * D * a * ((1 - a) + u) / u = lam * D * a * (1 - a) / u + lam * D * a := by
    field_simp
  rw [this]

lemma G_strictAnti (lam mu θ γ x0 T a D : ℝ) (hlam : 0 < lam) (hmu : 0 < mu)
    (hθγT : 0 < θ * γ * T) (ha0 : 0 < a) (ha1 : a < 1) (hD : 0 < D) :
    StrictAntiOn (G lam mu θ γ x0 T a D) (Set.Ioi 0) := by
  intro u hu v hv huv
  have hu0 : (0:ℝ) < u := hu
  have hv0 : (0:ℝ) < v := hv
  have hc : 0 < 1 - a := by linarith
  have hψ := psi_anti (1 - a) hc hu hv huv.le
  simp only at hψ
  rw [G_eq _ _ _ _ _ _ _ _ _ hu0, G_eq _ _ _ _ _ _ _ _ _ hv0]
  have hK : 0 < lam * D * a * (1 - a) := by positivity
  have h2 : lam * D * a * (1 - a) / v < lam * D * a * (1 - a) / u :=
    div_lt_div_of_pos_left hK hu0 huv
  have h3 := mul_le_mul_of_nonneg_left hψ (le_of_lt (div_pos hmu ha0))
  have h4 := mul_lt_mul_of_pos_left huv hθγT
  nlinarith

lemma G_contOn (lam mu θ γ x0 T a D : ℝ) (ha1 : a < 1) :
    ContinuousOn (G lam mu θ γ x0 T a D) (Set.Ioi 0) := by
  intro u hu
  have hu0 : (0:ℝ) < u := hu
  apply ContinuousAt.continuousWithinAt
  have hc : 0 < (1 - a) + u := by linarith
  have hu' : u ≠ 0 := ne_of_gt hu0
  have hc' : (1 - a) + u ≠ 0 := ne_of_gt hc
  have h1 : ContinuousAt (fun u : ℝ => u / ((1 - a) + u)) u :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) hc'
  have h2 : ContinuousAt (fun u : ℝ => Real.log (u / ((1 - a) + u))) u :=
    h1.log (ne_of_gt (div_pos hu0 hc))
  unfold G
  fun_prop (disch := assumption)

lemma quad_iff (L D B th w M h : ℝ) (hL : 0 < L) (hD : 0 < D) (hB : 0 < B) (hM : 0 < M)
    (hh : h ≤ 0) :
    B = 1 / (2 * L * D) * (th * w + Real.sqrt (th ^ 2 * w ^ 2 - 4 * L * D * M * h)) ↔
      L * D * B ^ 2 - th * w * B + M * h = 0 := by
  have hLD : 0 < L * D := mul_pos hL hD
  have hS : 0 ≤ th ^ 2 * w ^ 2 - 4 * L * D * M * h := by
    have : 0 ≤ -(4 * L * D * M * h) := by
      have : 0 ≤ 4 * L * D * M := by positivity
      nlinarith
    nlinarith [sq_nonneg (th * w)]
  have h3 := Real.sq_sqrt hS
  set s := Real.sqrt (th ^ 2 * w ^ 2 - 4 * L * D * M * h) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hne : 2 * L * D ≠ 0 := by positivity
  constructor
  · intro h1
    have h2 : 2 * L * D * B = th * w + s := by
      rw [h1]
      field_simp
    have h2' : s = 2 * L * D * B - th * w := by linarith
    rw [h2'] at h3
    have h4 : 4 * L * D * (L * D * B ^ 2 - th * w * B + M * h) = 0 := by nlinarith
    have h5 : (4 * L * D) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h4).resolve_left h5
  · intro hq
    have hpos : 0 ≤ 2 * L * D * B - th * w := by
      have e1 : B * (2 * L * D * B - th * w) = L * D * B ^ 2 - M * h := by
        linear_combination hq
      have e2 : 0 < L * D * B ^ 2 - M * h := by
        have : 0 < L * D * B ^ 2 := by positivity
        nlinarith
      rw [← e1] at e2
      exact le_of_lt (pos_of_mul_pos_right e2 hB.le)
    have hS' : th ^ 2 * w ^ 2 - 4 * L * D * M * h = (2 * L * D * B - th * w) ^ 2 := by
      linear_combination (-4 * L * D) * hq
    have hs' : s = 2 * L * D * B - th * w := by
      rw [hs, hS', Real.sqrt_sq hpos]
    rw [hs']
    field_simp
    ring

lemma eq59_iff (lam mu θ γ x0 T A : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ)
    (hT : 0 < T) (hA : A < Real.exp (-θ * T)) :
    eq59 lam mu θ γ x0 T A ↔
      G lam mu θ γ x0 T (Real.exp (-θ * T)) (θ * T - 1 + Real.exp (-θ * T))
        (Real.exp (-θ * T) - A) = 0 := by
  have hθT : 0 < θ * T := mul_pos hθ hT
  set a := Real.exp (-θ * T) with ha_def
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by
    rw [ha_def]
    apply Real.exp_lt_one_iff.mpr
    linarith
  have hD : 0 < θ * T - 1 + a := by
    have := Real.add_one_lt_exp (x := -θ * T) (by
      intro h0
      have : θ * T = 0 := by linarith
      linarith)
    linarith
  have hea : Real.exp (θ * T) = a⁻¹ := by
    rw [ha_def, ← Real.exp_neg]
    congr 1
    ring
  have hu : 0 < a - A := by linarith
  have h1A : 0 < 1 - A := by linarith
  have hB : 1 - A * Real.exp (θ * T) = (a - A) / a := by
    rw [hea]
    field_simp
  have hBpos : 0 < 1 / (1 - A * Real.exp (θ * T)) := by
    rw [hB]
    positivity
  have hLam : Lam θ A T = (a - A) / (1 - A) := rfl
  have hLpos : 0 < Lam θ A T := by
    rw [hLam]
    positivity
  have hh : Real.log (Lam θ A T) - Lam θ A T + 1 ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos hLpos]
  unfold eq59
  rw [quad_iff lam (θ * T - 1 + a) _ θ _ mu _ hlam hD hBpos hmu hh]
  rw [hB, hLam]
  have hc' : (1 - a) + (a - A) = 1 - A := by ring
  have key : G lam mu θ γ x0 T a (θ * T - 1 + a) (a - A) =
      ((1 - A) * (a - A) / a) *
        (lam * (θ * T - 1 + a) * (1 / ((a - A) / a)) ^ 2
          - θ * (γ * T - x0 + x0 * ((a - A) / (1 - A))) * (1 / ((a - A) / a))
          + mu * (Real.log ((a - A) / (1 - A)) - (a - A) / (1 - A) + 1)) := by
    unfold G
    rw [hc']
    have hu' : a - A ≠ 0 := ne_of_gt hu
    have h1A' : 1 - A ≠ 0 := ne_of_gt h1A
    have ha' : a ≠ 0 := ne_of_gt ha0
    field_simp
    ring
  rw [key]
  have hfac : (1 - A) * (a - A) / a ≠ 0 := by positivity
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hfac

end Gb2A

namespace Gb2B
open Gb2A

lemma z_pos' (lam mu γ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) : 0 < z lam mu γ := by
  unfold z
  apply div_pos _ (by positivity)
  have h : γ < Real.sqrt (γ ^ 2 + 4 * lam * mu) := by
    rcases le_or_gt γ 0 with hγ | hγ
    · have : 0 < Real.sqrt (γ ^ 2 + 4 * lam * mu) := Real.sqrt_pos.mpr (by positivity)
      linarith
    · rw [Real.lt_sqrt hγ.le]
      nlinarith
  linarith

lemma z_eq' (lam mu γ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) :
    mu * z lam mu γ ^ 2 + γ * z lam mu γ = lam := by
  unfold z
  set s := Real.sqrt (γ ^ 2 + 4 * lam * mu) with hs
  have hs2 : s ^ 2 = γ ^ 2 + 4 * lam * mu := Real.sq_sqrt (by positivity)
  have : mu * ((s - γ) / (2 * mu)) ^ 2 + γ * ((s - γ) / (2 * mu)) = (s ^ 2 - γ ^ 2) / (4 * mu) := by
    field_simp
    ring
  rw [this, hs2]
  field_simp
  ring

noncomputable def F (lam mu θ γ v : ℝ) (p : ℝ × ℝ) : ℝ :=
  lam * (θ - (1 - p.1) * p.2) * ((1 - p.1) + p.1 * v) / v - θ * γ * ((1 - p.1) + p.1 * v)
    - mu * θ * v * ((1 - p.1) + p.1 * v)
    + mu * v * ((1 - p.1) + p.1 * v) * (Real.log v - Real.log ((1 - p.1) + p.1 * v)) * p.2
    + mu * (1 - p.1) * v * p.2

lemma F_cont (lam mu θ γ v : ℝ) : ContinuousAt (F lam mu θ γ v) ((0 : ℝ), (0 : ℝ)) := by
  unfold F
  fun_prop (disch := simp)

lemma F_zero (lam mu θ γ v : ℝ) :
    F lam mu θ γ v ((0 : ℝ), (0 : ℝ)) = θ * (lam / v - γ - mu * v) := by
  simp [F]
  ring

lemma exp_tendsto (θ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun T : ℝ => Real.exp (-θ * T)) atTop (𝓝 0) := by
  have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hθ)
  refine this.congr (fun T => ?_)
  simp [neg_mul]

lemma F_tendsto (lam mu θ γ v : ℝ) (hθ : 0 < θ) :
    Tendsto (fun T : ℝ => F lam mu θ γ v (Real.exp (-θ * T), T⁻¹)) atTop
      (𝓝 (θ * (lam / v - γ - mu * v))) := by
  have hp : Tendsto (fun T : ℝ => (Real.exp (-θ * T), T⁻¹)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    (exp_tendsto θ hθ).prodMk_nhds tendsto_inv_atTop_zero
  rw [← F_zero lam mu θ γ v]
  exact (F_cont lam mu θ γ v).tendsto.comp hp

lemma G_F (lam mu θ γ x0 T v : ℝ) (hT : 0 < T) (hv : 0 < v) (ha1 : Real.exp (-θ * T) < 1) :
    G lam mu θ γ x0 T (Real.exp (-θ * T)) (θ * T - 1 + Real.exp (-θ * T)) (Real.exp (-θ * T) * v) =
      T * F lam mu θ γ v (Real.exp (-θ * T), T⁻¹) + θ * x0 * (1 - Real.exp (-θ * T)) := by
  set a := Real.exp (-θ * T) with ha_def
  have ha0 : 0 < a := Real.exp_pos _
  have hc : 0 < (1 - a) + a * v := by nlinarith
  have hlog : Real.log (a * v / ((1 - a) + a * v)) = -θ * T + Real.log v - Real.log ((1 - a) + a * v) := by
    rw [Real.log_div (by positivity) hc.ne', Real.log_mul ha0.ne' hv.ne', ha_def, Real.log_exp]
  unfold G F
  simp only
  rw [hlog]
  have ha' : a ≠ 0 := ha0.ne'
  have hv' : v ≠ 0 := hv.ne'
  have hT' : T ≠ 0 := hT.ne'
  field_simp
  ring

end Gb2B

open Gb2A Gb2B in
theorem L52b (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ : ℝ) (hγ : 0 < γ)
    (K : Set ℝ) (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0) :
    ∀ ε : ℝ, 0 < ε → ∃ T' : ℝ, ∀ T : ℝ, T' ≤ T → ∀ x0 ∈ K, ∀ A : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
        |(1 - A * Real.exp (θ * T)) - z lam mu γ| < ε ∧ |A| < ε ∧
          |1 / (1 - A * Real.exp (θ * T)) - (z lam mu γ)⁻¹| < ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := hK.bddAbove
  obtain ⟨M', hM'0, hMM'⟩ : ∃ M' : ℝ, 0 ≤ M' ∧ M ≤ M' := ⟨max M 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = z lam mu γ := ⟨_, rfl⟩
  rw [← hz0]
  have hzpos : 0 < z0 := hz0 ▸ z_pos' lam mu γ hlam hmu
  have hzeq : mu * z0 ^ 2 + γ * z0 = lam := hz0 ▸ z_eq' lam mu γ hlam hmu
  obtain ⟨e', he'⟩ : ∃ e', e' = min (z0 / 2) (min (ε / 2) (ε * z0 ^ 2 / 4)) := ⟨_, rfl⟩
  have he'1 : e' ≤ z0 / 2 := he' ▸ min_le_left _ _
  have he'2 : e' ≤ ε / 2 := he' ▸ (min_le_right _ _).trans (min_le_left _ _)
  have he'3 : e' ≤ ε * z0 ^ 2 / 4 := he' ▸ (min_le_right _ _).trans (min_le_right _ _)
  have he'pos : 0 < e' := he' ▸ lt_min (by linarith) (lt_min (by linarith) (by positivity))
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = z0 - e' := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v₂, v₂ = z0 + e' := ⟨_, rfl⟩
  have hv₁pos : 0 < v₁ := by linarith
  have hv₂pos : 0 < v₂ := by linarith
  have h2z : lam / z0 = γ + mu * z0 := by
    rw [div_eq_iff hzpos.ne']
    linear_combination -hzeq
  obtain ⟨f₁, hf₁⟩ : ∃ f₁, f₁ = lam / v₁ - γ - mu * v₁ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f₂, f₂ = lam / v₂ - γ - mu * v₂ := ⟨_, rfl⟩
  have hf1 : 0 < f₁ := by
    have h1 : lam / z0 < lam / v₁ := div_lt_div_of_pos_left hlam hv₁pos (by linarith)
    have h3 : mu * v₁ < mu * z0 := mul_lt_mul_of_pos_left (by linarith) hmu
    linarith
  have hf2 : f₂ < 0 := by
    have h1 : lam / v₂ < lam / z0 := div_lt_div_of_pos_left hlam hzpos (by linarith)
    have h3 : mu * z0 < mu * v₂ := mul_lt_mul_of_pos_left (by linarith) hmu
    linarith
  have hf1' : 0 < θ * f₁ / 2 := by positivity
  have hf2' : θ * f₂ / 2 < 0 := by
    have := mul_neg_of_pos_of_neg hθ hf2
    linarith
  have ev1 : ∀ᶠ T in atTop, θ * f₁ / 2 < F lam mu θ γ v₁ (Real.exp (-θ * T), T⁻¹) := by
    have h := F_tendsto lam mu θ γ v₁ hθ
    rw [← hf₁] at h
    exact h.eventually (lt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ T in atTop, F lam mu θ γ v₂ (Real.exp (-θ * T), T⁻¹) + θ * M' * T⁻¹ < θ * f₂ / 2 := by
    have h := (F_tendsto lam mu θ γ v₂ hθ).add (tendsto_inv_atTop_zero.const_mul (θ * M'))
    rw [mul_zero, add_zero, ← hf₂] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  have ev3 : ∀ᶠ T in atTop, Real.exp (-θ * T) * (1 + 2 * z0) < ε := by
    have h := (exp_tendsto θ hθ).mul_const (1 + 2 * z0)
    rw [zero_mul] at h
    exact h.eventually (gt_mem_nhds hε)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (ev1.and (ev2.and (ev3.and (eventually_gt_atTop 0))))
  refine ⟨T₀, fun T hT x0 hx0 A hA h59 => ?_⟩
  obtain ⟨h1, h2, h3, hTpos⟩ := hT₀ T hT
  have hx0n : 0 ≤ x0 := hK0 hx0
  have hx0M : x0 ≤ M' := (hM hx0).trans hMM'
  have hθT : 0 < θ * T := mul_pos hθ hTpos
  obtain ⟨a, ha_def⟩ : ∃ a, a = Real.exp (-θ * T) := ⟨_, rfl⟩
  rw [← ha_def] at h1 h2 h3 hA
  have ha0 : 0 < a := ha_def ▸ Real.exp_pos _
  have ha1 : a < 1 := by
    rw [ha_def]
    apply Real.exp_lt_one_iff.mpr
    linarith
  have hD : 0 < θ * T - 1 + a := by
    have := Real.add_one_lt_exp (x := -θ * T) (by
      intro h0
      have : θ * T = 0 := by linarith
      linarith)
    linarith
  have hG := (eq59_iff lam mu θ γ x0 T A hlam hmu hθ hTpos (ha_def ▸ hA)).mp h59
  rw [← ha_def] at hG
  have hanti := G_strictAnti lam mu θ γ x0 T a (θ * T - 1 + a) hlam hmu
    (by positivity) ha0 ha1 hD
  have hG1 : 0 < G lam mu θ γ x0 T a (θ * T - 1 + a) (a * v₁) := by
    have e := G_F lam mu θ γ x0 T v₁ hTpos hv₁pos (ha_def ▸ ha1)
    rw [← ha_def] at e
    rw [e]
    have : 0 ≤ θ * x0 * (1 - a) := by
      have : 0 ≤ 1 - a := by linarith
      positivity
    have : 0 < T * F lam mu θ γ v₁ (a, T⁻¹) := mul_pos hTpos (by linarith)
    linarith
  have hG2 : G lam mu θ γ x0 T a (θ * T - 1 + a) (a * v₂) < 0 := by
    have e := G_F lam mu θ γ x0 T v₂ hTpos hv₂pos (ha_def ▸ ha1)
    rw [← ha_def] at e
    rw [e]
    have hx1 : x0 * (1 - a) ≤ x0 := mul_le_of_le_one_right hx0n (by linarith)
    have hx : θ * x0 * (1 - a) ≤ θ * M' := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hx1.trans hx0M) hθ.le
    have hmul := mul_lt_mul_of_pos_left h2 hTpos
    have hTinv : T * (θ * M' * T⁻¹) = θ * M' := by field_simp
    have hexp : T * (F lam mu θ γ v₂ (a, T⁻¹) + θ * M' * T⁻¹) =
        T * F lam mu θ γ v₂ (a, T⁻¹) + θ * M' := by
      rw [mul_add, hTinv]
    have : T * (θ * f₂ / 2) < 0 := mul_neg_of_pos_of_neg hTpos hf2'
    linarith
  have hu : 0 < a - A := by linarith
  have hu1 : a * v₁ < a - A := by
    by_contra hcon
    push_neg at hcon
    rcases hcon.lt_or_eq with h | h
    · have := hanti (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr (by positivity)) h
      linarith
    · rw [h] at hG
      linarith
  have hu2 : a - A < a * v₂ := by
    by_contra hcon
    push_neg at hcon
    rcases hcon.lt_or_eq with h | h
    · have := hanti (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr hu) h
      linarith
    · rw [← h] at hG
      linarith
  have hea : Real.exp (θ * T) = a⁻¹ := by
    rw [ha_def, ← Real.exp_neg]
    congr 1
    ring
  rw [hea]
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - A * a⁻¹ := ⟨_, rfl⟩
  rw [← hv]
  have hav : a * v = a - A := by
    rw [hv]
    field_simp
  have hvv1 : v₁ < v := by
    rw [← hav] at hu1
    exact lt_of_mul_lt_mul_left hu1 ha0.le
  have hvv2 : v < v₂ := by
    rw [← hav] at hu2
    exact lt_of_mul_lt_mul_left hu2 ha0.le
  have hvpos : 0 < v := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith
  · have hA' : A = a * (1 - v) := by linarith
    rw [hA', abs_mul, abs_of_pos ha0]
    have : |1 - v| ≤ 1 + 2 * z0 := by
      rw [abs_le]
      constructor <;> linarith
    calc a * |1 - v| ≤ a * (1 + 2 * z0) := mul_le_mul_of_nonneg_left this ha0.le
      _ < ε := h3
  · have heq : 1 / v - z0⁻¹ = (z0 - v) / (v * z0) := by
      field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hvpos hzpos), div_lt_iff₀ (mul_pos hvpos hzpos)]
    have hzv : |z0 - v| < e' := by
      rw [abs_lt]
      constructor <;> linarith
    have hvz : z0 / 2 ≤ v := by linarith
    have hvz2 : z0 ^ 2 / 2 ≤ v * z0 := by
      have := mul_le_mul_of_nonneg_right hvz hzpos.le
      linarith [show z0 / 2 * z0 = z0 ^ 2 / 2 by ring]
    have hfin : ε * (z0 ^ 2 / 2) ≤ ε * (v * z0) := mul_le_mul_of_nonneg_left hvz2 hε.le
    have hpos : 0 < ε * z0 ^ 2 := by positivity
    linarith

namespace Gb2C
open Gb2A Gb2B

lemma exp_shift (θ t : ℝ) : Real.exp (θ * t) = (Real.exp (-θ * t))⁻¹ := by
  rw [← Real.exp_neg]
  congr 1
  ring

lemma xi_formula (lam mu θ x0 A v t : ℝ) (hθ : θ ≠ 0) (hv : v ≠ 0) (h1A : 1 - A ≠ 0) :
    xiBar lam mu θ x0 A (1 / v) t = x0 * (Real.exp (-θ * t) - A) / (1 - A) +
      (1 - Real.exp (-θ * t)) *
        (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
        (θ * Real.exp (-θ * t) * v * (1 - A)) := by
  unfold xiBar
  rw [exp_shift θ t]
  have hs : Real.exp (-θ * t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

lemma zeta_hasDeriv (lam mu θ x0 A v t : ℝ) (hθ : θ ≠ 0) (hv : v ≠ 0) (h1A : 0 < 1 - A)
    (hpos : 0 < Real.exp (-θ * t) - A) :
    HasDerivAt (fun t => zetaBar lam mu θ x0 A (1 / v) t)
      ((1 - Real.exp (-θ * t)) *
          (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
          (v * (Real.exp (-θ * t) - A) * (1 - A)) + θ * Real.exp (-θ * t) * x0 / (1 - A)) t := by
  have hs : HasDerivAt (fun t => Real.exp (-θ * t)) (Real.exp (-θ * t) * (-θ * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-θ)).exp
  have h1 : HasDerivAt (fun t => θ * t - 1 + Real.exp (-θ * t))
      (θ * 1 + Real.exp (-θ * t) * (-θ * 1)) t :=
    (((hasDerivAt_id' t).const_mul θ).sub_const 1).add hs
  have hΛ : HasDerivAt (fun t => (Real.exp (-θ * t) - A) / (1 - A))
      (Real.exp (-θ * t) * (-θ * 1) / (1 - A)) t :=
    (hs.sub_const A).div_const (1 - A)
  have hne : (Real.exp (-θ * t) - A) / (1 - A) ≠ 0 := (div_pos hpos h1A).ne'
  have hlog := hΛ.log hne
  have h3 : HasDerivAt (fun t => (1 - Real.exp (-θ * t)) / (1 - A) * x0)
      (-(Real.exp (-θ * t) * (-θ * 1)) / (1 - A) * x0) t :=
    ((hs.const_sub 1).div_const (1 - A)).mul_const x0
  have htot := ((h1.const_mul (lam * (1 / v) / θ)).add
    (((hlog.sub hΛ).add_const 1).const_mul (mu / (θ * (1 / v))))).add h3
  have h1A' : 1 - A ≠ 0 := h1A.ne'
  have hpos' : Real.exp (-θ * t) - A ≠ 0 := hpos.ne'
  have e : (1 - Real.exp (-θ * t)) *
          (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
          (v * (Real.exp (-θ * t) - A) * (1 - A)) + θ * Real.exp (-θ * t) * x0 / (1 - A) =
      lam * (1 / v) / θ * (θ * 1 + Real.exp (-θ * t) * (-θ * 1)) +
        mu / (θ * (1 / v)) * (Real.exp (-θ * t) * (-θ * 1) / (1 - A) /
          ((Real.exp (-θ * t) - A) / (1 - A)) - Real.exp (-θ * t) * (-θ * 1) / (1 - A)) +
        -(Real.exp (-θ * t) * (-θ * 1)) / (1 - A) * x0 := by
    generalize Real.exp (-θ * t) = s at hpos' ⊢
    field_simp
    ring
  rw [e]
  exact htot

lemma zeta_contDiffAt (lam mu θ x0 A B t : ℝ) (h1A : 0 < 1 - A)
    (hpos : 0 < Real.exp (-θ * t) - A) :
    ContDiffAt ℝ 1 (fun t => zetaBar lam mu θ x0 A B t) t := by
  have hne : (Real.exp (-θ * t) - A) / (1 - A) ≠ 0 := (div_pos hpos h1A).ne'
  unfold zetaBar
  fun_prop (disch := assumption)

lemma xi_contDiff (lam mu θ x0 A B : ℝ) : ContDiff ℝ 1 (fun t => xiBar lam mu θ x0 A B t) := by
  unfold xiBar
  fun_prop

/-- Positivity of the linear function `P(s)` on `[a, 1]` from its endpoint values. -/
lemma P_pos (lam mu A v a : ℝ) (ha1 : a < 1) (hPa : 0 < lam * (a - A) * (1 - A) - mu * v ^ 2 * a)
    (hP1 : 0 < lam * (1 - A) * (1 - A) - mu * v ^ 2 * 1) (s : ℝ) (hs1 : a ≤ s) (hs2 : s ≤ 1) :
    0 < lam * (s - A) * (1 - A) - mu * v ^ 2 * s := by
  have key : (1 - a) * (lam * (s - A) * (1 - A) - mu * v ^ 2 * s) =
      (1 - s) * (lam * (a - A) * (1 - A) - mu * v ^ 2 * a) +
        (s - a) * (lam * (1 - A) * (1 - A) - mu * v ^ 2 * 1) := by ring
  set m := min (lam * (a - A) * (1 - A) - mu * v ^ 2 * a) (lam * (1 - A) * (1 - A) - mu * v ^ 2 * 1)
    with hm
  have hm0 : 0 < m := lt_min hPa hP1
  have hm1 : m ≤ lam * (a - A) * (1 - A) - mu * v ^ 2 * a := min_le_left _ _
  have hm2 : m ≤ lam * (1 - A) * (1 - A) - mu * v ^ 2 * 1 := min_le_right _ _
  have i1 := mul_le_mul_of_nonneg_left hm1 (by linarith : (0:ℝ) ≤ 1 - s)
  have i2 := mul_le_mul_of_nonneg_left hm2 (by linarith : (0:ℝ) ≤ s - a)
  have h3 : (1 - a) * m ≤ (1 - a) * (lam * (s - A) * (1 - A) - mu * v ^ 2 * s) := by
    rw [key]
    nlinarith
  have h4 := le_of_mul_le_mul_left h3 (by linarith)
  linarith

lemma s_bounds (θ T t : ℝ) (hθ : 0 < θ) (ht : t ∈ Set.Icc 0 T) :
    Real.exp (-θ * T) ≤ Real.exp (-θ * t) ∧ Real.exp (-θ * t) ≤ 1 := by
  constructor
  · apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left ht.2 hθ.le
  · apply Real.exp_le_one_iff.mpr
    rw [neg_mul, neg_nonpos]
    exact mul_nonneg hθ.le ht.1

lemma s_lt_one (θ t : ℝ) (hθ : 0 < θ) (ht : 0 < t) : Real.exp (-θ * t) < 1 := by
  apply Real.exp_lt_one_iff.mpr
  rw [neg_mul]
  exact neg_neg_of_pos (mul_pos hθ ht)

lemma xi_nn_core (lam mu θ x0 A v t : ℝ) (hθ : 0 < θ) (hx0n : 0 ≤ x0) (hvpos : 0 < v)
    (h1A : 0 < 1 - A) (hpos : 0 < Real.exp (-θ * t) - A) (hs1 : Real.exp (-θ * t) ≤ 1)
    (hP : 0 < lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) :
    0 ≤ xiBar lam mu θ x0 A (1 / v) t := by
  rw [xi_formula lam mu θ x0 A v t hθ.ne' hvpos.ne' h1A.ne']
  have hsp : 0 < Real.exp (-θ * t) := Real.exp_pos _
  have t1 : 0 ≤ x0 * (Real.exp (-θ * t) - A) / (1 - A) :=
    div_nonneg (mul_nonneg hx0n hpos.le) h1A.le
  have t2 : 0 ≤ (1 - Real.exp (-θ * t)) *
      (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
      (θ * Real.exp (-θ * t) * v * (1 - A)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hP.le)
      (mul_pos (mul_pos (mul_pos hθ hsp) hvpos) h1A).le
  exact add_nonneg t1 t2

lemma xi_pos_core (lam mu θ x0 A v t : ℝ) (hθ : 0 < θ) (hx0n : 0 ≤ x0) (hvpos : 0 < v)
    (h1A : 0 < 1 - A) (hpos : 0 < Real.exp (-θ * t) - A) (hs1 : Real.exp (-θ * t) < 1)
    (hP : 0 < lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) :
    0 < xiBar lam mu θ x0 A (1 / v) t := by
  rw [xi_formula lam mu θ x0 A v t hθ.ne' hvpos.ne' h1A.ne']
  have hsp : 0 < Real.exp (-θ * t) := Real.exp_pos _
  have t1 : 0 ≤ x0 * (Real.exp (-θ * t) - A) / (1 - A) :=
    div_nonneg (mul_nonneg hx0n hpos.le) h1A.le
  have t2 : 0 < (1 - Real.exp (-θ * t)) *
      (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
      (θ * Real.exp (-θ * t) * v * (1 - A)) :=
    div_pos (mul_pos (sub_pos.mpr hs1) hP) (mul_pos (mul_pos (mul_pos hθ hsp) hvpos) h1A)
  exact add_pos_of_nonneg_of_pos t1 t2

lemma zeta_deriv_nn (lam mu θ x0 A v t : ℝ) (hθ : 0 < θ) (hx0n : 0 ≤ x0) (hvpos : 0 < v)
    (h1A : 0 < 1 - A) (hpos : 0 < Real.exp (-θ * t) - A) (hs1 : Real.exp (-θ * t) ≤ 1)
    (hP : 0 < lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) :
    0 ≤ (1 - Real.exp (-θ * t)) *
          (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
          (v * (Real.exp (-θ * t) - A) * (1 - A)) + θ * Real.exp (-θ * t) * x0 / (1 - A) := by
  have hsp : 0 < Real.exp (-θ * t) := Real.exp_pos _
  have t1 : 0 ≤ (1 - Real.exp (-θ * t)) *
      (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
      (v * (Real.exp (-θ * t) - A) * (1 - A)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hP.le) (mul_pos (mul_pos hvpos hpos) h1A).le
  have t2 : 0 ≤ θ * Real.exp (-θ * t) * x0 / (1 - A) :=
    div_nonneg (mul_nonneg (mul_pos hθ hsp).le hx0n) h1A.le
  exact add_nonneg t1 t2

lemma core (lam mu θ x0 A v T : ℝ) (hθ : 0 < θ) (hTpos : 0 < T) (hx0n : 0 ≤ x0) (hvpos : 0 < v)
    (h1A : 0 < 1 - A) (hposI : ∀ t ∈ Set.Icc 0 T, 0 < Real.exp (-θ * t) - A)
    (hP : ∀ t ∈ Set.Icc 0 T,
      0 < lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) :
    (∀ t ∈ Set.Ioc 0 T, 0 < xiBar lam mu θ x0 A (1 / v) t) ∧
      InCT x0 T (fun t => xiBar lam mu θ x0 A (1 / v) t)
        (fun t => zetaBar lam mu θ x0 A (1 / v) t) := by
  have hxi_pos : ∀ t ∈ Set.Ioc 0 T, 0 < xiBar lam mu θ x0 A (1 / v) t := by
    intro t ht
    have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
    exact xi_pos_core lam mu θ x0 A v t hθ hx0n hvpos h1A (hposI t ht') (s_lt_one θ t hθ ht.1)
      (hP t ht')
  have hzd : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => zetaBar lam mu θ x0 A (1 / v) t)
      ((1 - Real.exp (-θ * t)) *
          (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
          (v * (Real.exp (-θ * t) - A) * (1 - A)) + θ * Real.exp (-θ * t) * x0 / (1 - A)) t :=
    fun t ht => zeta_hasDeriv lam mu θ x0 A v t hθ.ne' hvpos.ne' h1A (hposI t ht)
  have hzcont : ContinuousOn (fun t => zetaBar lam mu θ x0 A (1 / v) t) (Set.Icc 0 T) :=
    fun t ht => (hzd t ht).continuousAt.continuousWithinAt
  have hzmono : MonotoneOn (fun t => zetaBar lam mu θ x0 A (1 / v) t) (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hzcont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hzd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      rw [(hzd t ht').deriv]
      exact zeta_deriv_nn lam mu θ x0 A v t hθ hx0n hvpos h1A (hposI t ht')
        (s_bounds θ T t hθ ht').2 (hP t ht')
  have hz0' : zetaBar lam mu θ x0 A (1 / v) 0 = 0 := by
    simp [zetaBar, div_self h1A.ne']
  have hx0' : xiBar lam mu θ x0 A (1 / v) 0 = x0 := by
    simp [xiBar, div_self h1A.ne']
  have hzac : AbsolutelyContinuousOnInterval (fun t => zetaBar lam mu θ x0 A (1 / v) t) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    intro t ht
    rw [Set.uIcc_of_le hTpos.le] at ht
    exact (zeta_contDiffAt lam mu θ x0 A (1 / v) t h1A (hposI t ht)).contDiffWithinAt
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      xiBar lam mu θ x0 A (1 / v) t = 0 → deriv (fun t => zetaBar lam mu θ x0 A (1 / v) t) t = 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht h0
    exact absurd h0 (hxi_pos t ht).ne'
  have hzeta_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ zetaBar lam mu θ x0 A (1 / v) t := by
    intro t ht
    have h := hzmono ⟨le_rfl, hTpos.le⟩ ht ht.1
    simp only at h
    rw [hz0'] at h
    exact h
  have hxi_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ xiBar lam mu θ x0 A (1 / v) t := fun t ht =>
    xi_nn_core lam mu θ x0 A v t hθ hx0n hvpos h1A (hposI t ht) (s_bounds θ T t hθ ht).2 (hP t ht)
  exact ⟨hxi_pos, ⟨⟨(xi_contDiff _ _ _ _ _ _).continuous.continuousOn, hzcont,
    fun t ht => ⟨hxi_nn t ht, hzeta_nn t ht⟩⟩,
    hx0', hz0', (xi_contDiff _ _ _ _ _ _).contDiffOn.absolutelyContinuousOnInterval, hzac, hae,
    hzmono⟩⟩

end Gb2C

open Gb2A Gb2B Gb2C in
theorem setup (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ : ℝ) (hγ : 0 < γ)
    (K : Set ℝ) (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ x0 ∈ K, ∀ A : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
        0 < T ∧ 0 < 1 - A * Real.exp (θ * T) ∧ 0 < 1 - A ∧
        (∀ t ∈ Set.Icc 0 T, 0 < Real.exp (-θ * t) - A) ∧
        (∀ t ∈ Set.Icc 0 T, 0 < lam * (Real.exp (-θ * t) - A) * (1 - A)
          - mu * (1 - A * Real.exp (θ * T)) ^ 2 * Real.exp (-θ * t)) := by
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = z lam mu γ := ⟨_, rfl⟩
  have hzpos : 0 < z0 := hz0 ▸ z_pos' lam mu γ hlam hmu
  have hzeq : mu * z0 ^ 2 + γ * z0 = lam := hz0 ▸ z_eq' lam mu γ hlam hmu
  have hγz : 0 < γ * z0 := mul_pos hγ hzpos
  have hmz : mu * z0 < lam := by
    by_contra h
    push_neg at h
    have hz1 : 1 ≤ z0 := by
      by_contra h'
      push_neg at h'
      have : mu * z0 < mu * 1 := mul_lt_mul_of_pos_left h' hmu
      linarith
    have : mu * z0 * 1 ≤ mu * z0 * z0 := mul_le_mul_of_nonneg_left hz1 (by positivity)
    nlinarith
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min 1 (min ((lam - mu * z0) / (lam + mu + 1))
      (γ * z0 / (2 * lam + mu * (2 * z0 + 1) + 1))) := ⟨_, rfl⟩
  have hd1 : 0 < lam + mu + 1 := by linarith
  have hd2 : 0 < 2 * lam + mu * (2 * z0 + 1) + 1 := by positivity
  have hε₀pos : 0 < ε₀ := by
    rw [hε₀]
    exact lt_min one_pos (lt_min (div_pos (by linarith) hd1) (div_pos hγz hd2))
  have hε₀1 : ε₀ ≤ 1 := hε₀ ▸ min_le_left _ _
  have hε₀2 : (lam + mu) * ε₀ < lam - mu * z0 := by
    have h : ε₀ ≤ (lam - mu * z0) / (lam + mu + 1) := hε₀ ▸ (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hd1] at h
    nlinarith
  have hε₀3 : (2 * lam + mu * (2 * z0 + 1)) * ε₀ < γ * z0 := by
    have h : ε₀ ≤ γ * z0 / (2 * lam + mu * (2 * z0 + 1) + 1) :=
      hε₀ ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hd2] at h
    nlinarith
  obtain ⟨T', hT'⟩ := L52b lam mu θ hlam hmu hθ hlm γ hγ K hK hK0 ε₀ hε₀pos
  refine ⟨max T' 1, by positivity, fun T hT x0 hx0 A hA h59 => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := by linarith
  have hx0n : 0 ≤ x0 := hK0 hx0
  obtain ⟨hv, hAε, -⟩ := hT' T (le_trans (le_max_left _ _) hT) x0 hx0 A hA h59
  rw [← hz0] at hv
  obtain ⟨v, hv_def⟩ : ∃ v, v = 1 - A * Real.exp (θ * T) := ⟨_, rfl⟩
  rw [← hv_def] at hv ⊢
  obtain ⟨a, ha_def⟩ : ∃ a, a = Real.exp (-θ * T) := ⟨_, rfl⟩
  rw [← ha_def] at hA
  have ha0 : 0 < a := ha_def ▸ Real.exp_pos _
  have ha1 : a < 1 := by
    rw [ha_def]
    apply Real.exp_lt_one_iff.mpr
    nlinarith
  have hav : a * v = a - A := by
    rw [hv_def, exp_shift θ T, ← ha_def]
    field_simp
  have hvpos : 0 < v := by
    by_contra h
    push_neg at h
    have : a * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le h
    linarith
  obtain ⟨hv1, hv2⟩ := abs_lt.mp hv
  obtain ⟨hA1, hA2⟩ := abs_lt.mp hAε
  have h1A : 0 < 1 - A := by linarith
  have c1 : 0 < lam * (1 - A) - mu * v := by
    have i1 := mul_lt_mul_of_pos_left hA2 hlam
    have i2 := mul_lt_mul_of_pos_left hv2 hmu
    nlinarith
  have c2 : 0 < lam * (1 - A) * (1 - A) - mu * v ^ 2 * 1 := by
    have i1 := mul_lt_mul_of_pos_left hA2 hlam
    have hsq : v ^ 2 < (z0 + ε₀) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    have hsq2 : (z0 + ε₀) ^ 2 ≤ z0 ^ 2 + (2 * z0 + 1) * ε₀ := by nlinarith
    have i2 : mu * v ^ 2 < mu * (z0 ^ 2 + (2 * z0 + 1) * ε₀) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hsq hsq2) hmu
    have hA2' : 0 ≤ A ^ 2 := sq_nonneg A
    nlinarith
  have hPa : 0 < lam * (a - A) * (1 - A) - mu * v ^ 2 * a := by
    rw [← hav]
    have : lam * (a * v) * (1 - A) - mu * v ^ 2 * a = a * v * (lam * (1 - A) - mu * v) := by ring
    rw [this]
    exact mul_pos (mul_pos ha0 hvpos) c1
  have hP := P_pos lam mu A v a ha1 hPa c2
  have hposI : ∀ t ∈ Set.Icc 0 T, 0 < Real.exp (-θ * t) - A := by
    intro t ht
    have := (s_bounds θ T t hθ ht).1
    rw [← ha_def] at this
    linarith
  exact ⟨hTpos, hvpos, h1A, hposI, fun t ht => by
    have hs := s_bounds θ T t hθ ht
    rw [← ha_def] at hs
    exact hP _ hs.1 hs.2⟩

namespace Gb2D5
open Gb2A Gb2B Gb2C

lemma bounds_core (lam mu θ x0 A v T : ℝ) (hmu : 0 < mu) (hθ : 0 < θ) (hTpos : 0 < T) (hx0p : 0 < x0)
    (hvpos : 0 < v) (h1A : 0 < 1 - A) (hposI : ∀ t ∈ Set.Icc 0 T, 0 < Real.exp (-θ * t) - A)
    (hP : ∀ t ∈ Set.Icc 0 T,
      0 < lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ t ∈ Set.Icc 0 T,
      c0⁻¹ ≤ xiBar lam mu θ x0 A (1 / v) t ∧ xiBar lam mu θ x0 A (1 / v) t ≤ c0 ∧
      |deriv (fun s => xiBar lam mu θ x0 A (1 / v) s) t| ≤ c0 ∧
      c0⁻¹ ≤ deriv (fun s => zetaBar lam mu θ x0 A (1 / v) s) t ∧
      deriv (fun s => zetaBar lam mu θ x0 A (1 / v) s) t ≤ c0 := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = Real.exp (-θ * T) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha_def ▸ Real.exp_pos _
  have hu : 0 < a - A := ha_def ▸ hposI T ⟨hTpos.le, le_rfl⟩
  obtain ⟨Lξ, hLξ_def⟩ : ∃ L, L = x0 * (a - A) / (1 - A) := ⟨_, rfl⟩
  have hLξ : 0 < Lξ := hLξ_def ▸ div_pos (mul_pos hx0p hu) h1A
  have hξlb : ∀ t ∈ Set.Icc 0 T, Lξ ≤ xiBar lam mu θ x0 A (1 / v) t := by
    intro t ht
    rw [xi_formula lam mu θ x0 A v t hθ.ne' hvpos.ne' h1A.ne']
    have hs := s_bounds θ T t hθ ht
    rw [← ha_def] at hs
    have hsp : 0 < Real.exp (-θ * t) := Real.exp_pos _
    have t1 : Lξ ≤ x0 * (Real.exp (-θ * t) - A) / (1 - A) := by
      rw [hLξ_def]
      apply div_le_div_of_nonneg_right _ h1A.le
      exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hx0p.le
    have t2 : 0 ≤ (1 - Real.exp (-θ * t)) *
        (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
        (θ * Real.exp (-θ * t) * v * (1 - A)) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hP t ht).le)
        (mul_pos (mul_pos (mul_pos hθ hsp) hvpos) h1A).le
    linarith
  obtain ⟨Mξ, hMξ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((xi_contDiff lam mu θ x0 A (1 / v)).continuous.continuousOn (s := Set.Icc 0 T))
  obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((xi_contDiff lam mu θ x0 A (1 / v)).continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 T))
  obtain ⟨Lζ, hLζ_def⟩ : ∃ L, L = θ * a * x0 / (1 - A) := ⟨_, rfl⟩
  have hLζ : 0 < Lζ := hLζ_def ▸ div_pos (mul_pos (mul_pos hθ ha0) hx0p) h1A
  have hζ : ∀ t ∈ Set.Icc 0 T, Lζ ≤ deriv (fun s => zetaBar lam mu θ x0 A (1 / v) s) t ∧
      deriv (fun s => zetaBar lam mu θ x0 A (1 / v) s) t ≤ lam / v + θ * x0 / (1 - A) := by
    intro t ht
    rw [(zeta_hasDeriv lam mu θ x0 A v t hθ.ne' hvpos.ne' h1A (hposI t ht)).deriv]
    have hs := s_bounds θ T t hθ ht
    rw [← ha_def] at hs
    have hsp : 0 < Real.exp (-θ * t) := Real.exp_pos _
    have hPt := hP t ht
    have hpt := hposI t ht
    have hden : 0 < v * (Real.exp (-θ * t) - A) * (1 - A) := mul_pos (mul_pos hvpos hpt) h1A
    have t1 : 0 ≤ (1 - Real.exp (-θ * t)) *
        (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
        (v * (Real.exp (-θ * t) - A) * (1 - A)) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hPt.le) hden.le
    have t1' : (1 - Real.exp (-θ * t)) *
        (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) /
        (v * (Real.exp (-θ * t) - A) * (1 - A)) ≤ lam / v := by
      rw [div_le_iff₀ hden]
      have e1 : (1 - Real.exp (-θ * t)) *
          (lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t)) ≤
          lam * (Real.exp (-θ * t) - A) * (1 - A) - mu * v ^ 2 * Real.exp (-θ * t) := by
        have := mul_nonneg hsp.le hPt.le
        nlinarith
      have e2 : 0 ≤ mu * v ^ 2 * Real.exp (-θ * t) :=
        mul_nonneg (mul_nonneg hmu.le (sq_nonneg v)) hsp.le
      have e3 : lam / v * (v * (Real.exp (-θ * t) - A) * (1 - A)) =
          lam * (Real.exp (-θ * t) - A) * (1 - A) := by
        field_simp
      linarith
    have t2 : Lζ ≤ θ * Real.exp (-θ * t) * x0 / (1 - A) := by
      rw [hLζ_def]
      apply div_le_div_of_nonneg_right _ h1A.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.1 hθ.le) hx0p.le
    have t2' : θ * Real.exp (-θ * t) * x0 / (1 - A) ≤ θ * x0 / (1 - A) := by
      apply div_le_div_of_nonneg_right _ h1A.le
      have := mul_le_mul_of_nonneg_left hs.2 hθ.le
      nlinarith
    constructor <;> linarith
  obtain ⟨c0, hc0⟩ : ∃ c, c = max (max Lξ⁻¹ (max Mξ Md)) (max Lζ⁻¹ (lam / v + θ * x0 / (1 - A))) :=
    ⟨_, rfl⟩
  have hc1 : Lξ⁻¹ ≤ c0 := hc0 ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hc2 : Mξ ≤ c0 := hc0 ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hc3 : Md ≤ c0 := hc0 ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hc4 : Lζ⁻¹ ≤ c0 := hc0 ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hc5 : lam / v + θ * x0 / (1 - A) ≤ c0 := hc0 ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨c0, lt_of_lt_of_le (inv_pos.mpr hLξ) hc1, fun t ht => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (inv_le_of_inv_le₀ hLξ hc1).trans (hξlb t ht)
  · have := hMξ t ht
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans hc2)
  · have := hMd t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans hc3
  · exact (inv_le_of_inv_le₀ hLζ hc4).trans (hζ t ht).1
  · exact (hζ t ht).2.trans hc5

end Gb2D5

open Gb2A Gb2B Gb2C Gb2D5 in
theorem solution (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ : ℝ) (hγ : 0 < γ)
    (K : Set ℝ) (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ x0 ∈ K, x0 ≠ 0 → ∀ A B : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
      B = 1 / (1 - A * Real.exp (θ * T)) →
        ∃ c0 : ℝ, 0 < c0 ∧ ∀ t ∈ Set.Icc 0 T,
          c0⁻¹ ≤ xiBar lam mu θ x0 A B t ∧ xiBar lam mu θ x0 A B t ≤ c0 ∧
          |deriv (fun s => xiBar lam mu θ x0 A B s) t| ≤ c0 ∧
          c0⁻¹ ≤ deriv (fun s => zetaBar lam mu θ x0 A B s) t ∧
          deriv (fun s => zetaBar lam mu θ x0 A B s) t ≤ c0 := by
  obtain ⟨T0, hT0, hS⟩ := setup lam mu θ hlam hmu hθ hlm γ hγ K hK hK0
  refine ⟨T0, hT0, fun T hT x0 hx0 hx0ne A B hA h59 hB => ?_⟩
  obtain ⟨hTpos, hvpos, h1A, hposI, hP⟩ := hS T hT x0 hx0 A hA h59
  obtain ⟨v, hv_def⟩ : ∃ v, v = 1 - A * Real.exp (θ * T) := ⟨_, rfl⟩
  rw [← hv_def] at hvpos hP hB
  subst hB
  have hx0p : 0 < x0 := lt_of_le_of_ne (hK0 hx0) (Ne.symm hx0ne)
  exact bounds_core lam mu θ x0 A v T hmu hθ hTpos hx0p hvpos h1A hposI hP
