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

open Gb2A in
theorem solution (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ x0 T : ℝ) (hγ : 0 < γ) (hx0 : 0 ≤ x0) (hT : 0 < T) :
    ∃! A : ℝ, A < Real.exp (-θ * T) ∧ eq59 lam mu θ γ x0 T A := by
  have hθT : 0 < θ * T := mul_pos hθ hT
  have ha0 : 0 < Real.exp (-θ * T) := Real.exp_pos _
  have ha1 : Real.exp (-θ * T) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    linarith
  have hD : 0 < θ * T - 1 + Real.exp (-θ * T) := by
    have := Real.add_one_lt_exp (x := -θ * T) (by
      intro h0
      have : θ * T = 0 := by linarith
      linarith)
    linarith
  have hθγT : 0 < θ * γ * T := by positivity
  set a := Real.exp (-θ * T) with ha_def
  set D := θ * T - 1 + a with hD_def
  have hc : 0 < 1 - a := by linarith
  -- lower test point
  have hK : 0 < lam * D * a * (1 - a) := by positivity
  set M := θ * γ * T * ((1 - a) + 1) + mu / a * (1 - a) ^ 2 + 1 with hM_def
  have hM : 0 < M := by positivity
  set u1 := min 1 (lam * D * a * (1 - a) / M) with hu1_def
  have hu1pos : 0 < u1 := lt_min one_pos (div_pos hK hM)
  have hu1le : u1 ≤ 1 := min_le_left _ _
  have hGu1 : 0 < G lam mu θ γ x0 T a D u1 := by
    rw [G_eq _ _ _ _ _ _ _ _ _ hu1pos]
    have hψ := psi_ge (1 - a) u1 hc hu1pos
    have hMK : M ≤ lam * D * a * (1 - a) / u1 := by
      rw [le_div_iff₀ hu1pos]
      calc M * u1 ≤ M * (lam * D * a * (1 - a) / M) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
        _ = lam * D * a * (1 - a) := by field_simp
    have h1 : 0 ≤ lam * D * a := by positivity
    have h2 : 0 ≤ θ * x0 * (1 - a) := by positivity
    have h3 : θ * γ * T * ((1 - a) + u1) ≤ θ * γ * T * ((1 - a) + 1) := by
      apply mul_le_mul_of_nonneg_left _ hθγT.le
      linarith
    have h4 : mu / a * (-(1 - a) ^ 2) ≤
        mu / a * (u1 * ((1 - a) + u1) * Real.log (u1 / ((1 - a) + u1)) + (1 - a) * u1) :=
      mul_le_mul_of_nonneg_left hψ (le_of_lt (div_pos hmu ha0))
    have h5 : mu / a * (-(1 - a) ^ 2) = -(mu / a * (1 - a) ^ 2) := by ring
    linarith
  -- upper test point
  set N := lam * D * a * (1 - a) + lam * D * a + θ * x0 * (1 - a) + 1 with hN_def
  have hN : 0 < N := by positivity
  set u2 := max 1 (N / (θ * γ * T)) with hu2_def
  have hu2ge : 1 ≤ u2 := le_max_left _ _
  have hu2pos : 0 < u2 := by linarith
  have hGu2 : G lam mu θ γ x0 T a D u2 < 0 := by
    rw [G_eq _ _ _ _ _ _ _ _ _ hu2pos]
    have hψ := psi_le (1 - a) u2 hc hu2pos
    have hNu : N ≤ θ * γ * T * u2 := by
      have := le_max_right 1 (N / (θ * γ * T))
      rw [div_le_iff₀ hθγT] at this
      linarith
    have h1 : lam * D * a * (1 - a) / u2 ≤ lam * D * a * (1 - a) := by
      rw [div_le_iff₀ hu2pos]
      nlinarith
    have h4 : mu / a * (u2 * ((1 - a) + u2) * Real.log (u2 / ((1 - a) + u2)) + (1 - a) * u2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (div_pos hmu ha0)) hψ
    have h5 : θ * γ * T * ((1 - a) + u2) = θ * γ * T * (1 - a) + θ * γ * T * u2 := by ring
    have h6 : 0 ≤ θ * γ * T * (1 - a) := by positivity
    linarith
  -- IVT
  have hu12 : u1 ≤ u2 := le_trans hu1le hu2ge
  have hcont : ContinuousOn (G lam mu θ γ x0 T a D) (Set.Icc u1 u2) :=
    (G_contOn lam mu θ γ x0 T a D ha1).mono (fun x hx => lt_of_lt_of_le hu1pos hx.1)
  obtain ⟨u0, hu0mem, hGu0⟩ :=
    intermediate_value_Icc' hu12 hcont ⟨le_of_lt hGu2, le_of_lt hGu1⟩
  have hu0pos : 0 < u0 := lt_of_lt_of_le hu1pos hu0mem.1
  refine ⟨a - u0, ⟨by linarith, ?_⟩, ?_⟩
  · rw [eq59_iff lam mu θ γ x0 T (a - u0) hlam hmu hθ hT (by linarith)]
    have : a - (a - u0) = u0 := by ring
    rw [this]
    exact hGu0
  · rintro A ⟨hA, hA59⟩
    rw [eq59_iff lam mu θ γ x0 T A hlam hmu hθ hT hA] at hA59
    have hmem : a - A ∈ Set.Ioi (0:ℝ) := by
      show 0 < a - A
      linarith
    have := (G_strictAnti lam mu θ γ x0 T a D hlam hmu hθγT ha0 ha1 hD).injOn hmem hu0pos
      (hA59.trans hGu0.symm)
    linarith
