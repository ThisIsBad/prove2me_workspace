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
theorem L52a (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ x0 T : ℝ) (hγ : 0 < γ) (hx0 : 0 ≤ x0) (hT : 0 < T) :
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
namespace Gb2E

lemma ell_zero : ell 0 = 1 := by simp [ell]

lemma ell_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ell x := by
  unfold ell
  rcases hx.lt_or_eq with hx | hx
  · have h := Real.one_sub_inv_le_log_of_pos hx
    have h2 : x * (1 - x⁻¹) = x - 1 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h hx.le
    linarith
  · subst hx; simp

/-- Convex-duality bound `s y + 1 - e^s ≤ ℓ(y)` for `y ≥ 0`. -/
lemma ell_dual (y s : ℝ) (hy : 0 ≤ y) : s * y + 1 - Real.exp s ≤ ell y := by
  unfold ell
  rcases hy.lt_or_eq with hy | hy
  · have he : 0 < Real.exp s := Real.exp_pos s
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hy he)
    rw [Real.log_div (ne_of_gt hy) he.ne', Real.log_exp, inv_div] at h
    have h2 : y * (1 - Real.exp s / y) = y - Real.exp s := by
      have : y ≠ 0 := ne_of_gt hy
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h hy.le
    nlinarith
  · subst hy
    simp [(Real.exp_pos s).le]

lemma skor_ge (ψ : ℝ → ℝ) (t : ℝ) : ψ t ≤ skorokhod ψ t := by
  unfold skorokhod
  have : (⨅ s : Set.Icc (0:ℝ) t, min (ψ s) 0) ≤ 0 :=
    Real.iInf_nonpos (fun s => min_le_right _ _)
  linarith

lemma cost_eq (lam mu θ T : ℝ) (hT : 0 ≤ T) (ξ : ℝ → ℝ) (ϕ : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :
    cost lam mu θ T ξ ϕ = ENNReal.ofReal lam * ((∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.1 s)))
      + ENNReal.ofReal mu * ((∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)))
        + ENNReal.ofReal θ * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))
          * ENNReal.ofReal T) * ENNReal.ofReal T) := by
  have inner : ∫⁻ s in Set.Icc 0 T, (ENNReal.ofReal (ell (ϕ.2.1 s)) + ENNReal.ofReal θ *
      ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s))) =
      (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)))
        + ENNReal.ofReal θ * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))
          * ENNReal.ofReal T := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero]
  have outer : ∫⁻ s in Set.Icc 0 T, (ENNReal.ofReal (ell (ϕ.1 s)) + ENNReal.ofReal mu *
      ((∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)))
        + ENNReal.ofReal θ * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))
          * ENNReal.ofReal T)) =
      (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.1 s))) + ENNReal.ofReal mu *
      ((∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)))
        + ENNReal.ofReal θ * (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)))
          * ENNReal.ofReal T) * ENNReal.ofReal T := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero]
  unfold cost
  rw [inner, outer]

/-- Lower bound with a nonnegative dual variable. -/
lemma lint_lb_pos (f : ℝ → ℝ) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hnn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x) (hfi : IntervalIntegrable f volume 0 t)
    (hfin : (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))) ≠ ⊤) :
    s * (∫ x in (0)..t, f x) ≤
      (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))).toReal + (Real.exp s - 1) * t := by
  have he : 0 ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have hI : 0 ≤ ∫ x in (0)..t, f x := intervalIntegral.integral_nonneg ht hnn
  have hnnae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] (fun x => s * f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg hs (hnn x ⟨hx.1.le, hx.2⟩)
  have key : ENNReal.ofReal (s * ∫ x in (0)..t, f x) ≤
      (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))) + ENNReal.ofReal ((Real.exp s - 1) * t) := by
    calc ENNReal.ofReal (s * ∫ x in (0)..t, f x)
        = ∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (s * f x) := by
          rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
          exact ofReal_integral_eq_lintegral_ofReal (hfi.1.const_mul s) hnnae
      _ ≤ ∫⁻ x in Set.Ioc 0 t, (ENNReal.ofReal (ell (f x)) + ENNReal.ofReal (Real.exp s - 1)) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro x hx
          have hfx := hnn x ⟨hx.1.le, hx.2⟩
          rw [← ENNReal.ofReal_add (ell_nonneg _ hfx) he]
          apply ENNReal.ofReal_le_ofReal
          linarith [ell_dual (f x) s hfx]
      _ = (∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (ell (f x))) +
            ENNReal.ofReal ((Real.exp s - 1) * t) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
            sub_zero, ← ENNReal.ofReal_mul he]
      _ ≤ _ := by
          gcongr
          exact Set.Ioc_subset_Icc_self
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) key
  rwa [ENNReal.toReal_ofReal (mul_nonneg hs hI), ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg he ht)] at h2

/-- Lower bound with a nonpositive dual variable `-b`. -/
lemma lint_lb_neg (f : ℝ → ℝ) (t b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) (hfm : Measurable f)
    (hnn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x) (hfi : IntervalIntegrable f volume 0 t)
    (hfin : (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))) ≠ ⊤) :
    (1 - Real.exp (-b)) * t ≤
      (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))).toReal + b * (∫ x in (0)..t, f x) := by
  have he : 0 ≤ 1 - Real.exp (-b) := by
    have : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hI : 0 ≤ ∫ x in (0)..t, f x := intervalIntegral.integral_nonneg ht hnn
  have hnnae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] (fun x => b * f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg hb (hnn x ⟨hx.1.le, hx.2⟩)
  have key : ENNReal.ofReal ((1 - Real.exp (-b)) * t) ≤
      (∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (ell (f x))) + ENNReal.ofReal (b * ∫ x in (0)..t, f x) := by
    calc ENNReal.ofReal ((1 - Real.exp (-b)) * t)
        = ∫⁻ _ in Set.Ioc 0 t, ENNReal.ofReal (1 - Real.exp (-b)) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul he]
      _ ≤ ∫⁻ x in Set.Ioc 0 t, (ENNReal.ofReal (ell (f x)) + ENNReal.ofReal (b * f x)) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro x hx
          have hfx := hnn x ⟨hx.1.le, hx.2⟩
          rw [← ENNReal.ofReal_add (ell_nonneg _ hfx) (mul_nonneg hb hfx)]
          apply ENNReal.ofReal_le_ofReal
          have := ell_dual (f x) (-b) hfx
          linarith
      _ = (∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (ell (f x))) +
            ∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (b * f x) := by
          exact lintegral_add_right' _ ((hfm.const_mul b).ennreal_ofReal.aemeasurable)
      _ = (∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (ell (f x))) +
            ENNReal.ofReal (b * ∫ x in (0)..t, f x) := by
          rw [intervalIntegral.integral_of_le ht, ← integral_const_mul,
            ofReal_integral_eq_lintegral_ofReal (hfi.1.const_mul b) hnnae]
      _ ≤ _ := by
          gcongr
          exact Set.Ioc_subset_Icc_self
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) key
  rwa [ENNReal.toReal_ofReal (mul_nonneg he ht), ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hb hI)] at h2

lemma exp_sub_one_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Real.exp s - 1 ≤ s + s ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_nonneg hs0]; exact hs1)
  have := (abs_le.mp h).2
  linarith

lemma real_combine (lam mu θ T b s tm x₁ x₂ a₃ I₁ I₂ ξm y₁ y₂ : ℝ) (hlam : 0 < lam)
    (hmu : 0 < mu) (hθ : 0 < θ) (hT : 1 ≤ T) (hb : 0 ≤ b) (hs : s * (lam * T) = b)
    (hs0 : 0 ≤ s) (htm : T - 1 ≤ tm) (htm0 : 0 ≤ tm)
    (e1 : (1 - Real.exp (-b)) * tm ≤ y₁ + b * I₁)
    (e2 : s * I₂ ≤ y₂ + (Real.exp s - 1) * tm)
    (e3 : y₁ ≤ x₁) (e4 : y₂ ≤ x₂) (e5 : lam * I₁ - mu * I₂ ≤ ξm) (e6 : ξm ≤ a₃)
    (e7 : Real.exp s - 1 ≤ s + s ^ 2) (hξm : 0 ≤ ξm) (hbT : b ≤ lam * mu * θ * T ^ 2)
    (hK : 0 ≤ lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T)) :
    (T - 1) * (lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T)) ≤
      lam * (x₁ + mu * (x₂ + θ * a₃ * T) * T) := by
  have hT0 : 0 < T := by linarith
  have hlT : 0 < lam * T := by positivity
  have hsq : mu * b ^ 2 / (lam * T) = lam * mu * T * s ^ 2 := by
    rw [← hs]; field_simp
  have hmb : mu * b = lam * mu * T * s := by rw [← hs]; ring
  -- scaled inequalities
  have p1 : lam * ((1 - Real.exp (-b)) * tm) ≤ lam * x₁ + lam * b * I₁ := by
    have := mul_le_mul_of_nonneg_left (e1.trans (add_le_add e3 le_rfl)) hlam.le
    linarith
  have hLMT : 0 ≤ lam * mu * T := by positivity
  have p2 : lam * mu * T * (s * I₂) ≤ lam * mu * T * x₂ + lam * mu * T * ((s + s ^ 2) * tm) := by
    have h1 : s * I₂ ≤ x₂ + (s + s ^ 2) * tm := by
      have := mul_le_mul_of_nonneg_right e7 htm0
      linarith
    have := mul_le_mul_of_nonneg_left h1 hLMT
    linarith
  have p3 : b * (lam * I₁ - mu * I₂) ≤ lam * mu * θ * T ^ 2 * a₃ := by
    have h1 := mul_le_mul_of_nonneg_left e5 hb
    have h2 : b * ξm ≤ lam * mu * θ * T ^ 2 * ξm := mul_le_mul_of_nonneg_right hbT hξm
    have h3 : lam * mu * θ * T ^ 2 * ξm ≤ lam * mu * θ * T ^ 2 * a₃ :=
      mul_le_mul_of_nonneg_left e6 (by positivity)
    linarith
  have hbI : lam * b * I₁ - lam * mu * T * (s * I₂) = b * (lam * I₁ - mu * I₂) := by
    rw [← hs]; ring
  have main : tm * (lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T)) ≤
      lam * (x₁ + mu * (x₂ + θ * a₃ * T) * T) := by
    rw [hsq, hmb]
    have expand : lam * (x₁ + mu * (x₂ + θ * a₃ * T) * T) =
        lam * x₁ + lam * mu * T * x₂ + lam * mu * θ * T ^ 2 * a₃ := by ring
    rw [expand]
    nlinarith [p1, p2, p3, hbI]
  have := mul_le_mul_of_nonneg_right htm hK
  linarith

/-- Lower bound for the cost of any admissible pair with no reneging (`γ = 0`). -/
lemma cost_lb (lam mu θ x0 T b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ)
    (hx0 : 0 ≤ x0) (hT : 1 ≤ T) (hb : 0 ≤ b) (hs1 : b / (lam * T) ≤ 1)
    (hbT : b ≤ lam * mu * θ * T ^ 2) (ξ ζ : ℝ → ℝ) (ϕ : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ))
    (hζ : ζ T = 0 * T) (hp : IsPath T ξ ζ) (hϕ : ϕ ∈ U lam mu θ x0 T ξ ζ) :
    ENNReal.ofReal ((T - 1) * (lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T))) ≤
      cost lam mu θ T ξ ϕ := by
  obtain ⟨hm1, hm2, _, hnn, hi1, hi2, hi3, heq⟩ := hϕ
  have hT0 : 0 < T := by linarith
  by_cases hK : 0 ≤ lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T)
  swap
  · push_neg at hK
    rw [ENNReal.ofReal_of_nonpos (by nlinarith)]
    exact bot_le
  -- minimiser of `ξ` on `[T-1, T]`
  have hsubT : Set.Icc (T - 1) T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : T - 1 ≤ T)) (hp.1.mono hsubT)
  have htmT : tm ∈ Set.Icc 0 T := hsubT htm
  have hsubI : Set.uIcc 0 tm ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le htmT.1, Set.uIcc_of_le hT0.le]
    exact Set.Icc_subset_Icc le_rfl htmT.2
  have hsubIcc : Set.Icc 0 tm ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl htmT.2
  rw [cost_eq lam mu θ T hT0.le ξ ϕ]
  set X₁ := ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.1 s)) with hX₁
  set X₂ := ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)) with hX₂
  set A₃ := ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)) with hA₃
  have hlam' : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hmu' : ENNReal.ofReal mu ≠ 0 := (ENNReal.ofReal_pos.mpr hmu).ne'
  have hθ' : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
  have hT' : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT0).ne'
  by_cases hfin : X₁ ≠ ⊤ ∧ X₂ ≠ ⊤ ∧ A₃ ≠ ⊤
  swap
  · have htop : X₁ + ENNReal.ofReal mu * (X₂ + ENNReal.ofReal θ * A₃ * ENNReal.ofReal T) *
        ENNReal.ofReal T = ⊤ := by
      by_cases h1 : X₁ = ⊤
      · rw [h1, top_add]
      · have h23 : X₂ + ENNReal.ofReal θ * A₃ * ENNReal.ofReal T = ⊤ := by
          by_cases h2 : X₂ = ⊤
          · rw [h2, top_add]
          · have h3 : A₃ = ⊤ := by tauto
            rw [h3, ENNReal.mul_top hθ', ENNReal.top_mul hT', add_top]
        rw [h23, ENNReal.mul_top hmu', ENNReal.top_mul hT', add_top]
    rw [htop, ENNReal.mul_top hlam']
    exact le_top
  obtain ⟨hf1, hf2, hf3⟩ := hfin
  -- reneging vanishes
  have hz0 : ∫ s in (0)..T, ϕ.2.2 s * ξ s = 0 := by
    have := (heq T ⟨hT0.le, le_rfl⟩).2
    rw [hζ, zero_mul] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · linarith
    · exact h
  have hnnae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] (fun s => ϕ.2.2 s * ξ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [Pi.zero_apply]
    exact mul_nonneg (hnn s ⟨hs.1.le, hs.2⟩).2.2 (hp.2.2 s ⟨hs.1.le, hs.2⟩).1
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ϕ.2.2 s * ξ s = 0 := by
    have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT0.le hnnae hi3).mp hz0
    filter_upwards [this] with s hs
    simpa using hs
  -- the reneging cost dominates `ξ tm`
  have hξm0 : 0 ≤ ξ tm := (hp.2.2 tm htmT).1
  have hA3 : ENNReal.ofReal (ξ tm) ≤ A₃ := by
    have hsub2 : Set.Ioc (T - 1) T ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc (by linarith) le_rfl
    have hae2 := ae_restrict_of_ae_restrict_of_subset hsub2 hae
    calc ENNReal.ofReal (ξ tm) = ∫⁻ _ in Set.Ioc (T - 1) T, ENNReal.ofReal (ξ tm) := by
          rw [setLIntegral_const, Real.volume_Ioc, show T - (T - 1) = 1 by ring,
            ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ s in Set.Ioc (T - 1) T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)) := by
          apply lintegral_mono_ae
          filter_upwards [hae2, ae_restrict_mem measurableSet_Ioc] with s hs hsmem
          apply ENNReal.ofReal_le_ofReal
          have hle : ξ tm ≤ ξ s := hmin ⟨hsmem.1.le, hsmem.2⟩
          rcases mul_eq_zero.mp hs with h | h
          · rw [h, ell_zero, mul_one]; exact hle
          · rw [h] at hle ⊢; simp; linarith
      _ ≤ A₃ := lintegral_mono_set (fun s hs => ⟨by linarith [hs.1], hs.2⟩)
  have e6 : ξ tm ≤ A₃.toReal := by
    have := ENNReal.toReal_mono hf3 hA3
    rwa [ENNReal.toReal_ofReal hξm0] at this
  -- dynamics up to `tm`
  have e5 : lam * (∫ s in (0)..tm, ϕ.1 s) - mu * (∫ s in (0)..tm, ϕ.2.1 s) ≤ ξ tm := by
    have h1 := (heq tm htmT).1
    have h2 := skor_ge (fun r => x0 + lam * (∫ s in (0)..r, ϕ.1 s) - mu * (∫ s in (0)..r, ϕ.2.1 s)
      - θ * (∫ s in (0)..r, ϕ.2.2 s * ξ s)) tm
    rw [← h1] at h2
    have hJ : ∫ s in (0)..tm, ϕ.2.2 s * ξ s ≤ 0 := by
      have := intervalIntegral.integral_mono_interval (μ := volume) le_rfl htmT.1 htmT.2 hnnae hi3
      linarith
    have hJ0 : 0 ≤ ∫ s in (0)..tm, ϕ.2.2 s * ξ s :=
      intervalIntegral.integral_nonneg htmT.1 (fun s hs =>
        mul_nonneg (hnn s (hsubIcc hs)).2.2 (hp.2.2 s (hsubIcc hs)).1)
    have : θ * ∫ s in (0)..tm, ϕ.2.2 s * ξ s = 0 := by
      have : ∫ s in (0)..tm, ϕ.2.2 s * ξ s = 0 := le_antisymm hJ hJ0
      rw [this, mul_zero]
    linarith
  -- the two convex-duality estimates on `[0, tm]`
  have hY1 : (∫⁻ s in Set.Icc 0 tm, ENNReal.ofReal (ell (ϕ.1 s))) ≤ X₁ := lintegral_mono_set hsubIcc
  have hY2 : (∫⁻ s in Set.Icc 0 tm, ENNReal.ofReal (ell (ϕ.2.1 s))) ≤ X₂ := lintegral_mono_set hsubIcc
  have hY1f := ne_top_of_le_ne_top hf1 hY1
  have hY2f := ne_top_of_le_ne_top hf2 hY2
  set s := b / (lam * T) with hs_def
  have hs0 : 0 ≤ s := by positivity
  have hs : s * (lam * T) = b := by rw [hs_def]; field_simp
  have e1 := lint_lb_neg ϕ.1 tm b htmT.1 hb hm1 (fun x hx => (hnn x (hsubIcc hx)).1)
    (hi1.mono_set hsubI) hY1f
  have e2 := lint_lb_pos ϕ.2.1 tm s htmT.1 hs0 (fun x hx => (hnn x (hsubIcc hx)).2.1)
    (hi2.mono_set hsubI) hY2f
  have e3 := ENNReal.toReal_mono hf1 hY1
  have e4 := ENNReal.toReal_mono hf2 hY2
  have e7 := exp_sub_one_le s hs0 hs1
  have hreal := real_combine lam mu θ T b s tm X₁.toReal X₂.toReal A₃.toReal _ _ (ξ tm) _ _
    hlam hmu hθ hT hb hs hs0 htm.1 htmT.1 e1 e2 e3 e4 e5 e6 e7 hξm0 hbT hK
  -- convert back to `ℝ≥0∞`
  have hconv : ENNReal.ofReal lam * (X₁ + ENNReal.ofReal mu * (X₂ + ENNReal.ofReal θ * A₃ *
      ENNReal.ofReal T) * ENNReal.ofReal T) =
      ENNReal.ofReal (lam * (X₁.toReal + mu * (X₂.toReal + θ * A₃.toReal * T) * T)) := by
    rw [← ENNReal.ofReal_toReal hf1, ← ENNReal.ofReal_toReal hf2, ← ENNReal.ofReal_toReal hf3]
    have h1 := ENNReal.toReal_nonneg (a := X₁)
    have h2 := ENNReal.toReal_nonneg (a := X₂)
    have h3 := ENNReal.toReal_nonneg (a := A₃)
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add h2 (by positivity), ← ENNReal.ofReal_mul hmu.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h1 (by positivity),
      ← ENNReal.ofReal_mul hlam.le]
    simp only [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h3]
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal hreal

lemma Istar_lb (lam mu θ x0 T b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ)
    (hx0 : 0 ≤ x0) (hT : 1 ≤ T) (hb : 0 ≤ b) (hs1 : b / (lam * T) ≤ 1)
    (hbT : b ≤ lam * mu * θ * T ^ 2) :
    ENNReal.ofReal ((T - 1) * (lam * (1 - Real.exp (-b)) - mu * b - mu * b ^ 2 / (lam * T))) ≤
      Istar lam mu θ x0 0 T := by
  unfold Istar IT
  refine le_iInf fun ξ => le_iInf fun ζ => le_iInf fun hζ => le_iInf fun hp => ?_
  refine le_iInf₂ fun ϕ hϕ => ?_
  exact cost_lb lam mu θ x0 T b hlam hmu hθ hx0 hT hb hs1 hbT ξ ζ ϕ hζ hp hϕ

end Gb2E

namespace Gb2F
open Gb2E

lemma exp_shift' (θ t : ℝ) : Real.exp (θ * t) = (Real.exp (-θ * t))⁻¹ := by
  rw [← Real.exp_neg]
  congr 1
  ring

lemma real_combine2 (lam mu θ T b s x₁ x₂ a₃ I₁ I₂ W : ℝ) (hlam : 0 < lam) (hmu : 0 < mu)
    (hθ : 0 < θ) (hT : 0 < T) (hb : 0 ≤ b) (hs : s * (lam * T) = b) (ha₃ : 0 ≤ a₃)
    (e1 : (1 - Real.exp (-b)) * T ≤ x₁ + b * I₁)
    (e2 : s * I₂ ≤ x₂ + (Real.exp s - 1) * T)
    (e5 : lam * I₁ - mu * I₂ ≤ W) (e7 : Real.exp s - 1 ≤ s + s ^ 2) :
    -b * W + lam * (1 - Real.exp (-b)) * T - mu * b * T - mu * b ^ 2 / lam ≤
      lam * (x₁ + mu * (x₂ + θ * a₃ * T) * T) := by
  have hLMT : 0 < lam * mu * T := by positivity
  have p1 : lam * ((1 - Real.exp (-b)) * T) ≤ lam * (x₁ + b * I₁) :=
    mul_le_mul_of_nonneg_left e1 hlam.le
  have h1 : s * I₂ ≤ x₂ + (s + s ^ 2) * T := by
    have := mul_le_mul_of_nonneg_right e7 hT.le
    linarith
  have p2 : lam * mu * T * (s * I₂) ≤ lam * mu * T * (x₂ + (s + s ^ 2) * T) :=
    mul_le_mul_of_nonneg_left h1 hLMT.le
  have p3 : -b * W ≤ -b * (lam * I₁ - mu * I₂) :=
    mul_le_mul_of_nonpos_left e5 (by linarith)
  have q1 : lam * mu * T * (s * I₂) = mu * b * I₂ := by rw [← hs]; ring
  have q2 : lam * mu * T * (x₂ + (s + s ^ 2) * T) =
      lam * mu * T * x₂ + (mu * b * T + mu * b ^ 2 / lam) := by
    rw [← hs]
    field_simp
  have p4 : 0 ≤ lam * mu * θ * a₃ * T ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) ha₃) (by positivity)
  have expand : lam * (x₁ + mu * (x₂ + θ * a₃ * T) * T) =
      lam * x₁ + lam * mu * T * x₂ + lam * mu * θ * a₃ * T ^ 2 := by ring
  rw [expand]
  rw [q1, q2] at p2
  have r1 : lam * ((1 - Real.exp (-b)) * T) = lam * (1 - Real.exp (-b)) * T := by ring
  have r2 : lam * (x₁ + b * I₁) = lam * x₁ + b * (lam * I₁) := by ring
  have r3 : -b * (lam * I₁ - mu * I₂) = -(b * (lam * I₁)) + mu * b * I₂ := by ring
  rw [r1, r2] at p1
  rw [r3] at p3
  linarith

/-- Lower bound for the cost of any control, from `ψ ≤ Γ(ψ)` and convex duality. -/
lemma cost_lb2 (lam mu θ x0 T b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ)
    (hT : 1 ≤ T) (hb : 0 ≤ b) (hs1 : b / (lam * T) ≤ 1)
    (ξ ζ : ℝ → ℝ) (ϕ : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) (hϕ : ϕ ∈ U lam mu θ x0 T ξ ζ) :
    ENNReal.ofReal (-b * (ξ T - x0 + ζ T) + lam * (1 - Real.exp (-b)) * T - mu * b * T
      - mu * b ^ 2 / lam) ≤ cost lam mu θ T ξ ϕ := by
  obtain ⟨hm1, hm2, _, hnn, hi1, hi2, hi3, heq⟩ := hϕ
  have hT0 : 0 < T := by linarith
  rw [cost_eq lam mu θ T hT0.le ξ ϕ]
  set X₁ := ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.1 s)) with hX₁
  set X₂ := ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s)) with hX₂
  set A₃ := ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s)) with hA₃
  have hlam' : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hmu' : ENNReal.ofReal mu ≠ 0 := (ENNReal.ofReal_pos.mpr hmu).ne'
  have hθ' : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
  have hT' : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT0).ne'
  by_cases hfin : X₁ ≠ ⊤ ∧ X₂ ≠ ⊤ ∧ A₃ ≠ ⊤
  swap
  · have htop : X₁ + ENNReal.ofReal mu * (X₂ + ENNReal.ofReal θ * A₃ * ENNReal.ofReal T) *
        ENNReal.ofReal T = ⊤ := by
      by_cases h1 : X₁ = ⊤
      · rw [h1, top_add]
      · have h23 : X₂ + ENNReal.ofReal θ * A₃ * ENNReal.ofReal T = ⊤ := by
          by_cases h2 : X₂ = ⊤
          · rw [h2, top_add]
          · have h3 : A₃ = ⊤ := by tauto
            rw [h3, ENNReal.mul_top hθ', ENNReal.top_mul hT', add_top]
        rw [h23, ENNReal.mul_top hmu', ENNReal.top_mul hT', add_top]
    rw [htop, ENNReal.mul_top hlam']
    exact le_top
  obtain ⟨hf1, hf2, hf3⟩ := hfin
  have hTT : T ∈ Set.Icc 0 T := ⟨hT0.le, le_rfl⟩
  have e5 : lam * (∫ s in (0)..T, ϕ.1 s) - mu * (∫ s in (0)..T, ϕ.2.1 s) ≤ ξ T - x0 + ζ T := by
    have h1 := (heq T hTT).1
    have h2 := skor_ge (fun r => x0 + lam * (∫ s in (0)..r, ϕ.1 s) - mu * (∫ s in (0)..r, ϕ.2.1 s)
      - θ * (∫ s in (0)..r, ϕ.2.2 s * ξ s)) T
    rw [← h1] at h2
    have h3 := (heq T hTT).2
    linarith
  set s := b / (lam * T) with hs_def
  have hs0 : 0 ≤ s := by positivity
  have hs : s * (lam * T) = b := by rw [hs_def]; field_simp
  have e1 := lint_lb_neg ϕ.1 T b hT0.le hb hm1 (fun x hx => (hnn x hx).1) hi1 hf1
  have e2 := lint_lb_pos ϕ.2.1 T s hT0.le hs0 (fun x hx => (hnn x hx).2.1) hi2 hf2
  have e7 := exp_sub_one_le s hs0 hs1
  have hreal := real_combine2 lam mu θ T b s X₁.toReal X₂.toReal A₃.toReal _ _ _
    hlam hmu hθ hT0 hb hs ENNReal.toReal_nonneg e1 e2 e5 e7
  have hconv : ENNReal.ofReal lam * (X₁ + ENNReal.ofReal mu * (X₂ + ENNReal.ofReal θ * A₃ *
      ENNReal.ofReal T) * ENNReal.ofReal T) =
      ENNReal.ofReal (lam * (X₁.toReal + mu * (X₂.toReal + θ * A₃.toReal * T) * T)) := by
    rw [← ENNReal.ofReal_toReal hf1, ← ENNReal.ofReal_toReal hf2, ← ENNReal.ofReal_toReal hf3]
    have h1 := ENNReal.toReal_nonneg (a := X₁)
    have h2 := ENNReal.toReal_nonneg (a := X₂)
    have h3 := ENNReal.toReal_nonneg (a := A₃)
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add h2 (by positivity), ← ENNReal.ofReal_mul hmu.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h1 (by positivity),
      ← ENNReal.ofReal_mul hlam.le]
    simp only [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h3]
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal hreal

lemma xi_T (lam mu θ A v T : ℝ) (hθ : 0 < θ) (hv : 0 < v) (h1A : 0 < 1 - A)
    (hav : Real.exp (-θ * T) - A = Real.exp (-θ * T) * v) :
    xiBar lam mu θ 0 A (1 / v) T = lam * (1 - Real.exp (-θ * T)) / θ
      - mu * v * (1 - Real.exp (-θ * T)) / (θ * (1 - A)) := by
  unfold xiBar
  rw [exp_shift' θ T, hav]
  have ha : Real.exp (-θ * T) ≠ 0 := (Real.exp_pos _).ne'
  have hθ' : θ ≠ 0 := hθ.ne'
  have hv' : v ≠ 0 := hv.ne'
  have h1A' : 1 - A ≠ 0 := h1A.ne'
  field_simp
  ring

lemma zeta_T (lam mu θ A v T : ℝ) (hθ : 0 < θ) (hv : 0 < v) (h1A : 0 < 1 - A)
    (hav : Real.exp (-θ * T) - A = Real.exp (-θ * T) * v) :
    zetaBar lam mu θ 0 A (1 / v) T = lam / (θ * v) * (θ * T - 1 + Real.exp (-θ * T))
      + mu * v / θ * (-θ * T + Real.log v - Real.log (1 - A)
        - Real.exp (-θ * T) * v / (1 - A) + 1) := by
  unfold zetaBar
  rw [hav]
  have ha : 0 < Real.exp (-θ * T) := Real.exp_pos _
  have hlog : Real.log (Real.exp (-θ * T) * v / (1 - A)) =
      -θ * T + Real.log v - Real.log (1 - A) := by
    rw [Real.log_div (by positivity) h1A.ne', Real.log_mul ha.ne' hv.ne', Real.log_exp]
  rw [hlog]
  have hθ' : θ ≠ 0 := hθ.ne'
  have hv' : v ≠ 0 := hv.ne'
  field_simp
  ring

lemma sum_T_le (lam mu θ A v T : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hT : 0 < T)
    (hv : 0 < v) (h1A : 0 < 1 - A)
    (hav : Real.exp (-θ * T) - A = Real.exp (-θ * T) * v) :
    xiBar lam mu θ 0 A (1 / v) T - 0 + zetaBar lam mu θ 0 A (1 / v) T ≤
      lam / θ + (lam / v - mu * v) * T + mu * v / θ * (Real.log v - Real.log (1 - A) + 1) := by
  rw [xi_T lam mu θ A v T hθ hv h1A hav, zeta_T lam mu θ A v T hθ hv h1A hav]
  have ha0 : 0 < Real.exp (-θ * T) := Real.exp_pos _
  have ha1 : Real.exp (-θ * T) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    rw [neg_mul]
    exact neg_neg_of_pos (mul_pos hθ hT)
  have t1 : lam * (1 - Real.exp (-θ * T)) / θ ≤ lam / θ := by
    apply div_le_div_of_nonneg_right _ hθ.le
    nlinarith
  have t2 : 0 ≤ mu * v * (1 - Real.exp (-θ * T)) / (θ * (1 - A)) := by
    apply div_nonneg _ (mul_pos hθ h1A).le
    exact mul_nonneg (mul_pos hmu hv).le (by linarith)
  have t3 : lam / (θ * v) * (θ * T - 1 + Real.exp (-θ * T)) ≤ lam / v * T := by
    have e : lam / v * T = lam / (θ * v) * (θ * T) := by field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have t4 : 0 ≤ Real.exp (-θ * T) * v / (1 - A) := by positivity
  have t5 : mu * v / θ * (-θ * T + Real.log v - Real.log (1 - A)
        - Real.exp (-θ * T) * v / (1 - A) + 1) ≤
      mu * v / θ * (Real.log v - Real.log (1 - A) + 1) - mu * v * T := by
    have e : mu * v * T = mu * v / θ * (θ * T) := by field_simp
    rw [e]
    have hmv : 0 ≤ mu * v / θ := by positivity
    nlinarith
  nlinarith

lemma IT_lb (lam mu θ A v T b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hT : 1 ≤ T)
    (hb : 0 ≤ b) (hs1 : b / (lam * T) ≤ 1) (hv : 0 < v) (h1A : 0 < 1 - A)
    (hav : Real.exp (-θ * T) - A = Real.exp (-θ * T) * v) :
    ENNReal.ofReal (-b * (lam / θ + (lam / v - mu * v) * T
        + mu * v / θ * (Real.log v - Real.log (1 - A) + 1))
        + lam * (1 - Real.exp (-b)) * T - mu * b * T - mu * b ^ 2 / lam) ≤
      IT lam mu θ 0 T (fun t => xiBar lam mu θ 0 A (1 / v) t)
        (fun t => zetaBar lam mu θ 0 A (1 / v) t) := by
  unfold IT
  refine le_iInf fun hp => le_iInf₂ fun ϕ hϕ => ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (cost_lb2 lam mu θ 0 T b hlam hmu hθ hT hb hs1 _ _ ϕ hϕ)
  have h := sum_T_le lam mu θ A v T hlam hmu hθ (by linarith) hv h1A hav
  have := mul_le_mul_of_nonpos_left h (by linarith : -b ≤ 0)
  linarith

end Gb2F

open Gb2A Gb2B Gb2E Gb2F in
theorem solution : ¬ (∀ (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ : ℝ) (hγ : 0 < γ)
    (K : Set ℝ) (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0),
    (∃ T0 : ℝ, 0 < T0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ x0 ∈ K, ∀ A B : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
      B = 1 / (1 - A * Real.exp (θ * T)) →
        IT lam mu θ x0 T (fun t => xiBar lam mu θ x0 A B t)
            (fun t => zetaBar lam mu θ x0 A B t) ≠ ⊤ ∧
        (IT lam mu θ x0 T (fun t => xiBar lam mu θ x0 A B t)
            (fun t => zetaBar lam mu θ x0 A B t)).toReal =
          (xiBar lam mu θ x0 A B T + γ * T - x0) * Real.log B
            - xiBar lam mu θ x0 A B T * Real.log (1 / (1 - A * Real.exp (θ * T)))
            + x0 * Real.log (1 / (1 - A)) + lam * T + mu * T
            - lam * B / θ * (θ * T - A * (Real.exp (θ * T) - 1))
            + mu / (B * θ) * Real.log ((Real.exp (-θ * T) - A) / (1 - A))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T' : ℝ, ∀ T : ℝ, T' ≤ T → ∀ x0 ∈ K, ∀ A B : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
      B = 1 / (1 - A * Real.exp (θ * T)) →
        IT lam mu θ x0 T (fun t => xiBar lam mu θ x0 A B t)
            (fun t => zetaBar lam mu θ x0 A B t) ≠ ⊤ ∧
        |(IT lam mu θ x0 T (fun t => xiBar lam mu θ x0 A B t)
            (fun t => zetaBar lam mu θ x0 A B t)).toReal / T - C lam mu γ| < ε)) := by
  intro H
  have hK : IsCompact ({0} : Set ℝ) := isCompact_singleton
  have hK0 : ({0} : Set ℝ) ⊆ Set.Ici 0 := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Set.mem_Ici.mpr le_rfl
  obtain ⟨-, H2⟩ := H 24 1 1 (by norm_num) one_pos one_pos (by norm_num) 2 (by norm_num) {0} hK hK0
  obtain ⟨T', hT'⟩ := H2 1 one_pos
  obtain ⟨T₁, hT₁⟩ := L52b 24 1 1 (by norm_num) one_pos one_pos (by norm_num) 2 (by norm_num)
    {0} hK hK0 (1 / 100) (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max (max T' T₁) 100 := ⟨_, rfl⟩
  have hT100 : 100 ≤ T := hT ▸ le_max_right _ _
  have hTT' : T' ≤ T := hT ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hTT₁ : T₁ ≤ T := hT ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hTpos : 0 < T := by linarith
  obtain ⟨A, ⟨hA, h59⟩, -⟩ := L52a 24 1 1 (by norm_num) one_pos one_pos (by norm_num) 2 0 T
    (by norm_num) le_rfl hTpos
  have hmem : (0 : ℝ) ∈ ({0} : Set ℝ) := Set.mem_singleton 0
  obtain ⟨hv, hAε, -⟩ := hT₁ T hTT₁ 0 hmem A hA h59
  obtain ⟨hne, hlt⟩ := hT' T hTT' 0 hmem A _ hA h59 rfl
  have hz : z 24 1 2 = 4 := by
    unfold z
    rw [show (2:ℝ) ^ 2 + 4 * 24 * 1 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hz] at hv
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hC : C 24 1 2 = 15 - 4 * Real.log 2 := by
    unfold C
    rw [hz, hlog4]
    ring
  rw [hC] at hlt
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log 2 := ⟨_, rfl⟩
  rw [← hl] at hl1 hl2 hlt
  obtain ⟨v, hv_def⟩ : ∃ v, v = 1 - A * Real.exp (1 * T) := ⟨_, rfl⟩
  rw [← hv_def] at hv hne hlt
  obtain ⟨hv1, hv2⟩ := abs_lt.mp hv
  obtain ⟨hA1, hA2⟩ := abs_lt.mp hAε
  have hvpos : 0 < v := by linarith
  have h1A : 0 < 1 - A := by linarith
  have hav : Real.exp (-1 * T) - A = Real.exp (-1 * T) * v := by
    rw [hv_def, exp_shift' 1 T]
    have : Real.exp (-1 * T) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have hb : 0 ≤ 3 * l := by linarith
  have hs1 : 3 * l / (24 * T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hlb := IT_lb 24 1 1 A v T (3 * l) (by norm_num) one_pos one_pos (by linarith) hb hs1
    hvpos h1A hav
  have h8 : 3 * l = Real.log 8 := by
    rw [hl, show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have he : Real.exp (-(3 * l)) = 1 / 8 := by
    rw [Real.exp_neg, h8, Real.exp_log (by norm_num)]
    norm_num
  rw [he] at hlb
  have hq1 : 24 / v - 1 * v ≤ 203 / 100 := by
    have h : 24 / v ≤ 24 / (399 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h' : (24 : ℝ) / (399 / 100) ≤ 6016 / 1000 := by norm_num
    linarith
  have hlogv : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hvpos
  have hlogA : -Real.log (1 - A) ≤ 1 / 99 := by
    have h := Real.one_sub_inv_le_log_of_pos h1A
    have h2 : (1 - A)⁻¹ ≤ 100 / 99 := by
      rw [inv_le_comm₀ h1A (by norm_num)]
      norm_num
      linarith
    linarith
  have hq2 : 1 * v / 1 * (Real.log v - Real.log (1 - A) + 1) ≤ 162 / 10 := by
    have h : Real.log v - Real.log (1 - A) + 1 ≤ v + 1 / 99 := by linarith
    have h' := mul_le_mul_of_nonneg_left h hvpos.le
    have e : 1 * v / 1 * (Real.log v - Real.log (1 - A) + 1) =
        v * (Real.log v - Real.log (1 - A) + 1) := by ring
    rw [e]
    nlinarith
  have hX : (24 : ℝ) / 1 + (24 / v - 1 * v) * T + 1 * v / 1 * (Real.log v - Real.log (1 - A) + 1)
      ≤ 402 / 10 + 203 / 100 * T := by
    have := mul_le_mul_of_nonneg_right hq1 hTpos.le
    have e : (24 : ℝ) / 1 = 24 := by norm_num
    rw [e]
    linarith
  have hXb := mul_le_mul_of_nonpos_left hX (by linarith : -(3 * l) ≤ 0)
  have hIT := (ENNReal.ofReal_le_iff_le_toReal hne).mp hlb
  have hlt2 := (abs_lt.mp hlt).2
  have hlt3 : (IT 24 1 1 0 T (fun t => xiBar 24 1 1 0 A (1 / v) t)
      (fun t => zetaBar 24 1 1 0 A (1 / v) t)).toReal < (16 - 4 * l) * T := by
    have : (IT 24 1 1 0 T (fun t => xiBar 24 1 1 0 A (1 / v) t)
      (fun t => zetaBar 24 1 1 0 A (1 / v) t)).toReal / T < 16 - 4 * l := by linarith
    rwa [div_lt_iff₀ hTpos] at this
  have h5 : 0 < 5 - 509 / 100 * l := by linarith
  have h6 : 100 * (5 - 509 / 100 * l) ≤ T * (5 - 509 / 100 * l) :=
    mul_le_mul_of_nonneg_right hT100 h5.le
  have hl3 : l ^ 2 < 1 := by nlinarith
  nlinarith
