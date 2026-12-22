import Mathlib

open Metric Set MeasureTheory

namespace AGT.BrouwerAux

/-! Brouwer fixed-point theorem, analytic (Milnor–Rogers) route.

* (A)–(D), (L1): there is no `C¹` retraction `r` of the closed unit ball `B ⊆ ℝᵈ` onto the
  sphere. For small `t`, `x ↦ x + t (r x - x)` is a bijection of `B`, so by change of variables
  `∫_B det(1 + t A) = vol B`; the left side is a polynomial in `t`, hence equals `vol B` at
  `t = 1`, where the integrand `det (Dr)` vanishes because `r` takes values on the sphere.
* (L2): a fixed-point-free `C¹` self-map of `B` would give such a retraction.
* (L3): continuous maps are approximated by `C¹` maps (Stone–Weierstrass).
* (L4): a compact convex set is a retract of a ball (nearest-point map) after a linear
  identification of `E` with `ℝᵈ`. -/

/-- Helper for `A_perturb`: a Lipschitz map vanishing on the sphere is controlled by the
distance to any point outside the ball. -/
theorem A_perturb_boundary {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : NNReal) (hL : LipschitzOnWith L h (closedBall 0 1))
    (h0 : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, h x = 0)
    {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hz : z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖h x‖ ≤ L * dist x z := by
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  have hz' : 1 < ‖z‖ := by simpa using hz
  have hcont : ContinuousOn (fun s : ℝ => ‖x + s • (z - x)‖) (Icc 0 1) := by
    fun_prop
  have h1 : (1 : ℝ) ∈ Icc ((fun s : ℝ => ‖x + s • (z - x)‖) 0)
      ((fun s : ℝ => ‖x + s • (z - x)‖) 1) := by
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel]
    exact ⟨hx', hz'.le⟩
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc zero_le_one hcont h1
  have hwS : x + s • (z - x) ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hs
  have hwB : x + s • (z - x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    sphere_subset_closedBall hwS
  have hhw : h (x + s • (z - x)) = 0 := h0 _ hwS
  calc ‖h x‖ = dist (h x) (h (x + s • (z - x))) := by rw [hhw, dist_zero_right]
    _ ≤ L * dist x (x + s • (z - x)) := hL.dist_le_mul x hx _ hwB
    _ ≤ L * dist x z := by
      gcongr
      rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hs0, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) hs1

/-- Helper for `A_perturb`: the extension by zero outside the ball is globally Lipschitz. -/
theorem A_perturb_ext_lip {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : NNReal) (hL : LipschitzOnWith L h (closedBall 0 1))
    (h0 : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, h x = 0) :
    LipschitzWith L ((closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator h) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    exact hL.dist_le_mul x hx y hy
  · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy, dist_zero_right]
    exact A_perturb_boundary h L hL h0 hx hy
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, dist_zero_left, dist_comm]
    exact A_perturb_boundary h L hL h0 hy hx
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, dist_self]
    positivity

/-- (A) Lipschitz perturbation of the identity on the unit ball: injective and onto the ball. -/
theorem A_perturb {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : NNReal)
    (hL : LipschitzOnWith L h (closedBall 0 1))
    (h0 : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, h x = 0)
    (hB : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, x + h x ∈ closedBall 0 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htL : t * L < 1) :
    InjOn (fun x => x + t • h x) (closedBall 0 1) ∧
      (fun x => x + t • h x) '' closedBall 0 1 = closedBall 0 1 := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only at hxy
    have h1 : x - y = t • h y - t • h x := by
      rw [sub_eq_sub_iff_add_eq_add, hxy, add_comm]
    have h2 : ‖x - y‖ ≤ t * L * ‖x - y‖ := by
      calc ‖x - y‖ = t * ‖h y - h x‖ := by
            rw [h1, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0]
        _ ≤ t * (L * ‖y - x‖) := by
          gcongr
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact hL.dist_le_mul y hy x hx
        _ = t * L * ‖x - y‖ := by rw [norm_sub_rev]; ring
    have h3 : ‖x - y‖ ≤ 0 := by
      have := norm_nonneg (x - y)
      nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hc : x + t • h x = (1 - t) • x + t • (x + h x) := by
        rw [smul_add, sub_smul, one_smul]; abel
      simp only
      rw [hc]
      exact convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 hx (hB x hx)
        (sub_nonneg.2 ht1) ht0 (by ring)
    · intro y hy
      set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator h with hg
      have hgL : LipschitzWith L g := A_perturb_ext_lip h L hL h0
      set G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => y - t • g x
        with hG
      have hGc : ContractingWith (Real.toNNReal t * L) G := by
        refine ⟨?_, ?_⟩
        · rw [← NNReal.coe_lt_coe]
          simpa [Real.coe_toNNReal t ht0] using htL
        · refine LipschitzWith.of_dist_le_mul fun a b => ?_
          have : dist (G a) (G b) = t * dist (g a) (g b) := by
            simp only [hG, dist_eq_norm]
            rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0,
              norm_sub_rev]
          rw [this, NNReal.coe_mul, Real.coe_toNNReal t ht0, mul_assoc]
          gcongr
          exact hgL.dist_le_mul a b
      set x := ContractingWith.fixedPoint G hGc with hx
      have hfix : G x = x := ContractingWith.fixedPoint_isFixedPt hGc
      by_cases hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
      · refine ⟨x, hxB, ?_⟩
        have : y - t • h x = x := by simpa [hG, hg, Set.indicator_of_mem hxB] using hfix
        exact (sub_eq_iff_eq_add.mp this).symm
      · exfalso
        have : y = x := by simpa [hG, hg, Set.indicator_of_notMem hxB] using hfix
        exact hxB (this ▸ hy)

section C_poly_section
open Polynomial

/-- `t ↦ det (1 + t • T)` is a real polynomial of degree `≤ d`. -/
theorem C_poly_det_poly {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t : ℝ, (1 + t • T).det = p.eval t := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M := LinearMap.toMatrix b b (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin d) (Fin d) ℝ).map C), ?_, ?_⟩
  · simpa using natDegree_det_X_add_C_le M 1
  · intro t
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [M, h] <;> ring

/-- Lagrange interpolation at `d + 1` distinct nodes recovers the value at `1`
of any polynomial of degree `≤ d`. -/
theorem C_poly_interp {d : ℕ} (v : Fin (d+1) → ℝ) (hv : Function.Injective v) (p : ℝ[X])
    (hp : p.natDegree ≤ d) :
    p.eval 1 = ∑ i, (Lagrange.basis Finset.univ v i).eval 1 * p.eval (v i) := by
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (d+1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hp).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
  conv_lhs => rw [Lagrange.eq_interpolate hv.injOn hdeg]
  simp [Lagrange.interpolate_apply, eval_finsetSum, mul_comm]

end C_poly_section

/-- (C) If `t ↦ ∫_s det(1 + t A)` is constant on an interval `(0, t₀)`, it has the same value at `t = 1`. -/
theorem C_poly {d : ℕ} (A : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : MeasurableSet s) (hfin : volume s < ⊤)
    (hA : ∃ C, ∀ x ∈ s, ‖A x‖ ≤ C) (hmeas : AEStronglyMeasurable A (volume.restrict s))
    (c t₀ : ℝ) (ht₀ : 0 < t₀)
    (hconst : ∀ t ∈ Ioo 0 t₀, ∫ x in s, (1 + t • A x).det = c) :
    ∫ x in s, (1 + A x).det = c := by
  classical
  obtain ⟨C, hC⟩ := hA
  -- interpolation nodes in `(0, t₀)`
  set v : Fin (d+1) → ℝ := fun i => t₀ * ((i : ℕ) + 1 : ℝ) / ((d : ℝ) + 2) with hv_def
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hv_inj : Function.Injective v := by
    intro i j hij
    simp only [v] at hij
    have h1 : t₀ * (((i : ℕ) : ℝ) + 1) = t₀ * (((j : ℕ) : ℝ) + 1) := by
      have := congrArg (· * ((d : ℝ) + 2)) hij
      simpa [div_mul_cancel₀, hd2.ne'] using this
    have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
      have := mul_left_cancel₀ ht₀.ne' h1
      linarith
    exact Fin.ext (by exact_mod_cast h2)
  have hv_mem : ∀ i, v i ∈ Ioo 0 t₀ := by
    intro i
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (d : ℝ) + 1 := by
      have : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
      have : ((i : ℕ) : ℝ) ≤ d := by exact_mod_cast this
      linarith
    refine ⟨by positivity, ?_⟩
    simp only [v]
    rw [div_lt_iff₀ hd2]
    nlinarith
  -- interpolation weights
  set ℓ : Fin (d+1) → ℝ := fun i => (Lagrange.basis Finset.univ v i).eval 1 with hℓ_def
  have key : ∀ T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (1 + T).det = ∑ i, ℓ i * (1 + v i • T).det := by
    intro T
    obtain ⟨p, hp, hpt⟩ := C_poly_det_poly T
    have hint := C_poly_interp v hv_inj p hp
    rw [show (1 + T) = 1 + (1 : ℝ) • T by simp, hpt 1, hint]
    simp [ℓ, hpt]
  have hsum : ∑ i, ℓ i = 1 := by
    have h0 : ∀ a : ℝ, a • (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = 0 :=
      fun a => by ext x; simp
    have h1 : (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det = 1 := by
      simp [ContinuousLinearMap.det]
    have := key 0
    simp only [h0, add_zero, h1, mul_one] at this
    exact this.symm
  -- integrability of `x ↦ det (1 + t • A x)` on `s`
  have hint : ∀ t : ℝ, IntegrableOn (fun x => (1 + t • A x).det) s volume := by
    intro t
    have hcont : Continuous fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (1 + t • T).det :=
      ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_const_smul t))
    obtain ⟨K, hK⟩ := (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) C).exists_bound_of_continuousOn
      hcont.continuousOn
    refine IntegrableOn.of_bound hfin (hcont.comp_aestronglyMeasurable hmeas) K ?_
    refine ae_restrict_of_forall_mem hs (fun x hx => hK _ ?_)
    rw [mem_closedBall, dist_zero_right]
    exact hC x hx
  calc ∫ x in s, (1 + A x).det = ∫ x in s, ∑ i, ℓ i * (1 + v i • A x).det := by
        congr 1
        funext x
        exact key (A x)
    _ = ∑ i, ∫ x in s, ℓ i * (1 + v i • A x).det :=
        integral_finsetSum _ (fun i _ => (hint (v i)).const_mul (ℓ i))
    _ = ∑ i, ℓ i * c := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [integral_const_mul, hconst _ (hv_mem i)]
    _ = c := by rw [← Finset.sum_mul, hsum, one_mul]

/-- (D) A map with values on the unit sphere near `x` has singular derivative at `x`. -/
theorem D_det_zero {d : ℕ} (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin d))) (hU : U ∈ nhds x)
    (hr : DifferentiableAt ℝ r x) (hsph : ∀ y ∈ U, ‖r y‖ = 1) :
    (fderiv ℝ r x).det = 0 := by
  classical
  set Dr := fderiv ℝ r x with hDr
  -- derivative of `y ↦ ⟪r y, r y⟫` via the product rule
  have hφ : HasFDerivAt (fun y => inner ℝ (r y) (r y))
      ((fderivInnerCLM ℝ (r x, r x)).comp (Dr.prod Dr)) x :=
    hr.hasFDerivAt.inner ℝ hr.hasFDerivAt
  -- but `⟪r y, r y⟫ = 1` near `x`, so the derivative vanishes
  have hconst : (fun y => inner ℝ (r y) (r y)) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [hU] with y hy
    rw [real_inner_self_eq_norm_sq, hsph y hy]
    norm_num
  have h0 : HasFDerivAt (fun y => inner ℝ (r y) (r y))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hconst
  have heq := hφ.unique h0
  have horth : ∀ v, inner ℝ (r x) (Dr v) = 0 := by
    intro v
    have hv := congrArg (fun L => L v) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at hv
    have hc := real_inner_comm (Dr v) (r x)
    linarith
  -- if `det Dr ≠ 0`, then `Dr` is surjective, so `r x ∈ range Dr`, forcing `⟪r x, r x⟫ = 0`
  by_contra hdet
  have hunit : IsUnit (Dr : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hsurj : Function.Surjective
      (Dr : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [← LinearMap.range_eq_top]
    exact (LinearMap.isUnit_iff_range_eq_top _).1 hunit
  obtain ⟨v, hv⟩ := hsurj (r x)
  have h1 := horth v
  have hv' : Dr v = r x := hv
  rw [hv', real_inner_self_eq_norm_sq, hsph x (mem_of_mem_nhds hU)] at h1
  norm_num at h1

/-- Helper: `1 + T` has positive determinant when `‖T‖ < 1`. -/
theorem L1_no_retraction_det_pos {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (hT : ‖T‖ < 1) :
    0 < (1 + T).det := by
  set f : ℝ → ℝ := fun s => (1 + s • T).det with hf
  have hcont : Continuous f :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, f s ≠ 0 := by
    intro s hs
    have hn : ‖-(s • T)‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖T‖ ≤ 1 * ‖T‖ := by gcongr; exact hs.2
        _ = ‖T‖ := one_mul _
        _ < 1 := hT
    have hu : IsUnit (1 + s • T) := by
      have := (Units.oneSub (-(s • T)) hn).isUnit
      simpa [Units.val_oneSub, sub_neg_eq_add] using this
    have hu' : IsUnit ((1 + s • T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      hu.map ContinuousLinearMap.toLinearMapRingHom
    exact (LinearMap.isUnit_det _ hu').ne_zero
  have h0 : f 0 = 1 := by simp [hf, ContinuousLinearMap.det]
  by_contra hneg
  rw [not_lt] at hneg
  have h1 : f 1 ≤ 0 := by simpa [hf] using hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨h1, by rw [h0]; exact zero_le_one⟩)
  exact hne s hs hs0

/-- (L1) No `C¹` retraction of the closed unit ball onto the unit sphere. -/
theorem L1_no_retraction {d : ℕ} (hd : 0 < d)
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U) (hBU : closedBall 0 1 ⊆ U)
    (hr : ContDiffOn ℝ 1 r U)
    (hmaps : MapsTo r (closedBall 0 1) (sphere 0 1))
    (hid : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, r x = x) : False := by
  classical
  have hdiff : ∀ x ∈ U, HasFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    ((hr.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hcontD : ContinuousOn (fderiv ℝ r) U := hr.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
    (hcontD.mono hBU)
  set K : ℝ := max M 0 + 1 with hK
  have hK1 : 1 ≤ K := by
    have := le_max_right M 0
    linarith
  have hKpos : 0 < K := by linarith
  set A : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun x => fderiv ℝ r x - 1 with hA
  have hAbound : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖A x‖ ≤ K := by
    intro x hx
    calc ‖A x‖ ≤ ‖fderiv ℝ r x‖ +
          ‖(1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := norm_sub_le _ _
      _ ≤ max M 0 + 1 :=
          add_le_add ((hM x hx).trans (le_max_left _ _)) ContinuousLinearMap.norm_id_le
  set h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => r x - x with hh
  have hhderiv : ∀ x ∈ U, HasFDerivAt h (A x) x := fun x hx =>
    (hdiff x hx).sub (hasFDerivAt_id x)
  set L : NNReal := ⟨K, hKpos.le⟩ with hL
  have hLip : LipschitzOnWith L h (closedBall 0 1) := by
    apply (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := A)
    · intro x hx
      exact (hhderiv x (hBU hx)).hasFDerivWithinAt
    · intro x hx
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact hAbound x hx
  have h0 : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, h x = 0 := by
    intro x hx
    simp [hh, hid x hx]
  have hB : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, x + h x ∈ closedBall 0 1 := by
    intro x hx
    have : x + h x = r x := by simp [hh]
    rw [this]
    exact sphere_subset_closedBall (hmaps hx)
  set t₀ : ℝ := 1 / K with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have ht₀le : t₀ ≤ 1 := by
    rw [ht₀, div_le_one hKpos]
    exact hK1
  have hconst : ∀ t ∈ Ioo 0 t₀, ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 + t • A x).det = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro t ht
    have htK : t * K < 1 := by
      have := ht.2
      rw [ht₀, lt_div_iff₀ hKpos] at this
      exact this
    have htL : t * (L : ℝ) < 1 := htK
    obtain ⟨hinj, himg⟩ := A_perturb h L hLip h0 hB ht.1.le (ht.2.le.trans ht₀le) htL
    have hFd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        HasFDerivWithinAt (fun x => x + t • h x) (1 + t • A x) (closedBall 0 1) x := by
      intro x hx
      exact ((hasFDerivAt_id x).add ((hhderiv x (hBU hx)).const_smul t)).hasFDerivWithinAt
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
      hFd hinj (fun _ => (1 : ℝ))
    rw [himg, setIntegral_const, smul_eq_mul, mul_one] at hcov
    rw [hcov]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    simp only [smul_eq_mul, mul_one]
    have hn : ‖t • A x‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      calc t * ‖A x‖ ≤ t * K := mul_le_mul_of_nonneg_left (hAbound x hx) ht.1.le
        _ < 1 := htK
    exact (abs_of_pos (L1_no_retraction_det_pos _ hn)).symm
  have hmeas : AEStronglyMeasurable A (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    (measurable_fderiv ℝ r).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hC := C_poly A (closedBall 0 1) measurableSet_closedBall measure_closedBall_lt_top
    ⟨K, hAbound⟩ hmeas _ t₀ ht₀pos hconst
  simp only [hA, add_sub_cancel] at hC
  have hzero : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (fderiv ℝ r x).det = 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact hd)
    have hsph : volume (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = 0 :=
      Measure.addHaar_sphere volume 0 1
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        x ∉ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      measure_eq_zero_iff_ae_notMem.1 hsph
    have : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (fderiv ℝ r x).det =
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (0 : ℝ) := by
      apply setIntegral_congr_ae measurableSet_closedBall
      filter_upwards [hae] with x hx hxB
      have hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := lt_of_le_of_ne hxB hx
      refine D_det_zero r x (ball 0 1) (isOpen_ball.mem_nhds hxb)
        (hdiff x (hBU (ball_subset_closedBall hxb))).differentiableAt ?_
      intro y hy
      have := hmaps (ball_subset_closedBall hy)
      simpa using this
    rw [this, integral_zero]
  have hpos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  rw [hzero] at hC
  linarith

/-- Expansion of `‖x + λ v‖²`. -/
theorem L2_brouwer_C1_norm_sq_eq {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ‖x + lam • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * lam * inner ℝ x v + lam ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- (L2) Brouwer for globally `C¹` self-maps of the closed unit ball. -/
theorem L2_brouwer_C1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 1 f) (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f x = x := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨0, by simp, Subsingleton.elim _ _⟩
  by_contra hne
  push Not at hne
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      v = fun x => x - f x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin d) → ℝ, a = fun x => inner ℝ x (v x) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, b = fun x => ‖v x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin d) → ℝ, c = fun x => 1 - ‖x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨disc, hdisc⟩ : ∃ disc : EuclideanSpace ℝ (Fin d) → ℝ,
      disc = fun x => a x ^ 2 + b x * c x := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : EuclideanSpace ℝ (Fin d) → ℝ,
      lam = fun x => (-(a x) + Real.sqrt (disc x)) / b x := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      r = fun x => x + lam x • v x := ⟨_, rfl⟩
  -- smoothness of the ingredients
  have hvC : ContDiff ℝ 1 v := by rw [hv]; exact contDiff_id.sub hf
  have haC : ContDiff ℝ 1 a := by rw [ha]; exact contDiff_id.inner ℝ hvC
  have hbC : ContDiff ℝ 1 b := by rw [hb]; exact hvC.norm_sq ℝ
  have hcC : ContDiff ℝ 1 c := by rw [hc]; exact contDiff_const.sub (contDiff_norm_sq ℝ)
  have hdiscC : ContDiff ℝ 1 disc := by rw [hdisc]; exact (haC.pow 2).add (hbC.mul hcC)
  -- the open set
  set U : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < disc x ∧ 0 < b x} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const hdiscC.continuous).inter
      (isOpen_lt continuous_const hbC.continuous)
  -- key identity: `2 a = ‖x‖² - ‖f x‖² + b`
  have hkey : ∀ x, 2 * a x = ‖x‖ ^ 2 - ‖f x‖ ^ 2 + b x := by
    intro x
    have hfx : f x = x - v x := by rw [hv]; simp
    have h2 := norm_sub_sq_real x (v x)
    rw [← hfx] at h2
    rw [ha, hb]
    simp only
    linarith
  have hb_pos : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < b x := by
    intro x hx
    have hvx : v x ≠ 0 := by
      rw [hv]; exact sub_ne_zero.mpr (hne x hx).symm
    rw [hb]
    simp only
    have := norm_pos_iff.mpr hvx
    positivity
  have hfx1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖f x‖ ≤ 1 :=
    fun x hx => mem_closedBall_zero_iff.mp (hmaps hx)
  have hc_nonneg : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ c x := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    rw [hc]
    simp only
    nlinarith [norm_nonneg x]
  have hdisc_pos : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < disc x := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hbx := hb_pos x hx
    have hk := hkey x
    have hf1 := hfx1 x hx
    have hcx := hc_nonneg x hx
    rw [hdisc]
    simp only
    rcases hx1.lt_or_eq with hlt | heq
    · have hcpos : 0 < c x := by
        rw [hc]; simp only; nlinarith [norm_nonneg x]
      nlinarith [sq_nonneg (a x), mul_pos hbx hcpos]
    · have hax : 0 < a x := by
        rw [heq] at hk; nlinarith [norm_nonneg (f x)]
      nlinarith [mul_nonneg hbx.le hcx]
  have hBU : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ U :=
    fun x hx => ⟨hdisc_pos x hx, hb_pos x hx⟩
  -- `r` is `C¹` on `U`
  have hrC : ContDiffOn ℝ 1 r U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hsq : ContDiffAt ℝ 1 (fun y => Real.sqrt (disc y)) x :=
      hdiscC.contDiffAt.sqrt hx.1.ne'
    have hlamC : ContDiffAt ℝ 1 lam x := by
      rw [hlam]
      exact (haC.contDiffAt.neg.add hsq).fun_div hbC.contDiffAt hx.2.ne'
    rw [hr]
    exact contDiffAt_id.add (hlamC.smul hvC.contDiffAt)
  -- `r` maps the ball to the sphere
  have hr_norm : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖r x‖ = 1 := by
    intro x hx
    have hbx := hb_pos x hx
    have hdx := hdisc_pos x hx
    have hs : Real.sqrt (disc x) ^ 2 = a x ^ 2 + b x * c x := by
      rw [Real.sq_sqrt hdx.le, hdisc]
    have hl : lam x * b x = -(a x) + Real.sqrt (disc x) := by
      rw [hlam]; simp only; field_simp
    have hcx : c x = 1 - ‖x‖ ^ 2 := by rw [hc]
    have h1 : ‖r x‖ ^ 2 = 1 := by
      have e : ‖r x‖ ^ 2 = ‖x‖ ^ 2 + 2 * lam x * a x + lam x ^ 2 * b x := by
        rw [hr, ha, hb]
        simp only
        exact L2_brouwer_C1_norm_sq_eq x (v x) (lam x)
      rw [e]
      apply mul_left_cancel₀ hbx.ne'
      linear_combination (lam x * b x + Real.sqrt (disc x) + a x) * hl + hs + b x * hcx
    have h0 := norm_nonneg (r x)
    nlinarith
  have hmapsr : MapsTo r (closedBall 0 1) (sphere 0 1) :=
    fun x hx => mem_sphere_zero_iff_norm.mpr (hr_norm x hx)
  -- `r` is the identity on the sphere
  have hid : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, r x = x := by
    intro x hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      sphere_subset_closedBall hx
    have hbx := hb_pos x hxB
    have hk := hkey x
    have hf1 := hfx1 x hxB
    have hcx : c x = 0 := by rw [hc]; simp [hx1]
    have hax : 0 < a x := by
      rw [hx1] at hk; nlinarith [norm_nonneg (f x)]
    have hdx : disc x = a x ^ 2 := by rw [hdisc]; simp [hcx]
    have hlx : lam x = 0 := by
      rw [hlam]; simp only; rw [hdx, Real.sqrt_sq hax.le]; simp
    rw [hr]; simp [hlx]
  exact L1_no_retraction hd r U hUo hBU hrC hmapsr hid

theorem L3_brouwer_ball_scalar_approx {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContinuousOn φ (closedBall 0 1)) (η : ℝ) (hη : 0 < η) :
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 G ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |G x - φ x| < η := by
  set B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 1 with hB
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let A : Subalgebra ℝ C(B, ℝ) :=
    { carrier := {g | ∃ G : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 G ∧ ∀ x : B, g x = G x}
      mul_mem' := by
        rintro a b ⟨Ga, hGa, ha⟩ ⟨Gb, hGb, hb⟩
        exact ⟨fun x => Ga x * Gb x, hGa.mul hGb, fun x => by simp [ha, hb]⟩
      add_mem' := by
        rintro a b ⟨Ga, hGa, ha⟩ ⟨Gb, hGb, hb⟩
        exact ⟨fun x => Ga x + Gb x, hGa.add hGb, fun x => by simp [ha, hb]⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => by simp⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have : ∃ i, (x : EuclideanSpace ℝ (Fin d)) i ≠ (y : EuclideanSpace ℝ (Fin d)) i := by
      by_contra h
      push Not at h
      apply hxy
      apply Subtype.ext
      ext i
      exact h i
    obtain ⟨i, hi⟩ := this
    refine ⟨fun z : B => (z : EuclideanSpace ℝ (Fin d)) i, ?_, hi⟩
    refine ⟨⟨fun z : B => (z : EuclideanSpace ℝ (Fin d)) i, by fun_prop⟩, ?_, rfl⟩
    exact ⟨fun z => z i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff,
      fun z => rfl⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
    (fun x : B => φ x) hφ.domRestrict η hη
  obtain ⟨G, hG, hgG⟩ := g.2
  refine ⟨G, hG, fun x hx => ?_⟩
  have := hg ⟨x, hx⟩
  rw [Real.norm_eq_abs] at this
  simpa [hgG] using this

theorem L3_brouwer_ball_vec_approx {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : ContinuousOn f (closedBall 0 1)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 G ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖G x - f x‖ < δ := by
  set η : ℝ := δ / (d + 1) with hη_def
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hη : 0 < η := div_pos hδ hd1
  have hcoord : ∀ i : Fin d, ∃ Gi : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 Gi ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |Gi x - f x i| < η := by
    intro i
    refine L3_brouwer_ball_scalar_approx (fun x => f x i) ?_ η hη
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn hf
  choose Gi hGi hGiapprox using hcoord
  refine ⟨fun x => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Gi i x), ?_, ?_⟩
  · exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => hGi i)
  · intro x hx
    set v := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Gi i x) - f x with hv
    have hvi : ∀ i, v i = Gi i x - f x i := by
      intro i
      simp [hv]
    have hsq : ‖v‖ ^ 2 ≤ d * η ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, (v i) ^ 2 ≤ ∑ _i : Fin d, η ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [hvi i]
            have := hGiapprox i x hx
            rw [← sq_abs]
            have h0 : 0 ≤ |Gi i x - f x i| := abs_nonneg _
            nlinarith
        _ = d * η ^ 2 := by simp
    have hlt : ‖v‖ ^ 2 < δ ^ 2 := by
      have hδη : δ = (d + 1) * η := by rw [hη_def]; field_simp
      rw [hδη]
      have : (d : ℝ) * η ^ 2 < ((d : ℝ) + 1) ^ 2 * η ^ 2 := by
        have hdd : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
        have := pow_pos hη 2
        nlinarith
      nlinarith
    have hn : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith

/-- (L3) Brouwer for continuous self-maps of the closed unit ball. -/
theorem L3_brouwer_ball {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : ContinuousOn f (closedBall 0 1)) (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f x = x := by
  by_contra hno
  push Not at hno
  -- Step 1: minimal displacement
  have hcpt : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := isCompact_closedBall 0 1
  have hne : (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  have hcont : ContinuousOn (fun x => ‖f x - x‖) (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (hf.sub continuousOn_id).norm
  obtain ⟨x₀, hx₀, hmin⟩ := hcpt.exists_isMinOn hne hcont
  set ε : ℝ := ‖f x₀ - x₀‖ with hε_def
  have hε : 0 < ε := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀ hx₀))
  have hεle : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ε ≤ ‖f x - x‖ :=
    fun x hx => hmin hx
  -- Step 2: smooth approximation
  set η : ℝ := ε / 2 with hη_def
  have hη : 0 < η := half_pos hε
  obtain ⟨G, hG, hGapprox⟩ := L3_brouwer_ball_vec_approx f hf η hη
  -- Step 3: rescale
  set c : ℝ := 1 + η with hc_def
  have hc : 0 < c := by positivity
  set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => c⁻¹ • G x with hg_def
  have hgC1 : ContDiff ℝ 1 g := hG.const_smul c⁻¹
  have hGnorm : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖G x‖ ≤ c := by
    intro x hx
    have h1 : ‖f x‖ ≤ 1 := by simpa using hmaps hx
    have h2 := hGapprox x hx
    calc ‖G x‖ = ‖(G x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖G x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ c := by rw [hc_def]; linarith
  have hgmaps : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro x hx
    rw [mem_closedBall_zero_iff, hg_def]
    simp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    calc c⁻¹ * ‖G x‖ ≤ c⁻¹ * c := by
          exact mul_le_mul_of_nonneg_left (hGnorm x hx) (inv_pos.2 hc).le
      _ = 1 := inv_mul_cancel₀ hc.ne'
  have hgf : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖g x - f x‖ < ε := by
    intro x hx
    have h1 : ‖f x‖ ≤ 1 := by simpa using hmaps hx
    have h2 := hGapprox x hx
    have hkey : c • (g x - f x) = (G x - f x) - η • f x := by
      rw [hg_def]
      simp only
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, hc_def, add_smul, one_smul]
      abel
    have hnorm : c * ‖g x - f x‖ ≤ ‖G x - f x‖ + η * ‖f x‖ := by
      have := congrArg norm hkey
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at this
      rw [this]
      calc ‖(G x - f x) - η • f x‖ ≤ ‖G x - f x‖ + ‖η • f x‖ := norm_sub_le _ _
        _ = ‖G x - f x‖ + η * ‖f x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    have hc1 : 1 ≤ c := by rw [hc_def]; linarith
    have hn0 : 0 ≤ ‖g x - f x‖ := norm_nonneg _
    have : η * ‖f x‖ ≤ η := by nlinarith
    nlinarith
  obtain ⟨x, hx, hfix⟩ := L2_brouwer_C1 g hgC1 hgmaps
  have h1 := hεle x hx
  have h2 := hgf x hx
  rw [hfix, norm_sub_rev] at h2
  linarith

/-- Nearest-point retraction onto a nonempty complete convex set in a real inner product space. -/
theorem L4_retraction {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Set F} (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K) :
    ∃ p : F → F, Continuous p ∧ (∀ x, p x ∈ K) ∧ (∀ x ∈ K, p x = x) := by
  choose p hpK hpeq using exists_norm_eq_iInf_of_complete_convex hne hc hconv
  have hin : ∀ x, ∀ w ∈ K, inner ℝ (x - p x) (w - p x) ≤ 0 := fun x =>
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hpK x)).1 (hpeq x)
  refine ⟨p, ?_, hpK, ?_⟩
  · have hlip : LipschitzWith 1 p := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have h1 := hin x (p y) (hpK y)
      have h2 := hin y (p x) (hpK x)
      have key : ‖p x - p y‖ ^ 2 ≤ inner ℝ (x - y) (p x - p y) := by
        have e : inner ℝ (x - y) (p x - p y) - ‖p x - p y‖ ^ 2 =
            -inner ℝ (x - p x) (p y - p x) - inner ℝ (y - p y) (p x - p y) := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, real_inner_comm]
          ring
        linarith
      have hcs := real_inner_le_norm (x - y) (p x - p y)
      rcases eq_or_lt_of_le (norm_nonneg (p x - p y)) with h | h
      · rw [← h]; exact norm_nonneg _
      · nlinarith
    exact hlip.continuous
  · intro x hx
    have h0 : ‖x - p x‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact hin x x hx
    have h1 : ‖x - p x‖ = 0 := by nlinarith [norm_nonneg (x - p x)]
    exact (norm_sub_eq_zero_iff.1 h1).symm

/-- Brouwer for compact convex nonempty subsets of `EuclideanSpace ℝ (Fin d)`. -/
theorem L4_brouwer_euclid {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hKconv : Convex ℝ K)
    (hKcpt : IsCompact K) (hKne : K.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hf : ContinuousOn f K)
    (hfK : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  obtain ⟨p, hpc, hpK, hpid⟩ := L4_retraction hKne hKcpt.isComplete hKconv
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hKcpt.isBounded
  set R : ℝ := max R₀ 1 with hR
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : K ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z => R⁻¹ • f (p (R • z))
  have hgc : ContinuousOn g (closedBall 0 1) := by
    have hc : ContinuousOn (fun z => f (p (R • z))) univ :=
      hf.comp (hpc.comp (continuous_const_smul R)).continuousOn (fun z _ => hpK _)
    exact (hc.mono (subset_univ _)).const_smul R⁻¹
  have hgm : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro z _
    have h1 := hKR (hfK (hpK (R • z)))
    rw [mem_closedBall_zero_iff] at h1 ⊢
    simp only [g, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRpos]
    rw [inv_mul_le_iff₀ hRpos]
    linarith
  obtain ⟨z, -, hz⟩ := L3_brouwer_ball g hgc hgm
  have hx : f (p (R • z)) = R • z := by
    have := congrArg (fun v => R • v) hz
    simpa [g, smul_smul, mul_inv_cancel₀ hRpos.ne'] using this
  have hxK : R • z ∈ K := hx ▸ hfK (hpK _)
  refine ⟨R • z, hxK, ?_⟩
  rw [hpid _ hxK] at hx
  exact hx

end AGT.BrouwerAux

open AGT.BrouwerAux in
/-- (L4) The target statement. -/
theorem brouwer {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hKconv : Convex ℝ K) (hKcpt : IsCompact K) (hKne : K.Nonempty)
    (f : E → E) (hf : ContinuousOn f K) (hfK : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  classical
  let φ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hconv' : Convex ℝ (φ '' K) :=
    hKconv.linear_image (φ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have hcont : ContinuousOn (φ ∘ f ∘ φ.symm) (φ '' K) := by
    refine φ.continuous.comp_continuousOn (hf.comp φ.symm.continuous.continuousOn ?_)
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  have hmaps : MapsTo (φ ∘ f ∘ φ.symm) (φ '' K) (φ '' K) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨f y, hfK hy, by simp⟩
  obtain ⟨x, ⟨y, hyK, rfl⟩, hx⟩ :=
    L4_brouwer_euclid hconv' (hKcpt.image φ.continuous) (hKne.image φ) _ hcont hmaps
  refine ⟨y, hyK, ?_⟩
  apply φ.injective
  simpa using hx

namespace MoiseSep
open Set Metric Complex

lemma eilenberg {K A : Set ℂ} (hA : IsOpen A) (hAb : Bornology.IsBounded A)
    (hcl : closure A ⊆ A ∪ K) {p q : ℂ} (hp : p ∈ A) (hq : q ∉ A)
    (g : ℂ → ℂ) (hg : Continuous g) (h : ∀ z ∈ K, exp (g z) * (z - q) = z - p) : False := by
  classical
  let F : ℂ → ℂ := fun z => if z ∈ A then exp (g z) * (z - q) else z - p
  have hF : Continuous F := by
    refine Continuous.if ?_ (by fun_prop) (by fun_prop)
    intro z hz
    have hz : z ∈ frontier A := hz
    rw [hA.frontier_eq] at hz
    exact h z ((hcl hz.1).resolve_left hz.2)
  have hF0 : ∀ z, F z ≠ 0 := by
    intro z
    by_cases hz : z ∈ A
    · simp only [F, if_pos hz]
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun h => hq (h ▸ hz))
    · simp only [F, if_neg hz]
      exact sub_ne_zero.2 fun h => hz (h ▸ hp)
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, A ⊆ ball p R := by
    obtain ⟨R, hR⟩ := hAb.subset_ball p
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨z, hz, hfz⟩ := brouwer (convex_closedBall p R) (isCompact_closedBall p R)
    ⟨p, mem_closedBall_self hR0.le⟩ (fun z => p - ((R / ‖F z‖ : ℝ) : ℂ) * F z)
    (by
      refine Continuous.continuousOn ?_
      refine continuous_const.sub (Continuous.mul (continuous_ofReal.comp ?_) hF)
      exact continuous_const.div hF.norm fun z => norm_ne_zero_iff.2 (hF0 z))
    (by
      intro z _
      have : ‖F z‖ ≠ 0 := norm_ne_zero_iff.2 (hF0 z)
      rw [mem_closedBall, dist_eq_norm]
      rw [show p - ((R / ‖F z‖ : ℝ) : ℂ) * F z - p = -(((R / ‖F z‖ : ℝ) : ℂ) * F z) by ring, norm_neg, norm_mul,
        norm_real, norm_div, norm_norm, Real.norm_eq_abs, abs_of_pos hR0]
      rw [div_mul_cancel₀ _ this])
  have hn : ‖F z‖ ≠ 0 := norm_ne_zero_iff.2 (hF0 z)
  have h1 : ‖z - p‖ = R := by
    have : z - p = - (((R / ‖F z‖ : ℝ) : ℂ) * F z) := by linear_combination -hfz
    rw [this, norm_neg, norm_mul, norm_real, norm_div, norm_norm, Real.norm_eq_abs, abs_of_pos hR0,
      div_mul_cancel₀ _ hn]
  have h2 : z ∉ A := fun h => by
    have := mem_ball.1 (hR h)
    rw [dist_eq_norm] at this; linarith
  have h3 : F z = z - p := by simp only [F, if_neg h2]
  rw [h3, h1, div_self hR0.ne'] at hfz
  have h4 : z - p = 0 := by
    have : 2 * (z - p) = 0 := by
      have : p - (z - p) = z := by simpa using hfz
      linear_combination -this
    simpa using this
  rw [h4, norm_zero] at h1
  exact hR0.ne h1

/-- small relatively clopen neighbourhoods in a compact totally disconnected set -/
lemma small_clopen {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} (hM : IsCompact M)
    (hd : IsTotallyDisconnected M) {x : X} (hx : x ∈ M) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ M ∩ V ⊆ U ∧ IsClosed (M ∩ V) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have : TotallyDisconnectedSpace M := totallyDisconnectedSpace_subtype_iff.2 hd
  obtain ⟨V, hV, h1, h2⟩ := compact_exists_isClopen_in_isOpen (X := M) (U := Subtype.val ⁻¹' U)
    (hU.preimage continuous_subtype_val) (x := ⟨x, hx⟩) hxU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV.2
  have e : M ∩ W = Subtype.val '' ((Subtype.val : M → X) ⁻¹' W) := by
    rw [Subtype.image_preimage_coe]
  refine ⟨W, hW, h1, fun y hy => h2 (show (⟨y, hy.1⟩ : M) ∈ _ from hy.2), ?_⟩
  rw [e]
  exact ((hV.1.isCompact).image continuous_subtype_val).isClosed

lemma ext_cont {K : Set ℂ} (hK : IsClosed K) (g : ℂ → ℂ) (hg : ContinuousOn g K) :
    ∃ G : ℂ → ℂ, Continuous G ∧ ∀ z ∈ K, G z = g z := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK ⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩
  exact ⟨G, G.continuous, fun z hz => DFunLike.congr_fun hG ⟨z, hz⟩⟩

lemma glue_log {X : Type*} [TopologicalSpace X] (ψ : X → ℂ) {W₁ W₂ : Set X} (h1 : IsClopen W₁)
    (f₁ f₂ : X → ℂ) (c1 : ∀ x ∈ W₁, ContinuousAt f₁ x) (c2 : ∀ x ∈ W₂, ContinuousAt f₂ x)
    (e1 : ∀ x ∈ W₁, exp (f₁ x) = ψ x) (e2 : ∀ x ∈ W₂, exp (f₂ x) = ψ x) :
    ∃ f : X → ℂ, (∀ x ∈ W₁ ∪ W₂, ContinuousAt f x) ∧ ∀ x ∈ W₁ ∪ W₂, exp (f x) = ψ x := by
  classical
  refine ⟨fun x => if x ∈ W₁ then f₁ x else f₂ x, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ W₁
    · refine (c1 x h).congr ?_
      filter_upwards [h1.isOpen.mem_nhds h] with y hy
      rw [if_pos hy]
    · refine (c2 x (hx.resolve_left h)).congr ?_
      filter_upwards [h1.compl.isOpen.mem_nhds h] with y hy
      rw [if_neg hy]
  · intro x hx
    by_cases h : x ∈ W₁
    · simp only [if_pos h]; exact e1 x h
    · simp only [if_neg h]; exact e2 x (hx.resolve_left h)

lemma log_ext {K S M : Set ℂ} (hK : IsCompact K) (hS : IsClosed S) (hSK : S ⊆ K)
    (hM : IsCompact M) (hd : IsTotallyDisconnected M) (hKM : K \ S ⊆ M)
    (φ : ℂ → ℂ) (hφ : ContinuousOn φ K) (hφ0 : ∀ z ∈ K, φ z ≠ 0)
    (g₀ : ℂ → ℂ) (hg₀ : ContinuousOn g₀ S) (h₀ : ∀ z ∈ S, exp (g₀ z) = φ z) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z ∈ K, exp (g z) = φ z := by
  classical
  obtain ⟨G, hG, hG0⟩ := ext_cont hS g₀ hg₀
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let ψ : K → ℂ := fun z => φ z * exp (- G z)
  have hψ : Continuous ψ := by
    refine Continuous.mul (continuousOn_iff_continuous_domRestrict.1 hφ) ?_
    fun_prop
  have hψ0 : ∀ z, ψ z ≠ 0 := fun z => mul_ne_zero (hφ0 z z.2) (exp_ne_zero _)
  have hψS : ∀ z : K, (z : ℂ) ∈ S → ψ z = 1 := fun z hz => by
    simp only [ψ]; rw [hG0 _ hz, ← h₀ _ hz, ← Complex.exp_add]; simp
  let O : Set K := ψ ⁻¹' slitPlane
  have hO : IsOpen O := isOpen_slitPlane.preimage hψ
  let P : Set K → Prop := fun s => ∃ W, IsClopen W ∧ s ⊆ W ∧
    ∃ f : K → ℂ, (∀ x ∈ W, ContinuousAt f x) ∧ ∀ x ∈ W, exp (f x) = ψ x
  have hP : P Oᶜ := by
    refine hO.isClosed_compl.isCompact.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨∅, isClopen_empty, subset_rfl, 0, by simp, by simp⟩
    · rintro s t hst ⟨W, h1, h2, h3⟩; exact ⟨W, h1, hst.trans h2, h3⟩
    · rintro s t ⟨W, h1, h2, f, h3, h4⟩ ⟨W', h1', h2', f', h3', h4'⟩
      obtain ⟨f'', a, b⟩ := glue_log ψ h1 f f' h3 h3' h4 h4'
      exact ⟨W ∪ W', h1.union h1', union_subset_union h2 h2', f'', a, b⟩
    · intro x hx
      have hxS : (x : ℂ) ∉ S := fun h => hx (by
        show ψ x ∈ slitPlane
        rw [hψS x h]; exact one_mem_slitPlane)
      have hopen : IsOpen {y : K | ψ y / ψ x ∈ slitPlane} :=
        isOpen_slitPlane.preimage (hψ.div_const _)
      obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 hopen
      have hxU : (x : ℂ) ∈ U := by
        have : x ∈ Subtype.val ⁻¹' U := by
          rw [hU']; show ψ x / ψ x ∈ slitPlane
          rw [div_self (hψ0 x)]; exact one_mem_slitPlane
        exact this
      obtain ⟨V, hV, hxV, hVU, hVc⟩ := small_clopen hM hd (hKM ⟨x.2, hxS⟩)
        (U := U ∩ Sᶜ) (hU.inter hS.isOpen_compl) ⟨hxU, hxS⟩
      have e : {y : K | (y : ℂ) ∈ M ∩ V} = {y : K | (y : ℂ) ∈ V ∩ Sᶜ} := by
        ext y
        exact ⟨fun (h : (y : ℂ) ∈ M ∩ V) => (⟨h.2, (hVU h).2⟩ : (y : ℂ) ∈ V ∩ Sᶜ),
          fun (h : (y : ℂ) ∈ V ∩ Sᶜ) => (⟨hKM ⟨y.2, h.2⟩, h.1⟩ : (y : ℂ) ∈ M ∩ V)⟩
      have hW : IsClopen {y : K | (y : ℂ) ∈ M ∩ V} := by
        refine ⟨hVc.preimage continuous_subtype_val, ?_⟩
        rw [e]
        exact (hV.inter hS.isOpen_compl).preimage continuous_subtype_val
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hW.isOpen.mem_nhds ⟨hKM ⟨x.2, hxS⟩, hxV⟩), _, hW, subset_rfl,
        fun y => log (ψ y / ψ x) + log (ψ x), ?_, ?_⟩
      · intro y hy
        have hy' : ψ y / ψ x ∈ slitPlane := by
          have : y ∈ Subtype.val ⁻¹' U := (hVU hy).1
          rwa [hU'] at this
        exact ((hψ.div_const _).continuousAt.clog hy').add continuousAt_const
      · intro y _
        rw [Complex.exp_add, exp_log (div_ne_zero (hψ0 y) (hψ0 x)), exp_log (hψ0 x), div_mul_cancel₀ _ (hψ0 x)]
  obtain ⟨W, hW, hOW, f, hf1, hf2⟩ := hP
  obtain ⟨f', a, b⟩ := glue_log (W₂ := O) ψ hW f (fun x => log (ψ x)) hf1
    (fun x hx => hψ.continuousAt.clog hx) hf2 (fun x _ => exp_log (hψ0 x))
  have huniv : ∀ x, x ∈ W ∪ O := fun x => by
    by_cases h : x ∈ O
    · exact Or.inr h
    · exact Or.inl (hOW h)
  have hf' : Continuous f' := continuous_iff_continuousAt.2 fun x => a x (huniv x)
  let g : ℂ → ℂ := fun z => if hz : z ∈ K then f' ⟨z, hz⟩ + G z else 0
  have hgK : ∀ z : K, g z = f' z + G z := fun z => by simp only [g, dif_pos z.2]
  obtain ⟨g', hg', hg''⟩ := ext_cont hK.isClosed g (by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict g = fun z : K => f' z + G z := funext hgK
    rw [this]; fun_prop)
  refine ⟨g', hg', fun z hz => ?_⟩
  rw [hg'' z hz, hgK ⟨z, hz⟩, Complex.exp_add, b _ (huniv _)]
  simp only [ψ]
  rw [mul_assoc, ← Complex.exp_add]; simp

lemma sphere_log {c p q : ℂ} {r : ℝ} (hp : p ∈ ball c r) (hq : q ∈ ball c r) :
    ∃ g : ℂ → ℂ, ContinuousOn g (sphere c r) ∧ ∀ z ∈ sphere c r, exp (g z) = (z - p) / (z - q) := by
  have key : ∀ p ∈ ball c r, ∀ z ∈ sphere c r, z - c ≠ 0 ∧ 1 - (p - c) / (z - c) ∈ slitPlane := by
    intro p hp z hz
    rw [mem_ball, dist_eq_norm] at hp
    rw [mem_sphere, dist_eq_norm] at hz
    have h0 : 0 < ‖z - c‖ := by rw [hz]; exact (norm_nonneg _).trans_lt hp
    refine ⟨norm_pos_iff.1 h0, ?_⟩
    have : ‖- ((p - c) / (z - c))‖ < 1 := by
      rw [norm_neg, norm_div, div_lt_one h0, hz]; exact hp
    rw [sub_eq_add_neg]
    exact mem_slitPlane_of_norm_lt_one this
  have hc : ∀ p ∈ ball c r, ContinuousOn (fun z => log (1 - (p - c) / (z - c))) (sphere c r) := by
    intro p hp
    refine ContinuousOn.clog ?_ fun z hz => (key p hp z hz).2
    refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun z hz => (key p hp z hz).1)
  refine ⟨fun z => log (1 - (p - c) / (z - c)) - log (1 - (q - c) / (z - c)), (hc p hp).sub (hc q hq), ?_⟩
  intro z hz
  have h1 := key p hp z hz
  have h2 := key q hq z hz
  have h3 : z - q ≠ 0 := by
    intro h
    rw [sub_eq_zero.1 h] at hz
    exact absurd (mem_sphere.1 hz) (mem_ball.1 hq).ne
  rw [Complex.exp_sub, exp_log (slitPlane_ne_zero h1.2), exp_log (slitPlane_ne_zero h2.2)]
  have h4 := h1.1
  have e1 : 1 - (p - c) / (z - c) = (z - p) / (z - c) := by field_simp; ring
  have e2 : 1 - (q - c) / (z - c) = (z - q) / (z - c) := by field_simp; ring
  rw [e1, e2]; field_simp

lemma ball_sep {M : Set ℂ} (hM : IsCompact M) (hd : IsTotallyDisconnected M) (c : ℂ) (r : ℝ) :
    IsPreconnected (ball c r \ M) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hs huv
  by_contra hcon
  push Not at hcon
  obtain ⟨hcu, hcv⟩ := hcon
  obtain ⟨q, hqs, hqu⟩ := not_subset.1 hcu
  obtain ⟨p, hps, hpv⟩ := not_subset.1 hcv
  have hpu : p ∈ u := (hs hps).resolve_right hpv
  have hopen : IsOpen (ball c r \ M) := isOpen_ball.sdiff hM.isClosed
  let A := (ball c r \ M) ∩ u
  let K := sphere c r ∪ (M ∩ closedBall c r)
  have hK : IsCompact K := (isCompact_sphere c r).union (hM.inter_right isClosed_closedBall)
  have hcl : closure A ⊆ A ∪ K := by
    intro z hz
    have hz1 : z ∈ closedBall c r :=
      closure_minimal (fun y hy => ball_subset_closedBall hy.1.1) isClosed_closedBall hz
    by_cases hzK : z ∈ K
    · exact Or.inr hzK
    left
    have hzs : z ∈ ball c r \ M := by
      refine ⟨?_, fun h => hzK (Or.inr ⟨h, hz1⟩)⟩
      rcases (mem_closedBall.1 hz1).lt_or_eq with h | h
      · exact h
      · exact absurd (Or.inl h) hzK
    refine ⟨hzs, ?_⟩
    rcases hs hzs with h | h
    · exact h
    · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hz _ (hopen.inter hv) ⟨hzs, h⟩
      have : y ∈ (ball c r \ M) ∩ (u ∩ v) := ⟨hy2.1, hy2.2, hy1.2⟩
      rw [huv] at this; exact absurd this (notMem_empty _)
  have hne : ∀ x ∈ ball c r \ M, ∀ z ∈ K, z - x ≠ 0 := by
    intro x hx z hz h
    rw [sub_eq_zero] at h
    subst h
    rcases hz with hz | hz
    · exact absurd (mem_sphere.1 hz) (mem_ball.1 hx.1).ne
    · exact hx.2 hz.1
  obtain ⟨g₀, h1, h2⟩ := sphere_log hps.1 hqs.1
  obtain ⟨g, hg, hg'⟩ := log_ext hK isClosed_sphere subset_union_left hM hd
    (fun z hz => (hz.1.resolve_left hz.2).1) (fun z => (z - p) / (z - q))
    (ContinuousOn.div (by fun_prop) (by fun_prop) (hne q hqs))
    (fun z hz => div_ne_zero (hne p hps z hz) (hne q hqs z hz)) g₀ h1 h2
  refine eilenberg (K := K) (hopen.inter hu) (isBounded_ball.subset fun y hy => hy.1.1) hcl
    (p := p) (q := q) ⟨hps, hpu⟩ (fun h => hqu h.2) g hg fun z hz => ?_
  rw [hg' z hz, div_mul_cancel₀ _ (hne q hqs z hz)]

lemma ball_not_sub {M : Set ℂ} (hd : IsTotallyDisconnected M) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (ball c r \ M).Nonempty := by
  rw [sdiff_nonempty]
  intro h
  have := hd _ h (convex_ball c r).isPreconnected
  have h1 : c ∈ ball c r := mem_ball_self hr
  have h2 : c + (r / 2 : ℝ) ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h3 := this h1 h2
  have : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using h3
  rw [ofReal_eq_zero] at this
  linarith

theorem open_sep {M U : Set ℂ} (hM : IsCompact M) (hd : IsTotallyDisconnected M) (hU : IsOpen U)
    (hUc : IsPreconnected U) : IsPreconnected (U \ M) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hs huv
  let N : Set ℂ → Set ℂ := fun w => {x | ∃ r > 0, ball x r ⊆ U ∧ ball x r \ M ⊆ w}
  have hN : ∀ w, IsOpen (N w) := by
    intro w
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, h1, h2⟩
    refine ⟨r / 2, by positivity, fun y hy => ⟨r / 2, by positivity, ?_⟩⟩
    have : ball y (r / 2) ⊆ ball x r := ball_subset_ball' (by linarith [mem_ball.1 hy])
    exact ⟨this.trans h1, (sdiff_subset_sdiff_left this).trans h2⟩
  have hcov : U ⊆ N u ∪ N v := by
    intro x hx
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU x hx
    have h1 := isPreconnected_iff_subset_of_disjoint.1 (ball_sep hM hd x r) u v hu hv
      ((sdiff_subset_sdiff_left h).trans hs) (by
        refine subset_empty_iff.1 ?_
        rw [← huv]; exact inter_subset_inter_left _ (sdiff_subset_sdiff_left h))
    exact h1.imp (fun h2 => ⟨r, hr, h, h2⟩) (fun h2 => ⟨r, hr, h, h2⟩)
  have hdis : U ∩ (N u ∩ N v) = ∅ := by
    refine subset_empty_iff.1 ?_
    rintro x ⟨_, ⟨r, hr, h1, h2⟩, ⟨r', hr', h1', h2'⟩⟩
    obtain ⟨y, hy⟩ := ball_not_sub hd x (lt_min hr hr')
    have hy1 : y ∈ ball x r \ M := ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
    have hy2 : y ∈ ball x r' \ M := ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩
    exfalso
    have : y ∈ (U \ M) ∩ (u ∩ v) := ⟨⟨h1 hy1.1, hy.2⟩, h2 hy1, h2' hy2⟩
    rw [huv] at this; exact this
  rcases isPreconnected_iff_subset_of_disjoint.1 hUc _ _ (hN u) (hN v) hcov hdis with h | h
  · left; intro x hx
    obtain ⟨r, hr, _, h2⟩ := h hx.1
    exact h2 ⟨mem_ball_self hr, hx.2⟩
  · right; intro x hx
    obtain ⟨r, hr, _, h2⟩ := h hx.1
    exact h2 ⟨mem_ball_self hr, hx.2⟩

end MoiseSep

theorem solution
    (M U : Set (EuclideanSpace ℝ (Fin 2)))
    (hM_comp : IsCompact M) (hM_disc : IsTotallyDisconnected M)
    (hU_open : IsOpen U) (hU_conn : _root_.IsConnected U) (hMU : M ⊆ U) :
    _root_.IsConnected (U \ M) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have h1 := MoiseSep.open_sep (hM_comp.image e.continuous)
    (e.isEmbedding.isTotallyDisconnected_image.2 hM_disc) (e.isOpenMap _ hU_open)
    (hU_conn.isPreconnected.image e e.continuous.continuousOn)
  have h2 : (e '' U \ e '' M).Nonempty := by
    obtain ⟨x, hx⟩ := hU_conn.nonempty
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (e.isOpenMap _ hU_open) (e x) ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := MoiseSep.ball_not_sub (e.isEmbedding.isTotallyDisconnected_image.2 hM_disc) (e x) hr
    exact ⟨y, h hy.1, hy.2⟩
  have h3 : U \ M = e.symm '' (e '' U \ e '' M) := by
    rw [← Set.image_sdiff e.injective, Set.image_image]; simp
  rw [h3]
  exact (show IsConnected (e '' U \ e '' M) from ⟨h2, h1⟩).image _ e.symm.continuous.continuousOn
