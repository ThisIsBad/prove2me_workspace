import Mathlib
import Definitions.Def_Subamenable_EpiDiff_Composite

open Filter Topology
open scoped InnerProductSpace Pointwise
open Subamenable.EpiDiff

namespace Fb20

lemma coe_toReal_of_dom {m : ℕ} {theta : E m → EReal} (htheta : ∀ y, theta y ≠ ⊥) {y : E m}
    (hy : y ∈ dom theta) : theta y = (((theta y).toReal : ℝ) : EReal) :=
  (EReal.coe_toReal (ne_of_lt hy) (htheta y)).symm

lemma conv_comb {m : ℕ} {theta : E m → EReal} (htheta : ∀ y, theta y ≠ ⊥)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    {y1 y2 : E m} (h1 : y1 ∈ dom theta) (h2 : y2 ∈ dom theta) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • y1 + b • y2 ∈ dom theta ∧
      (theta (a • y1 + b • y2)).toReal ≤ a * (theta y1).toReal + b * (theta y2).toReal := by
  have e1 : (y1, (theta y1).toReal) ∈ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)} :=
    le_of_eq (coe_toReal_of_dom htheta h1)
  have e2 : (y2, (theta y2).toReal) ∈ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)} :=
    le_of_eq (coe_toReal_of_dom htheta h2)
  have h : theta (a • y1 + b • y2) ≤
      ((a * (theta y1).toReal + b * (theta y2).toReal : ℝ) : EReal) := hconv e1 e2 ha hb hab
  refine ⟨lt_of_le_of_lt h (EReal.coe_lt_top _), ?_⟩
  have := EReal.toReal_le_toReal h (htheta _) (EReal.coe_ne_top _)
  rwa [EReal.toReal_coe] at this

lemma reg_global {m : ℕ} {theta : E m → EReal} (htheta : ∀ y, theta y ≠ ⊥)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    {y lam : E m} (hreg : NonconvexSplitting.Shared.IsRegularSubgrad theta y lam)
    {z : E m} (hz : z ∈ dom theta) :
    (theta y).toReal + ⟪lam, z - y⟫_ℝ ≤ (theta z).toReal := by
  have hy : y ∈ dom theta := lt_top_iff_ne_top.mpr hreg.1
  have key : ∀ ε : ℝ, 0 < ε →
      ⟪lam, z - y⟫_ℝ - ε * ‖z - y‖ ≤ (theta z).toReal - (theta y).toReal := by
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hreg.2 ε hε)
    obtain ⟨s, hs0, hs1, hsd⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * ‖z - y‖ < δ := by
      refine ⟨min (1/2) (δ / (2 * (‖z - y‖ + 1))),
        lt_min (by norm_num) (div_pos hδ (by positivity)), (min_le_left _ _).trans (by norm_num), ?_⟩
      have h1 : min (1/2) (δ / (2 * (‖z - y‖ + 1))) ≤ δ / (2 * (‖z - y‖ + 1)) := min_le_right _ _
      calc min (1/2) (δ / (2 * (‖z - y‖ + 1))) * ‖z - y‖
          ≤ δ / (2 * (‖z - y‖ + 1)) * ‖z - y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (z - y)]
    have hw : (1 - s) • y + s • z = y + s • (z - y) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    obtain ⟨hyz, h2⟩ := conv_comb htheta hconv hy hz (by linarith : (0:ℝ) ≤ 1 - s) hs0.le (by ring)
    rw [hw] at hyz h2
    have hdist : dist (y + s • (z - y)) y < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
      exact hsd
    have h1 : theta y + ((⟪lam, y + s • (z - y) - y⟫_ℝ - ε * ‖y + s • (z - y) - y‖ : ℝ) : EReal)
        ≤ theta (y + s • (z - y)) := hball hdist
    rw [add_sub_cancel_left] at h1
    rw [coe_toReal_of_dom htheta hy, coe_toReal_of_dom htheta hyz, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs0.le] at h1
    have h3 : s * (⟪lam, z - y⟫_ℝ - ε * ‖z - y‖) ≤ s * ((theta z).toReal - (theta y).toReal) := by
      nlinarith
    exact le_of_mul_le_mul_left h3 hs0
  have : ⟪lam, z - y⟫_ℝ ≤ (theta z).toReal - (theta y).toReal := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h5 := key (ε / (‖z - y‖ + 1)) (div_pos hε (by positivity))
    have h4 : ε / (‖z - y‖ + 1) * ‖z - y‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (z - y)]
    linarith
  linarith

lemma lim_global {m : ℕ} {theta : E m → EReal} (htheta : ∀ y, theta y ≠ ⊥)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    {y lam : E m} (hlim : lam ∈ NonconvexSplitting.Shared.LimitingSubdiff theta y)
    {z : E m} (hz : z ∈ dom theta) :
    (theta y).toReal + ⟪lam, z - y⟫_ℝ ≤ (theta z).toReal := by
  obtain ⟨hy, ys, ls, hys, hth, hls, hreg⟩ := hlim
  have h1 : Tendsto (fun t => (theta (ys t)).toReal) atTop (𝓝 (theta y).toReal) :=
    (EReal.tendsto_toReal hy (htheta y)).comp hth
  have h2 : Tendsto (fun t => ⟪ls t, z - ys t⟫_ℝ) atTop (𝓝 ⟪lam, z - y⟫_ℝ) :=
    hls.inner (tendsto_const_nhds.sub hys)
  exact le_of_tendsto' (h1.add h2) (fun t => reg_global htheta hconv (hreg t) hz)

lemma strict_ball {n m : ℕ} {f : E n → E m} {A : E n →L[ℝ] E m} {xbar : E n}
    (hf : HasStrictFDerivAt f A xbar) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x x', dist x xbar < δ → dist x' xbar < δ →
      ‖f x - f x' - A (x - x')‖ ≤ η * ‖x - x'‖ := by
  have h0 := hf.isLittleO.def hη
  rw [nhds_prod_eq] at h0
  obtain ⟨pa, hpa, pb, hpb, h⟩ := Filter.eventually_prod_iff.mp h0
  obtain ⟨δ1, hδ1, h1⟩ := Metric.eventually_nhds_iff.mp hpa
  obtain ⟨δ2, hδ2, h2⟩ := Metric.eventually_nhds_iff.mp hpb
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x x' hx hx' => ?_⟩
  exact h (h1 (lt_of_lt_of_le hx (min_le_left _ _))) (h2 (lt_of_lt_of_le hx' (min_le_right _ _)))

lemma dirA {n m : ℕ} (theta : E m → EReal) (f : E n → E m) (xbar : E n)
    (htheta : ∀ y, theta y ≠ ⊥) (hdom : f xbar ∈ dom theta)
    (hstrict : HasStrictFDerivAt f (fderiv ℝ f xbar) xbar)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    (lam : E m) (hlam : lam ∈ NonconvexSplitting.Shared.LimitingSubdiff theta (f xbar)) :
    NonconvexSplitting.Shared.IsRegularSubgrad (fun x => theta (f x)) xbar
      ((fderiv ℝ f xbar).adjoint lam) := by
  refine ⟨ne_of_lt hdom, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hSD⟩ := strict_ball hstrict (η := ε / (‖lam‖ + 1)) (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun x hx => ?_⟩
  show theta (f xbar) + ((⟪(fderiv ℝ f xbar).adjoint lam, x - xbar⟫_ℝ - ε * ‖x - xbar‖ : ℝ) : EReal)
    ≤ theta (f x)
  by_cases hxD : f x ∈ dom theta
  · have hg := lim_global htheta hconv hlam hxD
    have h1 := hSD x xbar hx (by simpa using hδ)
    rw [coe_toReal_of_dom htheta hdom, coe_toReal_of_dom htheta hxD, ← EReal.coe_add,
      EReal.coe_le_coe_iff, ContinuousLinearMap.adjoint_inner_left]
    have e : ⟪lam, f x - f xbar⟫_ℝ = ⟪lam, fderiv ℝ f xbar (x - xbar)⟫_ℝ +
        ⟪lam, f x - f xbar - fderiv ℝ f xbar (x - xbar)⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hcs : -(‖lam‖ * ‖f x - f xbar - fderiv ℝ f xbar (x - xbar)‖) ≤
        ⟪lam, f x - f xbar - fderiv ℝ f xbar (x - xbar)⟫_ℝ := by
      have := abs_real_inner_le_norm lam (f x - f xbar - fderiv ℝ f xbar (x - xbar))
      rw [abs_le] at this; linarith [this.1]
    have h2 : ‖lam‖ * ‖f x - f xbar - fderiv ℝ f xbar (x - xbar)‖ ≤
        ‖lam‖ * (ε / (‖lam‖ + 1) * ‖x - xbar‖) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have h3' : ‖lam‖ * (ε / (‖lam‖ + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg lam]
    have h3 : ‖lam‖ * (ε / (‖lam‖ + 1) * ‖x - xbar‖) ≤ ε * ‖x - xbar‖ := by
      calc ‖lam‖ * (ε / (‖lam‖ + 1) * ‖x - xbar‖) = (‖lam‖ * (ε / (‖lam‖ + 1))) * ‖x - xbar‖ := by
            ring
        _ ≤ ε * ‖x - xbar‖ := mul_le_mul_of_nonneg_right h3' (norm_nonneg _)
    linarith
  · rw [show theta (f x) = ⊤ from not_lt_top_iff.mp hxD]; exact le_top

lemma dirB {n : ℕ} {g : E n → EReal} {xbar v : E n}
    (hv : NonconvexSplitting.Shared.IsRegularSubgrad g xbar v) :
    v ∈ NonconvexSplitting.Shared.LimitingSubdiff g xbar :=
  ⟨hv.1, fun _ => xbar, fun _ => v, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
    fun _ => hv⟩

lemma core_ineq {n m : ℕ} (theta : E m → EReal) (f : E n → E m) (A : E n →L[ℝ] E m)
    (xbar : E n) (htheta : ∀ y, theta y ≠ ⊥)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    (ell kappa L rho δs η ε M0 c : ℝ) (hell : 0 ≤ ell) (hkappa : 0 ≤ kappa) (hL : 0 ≤ L)
    (hc : c = M0 * kappa + ell)
    (hδs : 0 < δs) (hη : 0 < η) (hε : 0 < ε)
    (hSD : ∀ x x', dist x xbar < δs → dist x' xbar < δs →
      ‖f x - f x' - A (x - x')‖ ≤ η * ‖x - x'‖)
    (hLip : ∀ x x', dist x xbar < δs → dist x' xbar < δs → ‖f x - f x'‖ ≤ L * ‖x - x'‖)
    (hMS : ∀ x, dist x xbar < δs →
      Metric.infDist x (f ⁻¹' dom theta) ≤ kappa * Metric.infDist (f x) (dom theta))
    (hfc : ∀ x, dist x xbar < δs → dist (f x) (f xbar) < rho)
    (hlipθ : ∀ y, dist y (f xbar) < rho → y ∈ dom theta → ∀ y', dist y' (f xbar) < rho →
      y' ∈ dom theta → |(theta y).toReal - (theta y').toReal| ≤ ell * ‖y - y'‖)
    (hne : (f ⁻¹' dom theta).Nonempty)
    (xt vt : E n) (hxt : dist xt xbar < δs / 2) (hvt : ‖vt‖ + ε + ell * L ≤ M0)
    (hreg : NonconvexSplitting.Shared.IsRegularSubgrad (fun x => theta (f x)) xt vt)
    (u : E n) (z : E m) (hz : z ∈ dom theta) (hzρ : dist z (f xbar) < rho) :
    (theta (f xt)).toReal + ⟪vt, u⟫_ℝ - ε * ‖u‖ ≤
      (theta z).toReal + c * η * ‖u‖ + c * ‖f xt + A u - z‖ + M0 * ε := by
  have hytD : f xt ∈ dom theta := lt_top_iff_ne_top.mpr hreg.1
  have hytρ : dist (f xt) (f xbar) < rho := hfc xt (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hreg.2 ε hε)
  have hM0 : 0 ≤ M0 := by
    have := norm_nonneg vt; have := mul_nonneg hell hL; linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ‖u‖ + kappa * (η * ‖u‖ + ‖f xt + A u - z‖) + ε + 1 := ⟨_, rfl⟩
  have hκX : 0 ≤ kappa * (η * ‖u‖ + ‖f xt + A u - z‖) :=
    mul_nonneg hkappa (add_nonneg (mul_nonneg hη.le (norm_nonneg _)) (norm_nonneg _))
  have hBpos : 0 < B := by rw [hB]; have := norm_nonneg u; linarith
  have hR : 0 < min (δs / 2) r := lt_min (by linarith) hr
  obtain ⟨s, hs0, hs1, hsB⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * B < min (δs / 2) r := by
    refine ⟨min (1 / 2) (min (δs / 2) r / (2 * B)), lt_min (by norm_num) (div_pos hR (by linarith)),
      (min_le_left _ _).trans (by norm_num), ?_⟩
    calc min (1 / 2) (min (δs / 2) r / (2 * B)) * B ≤ min (δs / 2) r / (2 * B) * B :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hBpos.le
      _ = min (δs / 2) r / 2 := by field_simp
      _ < min (δs / 2) r := by linarith
  have hmin1 : min (δs / 2) r ≤ δs / 2 := min_le_left _ _
  have hmin2 : min (δs / 2) r ≤ r := min_le_right _ _
  obtain ⟨x, hx⟩ : ∃ x : E n, x = xt + s • u := ⟨_, rfl⟩
  obtain ⟨zs, hzs⟩ : ∃ zs : E m, zs = (1 - s) • f xt + s • z := ⟨_, rfl⟩
  obtain ⟨hzsD, hzsθ⟩ := conv_comb htheta hconv hytD hz (by linarith : (0:ℝ) ≤ 1 - s) hs0.le
    (by ring)
  rw [← hzs] at hzsD hzsθ
  have hzsρ : dist zs (f xbar) < rho := by
    have := (convex_ball (f xbar) rho) (Metric.mem_ball.mpr hytρ) (Metric.mem_ball.mpr hzρ)
      (by linarith : (0:ℝ) ≤ 1 - s) hs0.le (by ring)
    rw [← hzs] at this
    exact Metric.mem_ball.mp this
  have hxx : ‖x - xt‖ = s * ‖u‖ := by
    rw [hx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
  have hsu : s * ‖u‖ ≤ s * B := by
    apply mul_le_mul_of_nonneg_left _ hs0.le; rw [hB]; linarith
  have hxbar : dist x xbar < δs := by
    have := dist_triangle x xt xbar
    rw [dist_eq_norm x xt, hxx] at this
    linarith
  have hd_le : ‖f x - zs‖ ≤ s * (η * ‖u‖ + ‖f xt + A u - z‖) := by
    have e1 : f x - zs = (f x - f xt - A (x - xt)) + s • (f xt + A u - z) := by
      have : x - xt = s • u := by rw [hx]; abel
      rw [this, map_smul, hzs]; module
    rw [e1]
    calc ‖(f x - f xt - A (x - xt)) + s • (f xt + A u - z)‖
        ≤ ‖f x - f xt - A (x - xt)‖ + ‖s • (f xt + A u - z)‖ := norm_add_le _ _
      _ ≤ η * ‖x - xt‖ + s * ‖f xt + A u - z‖ := by
          refine add_le_add (hSD x xt hxbar (by linarith)) (le_of_eq ?_)
          rw [norm_smul, Real.norm_of_nonneg hs0.le]
      _ = s * (η * ‖u‖ + ‖f xt + A u - z‖) := by rw [hxx]; ring
  have hinf : Metric.infDist (f x) (dom theta) ≤ ‖f x - zs‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hzsD
  have hlt : Metric.infDist x (f ⁻¹' dom theta) < kappa * ‖f x - zs‖ + s * ε := by
    have h1 := hMS x hxbar
    have h2 : kappa * Metric.infDist (f x) (dom theta) ≤ kappa * ‖f x - zs‖ :=
      mul_le_mul_of_nonneg_left hinf hkappa
    have h3 : 0 < s * ε := mul_pos hs0 hε
    linarith
  obtain ⟨x', hx'D, hxx'⟩ := (Metric.infDist_lt_iff hne).mp hlt
  have hκd : kappa * ‖f x - zs‖ ≤ kappa * (s * (η * ‖u‖ + ‖f xt + A u - z‖)) :=
    mul_le_mul_of_nonneg_left hd_le hkappa
  have hn2 : ‖x' - x‖ < kappa * ‖f x - zs‖ + s * ε := by
    rw [← dist_eq_norm, dist_comm]; exact hxx'
  have hn1 : ‖x' - xt‖ ≤ ‖x' - x‖ + s * ‖u‖ := by
    rw [← hxx]; exact norm_sub_le_norm_sub_add_norm_sub x' x xt
  have hsBexp : s * B = s * ‖u‖ + kappa * (s * (η * ‖u‖ + ‖f xt + A u - z‖)) + s * ε + s := by
    rw [hB]; ring
  have hx't : ‖x' - xt‖ < min (δs / 2) r := by linarith
  have hx'r : dist x' xt < r := by rw [dist_eq_norm]; linarith
  have hx'bar : dist x' xbar < δs := by
    have := dist_triangle x' xt xbar
    rw [dist_eq_norm x' xt] at this
    linarith
  have hreg' : theta (f xt) + ((⟪vt, x' - xt⟫_ℝ - ε * ‖x' - xt‖ : ℝ) : EReal) ≤ theta (f x') :=
    hball hx'r
  have hfx'D : f x' ∈ dom theta := hx'D
  rw [coe_toReal_of_dom htheta hytD, coe_toReal_of_dom htheta hfx'D, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hreg'
  have hlip1 := hlipθ (f x') (hfc x' hx'bar) hfx'D zs hzsρ hzsD
  have hlip2 : (theta (f x')).toReal - (theta zs).toReal ≤ ell * ‖f x' - zs‖ :=
    (abs_le.mp hlip1).2
  have hfx' : ‖f x' - zs‖ ≤ L * ‖x' - x‖ + ‖f x - zs‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (f x') (f x) zs
    have h2 := hLip x' x hx'bar hxbar
    linarith
  have hlip3 : ell * ‖f x' - zs‖ ≤ ell * (L * ‖x' - x‖) + ell * ‖f x - zs‖ := by
    have := mul_le_mul_of_nonneg_left hfx' hell; linarith
  have hin : ⟪vt, x' - xt⟫_ℝ = s * ⟪vt, u⟫_ℝ + ⟪vt, x' - x⟫_ℝ := by
    rw [show x' - xt = s • u + (x' - x) by rw [hx]; abel, inner_add_right, real_inner_smul_right]
  have hcs : -(‖vt‖ * ‖x' - x‖) ≤ ⟪vt, x' - x⟫_ℝ := by
    have := abs_real_inner_le_norm vt (x' - x); rw [abs_le] at this; linarith [this.1]
  have hεn : ε * ‖x' - xt‖ ≤ ε * ‖x' - x‖ + ε * (s * ‖u‖) := by
    have := mul_le_mul_of_nonneg_left hn1 hε.le; linarith
  have hMa : (‖vt‖ + ε + ell * L) * ‖x' - x‖ ≤ M0 * (kappa * ‖f x - zs‖ + s * ε) :=
    mul_le_mul hvt hn2.le (norm_nonneg _) hM0
  have hM0κ : M0 * (kappa * ‖f x - zs‖) ≤ M0 * (kappa * (s * (η * ‖u‖ + ‖f xt + A u - z‖))) :=
    mul_le_mul_of_nonneg_left hκd hM0
  have hell_d : ell * ‖f x - zs‖ ≤ ell * (s * (η * ‖u‖ + ‖f xt + A u - z‖)) :=
    mul_le_mul_of_nonneg_left hd_le hell
  have key : s * ((theta (f xt)).toReal + ⟪vt, u⟫_ℝ - ε * ‖u‖) ≤
      s * ((theta z).toReal + c * η * ‖u‖ + c * ‖f xt + A u - z‖ + M0 * ε) := by
    rw [hc]
    linarith [hreg', hlip2, hzsθ, hin, hcs, hεn, hMa, hM0κ, hell_d, hlip3]
  exact le_of_mul_le_mul_left key hs0

lemma stepB {n m : ℕ} (theta : E m → EReal) (f : E n → E m) (xbar : E n)
    (htheta : ∀ y, theta y ≠ ⊥) (hdom : f xbar ∈ dom theta)
    (hstrict : HasStrictFDerivAt f (fderiv ℝ f xbar) xbar)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    (ell kappa rho : ℝ) (hell : 0 ≤ ell) (hkappa : 0 ≤ kappa) (hrho : 0 < rho)
    (hlipθ : ∀ y, dist y (f xbar) < rho → y ∈ dom theta → ∀ y', dist y' (f xbar) < rho →
      y' ∈ dom theta → |(theta y).toReal - (theta y').toReal| ≤ ell * ‖y - y'‖)
    (δU : ℝ) (hδU : 0 < δU)
    (hMS : ∀ x, dist x xbar < δU →
      Metric.infDist x (f ⁻¹' dom theta) ≤ kappa * Metric.infDist (f x) (dom theta))
    (v : E n) (hv : v ∈ NonconvexSplitting.Shared.LimitingSubdiff (fun x => theta (f x)) xbar)
    (L M0 c : ℝ) (hL : L = ‖fderiv ℝ f xbar‖ + 1) (hM0 : M0 = ‖v‖ + 2 + ell * L)
    (hc : c = M0 * kappa + ell)
    (u : E n) (z : E m) (hz : z ∈ dom theta) (hzρ : dist z (f xbar) < rho) :
    (theta (f xbar)).toReal + ⟪v, u⟫_ℝ ≤
      (theta z).toReal + c * ‖f xbar + fderiv ℝ f xbar u - z‖ := by
  obtain ⟨_, xs, vs, hxs, _, hvs, hreg⟩ := hv
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hM00 : 0 ≤ M0 := by
    rw [hM0]; have := norm_nonneg v; have := mul_nonneg hell hL0; linarith
  have hc0 : 0 ≤ c := by rw [hc]; have := mul_nonneg hM00 hkappa; linarith
  obtain ⟨δ1, hδ1, hSD1⟩ := strict_ball hstrict one_pos
  have hLip : ∀ x x', dist x xbar < δ1 → dist x' xbar < δ1 → ‖f x - f x'‖ ≤ L * ‖x - x'‖ := by
    intro x x' hx hx'
    have h := hSD1 x x' hx hx'
    have h2 : ‖fderiv ℝ f xbar (x - x')‖ ≤ ‖fderiv ℝ f xbar‖ * ‖x - x'‖ :=
      (fderiv ℝ f xbar).le_opNorm _
    have h3 : ‖f x - f x'‖ ≤ ‖f x - f x' - fderiv ℝ f xbar (x - x')‖ +
        ‖fderiv ℝ f xbar (x - x')‖ := by
      have := norm_add_le (f x - f x' - fderiv ℝ f xbar (x - x')) (fderiv ℝ f xbar (x - x'))
      rwa [sub_add_cancel] at this
    rw [hL]; linarith
  have hcont := hstrict.continuousAt
  obtain ⟨δc, hδc, hfc⟩ := Metric.continuousAt_iff.mp hcont rho hrho
  have hne : (f ⁻¹' dom theta).Nonempty := ⟨xbar, hdom⟩
  apply le_of_forall_pos_le_add
  intro ε0 hε0
  have hK : 0 < c + c * ‖u‖ + M0 + 2 * ‖u‖ + ell + 1 := by
    have := norm_nonneg u; have := mul_nonneg hc0 (norm_nonneg u); linarith
  obtain ⟨τ, hτ0, hτ1, hτK⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      τ * (c + c * ‖u‖ + M0 + 2 * ‖u‖ + ell + 1) ≤ ε0 := by
    refine ⟨min 1 (ε0 / (c + c * ‖u‖ + M0 + 2 * ‖u‖ + ell + 1)),
      lt_min one_pos (div_pos hε0 hK), min_le_left _ _, ?_⟩
    calc min 1 (ε0 / (c + c * ‖u‖ + M0 + 2 * ‖u‖ + ell + 1)) *
          (c + c * ‖u‖ + M0 + 2 * ‖u‖ + ell + 1)
        ≤ ε0 / (c + c * ‖u‖ + M0 + 2 * ‖u‖ + ell + 1) *
          (c + c * ‖u‖ + M0 + 2 * ‖u‖ + ell + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = ε0 := div_mul_cancel₀ _ hK.ne'
  obtain ⟨δη, hδη, hSDη⟩ := strict_ball hstrict hτ0
  obtain ⟨δs, hδs0, hδs1, hδs2, hδs3, hδs4⟩ :
      ∃ δs : ℝ, 0 < δs ∧ δs ≤ δ1 ∧ δs ≤ δη ∧ δs ≤ δU ∧ δs ≤ δc :=
    ⟨min (min δ1 δη) (min δU δc), lt_min (lt_min hδ1 hδη) (lt_min hδU hδc),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hyt : Tendsto (fun t => f (xs t)) atTop (𝓝 (f xbar)) := hcont.tendsto.comp hxs
  have ev1 : ∀ᶠ t in atTop, dist (xs t) xbar < δs / 2 :=
    (Metric.tendsto_nhds.mp hxs) _ (by linarith)
  have ev2 : ∀ᶠ t in atTop, dist (vs t) v < τ := (Metric.tendsto_nhds.mp hvs) _ hτ0
  have ev3 : ∀ᶠ t in atTop, dist (f (xs t)) (f xbar) < min rho τ :=
    (Metric.tendsto_nhds.mp hyt) _ (lt_min hrho hτ0)
  obtain ⟨t, ht1, ht2, ht3⟩ := (ev1.and (ev2.and ev3)).exists
  have hvt : ‖vs t‖ + τ + ell * L ≤ M0 := by
    have h1 := norm_sub_norm_le (vs t) v
    rw [dist_eq_norm] at ht2
    rw [hM0]; linarith
  have hcore := core_ineq theta f (fderiv ℝ f xbar) xbar htheta hconv ell kappa L rho δs τ τ M0 c
    hell hkappa hL0 hc hδs0 hτ0 hτ0
    (fun x x' hx hx' => hSDη x x' (lt_of_lt_of_le hx hδs2) (lt_of_lt_of_le hx' hδs2))
    (fun x x' hx hx' => hLip x x' (lt_of_lt_of_le hx hδs1) (lt_of_lt_of_le hx' hδs1))
    (fun x hx => hMS x (lt_of_lt_of_le hx hδs3))
    (fun x hx => hfc (lt_of_lt_of_le hx hδs4))
    hlipθ hne (xs t) (vs t) ht1 hvt (hreg t) u z hz hzρ
  have hytD : f (xs t) ∈ dom theta := lt_top_iff_ne_top.mpr (hreg t).1
  have ht3a : dist (f (xs t)) (f xbar) < rho := lt_of_lt_of_le ht3 (min_le_left _ _)
  have ht3b : dist (f (xs t)) (f xbar) < τ := lt_of_lt_of_le ht3 (min_le_right _ _)
  have hl1 := hlipθ (f xbar) (by simpa using hrho) hdom (f (xs t)) ht3a hytD
  have hl2 : ‖f xbar - f (xs t)‖ < τ := by rw [← dist_eq_norm, dist_comm]; exact ht3b
  have hl3 : (theta (f xbar)).toReal - (theta (f (xs t))).toReal ≤ ell * τ := by
    have h1 := (abs_le.mp hl1).2
    have h2 : ell * ‖f xbar - f (xs t)‖ ≤ ell * τ := mul_le_mul_of_nonneg_left hl2.le hell
    linarith
  have hin : ⟪v, u⟫_ℝ - ⟪vs t, u⟫_ℝ ≤ τ * ‖u‖ := by
    rw [← inner_sub_left]
    have h := real_inner_le_norm (v - vs t) u
    have h2 : ‖v - vs t‖ < τ := by rw [← dist_eq_norm, dist_comm]; exact ht2
    have h3 : ‖v - vs t‖ * ‖u‖ ≤ τ * ‖u‖ := mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)
    linarith
  have hnorm : ‖f (xs t) + fderiv ℝ f xbar u - z‖ ≤ ‖f xbar + fderiv ℝ f xbar u - z‖ + τ := by
    have e : f (xs t) + fderiv ℝ f xbar u - z =
        (f xbar + fderiv ℝ f xbar u - z) + (f (xs t) - f xbar) := by abel
    rw [e]
    have h2 : ‖f (xs t) - f xbar‖ < τ := by rw [← dist_eq_norm]; exact ht3b
    linarith [norm_add_le (f xbar + fderiv ℝ f xbar u - z) (f (xs t) - f xbar)]
  have hcn : c * ‖f (xs t) + fderiv ℝ f xbar u - z‖ ≤
      c * ‖f xbar + fderiv ℝ f xbar u - z‖ + c * τ := by
    have := mul_le_mul_of_nonneg_left hnorm hc0; linarith
  linarith [hcore, hl3, hin, hcn, hτK]

lemma sepC {n m : ℕ} (theta : E m → EReal) (A : E n →L[ℝ] E m) (ybar : E m)
    (htheta : ∀ y, theta y ≠ ⊥) (hdom : ybar ∈ dom theta)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    (rho c : ℝ) (hrho : 0 < rho) (hc : 0 ≤ c) (v : E n)
    (hB : ∀ u z, z ∈ dom theta → dist z ybar < rho →
      (theta ybar).toReal + ⟪v, u⟫_ℝ ≤ (theta z).toReal + c * ‖ybar + A u - z‖) :
    ∃ lam : E m, A.adjoint lam = v ∧ ∀ z, z ∈ dom theta → dist z ybar < rho →
      (theta ybar).toReal + ⟪lam, z - ybar⟫_ℝ ≤ (theta z).toReal := by
  let S1 : Set (E m × ℝ) := {p | theta p.1 ≤ (p.2 : EReal)} ∩ {p | dist p.1 ybar < rho}
  let K : Set (E m × ℝ) := {q | c * ‖q.1‖ < q.2}
  let G : Set (E m × ℝ) :=
    Set.range (fun u : E n => (ybar + A u, (theta ybar).toReal + ⟪v, u⟫_ℝ))
  have hS1 : Convex ℝ S1 := by
    refine hconv.inter ?_
    intro p hp q hq a b ha hb hab
    have := (convex_ball ybar rho) (Metric.mem_ball.mpr hp) (Metric.mem_ball.mpr hq) ha hb hab
    exact Metric.mem_ball.mp this
  have hKc : Convex ℝ K := by
    intro p hp q hq a b ha hb hab
    have hp' : c * ‖p.1‖ < p.2 := hp
    have hq' : c * ‖q.1‖ < q.2 := hq
    show c * ‖a • p.1 + b • q.1‖ < a * p.2 + b * q.2
    have h1 : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
      calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
        _ = a * ‖p.1‖ + b * ‖q.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h2 : c * ‖a • p.1 + b • q.1‖ ≤ a * (c * ‖p.1‖) + b * (c * ‖q.1‖) := by
      have := mul_le_mul_of_nonneg_left h1 hc; linarith
    have h3 : a * (c * ‖p.1‖) + b * (c * ‖q.1‖) < a * p.2 + b * q.2 := by
      rcases ha.eq_or_lt with ha0 | ha0
      · have hb1 : b = 1 := by rw [← ha0] at hab; linarith
        rw [← ha0, hb1]; simp only [zero_mul, zero_add, one_mul]; exact hq'
      · have := mul_lt_mul_of_pos_left hp' ha0
        have := mul_le_mul_of_nonneg_left hq'.le hb
        linarith
    linarith
  have hKo : IsOpen K :=
    isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_fst)) continuous_snd
  have hOc : Convex ℝ (S1 + K) := hS1.add hKc
  have hOo : IsOpen (S1 + K) := hKo.add_left
  have hGc : Convex ℝ G := by
    rintro p ⟨u1, rfl⟩ q ⟨u2, rfl⟩ a b ha hb hab
    refine ⟨a • u1 + b • u2, ?_⟩
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [map_add, map_smul, inner_add_right, real_inner_smul_right, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by module, by ring⟩
  have hdisj : Disjoint (S1 + K) G := by
    rw [Set.disjoint_left]
    rintro p ⟨e, ⟨he1, he2⟩, k, hk, rfl⟩ ⟨u, hu⟩
    have h1 : ybar + A u = e.1 + k.1 := congrArg Prod.fst hu
    have h2 : (theta ybar).toReal + ⟪v, u⟫_ℝ = e.2 + k.2 := congrArg Prod.snd hu
    have he1' : theta e.1 ≤ (e.2 : EReal) := he1
    have he2' : dist e.1 ybar < rho := he2
    have heD : e.1 ∈ dom theta := lt_of_le_of_lt he1' (EReal.coe_lt_top _)
    have hB' := hB u e.1 heD he2'
    have hk1 : ybar + A u - e.1 = k.1 := by rw [h1]; abel
    rw [hk1] at hB'
    have hθe : (theta e.1).toReal ≤ e.2 := by
      have := EReal.toReal_le_toReal he1' (htheta _) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at this
    have hk' : c * ‖k.1‖ < k.2 := hk
    linarith
  obtain ⟨F, u0, hFO, hFG⟩ := geometric_hahn_banach_open hOc hOo hGc hdisj
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = F ((0 : E m), (1 : ℝ)) := ⟨_, rfl⟩
  have hF : ∀ (y : E m) (r : ℝ), F (y, r) = F (y, 0) + r * α := by
    intro y r
    have e : ((y, r) : E m × ℝ) = (y, 0) + r • ((0 : E m), (1 : ℝ)) := by
      simp [Prod.smul_mk]
    rw [e, map_add, map_smul, smul_eq_mul, hα]
  let μ' : StrongDual ℝ (E m) := F.comp (ContinuousLinearMap.inl ℝ (E m) ℝ)
  let μ : E m := (InnerProductSpace.toDual ℝ (E m)).symm μ'
  have hμ : ∀ y, ⟪μ, y⟫_ℝ = F (y, 0) := fun y => by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hmemO : ∀ z, z ∈ dom theta → dist z ybar < rho → ∀ s : ℝ, 0 < s →
      (z, (theta z).toReal + s) ∈ S1 + K := by
    intro z hz hzρ s hs
    refine ⟨(z, (theta z).toReal), ⟨?_, hzρ⟩, ((0 : E m), s), ?_, ?_⟩
    · show theta z ≤ (((theta z).toReal : ℝ) : EReal)
      exact le_of_eq (coe_toReal_of_dom htheta hz)
    · show c * ‖(0 : E m)‖ < s
      simpa using hs
    · simp
  have hmemG : ∀ u, (ybar + A u, (theta ybar).toReal + ⟪v, u⟫_ℝ) ∈ G := fun u => ⟨u, rfl⟩
  have hG0 : u0 ≤ F (ybar, (theta ybar).toReal) := by
    have h := hFG _ (hmemG 0)
    simp only [map_zero, add_zero, inner_zero_right] at h
    exact h
  have hO1 := hFO _ (hmemO ybar hdom (by simpa using hrho) 1 one_pos)
  rw [hF] at hO1
  have hG0' := hG0
  rw [hF] at hG0'
  have hαneg : α < 0 := by linarith
  have hαne : α ≠ 0 := hαneg.ne
  have hGlin : ∀ w, F (ybar + A w, (theta ybar).toReal + ⟪v, w⟫_ℝ) =
      F (ybar, (theta ybar).toReal) + F (A w, ⟪v, w⟫_ℝ) := by
    intro w
    rw [← map_add, Prod.mk_add_mk]
  have hGsmul : ∀ (τ : ℝ) w, F (A (τ • w), ⟪v, τ • w⟫_ℝ) = τ * F (A w, ⟪v, w⟫_ℝ) := by
    intro τ w
    have e : ((A (τ • w), ⟪v, τ • w⟫_ℝ) : E m × ℝ) = τ • (A w, ⟪v, w⟫_ℝ) := by
      rw [map_smul, real_inner_smul_right, Prod.smul_mk, smul_eq_mul]
    rw [e, map_smul, smul_eq_mul]
  have hβ : ∀ u, F (A u, ⟪v, u⟫_ℝ) = 0 := by
    intro u
    by_contra hne
    have h2 := hFG _ (hmemG ((α / F (A u, ⟪v, u⟫_ℝ)) • u))
    rw [hGlin, hGsmul, div_mul_cancel₀ _ hne] at h2
    linarith [hF ybar (theta ybar).toReal]
  refine ⟨(-α)⁻¹ • μ, ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left, hμ]
    have h1 := hβ w
    rw [hF] at h1
    rw [show F (A w, 0) = -(⟪v, w⟫_ℝ * α) by linarith, inv_mul_eq_div,
      div_eq_iff (neg_ne_zero.mpr hαne)]
    ring
  · intro z hz hzρ
    have key : F (z, 0) - F (ybar, 0) + ((theta z).toReal - (theta ybar).toReal) * α ≤ 0 := by
      by_contra hpos
      replace hpos := not_le.mp hpos
      have h1 := hFO _ (hmemO z hz hzρ
        ((F (z, 0) - F (ybar, 0) + ((theta z).toReal - (theta ybar).toReal) * α) / (-α))
        (div_pos hpos (neg_pos.mpr hαneg)))
      rw [hF] at h1
      have e : ((F (z, 0) - F (ybar, 0) + ((theta z).toReal - (theta ybar).toReal) * α) / (-α))
          * α = -(F (z, 0) - F (ybar, 0) + ((theta z).toReal - (theta ybar).toReal) * α) := by
        rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hαne)]; ring
      linarith
    have hsub : ⟪(-α)⁻¹ • μ, z - ybar⟫_ℝ = (-α)⁻¹ * (F (z, 0) - F (ybar, 0)) := by
      rw [real_inner_smul_left, hμ,
        show ((z - ybar, (0:ℝ)) : E m × ℝ) = (z, 0) - (ybar, 0) by simp, map_sub]
    rw [hsub]
    have hpos : 0 < -α := neg_pos.mpr hαneg
    have : (-α)⁻¹ * (F (z, 0) - F (ybar, 0)) ≤ (theta z).toReal - (theta ybar).toReal := by
      rw [inv_mul_le_iff₀ hpos]; linarith
    linarith

end Fb20

open Fb20 in
theorem solution {n m : ℕ} (theta : E m → EReal) (f : E n → E m)
    (xbar : E n) (htheta : ∀ y, theta y ≠ ⊥) (hdom : f xbar ∈ dom theta)
    (hstrict : HasStrictFDerivAt f (fderiv ℝ f xbar) xbar)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    (hlsc : ∀ᶠ y in 𝓝 (f xbar), LowerSemicontinuousAt theta y)
    (ell kappa : ℝ) (hlip : LipschitzRelativeAt theta (f xbar) ell)
    (hmsqc : MSQC theta f xbar kappa) :
    NonconvexSplitting.Shared.LimitingSubdiff (fun x => theta (f x)) xbar =
      {v | NonconvexSplitting.Shared.IsRegularSubgrad (fun x => theta (f x)) xbar v} ∧
    {v | NonconvexSplitting.Shared.IsRegularSubgrad (fun x => theta (f x)) xbar v} =
      (fderiv ℝ f xbar).adjoint ''
        NonconvexSplitting.Shared.LimitingSubdiff theta (f xbar) := by
  have hTR : (fderiv ℝ f xbar).adjoint '' NonconvexSplitting.Shared.LimitingSubdiff theta (f xbar)
      ⊆ {v | NonconvexSplitting.Shared.IsRegularSubgrad (fun x => theta (f x)) xbar v} := by
    rintro _ ⟨lam, hlam, rfl⟩
    exact dirA theta f xbar htheta hdom hstrict hconv lam hlam
  have hRL : {v | NonconvexSplitting.Shared.IsRegularSubgrad (fun x => theta (f x)) xbar v} ⊆
      NonconvexSplitting.Shared.LimitingSubdiff (fun x => theta (f x)) xbar :=
    fun v hv => dirB hv
  have hLT : NonconvexSplitting.Shared.LimitingSubdiff (fun x => theta (f x)) xbar ⊆
      (fderiv ℝ f xbar).adjoint '' NonconvexSplitting.Shared.LimitingSubdiff theta (f xbar) := by
    intro v hv
    obtain ⟨hell, U, hU, hUlip⟩ := hlip
    obtain ⟨rho, hrho, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨hkappa, V, hV, hVms⟩ := hmsqc
    obtain ⟨δU, hδU, hballV⟩ := Metric.mem_nhds_iff.mp hV
    have hlipθ : ∀ y, dist y (f xbar) < rho → y ∈ dom theta → ∀ y', dist y' (f xbar) < rho →
        y' ∈ dom theta → |(theta y).toReal - (theta y').toReal| ≤ ell * ‖y - y'‖ :=
      fun y hy hyD y' hy' hy'D => hUlip y (hball hy) hyD y' (hball hy') hy'D
    have hMS : ∀ x, dist x xbar < δU →
        Metric.infDist x (f ⁻¹' dom theta) ≤ kappa * Metric.infDist (f x) (dom theta) :=
      fun x hx => hVms x (hballV hx)
    have hL0 : (0 : ℝ) ≤ ‖fderiv ℝ f xbar‖ + 1 := by positivity
    have hM0 : (0 : ℝ) ≤ ‖v‖ + 2 + ell * (‖fderiv ℝ f xbar‖ + 1) := by
      have := norm_nonneg v; have := mul_nonneg hell hL0; linarith
    have hc : (0 : ℝ) ≤ (‖v‖ + 2 + ell * (‖fderiv ℝ f xbar‖ + 1)) * kappa + ell := by
      have := mul_nonneg hM0 hkappa; linarith
    have hB := stepB theta f xbar htheta hdom hstrict hconv ell kappa rho hell hkappa hrho hlipθ
      δU hδU hMS v hv _ _ _ rfl rfl rfl
    obtain ⟨lam, hadj, hsub⟩ := sepC theta (fderiv ℝ f xbar) (f xbar) htheta hdom hconv rho _
      hrho hc v hB
    refine ⟨lam, ?_, hadj⟩
    have hreg : NonconvexSplitting.Shared.IsRegularSubgrad theta (f xbar) lam := by
      refine ⟨ne_of_lt hdom, fun ε hε => ?_⟩
      filter_upwards [Metric.ball_mem_nhds (f xbar) hrho] with z hz
      by_cases hzD : z ∈ dom theta
      · have h := hsub z hzD hz
        rw [coe_toReal_of_dom htheta hdom, coe_toReal_of_dom htheta hzD, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        have : 0 ≤ ε * ‖z - f xbar‖ := mul_nonneg hε.le (norm_nonneg _)
        linarith
      · rw [show theta z = ⊤ from not_lt_top_iff.mp hzD]; exact le_top
    exact dirB hreg
  exact ⟨Set.Subset.antisymm (hLT.trans hTR) hRL, Set.Subset.antisymm (hRL.trans hLT) hTR⟩
