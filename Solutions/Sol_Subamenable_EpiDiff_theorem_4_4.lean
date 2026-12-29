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
theorem Fb20.thm36 {n m : ℕ} (theta : E m → EReal) (f : E n → E m)
    (xbar : E n) (htheta : ∀ y, theta y ≠ ⊥) (hdom : f xbar ∈ dom theta)
    (hstrict : HasStrictFDerivAt f (fderiv ℝ f xbar) xbar)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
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

namespace Fb20

/-! ## PWLQ pieces -/

noncomputable def qp {m : ℕ} (R : PWLQRep m) (i : Fin R.s) (y : E m) : ℝ :=
  (1 / 2 : ℝ) * ⟪R.A i y, y⟫_ℝ + ⟪R.a i, y⟫_ℝ + R.alpha i

lemma qp_expand {m : ℕ} (R : PWLQRep m) (i : Fin R.s) (hsa : IsSelfAdjoint (R.A i))
    (b d : E m) (s : ℝ) :
    qp R i (b + s • d) = qp R i b + s * ⟪R.A i b + R.a i, d⟫_ℝ +
      s ^ 2 / 2 * ⟪R.A i d, d⟫_ℝ := by
  have hsym : ⟪R.A i d, b⟫_ℝ = ⟪R.A i b, d⟫_ℝ := by
    have := hsa.isSymmetric d b
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, real_inner_comm]
  simp only [qp, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [hsym]; ring

lemma poly_closed {m : ℕ} {C : Set (E m)} (h : IsPolyhedral C) : IsClosed C := by
  obtain ⟨k, c, b, rfl⟩ := h
  have : {y : E m | ∀ j, ⟪c j, y⟫_ℝ ≤ b j} = ⋂ j, {y | ⟪c j, y⟫_ℝ ≤ b j} := by ext; simp
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (continuous_const.inner continuous_id) continuous_const

lemma theta_qp {m : ℕ} {theta : E m → EReal} {R : PWLQRep m} (hR : IsPWLQRep theta R)
    {i : Fin R.s} {y : E m} (hy : y ∈ R.Omega i) : (theta y).toReal = qp R i y := by
  rw [hR.2.2.2 i y hy, EReal.toReal_coe]; rfl

lemma omega_dom {m : ℕ} {theta : E m → EReal} {R : PWLQRep m} (hR : IsPWLQRep theta R)
    {i : Fin R.s} {y : E m} (hy : y ∈ R.Omega i) : y ∈ dom theta := by
  rw [hR.2.2.1]; exact Set.mem_iUnion.mpr ⟨i, hy⟩

lemma piece_step {m : ℕ} {theta : E m → EReal} (htheta : ∀ y, theta y ≠ ⊥)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    {R : PWLQRep m} (hR : IsPWLQRep theta R) {b y : E m} (hb : b ∈ dom theta)
    (hy : y ∈ dom theta) {j : Fin R.s} (hbj : b ∈ R.Omega j) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hpj : (1 - s) • b + s • y ∈ R.Omega j) :
    ⟪R.A j b + R.a j, y - b⟫_ℝ ≤ (theta y).toReal - (theta b).toReal +
      s / 2 * |⟪R.A j (y - b), y - b⟫_ℝ| := by
  have e : (1 - s) • b + s • y = b + s • (y - b) := by module
  have hq1 : (theta ((1 - s) • b + s • y)).toReal = qp R j (b + s • (y - b)) := by
    rw [theta_qp hR hpj, e]
  have hq0 : (theta b).toReal = qp R j b := theta_qp hR hbj
  have hc := (conv_comb (a := 1 - s) (b := s) htheta hconv hb hy (by linarith) hs0.le
    (by ring)).2
  rw [hq1, hq0, qp_expand R j (hR.2.1 j)] at hc
  rw [hq0]
  have habs : -|⟪R.A j (y - b), y - b⟫_ℝ| ≤ ⟪R.A j (y - b), y - b⟫_ℝ := neg_abs_le _
  have key : s * ⟪R.A j b + R.a j, y - b⟫_ℝ ≤
      s * ((theta y).toReal - qp R j b + s / 2 * |⟪R.A j (y - b), y - b⟫_ℝ|) := by
    nlinarith
  exact le_of_mul_le_mul_left key hs0

lemma piece_lb {m : ℕ} {theta : E m → EReal} (htheta : ∀ y, theta y ≠ ⊥)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    {R : PWLQRep m} (hR : IsPWLQRep theta R) {b y : E m} (hb : b ∈ dom theta)
    (hy : y ∈ dom theta) :
    ∃ j, b ∈ R.Omega j ∧ ⟪R.A j b + R.a j, y - b⟫_ℝ ≤ (theta y).toReal - (theta b).toReal := by
  have hsk0 : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 2) := fun k => by positivity
  have hsk1 : ∀ k : ℕ, 1 / ((k:ℝ) + 2) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
  have hp : ∀ k : ℕ, ∃ j, (1 - 1 / ((k:ℝ) + 2)) • b + (1 / ((k:ℝ) + 2)) • y ∈ R.Omega j := by
    intro k
    have hmem := (conv_comb (a := 1 - 1 / ((k:ℝ) + 2)) (b := 1 / ((k:ℝ) + 2)) htheta hconv hb hy
      (by linarith [hsk1 k]) (hsk0 k).le (by ring)).1
    rw [hR.2.2.1] at hmem
    exact Set.mem_iUnion.mp hmem
  choose idx hidx using hp
  obtain ⟨j, hj⟩ := Finite.exists_infinite_fiber idx
  have hinf : Set.Infinite {k | idx k = j} := Set.infinite_coe_iff.mp hj
  have hfreq : ∃ᶠ k in atTop, idx k = j := Nat.frequently_atTop_iff_infinite.mpr hinf
  have hs : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k:ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine (h1.inv_tendsto_atTop).congr ?_
    intro k; simp
  have htend : Tendsto (fun k : ℕ => (1 - 1 / ((k:ℝ) + 2)) • b + (1 / ((k:ℝ) + 2)) • y)
      atTop (𝓝 b) := by
    have := (((tendsto_const_nhds (x := (1:ℝ))).sub hs).smul (tendsto_const_nhds (x := b))).add
      (hs.smul (tendsto_const_nhds (x := y)))
    simpa using this
  have hbj : b ∈ R.Omega j :=
    (poly_closed (hR.1 j)).mem_of_frequently_of_tendsto
      (hfreq.mono fun k hk => hk ▸ hidx k) htend
  refine ⟨j, hbj, ?_⟩
  apply le_of_forall_pos_lt_add
  intro ε hε
  set K := |⟪R.A j (y - b), y - b⟫_ℝ|
  have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k:ℝ) + 2) * K < ε := by
    have : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 2) * K) atTop (𝓝 (0 * K)) := hs.mul_const K
    rw [zero_mul] at this
    exact (this.eventually (gt_mem_nhds hε))
  obtain ⟨k, hk, hk2⟩ := (hfreq.and_eventually hev).exists
  have := piece_step htheta hconv hR hb hy hbj (hsk0 k) (hsk1 k) (hk ▸ hidx k)
  have hK : 0 ≤ K := abs_nonneg _
  have : 1 / ((k:ℝ) + 2) / 2 * K ≤ 1 / ((k:ℝ) + 2) * K := by
    have := hsk0 k; nlinarith
  linarith

lemma pwlq_lip {m : ℕ} {theta : E m → EReal} (htheta : ∀ y, theta y ≠ ⊥)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    {R : PWLQRep m} (hR : IsPWLQRep theta R) (ybar : E m) :
    ∃ ell : ℝ, 0 ≤ ell ∧ ∀ y, dist y ybar < 1 → y ∈ dom theta → ∀ z, dist z ybar < 1 →
      z ∈ dom theta → |(theta y).toReal - (theta z).toReal| ≤ ell * ‖y - z‖ := by
  obtain ⟨ell, hell⟩ : ∃ ell : ℝ, ell = ∑ j, (‖R.A j‖ * (‖ybar‖ + 1) + ‖R.a j‖) := ⟨_, rfl⟩
  have hell0 : 0 ≤ ell := by rw [hell]; exact Finset.sum_nonneg (fun j _ => by positivity)
  have one_side : ∀ y, dist y ybar < 1 → y ∈ dom theta → ∀ z, dist z ybar < 1 →
      z ∈ dom theta → (theta z).toReal - (theta y).toReal ≤ ell * ‖y - z‖ := by
    intro y _ hyD z hz hzD
    obtain ⟨j, -, hj⟩ := piece_lb htheta hconv hR hzD hyD
    have h1 : -(‖R.A j z + R.a j‖ * ‖y - z‖) ≤ ⟪R.A j z + R.a j, y - z⟫_ℝ := by
      have := abs_real_inner_le_norm (R.A j z + R.a j) (y - z)
      rw [abs_le] at this; linarith [this.1]
    have h2 : ‖R.A j z + R.a j‖ ≤ ‖R.A j‖ * (‖ybar‖ + 1) + ‖R.a j‖ := by
      have hz' : ‖z‖ ≤ ‖ybar‖ + 1 := by
        have := norm_sub_norm_le z ybar
        rw [dist_eq_norm] at hz; linarith
      have h3 := (R.A j).le_opNorm z
      have h4 : ‖R.A j‖ * ‖z‖ ≤ ‖R.A j‖ * (‖ybar‖ + 1) :=
        mul_le_mul_of_nonneg_left hz' (norm_nonneg _)
      linarith [norm_add_le (R.A j z) (R.a j)]
    have h3 : ‖R.A j‖ * (‖ybar‖ + 1) + ‖R.a j‖ ≤ ell := by
      rw [hell]
      exact Finset.single_le_sum (f := fun j => ‖R.A j‖ * (‖ybar‖ + 1) + ‖R.a j‖)
        (fun j _ => by positivity) (Finset.mem_univ j)
    have h4 : ‖R.A j z + R.a j‖ * ‖y - z‖ ≤ ell * ‖y - z‖ :=
      mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg _)
    linarith
  refine ⟨ell, hell0, fun y hy hyD z hz hzD => abs_le.mpr ⟨?_, ?_⟩⟩
  · have := one_side y hy hyD z hz hzD; linarith
  · have := one_side z hz hzD y hy hyD; rw [norm_sub_rev] at this; linarith

/-! ## Smoothness of `f` -/

lemma twice_strict {n m : ℕ} {f : E n → E m} {xbar : E n} (hf : TwiceDiffAt f xbar) :
    HasStrictFDerivAt f (fderiv ℝ f xbar) xbar :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (hf.1.mono fun _ hy => hy.hasFDerivAt)
    hf.2.continuousAt

lemma taylor2 {n m : ℕ} {f : E n → E m} {xbar : E n} (hf : TwiceDiffAt f xbar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0, ∀ x, dist x xbar < δ →
      ‖f x - f xbar - fderiv ℝ f xbar (x - xbar)‖ ≤ C * ‖x - xbar‖ ^ 2 := by
  obtain ⟨hdiff, hdd⟩ := hf
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdd.hasFDerivAt)
  have h1 := ho.def one_pos
  rw [← map_add_left_nhds_zero xbar, Filter.eventually_map] at hdiff
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and hdiff)
  set B := fderiv ℝ (fderiv ℝ f) xbar
  refine ⟨‖B‖ + 1, by positivity, δ, hδ, fun x hx => ?_⟩
  have hxr : ‖x - xbar‖ < δ := by rw [← dist_eq_norm]; exact hx
  set r := ‖x - xbar‖ with hr
  have hyδ : ∀ y ∈ Metric.closedBall xbar r, dist (y - xbar) 0 < δ := by
    intro y hy
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hxr
  have hderiv : ∀ y ∈ Metric.closedBall xbar r,
      HasFDerivWithinAt (fun y => f y - fderiv ℝ f xbar y)
        (fderiv ℝ f y - fderiv ℝ f xbar) (Metric.closedBall xbar r) y := by
    intro y hy
    have h2 : DifferentiableAt ℝ f (xbar + (y - xbar)) := (hball (hyδ y hy)).2
    rw [add_sub_cancel] at h2
    exact (h2.hasFDerivAt.sub (fderiv ℝ f xbar).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall xbar r,
      ‖fderiv ℝ f y - fderiv ℝ f xbar‖ ≤ (‖B‖ + 1) * r := by
    intro y hy
    have hyr : ‖y - xbar‖ ≤ r := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hy
    have h : ‖fderiv ℝ f (xbar + (y - xbar)) - fderiv ℝ f xbar - B (y - xbar)‖ ≤
        1 * ‖y - xbar‖ := (hball (hyδ y hy)).1
    rw [add_sub_cancel] at h
    have hB : ‖B (y - xbar)‖ ≤ ‖B‖ * ‖y - xbar‖ := B.le_opNorm _
    have h3 : ‖fderiv ℝ f y - fderiv ℝ f xbar‖ ≤
        ‖fderiv ℝ f y - fderiv ℝ f xbar - B (y - xbar)‖ + ‖B (y - xbar)‖ := by
      have := norm_add_le (fderiv ℝ f y - fderiv ℝ f xbar - B (y - xbar)) (B (y - xbar))
      rwa [sub_add_cancel] at this
    have h4 : ‖B‖ * ‖y - xbar‖ ≤ ‖B‖ * r := mul_le_mul_of_nonneg_left hyr (norm_nonneg B)
    nlinarith
  have hmv := (convex_closedBall xbar r).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv
    hbound (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.mpr (le_of_eq (dist_eq_norm _ _)))
  have e : f x - fderiv ℝ f xbar x - (f xbar - fderiv ℝ f xbar xbar) =
      f x - f xbar - fderiv ℝ f xbar (x - xbar) := by
    rw [map_sub]; abel
  rw [e] at hmv
  calc _ ≤ (‖B‖ + 1) * r * ‖x - xbar‖ := hmv
    _ = (‖B‖ + 1) * ‖x - xbar‖ ^ 2 := by rw [hr]; ring

/-! ## Locality of the limiting subdifferential -/

lemma lim_local {n : ℕ} {φ ψ : E n → EReal} {xbar : E n} {r : ℝ} (hr : 0 < r)
    (heq : ∀ x, dist x xbar < r → φ x = ψ x) {v : E n}
    (hv : v ∈ NonconvexSplitting.Shared.LimitingSubdiff φ xbar) :
    v ∈ NonconvexSplitting.Shared.LimitingSubdiff ψ xbar := by
  obtain ⟨h0, xs, vs, hxs, hφs, hvs, hreg⟩ := hv
  have hx0 : φ xbar = ψ xbar := heq xbar (by simpa using hr)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hxs) r hr)
  refine ⟨by rwa [← hx0], fun t => xs (t + N), fun t => vs (t + N),
    (tendsto_add_atTop_iff_nat N).mpr hxs, ?_, (tendsto_add_atTop_iff_nat N).mpr hvs, fun t => ?_⟩
  · have := (tendsto_add_atTop_iff_nat N).mpr hφs
    rw [← hx0]
    exact this.congr (fun t => heq _ (hN _ (Nat.le_add_left N t)))
  · obtain ⟨h1, h2⟩ := hreg (t + N)
    have hin : dist (xs (t + N)) xbar < r := hN _ (Nat.le_add_left N t)
    refine ⟨by rwa [← heq _ hin], fun ε hε => ?_⟩
    have hopen : ∀ᶠ z in 𝓝 (xs (t + N)), dist z xbar < r :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hin)
    filter_upwards [h2 ε hε, hopen] with z hz hzr
    rw [← heq _ hin, ← heq _ hzr]; exact hz

end Fb20

namespace Fb20

/-! ## EReal helpers -/

lemma er_ub {X : EReal} (hX : X ≠ ⊥) {r b s : ℝ} (h : X ≤ (r : EReal)) (hs : 0 ≤ s) :
    (X - (b : EReal)) * (s : EReal) ≤ (((r - b) * s : ℝ) : EReal) := by
  induction X using EReal.rec with
  | bot => exact absurd rfl hX
  | top => exact absurd h (by simp)
  | coe x =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    rw [EReal.coe_le_coe_iff] at h
    exact mul_le_mul_of_nonneg_right (by linarith) hs

lemma er_lb {X : EReal} {a b s : ℝ} (h : (a : EReal) ≤ X) (hs : 0 < s) :
    (((a - b) * s : ℝ) : EReal) ≤ (X - (b : EReal)) * (s : EReal) := by
  induction X using EReal.rec with
  | bot => exact absurd h (by simp)
  | top => rw [EReal.top_sub_coe, EReal.top_mul_coe_of_pos hs]; exact le_top
  | coe x =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    rw [EReal.coe_le_coe_iff] at h
    exact mul_le_mul_of_nonneg_right (by linarith) hs.le

lemma er_div {X : EReal} {b s M : ℝ} (h : (X - (b : EReal)) * (s : EReal) < (M : EReal))
    (hs : 0 < s) : X ≤ ((b + M / s : ℝ) : EReal) := by
  induction X using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.top_sub_coe, EReal.top_mul_coe_of_pos hs] at h
    exact absurd h (not_lt.mpr le_top)
  | coe x =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at h
    rw [EReal.coe_le_coe_iff]
    have : x - b < M / s := by rw [lt_div_iff₀ hs]; linarith
    linarith

lemma er_squeeze {X : EReal} {a : ℝ} (h1 : ∀ ε : ℝ, 0 < ε → X ≤ ((a + ε : ℝ) : EReal))
    (h2 : ∀ ε : ℝ, 0 < ε → ((a - ε : ℝ) : EReal) ≤ X) : X = (a : EReal) := by
  induction X using EReal.rec with
  | bot => exact absurd (h2 1 one_pos) (not_le.mpr (EReal.bot_lt_coe _))
  | top => exact absurd (h1 1 one_pos) (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    congr 1
    apply le_antisymm
    · apply le_of_forall_pos_le_add; intro ε hε
      have := h1 ε hε; rw [EReal.coe_le_coe_iff] at this; exact this
    · apply le_of_forall_pos_le_add; intro ε hε
      have := h2 ε hε; rw [EReal.coe_le_coe_iff] at this; linarith

/-! ## Filter helpers -/

lemma tend_F {n : ℕ} {w : E n} {ts : ℕ → ℝ} {ws : ℕ → E n} (h1 : ∀ k, 0 < ts k)
    (h2 : Tendsto ts atTop (𝓝 0)) (h3 : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun k => (ts k, ws k)) atTop (𝓝[>] (0:ℝ) ×ˢ 𝓝 w) :=
  (tendsto_nhdsWithin_iff.mpr ⟨h2, Eventually.of_forall h1⟩).prodMk h3

lemma ev_F {n : ℕ} (w : E n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝 w, 0 < p.1 ∧ p.1 < δ ∧ dist p.2 w < δ := by
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hδ) (Metric.ball_mem_nhds w hδ)] with p hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

lemma seq_of_freq {n : ℕ} {w : E n} {P : ℝ × E n → Prop}
    (h : ∀ k : ℕ, ∃ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝 w, P p) :
    ∃ p : ℕ → ℝ × E n, (∀ k, 0 < (p k).1 ∧ (p k).1 < 1 / ((k:ℝ) + 1) ∧
      dist (p k).2 w < 1 / ((k:ℝ) + 1) ∧ P (p k)) := by
  have : ∀ k : ℕ, ∃ q : ℝ × E n, 0 < q.1 ∧ q.1 < 1 / ((k:ℝ) + 1) ∧
      dist q.2 w < 1 / ((k:ℝ) + 1) ∧ P q := by
    intro k
    obtain ⟨q, hq1, hq2⟩ := ((h k).and_eventually (ev_F w (by positivity :
      (0:ℝ) < 1 / ((k:ℝ) + 1)))).exists
    exact ⟨q, hq2.1, hq2.2.1, hq2.2.2, hq1⟩
  choose p hp using this
  exact ⟨p, hp⟩

lemma seq_tend {n : ℕ} {w : E n} (p : ℕ → ℝ × E n)
    (hp : ∀ k, 0 < (p k).1 ∧ (p k).1 < 1 / ((k:ℝ) + 1) ∧ dist (p k).2 w < 1 / ((k:ℝ) + 1)) :
    Tendsto (fun k => (p k).1) atTop (𝓝 0) ∧ Tendsto (fun k => (p k).2) atTop (𝓝 w) := by
  have h0 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · exact squeeze_zero (fun k => (hp k).1.le) (fun k => (hp k).2.1.le) h0
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun k => dist_nonneg) (fun k => (hp k).2.2.le) h0

lemma seq_of_constr {n : ℕ} {t0 B : ℝ} (ht0 : 0 < t0) {P : ℝ → E n → Prop}
    (h : ∀ t, 0 < t → t < t0 → ∃ z : E n, ‖z‖ ≤ B ∧ P t z) :
    ∃ τ : ℕ → ℝ, ∃ z : ℕ → E n, (∀ k, 0 < τ k ∧ τ k < t0 ∧ τ k ≤ 1) ∧
      Tendsto τ atTop (𝓝 0) ∧ (∀ k, ‖z k‖ ≤ B ∧ P (τ k) (z k)) ∧
      ∀ w : E n, Tendsto (fun k => w + (τ k / 2) • z k) atTop (𝓝 w) := by
  set c := min t0 1 with hc
  have hc0 : 0 < c := lt_min ht0 one_pos
  have hτ : ∀ k : ℕ, 0 < c / ((k:ℝ) + 2) ∧ c / ((k:ℝ) + 2) < t0 ∧ c / ((k:ℝ) + 2) ≤ 1 := by
    intro k
    have hk : (1:ℝ) < (k:ℝ) + 2 := by linarith [k.cast_nonneg (α := ℝ)]
    have h1 : c / ((k:ℝ) + 2) < c := div_lt_self hc0 hk
    exact ⟨by positivity, lt_of_lt_of_le h1 (min_le_left _ _),
      (lt_of_lt_of_le h1 (min_le_right _ _)).le⟩
  have hz : ∀ k : ℕ, ∃ z : E n, ‖z‖ ≤ B ∧ P (c / ((k:ℝ) + 2)) z :=
    fun k => h _ (hτ k).1 (hτ k).2.1
  choose z hzB using hz
  have hτt : Tendsto (fun k : ℕ => c / ((k:ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k:ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact h1.const_div_atTop c
  refine ⟨fun k => c / ((k:ℝ) + 2), z, hτ, hτt, hzB, fun w => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hzB 0).1
  have h2 : Tendsto (fun k : ℕ => (c / ((k:ℝ) + 2) / 2) • z k) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun k : ℕ => c / ((k:ℝ) + 2) / 2 * B)
    · intro k
      rw [norm_smul, Real.norm_of_nonneg (by have := (hτ k).1; positivity)]
      exact mul_le_mul_of_nonneg_left (hzB k).1 (by have := (hτ k).1; positivity)
    · have := (hτt.div_const 2).mul_const B
      simpa using this
  simpa using (tendsto_const_nhds (x := w)).add h2

end Fb20

namespace Fb20

lemma dq {n m : ℕ} {f : E n → E m} {xbar : E n} {A : E n →L[ℝ] E m} {δ C : ℝ} (hδ : 0 < δ)
    (hT : ∀ x, dist x xbar < δ → ‖f x - f xbar - A (x - xbar)‖ ≤ C * ‖x - xbar‖ ^ 2)
    {w : E n} {t : ℕ → ℝ} {u : ℕ → E n} (ht0 : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun k => (t k)⁻¹ • (f (xbar + t k • u k) - f xbar)) atTop (𝓝 (A w)) := by
  have hn : Tendsto (fun k => t k * ‖u k‖) atTop (𝓝 0) := by
    simpa using ht.mul hu.norm
  have he : Tendsto (fun k => (t k)⁻¹ • (f (xbar + t k • u k) - f xbar) - A (u k)) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun k => C * (t k * ‖u k‖) * ‖u k‖)
    · filter_upwards [hn.eventually (gt_mem_nhds hδ)] with k hk
      have hd : dist (xbar + t k • u k) xbar < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht0 k).le]
        exact hk
      have h1 := hT _ hd
      rw [add_sub_cancel_left] at h1
      have htk := (ht0 k).ne'
      have e : (t k)⁻¹ • (f (xbar + t k • u k) - f xbar) - A (u k) =
          (t k)⁻¹ • (f (xbar + t k • u k) - f xbar - A (t k • u k)) := by
        rw [map_smul]; simp only [smul_sub, smul_smul, inv_mul_cancel₀ htk, one_smul]
      rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht0 k).le)]
      rw [norm_smul, Real.norm_of_nonneg (ht0 k).le] at h1
      calc (t k)⁻¹ * ‖f (xbar + t k • u k) - f xbar - A (t k • u k)‖
          ≤ (t k)⁻¹ * (C * (t k * ‖u k‖) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (ht0 k).le)
        _ = C * (t k * ‖u k‖) * ‖u k‖ := by field_simp
    · have := ((tendsto_const_nhds (x := C)).mul hn).mul hu.norm
      simpa using this
  have := he.add ((A.continuous.tendsto w).comp hu)
  simpa using this

lemma piece {n m : ℕ} {theta : E m → EReal} {f : E n → E m} {xbar : E n} {R : PWLQRep m}
    (hR : IsPWLQRep theta R) {A : E n →L[ℝ] E m} {δ C : ℝ} (hδ : 0 < δ)
    (hT : ∀ x, dist x xbar < δ → ‖f x - f xbar - A (x - xbar)‖ ≤ C * ‖x - xbar‖ ^ 2)
    {w : E n} {t : ℕ → ℝ} {u : ℕ → E n} (ht0 : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 w))
    (hD : ∃ᶠ k in atTop, f (xbar + t k • u k) ∈ dom theta) :
    ∃ i, f xbar ∈ R.Omega i ∧ (∀ᶠ s in 𝓝[>] (0:ℝ), f xbar + s • A w ∈ R.Omega i) ∧
      ∀ ε > 0, ∃ᶠ k in atTop, f (xbar + t k • u k) ∈ R.Omega i ∧
        t k * (⟪R.A i (f xbar) + R.a i, A w⟫_ℝ - ε) ≤
          qp R i (f (xbar + t k • u k)) - qp R i (f xbar) := by
  set d := fun k => (t k)⁻¹ • (f (xbar + t k • u k) - f xbar) with hd_def
  have hd : Tendsto d atTop (𝓝 (A w)) := dq hδ hT ht0 ht hu
  have hy : ∀ k, f (xbar + t k • u k) = f xbar + t k • d k := by
    intro k; simp only [hd_def, smul_smul, mul_inv_cancel₀ (ht0 k).ne', one_smul]; abel
  have hyt : Tendsto (fun k => f (xbar + t k • u k)) atTop (𝓝 (f xbar)) := by
    have := (tendsto_const_nhds (x := f xbar)).add (ht.smul hd)
    rw [zero_smul, add_zero] at this
    exact this.congr (fun k => (hy k).symm)
  have hfreq : ∃ i, ∃ᶠ k in atTop, f (xbar + t k • u k) ∈ R.Omega i := by
    by_contra hcon
    have h1 : ∀ i, ∀ᶠ k in atTop, f (xbar + t k • u k) ∉ R.Omega i := fun i =>
      Filter.not_frequently.mp (fun h => hcon ⟨i, h⟩)
    have h2 := Filter.eventually_all.mpr h1
    apply hD
    filter_upwards [h2] with k hk hkD
    rw [hR.2.2.1] at hkD
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hkD
    exact hk i hi
  obtain ⟨i, hi⟩ := hfreq
  have hyi : f xbar ∈ R.Omega i := (poly_closed (hR.1 i)).mem_of_frequently_of_tendsto hi hyt
  refine ⟨i, hyi, ?_, ?_⟩
  · obtain ⟨K, cc, bb, hΩ⟩ := hR.1 i
    rw [hΩ] at hyi hi ⊢
    simp only [Set.mem_ofPred_eq] at hyi hi ⊢
    apply Filter.eventually_all.mpr
    intro l
    rcases (hyi l).lt_or_eq with hlt | heq
    · have hc : Continuous (fun s : ℝ => ⟪cc l, f xbar + s • A w⟫_ℝ) := by fun_prop
      have h0 : ⟪cc l, f xbar + (0:ℝ) • A w⟫_ℝ < bb l := by simpa using hlt
      have := (hc.tendsto 0).eventually (gt_mem_nhds h0)
      exact (this.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).mono fun s hs => hs.le
    · have hneg : ⟪cc l, A w⟫_ℝ ≤ 0 := by
        have hlim : Tendsto (fun k => ⟪cc l, d k⟫_ℝ) atTop (𝓝 ⟪cc l, A w⟫_ℝ) :=
          tendsto_const_nhds.inner hd
        apply isClosed_Iic.mem_of_frequently_of_tendsto _ hlim
        refine hi.mono fun k hk => ?_
        have h3 := hk l
        rw [hy k, inner_add_right, real_inner_smul_right, heq] at h3
        have h2 : t k * ⟪cc l, d k⟫_ℝ ≤ 0 := by linarith
        have := ht0 k
        show ⟪cc l, d k⟫_ℝ ≤ 0
        nlinarith
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      rw [inner_add_right, real_inner_smul_right, heq]
      nlinarith
  · intro ε hε
    have hAd : Tendsto (fun k => R.A i (d k)) atTop (𝓝 (R.A i (A w))) :=
      ((R.A i).continuous.tendsto _).comp hd
    have hq : Tendsto (fun k => ⟪R.A i (f xbar) + R.a i, d k⟫_ℝ + t k / 2 * ⟪R.A i (d k), d k⟫_ℝ)
        atTop (𝓝 (⟪R.A i (f xbar) + R.a i, A w⟫_ℝ + 0 / 2 * ⟪R.A i (A w), A w⟫_ℝ)) :=
      (tendsto_const_nhds.inner hd).add ((ht.div_const 2).mul (hAd.inner hd))
    rw [zero_div, zero_mul, add_zero] at hq
    have hev := hq.eventually (lt_mem_nhds (by linarith :
      ⟪R.A i (f xbar) + R.a i, A w⟫_ℝ - ε < ⟪R.A i (f xbar) + R.a i, A w⟫_ℝ))
    refine (hi.and_eventually hev).mono fun k hk => ⟨hk.1, ?_⟩
    have hk2 := hk.2
    rw [hy k, qp_expand R i (hR.2.1 i)]
    have := ht0 k
    nlinarith

lemma uniq {m : ℕ} {theta : E m → EReal} {R : PWLQRep m} (hR : IsPWLQRep theta R)
    {ybar u : E m} {i j : Fin R.s} (hi : ybar ∈ R.Omega i) (hj : ybar ∈ R.Omega j)
    (hi' : ∀ᶠ s in 𝓝[>] (0:ℝ), ybar + s • u ∈ R.Omega i)
    (hj' : ∀ᶠ s in 𝓝[>] (0:ℝ), ybar + s • u ∈ R.Omega j) :
    ⟪R.A i ybar + R.a i, u⟫_ℝ = ⟪R.A j ybar + R.a j, u⟫_ℝ := by
  set D := ⟪R.A i ybar + R.a i, u⟫_ℝ - ⟪R.A j ybar + R.a j, u⟫_ℝ with hDdef
  have h0 : qp R i ybar = qp R j ybar := by rw [← theta_qp hR hi, ← theta_qp hR hj]
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), D = s / 2 * (⟪R.A j u, u⟫_ℝ - ⟪R.A i u, u⟫_ℝ) := by
    filter_upwards [hi', hj', self_mem_nhdsWithin] with s h1 h2 h3
    have hs : 0 < s := h3
    have e : qp R i (ybar + s • u) = qp R j (ybar + s • u) := by
      rw [← theta_qp hR h1, ← theta_qp hR h2]
    rw [qp_expand R i (hR.2.1 i), qp_expand R j (hR.2.1 j), h0] at e
    have : s * D = s * (s / 2 * (⟪R.A j u, u⟫_ℝ - ⟪R.A i u, u⟫_ℝ)) := by
      rw [hDdef]; linarith
    exact mul_left_cancel₀ hs.ne' this
  have ht : Tendsto (fun s : ℝ => s / 2 * (⟪R.A j u, u⟫_ℝ - ⟪R.A i u, u⟫_ℝ)) (𝓝[>] 0)
      (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s / 2 * (⟪R.A j u, u⟫_ℝ - ⟪R.A i u, u⟫_ℝ)) (𝓝 0)
        (𝓝 (0 / 2 * (⟪R.A j u, u⟫_ℝ - ⟪R.A i u, u⟫_ℝ))) :=
      ((continuous_id.div_const 2).mul continuous_const).tendsto 0
    rw [zero_div, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hD : Tendsto (fun _ : ℝ => D) (𝓝[>] 0) (𝓝 0) := ht.congr' (hev.mono fun s hs => hs.symm)
  have := tendsto_nhds_unique tendsto_const_nhds hD
  linarith

end Fb20

namespace Fb20

structure Setup {n m : ℕ} (phi : E n → EReal) (theta : E m → EReal) (f : E n → E m)
    (xbar : E n) (R : PWLQRep m) (A : E n →L[ℝ] E m) where
  δ : ℝ
  C : ℝ
  κ : ℝ
  L : ℝ
  ℓ : ℝ
  hδ : 0 < δ
  hC : 0 ≤ C
  hκ : 0 ≤ κ
  hL0 : 0 ≤ L
  hℓ0 : 0 ≤ ℓ
  htheta : ∀ y, theta y ≠ ⊥
  hR : IsPWLQRep theta R
  hdom : f xbar ∈ dom theta
  hbot : ∀ x, phi x ≠ ⊥
  hφ : ∀ x, dist x xbar < δ → phi x = theta (f x)
  hT : ∀ x, dist x xbar < δ → ‖f x - f xbar - A (x - xbar)‖ ≤ C * ‖x - xbar‖ ^ 2
  hMS : ∀ x, dist x xbar < δ →
    Metric.infDist x (f ⁻¹' dom theta) ≤ κ * Metric.infDist (f x) (dom theta)
  hL : ∀ x x', dist x xbar < δ → dist x' xbar < δ → ‖f x - f x'‖ ≤ L * ‖x - x'‖
  hℓ : ∀ y, dist y (f xbar) < 1 → y ∈ dom theta → ∀ z, dist z (f xbar) < 1 →
    z ∈ dom theta → |(theta y).toReal - (theta z).toReal| ≤ ℓ * ‖y - z‖

variable {n m : ℕ} {phi : E n → EReal} {theta : E m → EReal} {f : E n → E m} {xbar : E n}
  {R : PWLQRep m} {A : E n →L[ℝ] E m}

lemma Setup.phi_eq (S : Setup phi theta f xbar R A) {i : Fin R.s} (hi : f xbar ∈ R.Omega i) :
    (phi xbar).toReal = qp R i (f xbar) := by
  rw [S.hφ xbar (by simpa using S.hδ)]; exact theta_qp S.hR hi

lemma constr (S : Setup phi theta f xbar R A) {w : E n} {i : Fin R.s}
    (hi : f xbar ∈ R.Omega i) (hi' : ∀ᶠ s in 𝓝[>] (0:ℝ), f xbar + s • A w ∈ R.Omega i) :
    ∃ t0 > 0, ∃ B M : ℝ, ∀ t, 0 < t → t < t0 → ∃ z : E n, ‖z‖ ≤ B ∧
      phi (xbar + t • w + (t ^ 2 / 2) • z) ≤
        (((phi xbar).toReal + t * ⟪R.A i (f xbar) + R.a i, A w⟫_ℝ + t ^ 2 / 2 * M : ℝ) :
          EReal) := by
  obtain ⟨t1, ht1, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hi'
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (S.κ * S.C * ‖w‖ ^ 2 + 1) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; have := S.hκ; have := S.hC; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ‖w‖ + B + ‖A w‖ + S.L * (‖w‖ + B) + 1 := ⟨_, rfl⟩
  have hLwB : 0 ≤ S.L * (‖w‖ + B) := by have := S.hL0; positivity
  have hK0 : 0 < K := by rw [hK]; have := norm_nonneg w; have := norm_nonneg (A w); linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ⟪R.A i (A w), A w⟫_ℝ + S.ℓ * (S.L * B + 2 * S.C * ‖w‖ ^ 2) :=
    ⟨_, rfl⟩
  refine ⟨min t1 (min 1 (min S.δ 1 / K)),
    lt_min ht1 (lt_min one_pos (div_pos (lt_min S.hδ one_pos) hK0)), B, M,
    fun t ht0 htt => ?_⟩
  have ht1' : t < t1 := lt_of_lt_of_le htt (min_le_left _ _)
  have htone : t ≤ 1 := (lt_of_lt_of_le htt ((min_le_right _ _).trans (min_le_left _ _))).le
  have htK : t * K < min S.δ 1 := by
    have : t < min S.δ 1 / K :=
      lt_of_lt_of_le htt ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ hK0] at this
  have htKδ : t * K < S.δ := lt_of_lt_of_le htK (min_le_left _ _)
  have htK1 : t * K < 1 := lt_of_lt_of_le htK (min_le_right _ _)
  have hwK : ‖w‖ + B ≤ K := by rw [hK]; have := norm_nonneg (A w); linarith
  have hAwK : ‖A w‖ ≤ K := by rw [hK]; have := norm_nonneg w; linarith
  have hLK : S.L * (‖w‖ + B) ≤ K := by rw [hK]; have := norm_nonneg w; have := norm_nonneg (A w); linarith
  obtain ⟨x, hx⟩ : ∃ x, x = xbar + t • w := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = f xbar + t • A w := ⟨_, rfl⟩
  have hpΩ : p ∈ R.Omega i := hp ▸ hsub ⟨ht0, ht1'⟩
  have hpD : p ∈ dom theta := omega_dom S.hR hpΩ
  have hxd : dist x xbar = t * ‖w‖ := by
    rw [hx, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
  have htw : t * ‖w‖ ≤ t * K := mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have hxδ : dist x xbar < S.δ := by rw [hxd]; linarith
  have hfx : ‖f x - p‖ ≤ S.C * t ^ 2 * ‖w‖ ^ 2 := by
    have h := S.hT x hxδ
    have e1 : f x - f xbar - A (x - xbar) = f x - p := by
      rw [hp, hx, add_sub_cancel_left, map_smul]; abel
    have e2 : ‖x - xbar‖ = t * ‖w‖ := by rw [← dist_eq_norm]; exact hxd
    rw [e1, e2] at h
    calc ‖f x - p‖ ≤ S.C * (t * ‖w‖) ^ 2 := h
      _ = S.C * t ^ 2 * ‖w‖ ^ 2 := by ring
  have hinf1 : Metric.infDist (f x) (dom theta) ≤ S.C * t ^ 2 * ‖w‖ ^ 2 :=
    (Metric.infDist_le_dist_of_mem hpD).trans (by rw [dist_eq_norm]; exact hfx)
  have hinf2 : Metric.infDist x (f ⁻¹' dom theta) < S.κ * S.C * t ^ 2 * ‖w‖ ^ 2 + t ^ 2 := by
    have h := S.hMS x hxδ
    have h2 : S.κ * Metric.infDist (f x) (dom theta) ≤ S.κ * (S.C * t ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hinf1 S.hκ
    have : 0 < t ^ 2 := by positivity
    nlinarith
  obtain ⟨x', hx'D, hxx'⟩ := (Metric.infDist_lt_iff ⟨xbar, S.hdom⟩).mp hinf2
  obtain ⟨z, hz⟩ : ∃ z : E n, z = (2 / t ^ 2) • (x' - x) := ⟨_, rfl⟩
  have ht2 : t ^ 2 ≠ 0 := by positivity
  have hx'eq : xbar + t • w + (t ^ 2 / 2) • z = x' := by
    rw [hz, smul_smul, show t ^ 2 / 2 * (2 / t ^ 2) = 1 by field_simp, one_smul, ← hx]; abel
  have hzB : ‖z‖ ≤ B := by
    rw [hz, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
    have h2 : 2 / t ^ 2 * dist x x' ≤ 2 / t ^ 2 * (S.κ * S.C * t ^ 2 * ‖w‖ ^ 2 + t ^ 2) :=
      mul_le_mul_of_nonneg_left hxx'.le (by positivity)
    have h3 : 2 / t ^ 2 * (S.κ * S.C * t ^ 2 * ‖w‖ ^ 2 + t ^ 2) = B := by
      rw [hB]; field_simp
    linarith
  have hx'x : dist x' x ≤ t ^ 2 / 2 * B := by
    rw [dist_eq_norm, ← hx'eq, hx, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hzB (by positivity)
  have hx'd : dist x' xbar ≤ t * (‖w‖ + B) := by
    have h1 := dist_triangle x' x xbar
    rw [hxd] at h1
    have : t ^ 2 / 2 * B ≤ t * B := by nlinarith [mul_nonneg ht0.le hB0]
    nlinarith
  have htwB : t * (‖w‖ + B) ≤ t * K := mul_le_mul_of_nonneg_left hwK ht0.le
  have hx'δ : dist x' xbar < S.δ := by linarith
  have hxb : dist xbar xbar < S.δ := by simpa using S.hδ
  have hfx'x : ‖f x' - f x‖ ≤ S.L * (t ^ 2 / 2 * B) := by
    have := S.hL x' x hx'δ hxδ
    rw [← dist_eq_norm x' x] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx'x S.hL0)
  have hfx'y : dist (f x') (f xbar) < 1 := by
    have := S.hL x' xbar hx'δ hxb
    rw [← dist_eq_norm, ← dist_eq_norm] at this
    have h2 : S.L * dist x' xbar ≤ S.L * (t * (‖w‖ + B)) := mul_le_mul_of_nonneg_left hx'd S.hL0
    have h3 : S.L * (t * (‖w‖ + B)) ≤ t * K := by
      have := mul_le_mul_of_nonneg_left hLK ht0.le; linarith
    linarith
  have hpy : dist p (f xbar) < 1 := by
    rw [hp, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    have := mul_le_mul_of_nonneg_left hAwK ht0.le; linarith
  have hlip := S.hℓ (f x') hfx'y hx'D p hpy hpD
  have hnorm : ‖f x' - p‖ ≤ S.L * (t ^ 2 / 2 * B) + S.C * t ^ 2 * ‖w‖ ^ 2 :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfx'x hfx)
  refine ⟨z, hzB, ?_⟩
  rw [hx'eq, S.hφ x' hx'δ, coe_toReal_of_dom S.htheta hx'D, EReal.coe_le_coe_iff]
  have hθp : (theta p).toReal = qp R i (f xbar) + t * ⟪R.A i (f xbar) + R.a i, A w⟫_ℝ +
      t ^ 2 / 2 * ⟪R.A i (A w), A w⟫_ℝ := by
    rw [theta_qp S.hR hpΩ, hp, qp_expand R i (S.hR.2.1 i)]
  have hab := (abs_le.mp hlip).2
  have hℓn : S.ℓ * ‖f x' - p‖ ≤ S.ℓ * (S.L * (t ^ 2 / 2 * B) + S.C * t ^ 2 * ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hnorm S.hℓ0
  rw [S.phi_eq hi, hM]
  linarith

lemma subd (S : Setup phi theta f xbar R A) {w : E n} {i : Fin R.s}
    (hi : f xbar ∈ R.Omega i) (hi' : ∀ᶠ s in 𝓝[>] (0:ℝ), f xbar + s • A w ∈ R.Omega i) :
    subderiv phi xbar w = ((⟪R.A i (f xbar) + R.a i, A w⟫_ℝ : ℝ) : EReal) := by
  apply er_squeeze
  · intro ε hε
    obtain ⟨t0, ht0, B, M, hcon⟩ := constr S hi hi'
    obtain ⟨τ, z, hτ, hτt, hz, hw⟩ := seq_of_constr ht0 hcon
    have hF := tend_F (fun k => (hτ k).1) hτt (hw w)
    unfold subderiv
    apply Filter.liminf_le_of_frequently_le'
    apply hF.frequently
    have hev : ∀ᶠ k in atTop, τ k * |M| / 2 < ε := by
      have : Tendsto (fun k => τ k * |M| / 2) atTop (𝓝 (0 * |M| / 2)) :=
        (hτt.mul_const _).div_const _
      rw [zero_mul, zero_div] at this
      exact this.eventually (gt_mem_nhds hε)
    refine (hev.mono fun k hk => ?_).frequently
    have hτk := (hτ k).1
    have e : xbar + τ k • (w + (τ k / 2) • z k) = xbar + τ k • w + (τ k ^ 2 / 2) • z k := by
      rw [smul_add, smul_smul, ← add_assoc, show τ k * (τ k / 2) = τ k ^ 2 / 2 by ring]
    dsimp only
    rw [e]
    refine (er_ub (S.hbot _) (hz k).2 (inv_nonneg.mpr hτk.le)).trans ?_
    rw [EReal.coe_le_coe_iff]
    have e2 : ((phi xbar).toReal + τ k * ⟪R.A i (f xbar) + R.a i, A w⟫_ℝ + τ k ^ 2 / 2 * M -
        (phi xbar).toReal) * (τ k)⁻¹ = ⟪R.A i (f xbar) + R.a i, A w⟫_ℝ + τ k * M / 2 := by
      field_simp; ring
    rw [e2]
    have : τ k * M / 2 ≤ τ k * |M| / 2 := by have := le_abs_self M; nlinarith
    linarith
  · intro ε hε
    by_contra hlt
    rw [not_le] at hlt
    unfold subderiv at hlt
    have hfr := Filter.frequently_lt_of_liminf_lt (h := hlt)
    obtain ⟨p, hp⟩ := seq_of_freq (fun _ => hfr)
    obtain ⟨ht, hu⟩ := seq_tend p (fun k => ⟨(hp k).1, (hp k).2.1, (hp k).2.2.1⟩)
    have hball : ∀ᶠ k in atTop, dist (xbar + (p k).1 • (p k).2) xbar < S.δ := by
      have : Tendsto (fun k => xbar + (p k).1 • (p k).2) atTop (𝓝 (xbar + (0:ℝ) • w)) :=
        tendsto_const_nhds.add (ht.smul hu)
      rw [zero_smul, add_zero] at this
      exact (Metric.tendsto_nhds.mp this) S.δ S.hδ
    have hfin : ∀ k, phi (xbar + (p k).1 • (p k).2) ≠ ⊤ := by
      intro k htop
      have h1 := (hp k).2.2.2
      rw [htop, EReal.top_sub_coe, EReal.top_mul_coe_of_pos (inv_pos.mpr (hp k).1)] at h1
      exact absurd h1 (not_lt.mpr le_top)
    have hD : ∃ᶠ k in atTop, f (xbar + (p k).1 • (p k).2) ∈ dom theta :=
      (hball.mono fun k hk => by
        show theta _ < ⊤
        rw [← S.hφ _ hk]; exact lt_top_iff_ne_top.mpr (hfin k)).frequently
    obtain ⟨j, hj, hj', hjq⟩ := piece S.hR S.hδ S.hT (fun k => (hp k).1) ht hu hD
    have hcj := uniq S.hR hj hi hj' hi'
    obtain ⟨k, ⟨hkΩ, hkq⟩, hkb⟩ := ((hjq (ε / 2) (by linarith)).and_eventually hball).exists
    have hq := (hp k).2.2.2
    rw [S.hφ _ hkb, coe_toReal_of_dom S.htheta (omega_dom S.hR hkΩ), theta_qp S.hR hkΩ,
      S.phi_eq hj, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hq
    rw [hcj] at hkq
    have hk0 := (hp k).1
    have h2 := mul_le_mul_of_nonneg_right hkq (inv_nonneg.mpr hk0.le)
    have h3 : (p k).1 * (⟪R.A i (f xbar) + R.a i, A w⟫_ℝ - ε / 2) * ((p k).1)⁻¹ =
        ⟪R.A i (f xbar) + R.a i, A w⟫_ℝ - ε / 2 := by field_simp
    linarith

end Fb20

namespace Fb20

lemma ev_cont {n : ℕ} (w : E n) {g : ℝ × E n → ℝ} (hg : Continuous g) {a : ℝ}
    (ha : a < g (0, w)) : ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝 w, a < g p := by
  have hle : 𝓝[>] (0:ℝ) ×ˢ 𝓝 w ≤ 𝓝 ((0:ℝ), w) := by
    rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  exact ((hg.tendsto _).eventually (lt_mem_nhds ha)).filter_mono hle

lemma ev_cont' {n : ℕ} (w : E n) {g : ℝ × E n → ℝ} (hg : Continuous g) {a : ℝ}
    (ha : g (0, w) < a) : ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝 w, g p < a := by
  have hle : 𝓝[>] (0:ℝ) ×ˢ 𝓝 w ≤ 𝓝 ((0:ℝ), w) := by
    rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  exact ((hg.tendsto _).eventually (gt_mem_nhds ha)).filter_mono hle

variable {n m : ℕ} {phi : E n → EReal} {theta : E m → EReal} {f : E n → E m} {xbar : E n}
  {R : PWLQRep m} {A : E n →L[ℝ] E m}

lemma piece_of_subd (S : Setup phi theta f xbar R A) {w : E n}
    (hlt : subderiv phi xbar w < ⊤) :
    ∃ i, f xbar ∈ R.Omega i ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), f xbar + s • A w ∈ R.Omega i := by
  unfold subderiv at hlt
  have hfr := Filter.frequently_lt_of_liminf_lt (h := hlt)
  obtain ⟨p, hp⟩ := seq_of_freq (fun _ => hfr)
  obtain ⟨ht, hu⟩ := seq_tend p (fun k => ⟨(hp k).1, (hp k).2.1, (hp k).2.2.1⟩)
  have hball : ∀ᶠ k in atTop, dist (xbar + (p k).1 • (p k).2) xbar < S.δ := by
    have : Tendsto (fun k => xbar + (p k).1 • (p k).2) atTop (𝓝 (xbar + (0:ℝ) • w)) :=
      tendsto_const_nhds.add (ht.smul hu)
    rw [zero_smul, add_zero] at this
    exact (Metric.tendsto_nhds.mp this) S.δ S.hδ
  have hfin : ∀ k, phi (xbar + (p k).1 • (p k).2) ≠ ⊤ := by
    intro k htop
    have h1 := (hp k).2.2.2
    rw [htop, EReal.top_sub_coe, EReal.top_mul_coe_of_pos (inv_pos.mpr (hp k).1)] at h1
    exact lt_irrefl _ h1
  have hD : ∃ᶠ k in atTop, f (xbar + (p k).1 • (p k).2) ∈ dom theta :=
    (hball.mono fun k hk => by
      show theta _ < ⊤
      rw [← S.hφ _ hk]; exact lt_top_iff_ne_top.mpr (hfin k)).frequently
  obtain ⟨i, hi, hi', -⟩ := piece S.hR S.hδ S.hT (fun k => (hp k).1) ht hu hD
  exact ⟨i, hi, hi'⟩

end Fb20

open Fb20 in
theorem Fb20.thm44 {n m : ℕ} (phi : E n → EReal) (theta : E m → EReal)
    (f : E n → E m) (xbar : E n)
    (h : IsFullySubamenableRep phi theta f xbar) :
    NonconvexSplitting.Shared.LimitingSubdiff phi xbar = proxSubdiff phi xbar ∧
    (∀ w ∈ tangentCone (f ⁻¹' dom theta) xbar,
      ∃ c : ℝ, subderiv phi xbar w = (c : EReal) ∧
        (secondTangentSet
          {p : E n × ℝ | phi p.1 ≤ (p.2 : EReal)}
          (xbar, (phi xbar).toReal) (w, c)).Nonempty) ∧
    ∀ vbar ∈ NonconvexSplitting.Shared.LimitingSubdiff phi xbar,
      criticalCone phi xbar vbar = dom (secondSubderiv phi xbar vbar) := by
  obtain ⟨hx, hbot, ⟨U, hU, hUeq⟩, hf, ⟨htheta, hconv, R, hR⟩, κ, hmsqc⟩ := h
  obtain ⟨r0, hr0, hr0U⟩ := Metric.mem_nhds_iff.mp hU
  have hφ0 : ∀ x, dist x xbar < r0 → phi x = theta (f x) := fun x hx => hUeq x (hr0U hx)
  have hxx : dist xbar xbar < r0 := by simpa using hr0
  have hdom : f xbar ∈ dom theta := by
    show theta (f xbar) < ⊤; rw [← hφ0 xbar hxx]; exact hx
  obtain ⟨ell, hell0, hell⟩ := pwlq_lip htheta hconv hR (f xbar)
  have hstrict := twice_strict hf
  obtain ⟨C, hC0, δT, hδT, hT⟩ := taylor2 hf
  have hlip : LipschitzRelativeAt theta (f xbar) ell :=
    ⟨hell0, Metric.ball (f xbar) 1, Metric.ball_mem_nhds _ one_pos,
      fun y hy hyD z hz hzD => hell y hy hyD z hz hzD⟩
  have h36 := Fb20.thm36 theta f xbar htheta hdom hstrict hconv ell κ hlip hmsqc
  obtain ⟨hκ, V, hV, hVms⟩ := hmsqc
  obtain ⟨δM, hδM, hδMV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨δL, hδL, hLf⟩ := strict_ball hstrict one_pos
  set A := fderiv ℝ f xbar with hA
  have hδ : 0 < min (min r0 δT) (min δM δL) := lt_min (lt_min hr0 hδT) (lt_min hδM hδL)
  let S : Setup phi theta f xbar R A :=
    { δ := min (min r0 δT) (min δM δL), C := C, κ := κ, L := ‖A‖ + 1, ℓ := ell,
      hδ := hδ, hC := hC0, hκ := hκ, hL0 := by positivity, hℓ0 := hell0,
      htheta := htheta, hR := hR, hdom := hdom, hbot := hbot,
      hφ := fun x hx => hφ0 x (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))),
      hT := fun x hx => hT x (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))),
      hMS := fun x hx => hVms x (hδMV (Metric.mem_ball.mpr
        (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))))),
      hL := fun x x' hx hx' => by
        have h1 := hLf x x' (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _)))
          (lt_of_lt_of_le hx' ((min_le_right _ _).trans (min_le_right _ _)))
        have h2 : ‖f x - f x'‖ ≤ ‖f x - f x' - A (x - x')‖ + ‖A (x - x')‖ := by
          have := norm_add_le (f x - f x' - A (x - x')) (A (x - x'))
          rwa [sub_add_cancel] at this
        have h3 := A.le_opNorm (x - x')
        linarith,
      hℓ := hell }
  have hphiR : (phi xbar).toReal = (theta (f xbar)).toReal := by rw [hφ0 xbar hxx]
  -- Part (1)
  have P1 : NonconvexSplitting.Shared.LimitingSubdiff phi xbar = proxSubdiff phi xbar := by
    ext v; constructor
    · intro hv
      have hv' := lim_local hr0 hφ0 hv
      rw [h36.1, h36.2] at hv'
      obtain ⟨lam, hlam, rfl⟩ := hv'
      refine ⟨ne_of_lt hx, min (r0 / 2) (δT / 2), 2 * (‖lam‖ * C + 1), by positivity,
        by positivity, fun x hxx' => ?_⟩
      have hd : dist x xbar ≤ min (r0 / 2) (δT / 2) := by rw [dist_eq_norm]; exact hxx'
      have hxr0 : dist x xbar < r0 := by
        have := hd.trans (min_le_left _ _); linarith
      have hxT : dist x xbar < δT := by
        have := hd.trans (min_le_right _ _); linarith
      rw [hφ0 x hxr0]
      by_cases hxD : f x ∈ dom theta
      · rw [coe_toReal_of_dom htheta hxD, EReal.coe_le_coe_iff]
        have hg := lim_global htheta hconv hlam hxD
        have hT' := hT x hxT
        have e : f x - f xbar = A (x - xbar) + (f x - f xbar - A (x - xbar)) := by abel
        have h1 := abs_real_inner_le_norm lam (f x - f xbar - A (x - xbar))
        have h1' := (abs_le.mp h1).1
        have h3 : ‖lam‖ * ‖f x - f xbar - A (x - xbar)‖ ≤ ‖lam‖ * (C * ‖x - xbar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hT' (norm_nonneg _)
        rw [e, inner_add_right] at hg
        have h2 : ⟪A.adjoint lam, x - xbar⟫_ℝ = ⟪lam, A (x - xbar)⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left _ _ _
        rw [hphiR, h2]
        nlinarith [sq_nonneg ‖x - xbar‖, norm_nonneg lam]
      · rw [show theta (f x) = ⊤ from not_lt_top_iff.mp hxD]; exact le_top
    · intro hv
      apply dirB
      obtain ⟨hne, γ, r, hγ, hr, hprox⟩ := hv
      refine ⟨hne, fun ε hε => ?_⟩
      have hball : ∀ᶠ z in 𝓝 xbar, dist z xbar < min γ (2 * ε / r) :=
        Metric.eventually_nhds_iff.mpr ⟨min γ (2 * ε / r), lt_min hγ (by positivity),
          fun _ hz => hz⟩
      filter_upwards [hball] with z hz
      have hz1 : ‖z - xbar‖ ≤ γ := by rw [← dist_eq_norm]; exact (hz.trans_le (min_le_left _ _)).le
      have hz2 : ‖z - xbar‖ < 2 * ε / r := by
        rw [← dist_eq_norm]; exact hz.trans_le (min_le_right _ _)
      have hz3 : r / 2 * ‖z - xbar‖ ≤ ε := by
        rw [lt_div_iff₀ hr] at hz2; linarith
      refine le_trans ?_ (hprox z hz1)
      rw [← EReal.coe_toReal hne (hbot xbar), EReal.toReal_coe, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have := mul_le_mul_of_nonneg_right hz3 (norm_nonneg (z - xbar))
      nlinarith
  refine ⟨P1, ?_, ?_⟩
  -- Part (2)
  · intro w hw
    obtain ⟨t, u, ht0, ht, hu, hmem⟩ := hw
    obtain ⟨i, hi, hi', -⟩ := piece S.hR S.hδ S.hT ht0 ht hu (Frequently.of_forall hmem)
    refine ⟨⟪R.A i (f xbar) + R.a i, A w⟫_ℝ, subd S hi hi', ?_⟩
    obtain ⟨t0, ht0', B, M, hcon⟩ := constr S hi hi'
    obtain ⟨τ, z, hτ, hτt, hz, -⟩ := seq_of_constr ht0' hcon
    obtain ⟨zs, -, ψ, hψ, hzψ⟩ := tendsto_subseq_of_bounded
      (Metric.isBounded_closedBall (x := (0 : E n)) (r := B))
      (fun k => mem_closedBall_zero_iff.mpr (hz k).1)
    refine ⟨(zs, M), fun k => τ (ψ k), fun k => (z (ψ k), M), fun k => (hτ (ψ k)).1,
      hτt.comp hψ.tendsto_atTop, hzψ.prodMk_nhds tendsto_const_nhds, fun k => ?_⟩
    have := (hz (ψ k)).2
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    exact this
  -- Part (3)
  · intro vbar hvbar
    have hprox : vbar ∈ proxSubdiff phi xbar := P1 ▸ hvbar
    obtain ⟨hne, γ, r, hγ, hr, hpx⟩ := hprox
    ext w
    constructor
    · intro hw
      have hw' : subderiv phi xbar w = ((⟪vbar, w⟫_ℝ : ℝ) : EReal) := hw
      show secondSubderiv phi xbar vbar w < ⊤
      have hlt : subderiv phi xbar w < ⊤ := by rw [hw']; exact EReal.coe_lt_top _
      obtain ⟨i, hi, hi'⟩ := piece_of_subd S hlt
      have hsub := subd S hi hi'
      rw [hw', EReal.coe_eq_coe_iff] at hsub
      obtain ⟨t0, ht0', B, M, hcon⟩ := constr S hi hi'
      obtain ⟨τ, z, hτ, hτt, hz, hwz⟩ := seq_of_constr ht0' hcon
      have hF := tend_F (fun k => (hτ k).1) hτt (hwz w)
      refine lt_of_le_of_lt ?_ (EReal.coe_lt_top (M + ‖vbar‖ * B))
      unfold secondSubderiv
      apply Filter.liminf_le_of_frequently_le'
      apply hF.frequently
      refine Frequently.of_forall fun k => ?_
      have hτk := (hτ k).1
      have e : xbar + τ k • (w + (τ k / 2) • z k) = xbar + τ k • w + (τ k ^ 2 / 2) • z k := by
        rw [smul_add, smul_smul, ← add_assoc, show τ k * (τ k / 2) = τ k ^ 2 / 2 by ring]
      have hzk := (hz k).2
      rw [← hsub] at hzk
      show delta2 phi xbar vbar (w + (τ k / 2) • z k) (τ k) ≤ _
      unfold delta2
      rw [e]
      refine (er_ub (S.hbot _) hzk (by positivity)).trans ?_
      rw [EReal.coe_le_coe_iff, inner_add_right, real_inner_smul_right]
      have e3 : ((phi xbar).toReal + τ k * ⟪vbar, w⟫_ℝ + τ k ^ 2 / 2 * M -
          ((phi xbar).toReal + τ k * (⟪vbar, w⟫_ℝ + τ k / 2 * ⟪vbar, z k⟫_ℝ))) * (2 / τ k ^ 2)
          = M - ⟪vbar, z k⟫_ℝ := by
        field_simp; ring
      rw [e3]
      have h4 := (abs_le.mp (abs_real_inner_le_norm vbar (z k))).1
      have h5 : ‖vbar‖ * ‖z k‖ ≤ ‖vbar‖ * B := mul_le_mul_of_nonneg_left (hz k).1 (norm_nonneg _)
      linarith
    · intro hw
      have hw' : secondSubderiv phi xbar vbar w < ⊤ := hw
      show subderiv phi xbar w = ((⟪vbar, w⟫_ℝ : ℝ) : EReal)
      obtain ⟨M, hM1, -⟩ := EReal.lt_iff_exists_real_btwn.mp hw'
      unfold secondSubderiv at hM1
      have hfr := Filter.frequently_lt_of_liminf_lt (h := hM1)
      apply er_squeeze
      · intro ε hε
        unfold subderiv
        apply Filter.liminf_le_of_frequently_le'
        have hev := (ev_F w one_pos).and (ev_cont' w
          (g := fun p : ℝ × E n => ⟪vbar, p.2⟫_ℝ + M * p.1 / 2) (by fun_prop)
          (a := ⟪vbar, w⟫_ℝ + ε) (by simp; linarith))
        refine (hfr.and_eventually hev).mono fun p hp => ?_
        obtain ⟨hp1, ⟨hp2, -, -⟩, hp3⟩ := hp
        have hp1' : delta2 phi xbar vbar p.2 p.1 < (M : EReal) := hp1
        unfold delta2 at hp1'
        have h4 := er_div hp1' (div_pos two_pos (pow_pos hp2 2))
        refine (er_ub (S.hbot _) h4 (inv_nonneg.mpr hp2.le)).trans ?_
        rw [EReal.coe_le_coe_iff]
        have e : ((phi xbar).toReal + p.1 * ⟪vbar, p.2⟫_ℝ + M / (2 / p.1 ^ 2) -
            (phi xbar).toReal) * p.1⁻¹ = ⟪vbar, p.2⟫_ℝ + M * p.1 / 2 := by
          field_simp; ring
        rw [e]; exact hp3.le
      · intro ε hε
        unfold subderiv
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        have hγw : 0 < min 1 (γ / (‖w‖ + 1)) := lt_min one_pos (by positivity)
        have hev := (ev_F w hγw).and (ev_cont w
          (g := fun p : ℝ × E n => ⟪vbar, p.2⟫_ℝ - r / 2 * p.1 * ‖p.2‖ ^ 2) (by fun_prop)
          (a := ⟪vbar, w⟫_ℝ - ε) (by simp; linarith))
        filter_upwards [hev] with p hp
        obtain ⟨⟨hp1, hp2, hp3⟩, hp4⟩ := hp
        have hn2 : ‖p.2‖ < ‖w‖ + 1 := by
          have := norm_sub_norm_le p.2 w
          rw [← dist_eq_norm] at this
          have := hp3.trans_le (min_le_left _ _); linarith
        have hn : ‖xbar + p.1 • p.2 - xbar‖ ≤ γ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp1.le]
          have h1 : p.1 < γ / (‖w‖ + 1) := hp2.trans_le (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at h1
          nlinarith [norm_nonneg p.2]
        have h5 := hpx _ hn
        rw [add_sub_cancel_left] at h5
        refine le_trans ?_ (er_lb h5 (inv_pos.mpr hp1))
        rw [EReal.coe_le_coe_iff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hp1.le]
        have e : ((phi xbar).toReal + p.1 * ⟪vbar, p.2⟫_ℝ - r / 2 * (p.1 * ‖p.2‖) ^ 2 -
            (phi xbar).toReal) * p.1⁻¹ = ⟪vbar, p.2⟫_ℝ - r / 2 * p.1 * ‖p.2‖ ^ 2 := by
          field_simp; ring
        rw [e]; linarith

theorem solution {n m : ℕ} (phi : E n → EReal) (theta : E m → EReal)
    (f : E n → E m) (xbar : E n)
    (h : IsFullySubamenableRep phi theta f xbar) :
    NonconvexSplitting.Shared.LimitingSubdiff phi xbar = proxSubdiff phi xbar ∧
    (∀ w ∈ tangentCone (f ⁻¹' dom theta) xbar,
      ∃ c : ℝ, subderiv phi xbar w = (c : EReal) ∧
        (secondTangentSet
          {p : E n × ℝ | phi p.1 ≤ (p.2 : EReal)}
          (xbar, (phi xbar).toReal) (w, c)).Nonempty) ∧
    ∀ vbar ∈ NonconvexSplitting.Shared.LimitingSubdiff phi xbar,
      criticalCone phi xbar vbar = dom (secondSubderiv phi xbar vbar) :=
  Fb20.thm44 phi theta f xbar h
