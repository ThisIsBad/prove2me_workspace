import Mathlib
import Definitions.Def_SilverRateSC_repairPhi
import Definitions.Def_SilverRateSC_IsTransfer
import Definitions.Def_SilverRateSC_IsLocalComponent
import Definitions.Def_SilverRateSC_envSupp
import Definitions.Def_SilverRateSC_bridgePhi
import Definitions.Def_SilverRateSC_pOf
import Definitions.Def_SilverRateSC_score
import Definitions.Def_SilverRateSC_costV
import Definitions.Def_SilverRateSC_IsRepairSelection
import Definitions.Def_SilverRateSC_repairChain
import Definitions.Def_SilverRateSC_arcK
import Definitions.Def_OrabonaOL_OGD_IsEuclideanProj
import Definitions.Def_SilverRateSC_aBeta
import Definitions.Def_SilverRateSC_etaGap
import Definitions.Def_SilverRateSC_worstDist
import Definitions.Def_SilverRateSC_worstGap

namespace P_lemma_3_2
open scoped InnerProductSpace

open SilverRateSC

lemma sr_grad {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ x y, Φ x + ⟪P x, y - x⟫_ℝ ≤ Φ y) (h2 : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin 2)) : HasGradientAt Φ (P x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds x hc] with y hy
  have hy' : ‖y - x‖ < c := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have a1 := h1 x y
  have a2 := h1 y x
  have a3 : ⟪P y, x - y⟫_ℝ = - ⟪P x, y - x⟫_ℝ - ⟪P y - P x, y - x⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right]; ring
  have a4 : ⟪P y - P x, y - x⟫_ℝ ≤ ‖y - x‖ * ‖y - x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h2 y x) (norm_nonneg _))
  have a5 := norm_nonneg (y - x)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

lemma sr_smooth {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ x y, Φ x + ⟪P x, y - x⟫_ℝ ≤ Φ y) (h2 : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖) :
    KatyushaNs.IsConvexLSmooth 1 Φ := by
  refine ⟨⟨convex_univ, ?_⟩, fun x => (sr_grad h1 h2 x).differentiableAt, ?_⟩
  · intro x _ y _ a b ha hb hab
    have e1 := mul_le_mul_of_nonneg_left (h1 (a • x + b • y) x) ha
    have e2 := mul_le_mul_of_nonneg_left (h1 (a • x + b • y) y) hb
    have e3 : a * ⟪P (a • x + b • y), x - (a • x + b • y)⟫_ℝ +
        b * ⟪P (a • x + b • y), y - (a • x + b • y)⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        module
      rw [this, inner_zero_right]
    simp only [smul_eq_mul]
    have e4 : Φ (a • x + b • y) = a * Φ (a • x + b • y) + b * Φ (a • x + b • y) := by
      rw [← add_mul, hab, one_mul]
    rw [e4]
    linarith
  · intro x y
    rw [(sr_grad h1 h2 x).gradient, (sr_grad h1 h2 y).gradient, one_mul]
    exact h2 x y

/-- the projection onto a compact convex nonempty set, by its variational inequality -/
lemma sr_proj {K : Set (EuclideanSpace ℝ (Fin 2))} (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hK0 : K.Nonempty) : ∃ P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0 := by
  have : ∀ x, ∃ p, p ∈ K ∧ ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0 := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_norm_eq_iInf_of_complete_convex hK0 hKc.isComplete hKcv x
    exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hKcv hp).1 hpe⟩
  choose P hP using this
  exact ⟨P, hP⟩

lemma sr_greatest {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) :
    IsGreatest ((fun g => ⟪g, x⟫_ℝ - ‖g‖ ^ 2 / 2) '' K) (⟪p, x⟫_ℝ - ‖p‖ ^ 2 / 2) := by
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have h := hv g hg
  have h2 : 0 ≤ ⟪g - p, g - p⟫_ℝ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right] at h h2
  simp only [← real_inner_self_eq_norm_sq]
  rw [real_inner_comm x g, real_inner_comm x p]
  rw [real_inner_comm p g] at h2
  linarith

lemma sr_env_eq {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) :
    envSupp K x = ⟪p, x⟫_ℝ - ‖p‖ ^ 2 / 2 := (sr_greatest hp hv).csSup_eq

lemma sr_env_ge {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ K) : ⟪g, x⟫_ℝ - ‖g‖ ^ 2 / 2 ≤ envSupp K x := by
  rw [sr_env_eq hp hv]
  exact (sr_greatest hp hv).2 ⟨g, hg, rfl⟩

lemma sr_nonexp {K : Set (EuclideanSpace ℝ (Fin 2))} {x y p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0)
    (hq : q ∈ K) (hw : ∀ w ∈ K, ⟪y - q, w - q⟫_ℝ ≤ 0) : ‖p - q‖ ≤ ‖x - y‖ := by
  have h1 := hv q hq
  have h2 := hw p hp
  have h3 : ‖p - q‖ * ‖p - q‖ ≤ ⟪x - y, p - q⟫_ℝ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    have e : ⟪x - y, p - q⟫_ℝ - ⟪p - q, p - q⟫_ℝ =
        - ⟪x - p, q - p⟫_ℝ - ⟪y - q, p - q⟫_ℝ := by
      rw [← neg_sub p q, inner_neg_right]
      simp only [inner_sub_left]
      ring
    linarith
  have h4 := real_inner_le_norm (x - y) (p - q)
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (h3.trans h4) h0

lemma sr_env_sub {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x y : EuclideanSpace ℝ (Fin 2)) :
    envSupp K (x - zo) + ⟪P (x - zo), y - x⟫_ℝ ≤ envSupp K (y - zo) := by
  have h := sr_env_ge (hP (y - zo)).1 (hP (y - zo)).2 (hP (x - zo)).1
  rw [sr_env_eq (hP (x - zo)).1 (hP (x - zo)).2]
  have e : ⟪P (x - zo), y - zo⟫_ℝ = ⟪P (x - zo), x - zo⟫_ℝ + ⟪P (x - zo), y - x⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  linarith

lemma sr_env_ne {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x y : EuclideanSpace ℝ (Fin 2)) :
    ‖P (x - zo) - P (y - zo)‖ ≤ ‖x - y‖ := by
  have := sr_nonexp (hP (x - zo)).1 (hP (x - zo)).2 (hP (y - zo)).1 (hP (y - zo)).2
  simpa using this

lemma sr_env_grad {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z => envSupp K (z - zo)) x = P (x - zo) :=
  (sr_grad (P := fun z => P (z - zo)) (sr_env_sub hP zo) (sr_env_ne hP zo) x).gradient

lemma sr_env_nonneg {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ envSupp K x := by
  have := sr_env_ge (hP x).1 (hP x).2 hK0
  simpa using this

lemma sr_inner (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [real_inner_comm]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

lemma sr_env_zero {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (zo : EuclideanSpace ℝ (Fin 2))
    (hq : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0)
    (θ ℓ : ℝ) (h1 : ∀ g ∈ K, -g 1 ≤ g 0 / θ) (h2 : 0 ≤ zo 1)
    (h3 : ℓ + zo 1 / θ ≤ zo 0) (X Y : ℝ) (hX : X ≤ ℓ) (hY : 0 ≤ Y) :
    envSupp K (!₂[X, Y] - zo) = 0 := by
  apply le_antisymm _ (sr_env_nonneg hP hK0 _)
  obtain ⟨hp, hv⟩ := hP (!₂[X, Y] - zo)
  rw [sr_env_eq hp hv]
  set p := P (!₂[X, Y] - zo)
  have : ⟪p, !₂[X, Y] - zo⟫_ℝ ≤ 0 := by
    rw [sr_inner]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨a, b⟩ := hq p hp
    have c := h1 p hp
    have e1 : p 0 * (X - zo 0) ≤ p 0 * (-(zo 1 / θ)) := mul_le_mul_of_nonneg_left (by linarith) a
    have e2 : -p 1 * zo 1 ≤ p 0 / θ * zo 1 := mul_le_mul_of_nonneg_right c h2
    have e3 : p 0 / θ * zo 1 = p 0 * (zo 1 / θ) := by ring
    nlinarith
  nlinarith [sq_nonneg ‖p‖]

lemma sr_env_flat {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (zo : EuclideanSpace ℝ (Fin 2)) (hq : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0)
    (h1 : ∀ g ∈ K, !₂[g 0, 0] ∈ K) (X Y : ℝ) (hY : zo 1 ≤ Y) :
    gradient (fun z => envSupp K (z - zo)) !₂[X, Y] 1 = 0 := by
  rw [sr_env_grad hP]
  obtain ⟨hp, hv⟩ := hP (!₂[X, Y] - zo)
  set p := P (!₂[X, Y] - zo)
  have := hv _ (h1 p hp)
  rw [sr_inner] at this
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  have h2 := (hq p hp).2
  nlinarith

lemma sr_chi_nil (κ : ℝ) : chiGap κ [] = 1 := by simp [chiGap]

lemma sr_chi_cons (κ h : ℝ) (hs : List ℝ) : chiGap κ (h :: hs) = (1 - h / κ) * chiGap κ hs := by
  simp [chiGap]

lemma sr_chi_append (κ : ℝ) (l₁ l₂ : List ℝ) :
    chiGap κ (l₁ ++ l₂) = chiGap κ l₁ * chiGap κ l₂ := by
  simp [chiGap]

lemma sr_chi_take_succ (κ : ℝ) (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    chiGap κ (hs.take (j + 1)) = chiGap κ (hs.take j) * (1 - hs.getD j 0 / κ) := by
  rw [List.take_add_one, sr_chi_append]
  simp [chiGap, hj]

lemma sr_chi_bounds (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) :
    0 < chiGap κ hs ∧ chiGap κ hs ≤ 1 ∧ 1 - hs.sum / κ ≤ chiGap κ hs := by
  induction hs with
  | nil => simp [chiGap]
  | cons h hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, b⟩ := hh h List.mem_cons_self
    have c1 : 0 ≤ h / κ := div_nonneg a hκ.le
    have c2 : h / κ < 1 := (div_lt_one hκ).2 b
    rw [sr_chi_cons]
    refine ⟨mul_pos (by linarith) i1, by nlinarith, ?_⟩
    rw [List.sum_cons, add_div]
    nlinarith

lemma sr_chi_take (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (j : ℕ) :
    chiGap κ hs ≤ chiGap κ (hs.take j) ∧ chiGap κ (hs.take j) ≤ 1 := by
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ hκ (hs.take j) (fun x hx => hh x (List.mem_of_mem_take hx))
  obtain ⟨b1, b2, _⟩ := sr_chi_bounds κ hκ (hs.drop j) (fun x hx => hh x (List.mem_of_mem_drop hx))
  refine ⟨?_, a2⟩
  have := sr_chi_append κ (hs.take j) (hs.drop j)
  rw [List.take_append_drop] at this
  rw [this]; nlinarith

lemma sr_delta (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) :
    0 < deltaH κ hs ℓ D ∧
    D * etaGap κ hs ℓ D = deltaH κ hs ℓ D * (2 + (κ - 1) * (1 - chiGap κ hs)) ∧
    D * etaGap κ hs ℓ D = chiGap κ hs * (ℓ + D) - ℓ := by
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ (by linarith) hs hh
  have h1 : 0 < 2 + (κ - 1) * (1 - chiGap κ hs) := by
    have := mul_nonneg (show 0 ≤ κ - 1 by linarith) (show 0 ≤ 1 - chiGap κ hs by linarith)
    linarith
  refine ⟨div_pos (mul_pos hD hη) h1, ?_, ?_⟩
  · unfold deltaH; field_simp
  · unfold etaGap; field_simp; ring

lemma sr_getD_lt (hs : List ℝ) (b : ℝ) (j : ℕ) (hj : j < hs.length) :
    (hs ++ [b]).getD j 0 = hs.getD j 0 := by
  rw [List.getD_append _ _ _ _ hj]

lemma sr_getD_last (hs : List ℝ) (b : ℝ) : (hs ++ [b]).getD hs.length 0 = b := by
  simp

lemma sr_step0 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 0 = (1 - h / κ) * z 0 - (1 - 1 / κ) * h / 2 * gradient Φ z 0 + h * f := by
  simp [localStep]

lemma sr_step1 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 1 = (1 - h / κ) * z 1 - (1 - 1 / κ) * h / 2 * gradient Φ z 1 := by
  simp [localStep]

lemma sr_region (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin 2))
    (h1 : z 1 = (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)))
    (h0 : chiGap κ (hs.take j) * (ℓ + D) -
      (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ≤ z 0) :
    2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ repairEll κ hs ℓ D := by
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ hD hh hη
  obtain ⟨c1, c2⟩ := sr_chi_take κ (by linarith) hs hh j
  set δ := deltaH κ hs ℓ D with hδ
  set χ := chiGap κ hs
  set χj := chiGap κ (hs.take j)
  have k1 : 0 ≤ (κ - 1) * δ := mul_nonneg (by linarith) d1.le
  have k2 := mul_le_mul_of_nonneg_left c1 k1
  have k3 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ ℓ + D by linarith)
  have k4 := mul_nonneg k1 (show 0 ≤ 1 - χj by linarith)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  unfold repairEll
  rw [← hδ]
  nlinarith

lemma sr_traj (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length) :
    localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 =
        (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ∧
      chiGap κ (hs.take j) * (ℓ + D) -
        (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ≤
        localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 0 := by
  have hκ0 : 0 < κ := by linarith
  induction j with
  | zero => simp [localIter, sr_chi_nil]
  | succ j ih =>
    obtain ⟨i1, i0⟩ := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := sr_region κ ℓ D hs hκ hℓ hD hh hη j _ i1 i0
    have hg := hΦ _ r1 r2 r3
    have hjl : j < hs.length := by omega
    have hmem : hs.getD j 0 ∈ hs := by
      rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _
    obtain ⟨m1, m2⟩ := hh _ hmem
    rw [sr_chi_take_succ κ hs j hjl]
    simp only [localIter]
    rw [sr_step0, sr_step1, hg, sr_getD_lt _ _ _ hjl]
    set z := localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j
    set δ := deltaH κ hs ℓ D
    set χj := chiGap κ (hs.take j)
    set h := hs.getD j 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [i1]; field_simp; ring
    · have e1 : 0 ≤ 1 - h / κ := by
        have := (div_lt_one hκ0).2 m2; linarith
      have e2 := mul_le_mul_of_nonneg_left i0 e1
      have e3 := mul_nonneg m1 (hf (j + 1))
      have e4 : χj * (1 - h / κ) * (ℓ + D) - (κ - 1) / 2 * δ * (1 - χj * (1 - h / κ)) =
          (1 - h / κ) * (χj * (ℓ + D) - (κ - 1) / 2 * δ * (1 - χj)) - (1 - 1 / κ) * h / 2 * δ := by
        field_simp; ring
      rw [e4]; linarith

lemma sr_traj_reg (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length) :
    2 * deltaH κ hs ℓ D + ℓ ≤ localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 0 -
        localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ∧
      0 ≤ localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ∧
      localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ≤ repairEll κ hs ℓ D := by
  obtain ⟨h1, h0⟩ := sr_traj κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf j hj
  exact sr_region κ ℓ D hs hκ hℓ hD hh hη j _ h1 h0

lemma sr_out (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b ℓ' : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    outExcess κ Φ hs b ℓ D ℓ' f = repairEll κ hs ℓ D +
      (1 - 1 / κ) * b / 2 * chiGap κ hs * deltaH κ hs ℓ D - ℓ' := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h1, h0⟩ := sr_traj κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf hs.length le_rfl
  obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf hs.length le_rfl
  have hg := hΦ _ r1 r2 r3
  unfold outExcess
  simp only [localIter]
  rw [sr_step1, hg, h1, List.take_length, sr_getD_last]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  unfold repairEll
  field_simp
  ring

lemma sr_same (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (hΨ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Ψ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length + 1) :
    localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j = localIter κ Ψ (hs ++ [b]) f !₂[ℓ + D, 0] j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf j (by omega)
    have g1 := hΦ _ r1 r2 r3
    have g2 := hΨ _ r1 r2 r3
    simp only [localIter]
    rw [← ih]
    unfold localStep
    rw [g1, g2]

lemma sr_nsq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sr_inner]; ring

/-- the clamp to `[0, d]` -/
noncomputable def srClamp (d u : ℝ) : ℝ := max 0 (min d u)

lemma sr_hub (d u v : ℝ) (hd : 0 < d) : SilverRateLB.oneSidedHuber d u + srClamp d u * (v - u) ≤
    SilverRateLB.oneSidedHuber d v := by
  unfold SilverRateLB.oneSidedHuber srClamp
  rcases le_total u 0 with hu | hu
  · have e : max 0 (min d u) = 0 := max_eq_left ((min_le_right _ _).trans hu)
    rw [e, if_pos hu]
    split_ifs with h1 h2
    · simp
    · nlinarith [sq_nonneg v]
    · nlinarith
  · rcases le_total u d with hu2 | hu2
    · have e : max 0 (min d u) = u := by rw [min_eq_right hu2, max_eq_right hu]
      rw [e]
      have e2 : (if u ≤ 0 then 0 else if u ≤ d then u ^ 2 / 2 else d * u - d ^ 2 / 2) = u ^ 2 / 2 := by
        split_ifs with h1
        · have : u = 0 := le_antisymm h1 hu
          rw [this]; simp
        · rfl
      rw [e2]
      split_ifs with h1 h2
      · nlinarith [sq_nonneg u, mul_nonneg hu (neg_nonneg.2 h1)]
      · nlinarith [sq_nonneg (u - v)]
      · push Not at h1 h2
        nlinarith [mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 h2.le), sq_nonneg (d - u)]
    · have e : max 0 (min d u) = d := by rw [min_eq_left hu2, max_eq_right hd.le]
      rw [e]
      have e2 : (if u ≤ 0 then 0 else if u ≤ d then u ^ 2 / 2 else d * u - d ^ 2 / 2) =
          d * u - d ^ 2 / 2 := by
        split_ifs with h1 h3
        · linarith
        · have : u = d := le_antisymm h3 hu2
          rw [this]; ring
        · rfl
      rw [e2]
      split_ifs with h1 h2
      · nlinarith [mul_nonneg hd.le (neg_nonneg.2 h1), sq_nonneg d]
      · nlinarith [sq_nonneg (d - v)]
      · linarith

lemma sr_clamp_lip (d u v : ℝ) : |srClamp d u - srClamp d v| ≤ |u - v| := by
  unfold srClamp
  rw [abs_le]
  have h1 := le_abs_self (u - v)
  have h2 := neg_abs_le (u - v)
  have h3 := abs_nonneg (u - v)
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine max_le (add_nonneg (le_max_left _ _) h3) ?_
    rcases le_total d u with h | h
    · rw [min_eq_left h]
      have := min_le_left d v
      have := le_max_right 0 d
      linarith
    · rw [min_eq_right h]
      have := min_le_right d v
      have := le_max_right 0 u
      linarith
  · rw [sub_le_iff_le_add]
    refine max_le (add_nonneg h3 (le_max_left _ _)) ?_
    rcases le_total d v with h | h
    · rw [min_eq_left h]
      have := min_le_left d u
      have := le_max_right 0 d
      linarith
    · rw [min_eq_right h]
      have := min_le_right d u
      have := le_max_right 0 v
      linarith

lemma sr_clamp_nonneg (d u : ℝ) : 0 ≤ srClamp d u := le_max_left _ _

noncomputable def srRP (d ℓ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[srClamp (2 * d) (z 0 - z 1 - ℓ) / 2, -(srClamp (2 * d) (z 0 - z 1 - ℓ) / 2)]

lemma sr_rep_sub (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    repairPhi κ hs ℓ D x + ⟪srRP (deltaH κ hs ℓ D) ℓ x, y - x⟫_ℝ ≤ repairPhi κ hs ℓ D y := by
  have := sr_hub (2 * deltaH κ hs ℓ D) (x 0 - x 1 - ℓ) (y 0 - y 1 - ℓ) (by linarith)
  unfold repairPhi
  rw [sr_inner]
  simp only [srRP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

lemma sr_rep_ne (d ℓ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖srRP d ℓ x - srRP d ℓ y‖ ≤ ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sr_nsq, sr_nsq]
  have h := sr_clamp_lip (2 * d) (x 0 - x 1 - ℓ) (y 0 - y 1 - ℓ)
  have h2 := sq_le_sq.2 h
  simp only [srRP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 - y 0 + (x 1 - y 1))]

lemma sr_rep_grad (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (repairPhi κ hs ℓ D) x = srRP (deltaH κ hs ℓ D) ℓ x :=
  (sr_grad (sr_rep_sub κ ℓ D hs hd) (sr_rep_ne _ _) x).gradient

lemma sr_rep_reg (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1) :
    gradient (repairPhi κ hs ℓ D) z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D] := by
  rw [sr_rep_grad κ ℓ D hs hd]
  have : srClamp (2 * deltaH κ hs ℓ D) (z 0 - z 1 - ℓ) = 2 * deltaH κ hs ℓ D := by
    unfold srClamp
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  unfold srRP
  rw [this, mul_div_cancel_left₀ _ (two_ne_zero)]

lemma sr_rep_comp (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D) :
    IsLocalComponent (repairPhi κ hs ℓ D) ℓ := by
  refine ⟨?_, sr_smooth (sr_rep_sub κ ℓ D hs hd) (sr_rep_ne _ _), ?_, ?_⟩
  · intro z
    unfold repairPhi SilverRateLB.oneSidedHuber
    split_ifs with h1 h2
    · simp
    · positivity
    · push Not at h1 h2
      have := mul_pos hd (sub_pos.2 h2)
      nlinarith [sq_nonneg (deltaH κ hs ℓ D)]
  · intro z
    rw [sr_rep_grad κ ℓ D hs hd]
    have := sr_clamp_nonneg (2 * deltaH κ hs ℓ D) (z 0 - z 1 - ℓ)
    simp only [srRP, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · intro X Y hX hY
    unfold repairPhi SilverRateLB.oneSidedHuber
    rw [if_pos (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)]
    simp

theorem lemma_3_2 (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) :
    IsLocalComponent (repairPhi κ hs ℓ D) ℓ ∧
      ∀ b : ℝ, 0 < b → ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        IsTransfer κ (repairPhi κ hs ℓ D) hs b ℓ D (repairEll κ hs ℓ D) f ∧
        outExcess κ (repairPhi κ hs ℓ D) hs b ℓ D (repairEll κ hs ℓ D) f / D =
          (1 - 1 / κ) * b * chiGap κ hs * etaGap κ hs ℓ D /
            (2 * (2 + (κ - 1) * (1 - chiGap κ hs))) ∧
        repairEll κ hs ℓ D / outExcess κ (repairPhi κ hs ℓ D) hs b ℓ D (repairEll κ hs ℓ D) f =
          κ * (1 - chiGap κ hs) / (b * chiGap κ hs) := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ hD hh hη
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ hκ0 hs hh
  refine ⟨sr_rep_comp κ ℓ D hs d1, fun b hb f hf => ?_⟩
  have hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D →
      gradient (repairPhi κ hs ℓ D) z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D] :=
    fun z hz _ _ => sr_rep_reg κ ℓ D hs d1 z hz
  have ho := sr_out κ ℓ D hs hκ hℓ hD hh hη _ hΦ b (repairEll κ hs ℓ D) f hf
  have hk : 0 < 1 - 1 / κ := by
    have := (div_lt_one hκ0).2 hκ; linarith
  have h2 : 0 < 2 + (κ - 1) * (1 - chiGap κ hs) := by
    have := mul_nonneg (show 0 ≤ κ - 1 by linarith) (show 0 ≤ 1 - chiGap κ hs by linarith)
    linarith
  have hk1 : κ - 1 ≠ 0 := by linarith
  refine ⟨⟨fun j hj => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη _ hΦ b f hf j hj
    exact ⟨by linarith, r2, r3⟩
  · rw [ho]
    have : 0 < (1 - 1 / κ) * b / 2 * chiGap κ hs * deltaH κ hs ℓ D := by positivity
    linarith
  · rw [ho]
    unfold deltaH
    field_simp
    ring
  · rw [ho]
    unfold repairEll
    have := d1.ne'
    have e : (κ - 1) * (1 - chiGap κ hs) * deltaH κ hs ℓ D / 2 + (1 - 1 / κ) * b / 2 * chiGap κ hs *
        deltaH κ hs ℓ D - (κ - 1) * (1 - chiGap κ hs) * deltaH κ hs ℓ D / 2 =
        (κ - 1) * b * chiGap κ hs * deltaH κ hs ℓ D / (2 * κ) := by
      field_simp; ring
    rw [e]
    field_simp

end P_lemma_3_2

namespace P_lemma_3_3
open scoped InnerProductSpace

open SilverRateSC

lemma sr_grad {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ x y, Φ x + ⟪P x, y - x⟫_ℝ ≤ Φ y) (h2 : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin 2)) : HasGradientAt Φ (P x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds x hc] with y hy
  have hy' : ‖y - x‖ < c := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have a1 := h1 x y
  have a2 := h1 y x
  have a3 : ⟪P y, x - y⟫_ℝ = - ⟪P x, y - x⟫_ℝ - ⟪P y - P x, y - x⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right]; ring
  have a4 : ⟪P y - P x, y - x⟫_ℝ ≤ ‖y - x‖ * ‖y - x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h2 y x) (norm_nonneg _))
  have a5 := norm_nonneg (y - x)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

lemma sr_smooth {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ x y, Φ x + ⟪P x, y - x⟫_ℝ ≤ Φ y) (h2 : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖) :
    KatyushaNs.IsConvexLSmooth 1 Φ := by
  refine ⟨⟨convex_univ, ?_⟩, fun x => (sr_grad h1 h2 x).differentiableAt, ?_⟩
  · intro x _ y _ a b ha hb hab
    have e1 := mul_le_mul_of_nonneg_left (h1 (a • x + b • y) x) ha
    have e2 := mul_le_mul_of_nonneg_left (h1 (a • x + b • y) y) hb
    have e3 : a * ⟪P (a • x + b • y), x - (a • x + b • y)⟫_ℝ +
        b * ⟪P (a • x + b • y), y - (a • x + b • y)⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        module
      rw [this, inner_zero_right]
    simp only [smul_eq_mul]
    have e4 : Φ (a • x + b • y) = a * Φ (a • x + b • y) + b * Φ (a • x + b • y) := by
      rw [← add_mul, hab, one_mul]
    rw [e4]
    linarith
  · intro x y
    rw [(sr_grad h1 h2 x).gradient, (sr_grad h1 h2 y).gradient, one_mul]
    exact h2 x y

/-- the projection onto a compact convex nonempty set, by its variational inequality -/
lemma sr_proj {K : Set (EuclideanSpace ℝ (Fin 2))} (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hK0 : K.Nonempty) : ∃ P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0 := by
  have : ∀ x, ∃ p, p ∈ K ∧ ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0 := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_norm_eq_iInf_of_complete_convex hK0 hKc.isComplete hKcv x
    exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hKcv hp).1 hpe⟩
  choose P hP using this
  exact ⟨P, hP⟩

lemma sr_greatest {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) :
    IsGreatest ((fun g => ⟪g, x⟫_ℝ - ‖g‖ ^ 2 / 2) '' K) (⟪p, x⟫_ℝ - ‖p‖ ^ 2 / 2) := by
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have h := hv g hg
  have h2 : 0 ≤ ⟪g - p, g - p⟫_ℝ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right] at h h2
  simp only [← real_inner_self_eq_norm_sq]
  rw [real_inner_comm x g, real_inner_comm x p]
  rw [real_inner_comm p g] at h2
  linarith

lemma sr_env_eq {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) :
    envSupp K x = ⟪p, x⟫_ℝ - ‖p‖ ^ 2 / 2 := (sr_greatest hp hv).csSup_eq

lemma sr_env_ge {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ K) : ⟪g, x⟫_ℝ - ‖g‖ ^ 2 / 2 ≤ envSupp K x := by
  rw [sr_env_eq hp hv]
  exact (sr_greatest hp hv).2 ⟨g, hg, rfl⟩

lemma sr_nonexp {K : Set (EuclideanSpace ℝ (Fin 2))} {x y p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0)
    (hq : q ∈ K) (hw : ∀ w ∈ K, ⟪y - q, w - q⟫_ℝ ≤ 0) : ‖p - q‖ ≤ ‖x - y‖ := by
  have h1 := hv q hq
  have h2 := hw p hp
  have h3 : ‖p - q‖ * ‖p - q‖ ≤ ⟪x - y, p - q⟫_ℝ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    have e : ⟪x - y, p - q⟫_ℝ - ⟪p - q, p - q⟫_ℝ =
        - ⟪x - p, q - p⟫_ℝ - ⟪y - q, p - q⟫_ℝ := by
      rw [← neg_sub p q, inner_neg_right]
      simp only [inner_sub_left]
      ring
    linarith
  have h4 := real_inner_le_norm (x - y) (p - q)
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (h3.trans h4) h0

lemma sr_env_sub {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x y : EuclideanSpace ℝ (Fin 2)) :
    envSupp K (x - zo) + ⟪P (x - zo), y - x⟫_ℝ ≤ envSupp K (y - zo) := by
  have h := sr_env_ge (hP (y - zo)).1 (hP (y - zo)).2 (hP (x - zo)).1
  rw [sr_env_eq (hP (x - zo)).1 (hP (x - zo)).2]
  have e : ⟪P (x - zo), y - zo⟫_ℝ = ⟪P (x - zo), x - zo⟫_ℝ + ⟪P (x - zo), y - x⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  linarith

lemma sr_env_ne {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x y : EuclideanSpace ℝ (Fin 2)) :
    ‖P (x - zo) - P (y - zo)‖ ≤ ‖x - y‖ := by
  have := sr_nonexp (hP (x - zo)).1 (hP (x - zo)).2 (hP (y - zo)).1 (hP (y - zo)).2
  simpa using this

lemma sr_env_grad {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z => envSupp K (z - zo)) x = P (x - zo) :=
  (sr_grad (P := fun z => P (z - zo)) (sr_env_sub hP zo) (sr_env_ne hP zo) x).gradient

lemma sr_env_nonneg {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ envSupp K x := by
  have := sr_env_ge (hP x).1 (hP x).2 hK0
  simpa using this

lemma sr_inner (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [real_inner_comm]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

lemma sr_env_zero {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (zo : EuclideanSpace ℝ (Fin 2))
    (hq : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0)
    (θ ℓ : ℝ) (h1 : ∀ g ∈ K, -g 1 ≤ g 0 / θ) (h2 : 0 ≤ zo 1)
    (h3 : ℓ + zo 1 / θ ≤ zo 0) (X Y : ℝ) (hX : X ≤ ℓ) (hY : 0 ≤ Y) :
    envSupp K (!₂[X, Y] - zo) = 0 := by
  apply le_antisymm _ (sr_env_nonneg hP hK0 _)
  obtain ⟨hp, hv⟩ := hP (!₂[X, Y] - zo)
  rw [sr_env_eq hp hv]
  set p := P (!₂[X, Y] - zo)
  have : ⟪p, !₂[X, Y] - zo⟫_ℝ ≤ 0 := by
    rw [sr_inner]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨a, b⟩ := hq p hp
    have c := h1 p hp
    have e1 : p 0 * (X - zo 0) ≤ p 0 * (-(zo 1 / θ)) := mul_le_mul_of_nonneg_left (by linarith) a
    have e2 : -p 1 * zo 1 ≤ p 0 / θ * zo 1 := mul_le_mul_of_nonneg_right c h2
    have e3 : p 0 / θ * zo 1 = p 0 * (zo 1 / θ) := by ring
    nlinarith
  nlinarith [sq_nonneg ‖p‖]

lemma sr_env_flat {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (zo : EuclideanSpace ℝ (Fin 2)) (hq : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0)
    (h1 : ∀ g ∈ K, !₂[g 0, 0] ∈ K) (X Y : ℝ) (hY : zo 1 ≤ Y) :
    gradient (fun z => envSupp K (z - zo)) !₂[X, Y] 1 = 0 := by
  rw [sr_env_grad hP]
  obtain ⟨hp, hv⟩ := hP (!₂[X, Y] - zo)
  set p := P (!₂[X, Y] - zo)
  have := hv _ (h1 p hp)
  rw [sr_inner] at this
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  have h2 := (hq p hp).2
  nlinarith

lemma sr_chi_nil (κ : ℝ) : chiGap κ [] = 1 := by simp [chiGap]

lemma sr_chi_cons (κ h : ℝ) (hs : List ℝ) : chiGap κ (h :: hs) = (1 - h / κ) * chiGap κ hs := by
  simp [chiGap]

lemma sr_chi_append (κ : ℝ) (l₁ l₂ : List ℝ) :
    chiGap κ (l₁ ++ l₂) = chiGap κ l₁ * chiGap κ l₂ := by
  simp [chiGap]

lemma sr_chi_take_succ (κ : ℝ) (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    chiGap κ (hs.take (j + 1)) = chiGap κ (hs.take j) * (1 - hs.getD j 0 / κ) := by
  rw [List.take_add_one, sr_chi_append]
  simp [chiGap, hj]

lemma sr_chi_bounds (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) :
    0 < chiGap κ hs ∧ chiGap κ hs ≤ 1 ∧ 1 - hs.sum / κ ≤ chiGap κ hs := by
  induction hs with
  | nil => simp [chiGap]
  | cons h hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, b⟩ := hh h List.mem_cons_self
    have c1 : 0 ≤ h / κ := div_nonneg a hκ.le
    have c2 : h / κ < 1 := (div_lt_one hκ).2 b
    rw [sr_chi_cons]
    refine ⟨mul_pos (by linarith) i1, by nlinarith, ?_⟩
    rw [List.sum_cons, add_div]
    nlinarith

lemma sr_chi_take (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (j : ℕ) :
    chiGap κ hs ≤ chiGap κ (hs.take j) ∧ chiGap κ (hs.take j) ≤ 1 := by
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ hκ (hs.take j) (fun x hx => hh x (List.mem_of_mem_take hx))
  obtain ⟨b1, b2, _⟩ := sr_chi_bounds κ hκ (hs.drop j) (fun x hx => hh x (List.mem_of_mem_drop hx))
  refine ⟨?_, a2⟩
  have := sr_chi_append κ (hs.take j) (hs.drop j)
  rw [List.take_append_drop] at this
  rw [this]; nlinarith

lemma sr_delta (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) :
    0 < deltaH κ hs ℓ D ∧
    D * etaGap κ hs ℓ D = deltaH κ hs ℓ D * (2 + (κ - 1) * (1 - chiGap κ hs)) ∧
    D * etaGap κ hs ℓ D = chiGap κ hs * (ℓ + D) - ℓ := by
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ (by linarith) hs hh
  have h1 : 0 < 2 + (κ - 1) * (1 - chiGap κ hs) := by
    have := mul_nonneg (show 0 ≤ κ - 1 by linarith) (show 0 ≤ 1 - chiGap κ hs by linarith)
    linarith
  refine ⟨div_pos (mul_pos hD hη) h1, ?_, ?_⟩
  · unfold deltaH; field_simp
  · unfold etaGap; field_simp; ring

lemma sr_getD_lt (hs : List ℝ) (b : ℝ) (j : ℕ) (hj : j < hs.length) :
    (hs ++ [b]).getD j 0 = hs.getD j 0 := by
  rw [List.getD_append _ _ _ _ hj]

lemma sr_getD_last (hs : List ℝ) (b : ℝ) : (hs ++ [b]).getD hs.length 0 = b := by
  simp

lemma sr_step0 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 0 = (1 - h / κ) * z 0 - (1 - 1 / κ) * h / 2 * gradient Φ z 0 + h * f := by
  simp [localStep]

lemma sr_step1 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 1 = (1 - h / κ) * z 1 - (1 - 1 / κ) * h / 2 * gradient Φ z 1 := by
  simp [localStep]

lemma sr_region (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin 2))
    (h1 : z 1 = (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)))
    (h0 : chiGap κ (hs.take j) * (ℓ + D) -
      (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ≤ z 0) :
    2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ repairEll κ hs ℓ D := by
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ hD hh hη
  obtain ⟨c1, c2⟩ := sr_chi_take κ (by linarith) hs hh j
  set δ := deltaH κ hs ℓ D with hδ
  set χ := chiGap κ hs
  set χj := chiGap κ (hs.take j)
  have k1 : 0 ≤ (κ - 1) * δ := mul_nonneg (by linarith) d1.le
  have k2 := mul_le_mul_of_nonneg_left c1 k1
  have k3 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ ℓ + D by linarith)
  have k4 := mul_nonneg k1 (show 0 ≤ 1 - χj by linarith)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  unfold repairEll
  rw [← hδ]
  nlinarith

lemma sr_traj (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length) :
    localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 =
        (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ∧
      chiGap κ (hs.take j) * (ℓ + D) -
        (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ≤
        localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 0 := by
  have hκ0 : 0 < κ := by linarith
  induction j with
  | zero => simp [localIter, sr_chi_nil]
  | succ j ih =>
    obtain ⟨i1, i0⟩ := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := sr_region κ ℓ D hs hκ hℓ hD hh hη j _ i1 i0
    have hg := hΦ _ r1 r2 r3
    have hjl : j < hs.length := by omega
    have hmem : hs.getD j 0 ∈ hs := by
      rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _
    obtain ⟨m1, m2⟩ := hh _ hmem
    rw [sr_chi_take_succ κ hs j hjl]
    simp only [localIter]
    rw [sr_step0, sr_step1, hg, sr_getD_lt _ _ _ hjl]
    set z := localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j
    set δ := deltaH κ hs ℓ D
    set χj := chiGap κ (hs.take j)
    set h := hs.getD j 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [i1]; field_simp; ring
    · have e1 : 0 ≤ 1 - h / κ := by
        have := (div_lt_one hκ0).2 m2; linarith
      have e2 := mul_le_mul_of_nonneg_left i0 e1
      have e3 := mul_nonneg m1 (hf (j + 1))
      have e4 : χj * (1 - h / κ) * (ℓ + D) - (κ - 1) / 2 * δ * (1 - χj * (1 - h / κ)) =
          (1 - h / κ) * (χj * (ℓ + D) - (κ - 1) / 2 * δ * (1 - χj)) - (1 - 1 / κ) * h / 2 * δ := by
        field_simp; ring
      rw [e4]; linarith

lemma sr_traj_reg (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length) :
    2 * deltaH κ hs ℓ D + ℓ ≤ localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 0 -
        localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ∧
      0 ≤ localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ∧
      localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ≤ repairEll κ hs ℓ D := by
  obtain ⟨h1, h0⟩ := sr_traj κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf j hj
  exact sr_region κ ℓ D hs hκ hℓ hD hh hη j _ h1 h0

lemma sr_out (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b ℓ' : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    outExcess κ Φ hs b ℓ D ℓ' f = repairEll κ hs ℓ D +
      (1 - 1 / κ) * b / 2 * chiGap κ hs * deltaH κ hs ℓ D - ℓ' := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h1, h0⟩ := sr_traj κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf hs.length le_rfl
  obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf hs.length le_rfl
  have hg := hΦ _ r1 r2 r3
  unfold outExcess
  simp only [localIter]
  rw [sr_step1, hg, h1, List.take_length, sr_getD_last]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  unfold repairEll
  field_simp
  ring

lemma sr_same (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (hΨ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Ψ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length + 1) :
    localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j = localIter κ Ψ (hs ++ [b]) f !₂[ℓ + D, 0] j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf j (by omega)
    have g1 := hΦ _ r1 r2 r3
    have g2 := hΨ _ r1 r2 r3
    simp only [localIter]
    rw [← ih]
    unfold localStep
    rw [g1, g2]

lemma sr_nsq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sr_inner]; ring

/-- the clamp to `[0, d]` -/
noncomputable def srClamp (d u : ℝ) : ℝ := max 0 (min d u)

lemma sr_hub (d u v : ℝ) (hd : 0 < d) : SilverRateLB.oneSidedHuber d u + srClamp d u * (v - u) ≤
    SilverRateLB.oneSidedHuber d v := by
  unfold SilverRateLB.oneSidedHuber srClamp
  rcases le_total u 0 with hu | hu
  · have e : max 0 (min d u) = 0 := max_eq_left ((min_le_right _ _).trans hu)
    rw [e, if_pos hu]
    split_ifs with h1 h2
    · simp
    · nlinarith [sq_nonneg v]
    · nlinarith
  · rcases le_total u d with hu2 | hu2
    · have e : max 0 (min d u) = u := by rw [min_eq_right hu2, max_eq_right hu]
      rw [e]
      have e2 : (if u ≤ 0 then 0 else if u ≤ d then u ^ 2 / 2 else d * u - d ^ 2 / 2) = u ^ 2 / 2 := by
        split_ifs with h1
        · have : u = 0 := le_antisymm h1 hu
          rw [this]; simp
        · rfl
      rw [e2]
      split_ifs with h1 h2
      · nlinarith [sq_nonneg u, mul_nonneg hu (neg_nonneg.2 h1)]
      · nlinarith [sq_nonneg (u - v)]
      · push Not at h1 h2
        nlinarith [mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 h2.le), sq_nonneg (d - u)]
    · have e : max 0 (min d u) = d := by rw [min_eq_left hu2, max_eq_right hd.le]
      rw [e]
      have e2 : (if u ≤ 0 then 0 else if u ≤ d then u ^ 2 / 2 else d * u - d ^ 2 / 2) =
          d * u - d ^ 2 / 2 := by
        split_ifs with h1 h3
        · linarith
        · have : u = d := le_antisymm h3 hu2
          rw [this]; ring
        · rfl
      rw [e2]
      split_ifs with h1 h2
      · nlinarith [mul_nonneg hd.le (neg_nonneg.2 h1), sq_nonneg d]
      · nlinarith [sq_nonneg (d - v)]
      · linarith

lemma sr_clamp_lip (d u v : ℝ) : |srClamp d u - srClamp d v| ≤ |u - v| := by
  unfold srClamp
  rw [abs_le]
  have h1 := le_abs_self (u - v)
  have h2 := neg_abs_le (u - v)
  have h3 := abs_nonneg (u - v)
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine max_le (add_nonneg (le_max_left _ _) h3) ?_
    rcases le_total d u with h | h
    · rw [min_eq_left h]
      have := min_le_left d v
      have := le_max_right 0 d
      linarith
    · rw [min_eq_right h]
      have := min_le_right d v
      have := le_max_right 0 u
      linarith
  · rw [sub_le_iff_le_add]
    refine max_le (add_nonneg h3 (le_max_left _ _)) ?_
    rcases le_total d v with h | h
    · rw [min_eq_left h]
      have := min_le_left d u
      have := le_max_right 0 d
      linarith
    · rw [min_eq_right h]
      have := min_le_right d u
      have := le_max_right 0 v
      linarith

lemma sr_clamp_nonneg (d u : ℝ) : 0 ≤ srClamp d u := le_max_left _ _

noncomputable def srRP (d ℓ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[srClamp (2 * d) (z 0 - z 1 - ℓ) / 2, -(srClamp (2 * d) (z 0 - z 1 - ℓ) / 2)]

lemma sr_rep_sub (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    repairPhi κ hs ℓ D x + ⟪srRP (deltaH κ hs ℓ D) ℓ x, y - x⟫_ℝ ≤ repairPhi κ hs ℓ D y := by
  have := sr_hub (2 * deltaH κ hs ℓ D) (x 0 - x 1 - ℓ) (y 0 - y 1 - ℓ) (by linarith)
  unfold repairPhi
  rw [sr_inner]
  simp only [srRP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

lemma sr_rep_ne (d ℓ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖srRP d ℓ x - srRP d ℓ y‖ ≤ ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sr_nsq, sr_nsq]
  have h := sr_clamp_lip (2 * d) (x 0 - x 1 - ℓ) (y 0 - y 1 - ℓ)
  have h2 := sq_le_sq.2 h
  simp only [srRP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 - y 0 + (x 1 - y 1))]

lemma sr_rep_grad (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (repairPhi κ hs ℓ D) x = srRP (deltaH κ hs ℓ D) ℓ x :=
  (sr_grad (sr_rep_sub κ ℓ D hs hd) (sr_rep_ne _ _) x).gradient

lemma sr_rep_reg (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1) :
    gradient (repairPhi κ hs ℓ D) z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D] := by
  rw [sr_rep_grad κ ℓ D hs hd]
  have : srClamp (2 * deltaH κ hs ℓ D) (z 0 - z 1 - ℓ) = 2 * deltaH κ hs ℓ D := by
    unfold srClamp
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  unfold srRP
  rw [this, mul_div_cancel_left₀ _ (two_ne_zero)]

lemma sr_rep_comp (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D) :
    IsLocalComponent (repairPhi κ hs ℓ D) ℓ := by
  refine ⟨?_, sr_smooth (sr_rep_sub κ ℓ D hs hd) (sr_rep_ne _ _), ?_, ?_⟩
  · intro z
    unfold repairPhi SilverRateLB.oneSidedHuber
    split_ifs with h1 h2
    · simp
    · positivity
    · push Not at h1 h2
      have := mul_pos hd (sub_pos.2 h2)
      nlinarith [sq_nonneg (deltaH κ hs ℓ D)]
  · intro z
    rw [sr_rep_grad κ ℓ D hs hd]
    have := sr_clamp_nonneg (2 * deltaH κ hs ℓ D) (z 0 - z 1 - ℓ)
    simp only [srRP, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · intro X Y hX hY
    unfold repairPhi SilverRateLB.oneSidedHuber
    rw [if_pos (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)]
    simp

lemma sr_tri_sub (d : ℝ) (hd : 0 < d) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 ≤ g 0 ∧ g 0 ≤ d ∧ -g 1 ≤ g 0 ∧ g 1 ≤ 0 := by
  have h1 : convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {g | 0 ≤ g 0 ∧ g 0 ≤ d ∧ -g 1 ≤ g 0 ∧ g 1 ≤ 0} := by
    apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · simp [hd.le]
      · simp [hd.le]
      · simp [hd.le]
    · intro x hx y hy a b ha hb hab
      obtain ⟨x1, x2, x3, x4⟩ := hx
      obtain ⟨y1, y2, y3, y4⟩ := hy
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      refine ⟨by positivity, ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left x2 ha
        have := mul_le_mul_of_nonneg_left y2 hb
        have : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
        linarith
      · nlinarith [mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left y3 hb]
      · nlinarith [mul_nonneg ha (neg_nonneg.2 x4), mul_nonneg hb (neg_nonneg.2 y4)]
  exact h1 hg

lemma sr_tri_flat (d : ℝ) (hd : 0 < d) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2)))) :
    !₂[g 0, 0] ∈ convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨h1, h2, _, _⟩ := sr_tri_sub d hd hg
  have a0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have a1 : !₂[d, 0] ∈
      convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have := convex_convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) a0 a1
    (show 0 ≤ 1 - g 0 / d by have := (div_le_one hd).2 h2; linarith)
    (show 0 ≤ g 0 / d by positivity) (by ring)
  convert this using 1
  ext i
  fin_cases i <;> simp [hd.ne']

lemma sr_br_eq (κ ℓ D : ℝ) (hs : List ℝ) : bridgePhi κ hs ℓ D =
    fun z => envSupp (bridgeK κ hs ℓ D)
      (z - !₂[ℓ + bridgeEll κ hs ℓ D, bridgeEll κ hs ℓ D]) := by
  funext z
  unfold bridgePhi
  congr 1
  ext i
  fin_cases i
  · simp; ring
  · simp

/-- everything on the bridge -/
lemma sr_br (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) :
    IsLocalComponent (bridgePhi κ hs ℓ D) ℓ ∧
    IsFlatAbove (bridgePhi κ hs ℓ D) (bridgeEll κ hs ℓ D) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D →
      gradient (bridgePhi κ hs ℓ D) z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D]) := by
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ hD hh hη
  have hE : 0 < bridgeEll κ hs ℓ D := by unfold bridgeEll; positivity
  have hEe : bridgeEll κ hs ℓ D = repairEll κ hs ℓ D + deltaH κ hs ℓ D := by
    unfold bridgeEll repairEll; rw [d2]; ring
  have hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ bridgeK κ hs ℓ D :=
    subset_convexHull ℝ _ (by simp)
  have hKc : IsCompact (bridgeK κ hs ℓ D) := by
    unfold bridgeK
    exact (Set.toFinite _).isCompact_convexHull ℝ
  obtain ⟨P, hP⟩ := sr_proj hKc (convex_convexHull ℝ _) ⟨0, hK0⟩
  have hq : ∀ g ∈ bridgeK κ hs ℓ D, 0 ≤ g 0 ∧ g 1 ≤ 0 := fun g hg => by
    obtain ⟨a, b, c, d⟩ := sr_tri_sub _ d1 hg
    exact ⟨a, d⟩
  rw [sr_br_eq]
  refine ⟨⟨fun z => sr_env_nonneg hP hK0 _,
    sr_smooth (P := fun z => P (z - _)) (sr_env_sub hP _) (sr_env_ne hP _), ?_, ?_⟩, ?_, ?_⟩
  · intro z
    rw [sr_env_grad hP]; exact (hq _ (hP _).1).2
  · intro X Y hX hY
    refine sr_env_zero hP hK0 _ hq 1 ℓ (fun g hg => ?_) ?_ ?_ X Y hX hY
    · obtain ⟨a, b, c, d⟩ := sr_tri_sub _ d1 hg
      linarith
    · simpa using hE.le
    · simp
  · intro X Y hY
    exact sr_env_flat hP _ hq (fun g hg => sr_tri_flat _ d1 hg) X Y (by simpa using hY)
  · intro z h1 h2 h3
    rw [sr_env_grad hP]
    set x := z - !₂[ℓ + bridgeEll κ hs ℓ D, bridgeEll κ hs ℓ D] with hx
    have hw : !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D] ∈ bridgeK κ hs ℓ D :=
      subset_convexHull ℝ _ (by simp)
    have hv : ∀ w ∈ bridgeK κ hs ℓ D, ⟪x - !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D],
        w - !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D]⟫_ℝ ≤ 0 := by
      intro w hw
      obtain ⟨a, b, c, d⟩ := sr_tri_sub _ d1 hw
      rw [sr_inner, hx]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      set δ := deltaH κ hs ℓ D
      set e := bridgeEll κ hs ℓ D
      have k1 : 0 ≤ (z 0 - (ℓ + e) - δ) - (z 1 - e - -δ) := by linarith
      have k2 : z 1 - e - -δ ≤ 0 := by linarith
      nlinarith [mul_nonneg k1 (sub_nonneg.2 b), mul_nonneg (neg_nonneg.2 k2) (show 0 ≤ w 0 + w 1 by linarith)]
    have := sr_nonexp (hP x).1 (hP x).2 hw hv
    rw [sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma sr_lt_of_sum (κ : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ)
    (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) : ∀ h ∈ hs, 0 ≤ h ∧ h < κ := by
  intro h hm
  refine ⟨hh h hm, ?_⟩
  have h1 : h ≤ hs.sum := List.single_le_sum hh h hm
  rw [div_le_iff₀ (by linarith)] at hsκ
  linarith

lemma sr_br_est (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) (hη : 0 < etaGap κ hs ℓ D)
    (b : ℝ) (hb : 4 < b) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
        IsTransfer κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ∧
        1 / 4 * etaGap κ hs ℓ D * ((b - 4) / (hs.sum + 2)) ≤
          outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f / D ∧
        bridgeEll κ hs ℓ D / outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ≤
          2 * (hs.sum + 2) / (b - 4) := by
  have hh' := sr_lt_of_sum κ hs hκ hh hsκ
  have hκ1 : 1 < κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hs0 : 0 ≤ hs.sum := List.sum_nonneg hh
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ1 hD hh' hη
  obtain ⟨a1, a2, a3⟩ := sr_chi_bounds κ hκ0 hs hh'
  obtain ⟨_, _, hΦ⟩ := sr_br κ ℓ D hs hκ1 hD hh' hη
  have hEe : bridgeEll κ hs ℓ D = repairEll κ hs ℓ D + deltaH κ hs ℓ D := by
    unfold bridgeEll repairEll; rw [d2]; ring
  have ho := sr_out κ ℓ D hs hκ1 hℓ hD hh' hη _ hΦ b (bridgeEll κ hs ℓ D) f hf
  have hEp : 0 < bridgeEll κ hs ℓ D := by unfold bridgeEll; positivity
  have hE2 : D * etaGap κ hs ℓ D = 2 * bridgeEll κ hs ℓ D := by unfold bridgeEll; ring
  set O := outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f
  set δ := deltaH κ hs ℓ D
  set χ := chiGap κ hs
  set s := hs.sum
  have k1 : (κ - 1) * (1 - χ) ≤ s := by
    have : (κ - 1) * (1 - χ) ≤ κ * (s / κ) := by nlinarith
    rwa [mul_div_cancel₀ _ hκ0.ne'] at this
  have k2 : 3 / 4 ≤ 1 - 1 / κ := by
    have : 1 / κ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hκ
    linarith
  have k3 : 15 / 16 ≤ χ := by linarith
  have k4 : 1 / 2 ≤ (1 - 1 / κ) * χ := by nlinarith
  have hO : δ * ((b - 4) / 4) ≤ O := by
    rw [ho, hEe]
    have : (1 - 1 / κ) * b / 2 * χ * δ = ((1 - 1 / κ) * χ) * (b * δ / 2) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right k4 (show 0 ≤ b * δ / 2 by positivity)
    nlinarith
  have hE3 : 2 * bridgeEll κ hs ℓ D ≤ δ * (s + 2) := by
    rw [← hE2, d2]; nlinarith
  have hOp : 0 < O := lt_of_lt_of_le (mul_pos d1 (by linarith)) hO
  have hmain : 2 * bridgeEll κ hs ℓ D * (b - 4) ≤ 4 * O * (s + 2) := by
    have := mul_le_mul_of_nonneg_right hE3 (show 0 ≤ b - 4 by linarith)
    have := mul_le_mul_of_nonneg_right hO (show 0 ≤ s + 2 by linarith)
    nlinarith
  refine ⟨⟨fun j hj => ?_, hOp⟩, ?_, ?_⟩
  · obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ1 hℓ hD hh' hη _ hΦ b f hf j hj
    exact ⟨by linarith, r2, by linarith⟩
  · rw [le_div_iff₀ hD]
    have : 1 / 4 * etaGap κ hs ℓ D * ((b - 4) / (s + 2)) * D =
        2 * bridgeEll κ hs ℓ D * (b - 4) / (4 * (s + 2)) := by
      rw [← hE2]; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_div_iff₀ hOp (by linarith)]
    linarith

theorem lemma_3_3 (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) (hη : 0 < etaGap κ hs ℓ D) :
    IsLocalComponent (bridgePhi κ hs ℓ D) ℓ ∧ IsFlatAbove (bridgePhi κ hs ℓ D) (bridgeEll κ hs ℓ D) ∧
      (∀ b : ℝ, 4 < b → ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        IsTransfer κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ∧
        1 / 4 * etaGap κ hs ℓ D * ((b - 4) / (hs.sum + 2)) ≤
          outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f / D ∧
        bridgeEll κ hs ℓ D / outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ≤
          2 * (hs.sum + 2) / (b - 4)) ∧
      ∀ b : ℝ, ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → ∀ j ≤ hs.length + 1,
        localIter κ (bridgePhi κ hs ℓ D) (hs ++ [b]) f !₂[ℓ + D, 0] j =
          localIter κ (repairPhi κ hs ℓ D) (hs ++ [b]) f !₂[ℓ + D, 0] j := by
  have hh' := sr_lt_of_sum κ hs hκ hh hsκ
  have hκ1 : 1 < κ := by linarith
  obtain ⟨c1, c2, c3⟩ := sr_br κ ℓ D hs hκ1 hD hh' hη
  obtain ⟨d1, _, _⟩ := sr_delta κ ℓ D hs hκ1 hD hh' hη
  refine ⟨c1, c2, fun b hb f hf => sr_br_est κ ℓ D hs hκ hℓ hD hh hsκ hη b hb f hf,
    fun b f hf j hj => ?_⟩
  exact sr_same κ ℓ D hs hκ1 hℓ hD hh' hη _ _ c3
    (fun z hz _ _ => sr_rep_reg κ ℓ D hs d1 z hz) b f hf j hj

end P_lemma_3_3

namespace P_lemma_4_1
open SilverRateSC

/-! ### The two-point inequality -/

lemma sr_convE (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun s => (1 + s) ^ q - (1 - s) ^ q) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun s => q * (1 + s) ^ (q - 1) + q * (1 - s) ^ (q - 1))
    (f'' := fun s => q * ((q - 1) * (1 + s) ^ (q - 1 - 1)) - q * ((q - 1) * (1 - s) ^ (q - 1 - 1)))
  · apply Continuous.continuousOn
    exact ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hq0.le)).sub
      ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hq0.le))
  · intro s hs
    rw [interior_Icc] at hs
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have h3 := h1.rpow_const (p := q) (Or.inl (by linarith [hs.1]))
    have h4 := h2.rpow_const (p := q) (Or.inl (by linarith [hs.2]))
    refine ((h3.sub h4).congr_deriv ?_).hasDerivWithinAt
    ring
  · intro s hs
    rw [interior_Icc] at hs
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have h3 := (h1.rpow_const (p := q - 1) (Or.inl (by linarith [hs.1]))).const_mul q
    have h4 := (h2.rpow_const (p := q - 1) (Or.inl (by linarith [hs.2]))).const_mul q
    refine ((h3.add h4).congr_deriv ?_).hasDerivWithinAt
    ring
  · intro s hs
    rw [interior_Icc] at hs
    have h := Real.rpow_le_rpow_of_nonpos (show 0 < 1 - s by linarith [hs.2])
      (show 1 - s ≤ 1 + s by linarith [hs.1]) (show q - 1 - 1 ≤ 0 by linarith)
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg hq0.le (show 0 ≤ 1 - q by linarith))
    linarith

lemma sr_key (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + s) ^ p + (1 - s) ^ p ≤ 2 + (2 ^ p - 2) * s ^ 2 := by
  by_contra hcon
  push Not at hcon
  set k : ℝ → ℝ := fun s => (1 + s) ^ p + (1 - s) ^ p - (2 ^ p - 2) * s ^ 2 with hk
  have hcont : Continuous k := by
    exact (((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith))).add
      ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith)))).sub
      (continuous_const.mul (continuous_id.pow 2))
  have k0 : k 0 = 2 := by simp [hk]; norm_num
  have k1 : k 1 = 2 := by
    simp only [hk, sub_self, one_pow, mul_one]
    rw [Real.zero_rpow (by linarith)]; norm_num
  have ks : 2 < k s := by simp only [hk]; linarith
  have s0 : 0 < s := lt_of_le_of_ne hs0 (fun h => by rw [← h, k0] at ks; exact lt_irrefl _ ks)
  have s1 : s < 1 := lt_of_le_of_ne hs1 (fun h => by rw [h, k1] at ks; exact lt_irrefl _ ks)
  set k' : ℝ → ℝ := fun s => p * ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) - 2 * (2 ^ p - 2) * s with hk'
  have hd : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt k (k' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have h3 := h1.rpow_const (p := p) (Or.inl (by linarith [hx.1]))
    have h4 := h2.rpow_const (p := p) (Or.inl (by linarith [hx.2]))
    have h5 := (hasDerivAt_pow 2 x).const_mul ((2:ℝ) ^ p - 2)
    refine ((h3.add h4).sub h5).congr_deriv ?_
    simp only [hk']
    push_cast
    ring
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope k k' s0 hcont.continuousOn
    (fun x hx => hd x ⟨hx.1, hx.2.trans s1⟩)
  obtain ⟨ζ, hζ, hζe⟩ := exists_hasDerivAt_eq_slope k k' s1 hcont.continuousOn
    (fun x hx => hd x ⟨s0.trans hx.1, hx.2⟩)
  have a1 : 0 < k' ξ := by rw [hξe, k0]; apply div_pos <;> linarith
  have a2 : k' ζ < 0 := by rw [hζe, k1]; apply div_neg_of_neg_of_pos <;> linarith
  have hζ0 : 0 < ζ := s0.trans hζ.1
  have hlt : ξ < ζ := hξ.2.trans hζ.1
  have hb1 : ξ / ζ ≤ 1 := (div_le_one hζ0).2 hlt.le
  have hb0 : 0 < ξ / ζ := div_pos hξ.1 hζ0
  have hc := (sr_convE (p - 1) (by linarith) (by linarith)).2
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) (show ζ ∈ Set.Icc (0:ℝ) 1 from ⟨hζ0.le, hζ.2.le⟩)
    (show 0 ≤ 1 - ξ / ζ by linarith) hb0.le (by ring)
  have e1 : (1 - ξ / ζ) • (0:ℝ) + (ξ / ζ) • ζ = ξ := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
  rw [e1] at hc
  simp only [smul_eq_mul, add_zero, sub_zero, Real.one_rpow, sub_self, mul_zero, zero_add] at hc
  have hc2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ p by linarith)
  have e2 : 2 * (2 ^ p - 2) * ξ = ξ / ζ * (2 * (2 ^ p - 2) * ζ) := by field_simp
  have a3 : k' ξ ≤ ξ / ζ * k' ζ := by
    simp only [hk']
    rw [e2]
    linarith
  have a4 : ξ / ζ * k' ζ < 0 := mul_neg_of_pos_of_neg hb0 a2
  linarith

lemma sr_two_point (p c : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (hc : c = 2 ^ p * (2 ^ p - 2))
    (X Y : ℝ) (hY : 0 < Y) (hXY : Y ≤ X) :
    X ^ p + Y ^ p + c * (X * Y / (X + Y)) ^ p ≤ (X + Y) ^ p := by
  have hX : 0 < X := hY.trans_le hXY
  set Z := (X + Y) / 2 with hZ
  have hZ0 : 0 < Z := by positivity
  set s := (X - Y) / (X + Y) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have e1 : X = Z * (1 + s) := by rw [hZ, hs]; field_simp; ring
  have e2 : Y = Z * (1 - s) := by rw [hZ, hs]; field_simp; ring
  have e3 : X * Y / (X + Y) = Z * ((1 - s ^ 2) / 2) := by rw [hZ, hs]; field_simp; ring
  have e4 : X + Y = Z * 2 := by rw [hZ]; ring
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hs3 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have h2p : (0:ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have h2p2 : (2:ℝ) ≤ 2 ^ p := by
    calc (2:ℝ) = 2 ^ (1:ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le one_le_two hp1.le
  have t1 : X ^ p = Z ^ p * (1 + s) ^ p := by
    conv_lhs => rw [e1]
    exact Real.mul_rpow hZ0.le (by linarith)
  have t2 : Y ^ p = Z ^ p * (1 - s) ^ p := by
    conv_lhs => rw [e2]
    exact Real.mul_rpow hZ0.le (by linarith)
  have t3 : (X * Y / (X + Y)) ^ p = Z ^ p * ((1 - s ^ 2) ^ p / 2 ^ p) := by
    rw [e3, Real.mul_rpow hZ0.le (by linarith), Real.div_rpow hs2 two_pos.le]
  have t4 : (X + Y) ^ p = Z ^ p * 2 ^ p := by
    rw [e4, Real.mul_rpow hZ0.le two_pos.le]
  rw [t1, t2, t3, t4]
  have k1 := sr_key p hp1 hp2 s hs0 hs1.le
  have k2 : (1 - s ^ 2) ^ p ≤ 1 - s ^ 2 := by
    rcases hs2.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]
    · calc (1 - s ^ 2) ^ p ≤ (1 - s ^ 2) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge h hs3 hp1.le
        _ = _ := Real.rpow_one _
  have k3 : c * ((1 - s ^ 2) ^ p / 2 ^ p) = (2 ^ p - 2) * (1 - s ^ 2) ^ p := by
    rw [hc]; field_simp
  have k4 := mul_le_mul_of_nonneg_left k2 (show (0:ℝ) ≤ 2 ^ p - 2 by linarith)
  have k5 : (1 + s) ^ p + (1 - s) ^ p + c * ((1 - s ^ 2) ^ p / 2 ^ p) ≤ 2 ^ p := by
    rw [k3]; linarith
  have := mul_le_mul_of_nonneg_left k5 (Real.rpow_pos_of_pos hZ0 p).le
  calc _ = Z ^ p * ((1 + s) ^ p + (1 - s) ^ p + c * ((1 - s ^ 2) ^ p / 2 ^ p)) := by ring
    _ ≤ _ := this

lemma sr_rr (p x : ℝ) (hp : 0 < p) (hx : 0 ≤ x) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]

lemma sr_rr' (p x : ℝ) (hp : 0 < p) (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]

lemma sr_root_le (p z L : ℝ) (hp : 0 < p) (hz : 0 ≤ z) (hL : 0 ≤ L) (h : z ≤ L ^ p) :
    z ^ (1 / p) ≤ L := by
  rw [← sr_rr' p L hp hL]
  exact Real.rpow_le_rpow hz h (by positivity)

lemma sr_min2 (p c : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (hc0 : 0 < c) (hc : c = 2 ^ p * (2 ^ p - 2))
    (x y B : ℝ) (hx : 0 < x) (hy : 0 < y) (hB : 0 < B) :
    min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p := by
  have hp0 : 0 < p := by linarith
  set X := x ^ (1 / p) with hX
  set Y := y ^ (1 / p) with hY
  have hX0 : 0 < X := Real.rpow_pos_of_pos hx _
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hy _
  have ex : X ^ p = x := sr_rr p x hp0 hx.le
  have ey : Y ^ p = y := sr_rr p y hp0 hy.le
  have tp : X ^ p + Y ^ p + c * (X * Y / (X + Y)) ^ p ≤ (X + Y) ^ p := by
    rcases le_total Y X with h | h
    · exact sr_two_point p c hp1 hp2 hc X Y hY0 h
    · have := sr_two_point p c hp1 hp2 hc Y X hX0 h
      rw [add_comm X Y, mul_comm X Y, add_comm (X ^ p)]; exact this
  have hXY : 0 < (X * Y / (X + Y)) ^ p := by positivity
  rcases le_total B (c * (X * Y / (X + Y)) ^ p) with h | h
  · refine (min_le_left _ _).trans ?_
    rw [ex, ey] at tp; linarith
  · refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hB]
    have e : c * x * y = (X + Y) ^ p * (c * (X * Y / (X + Y)) ^ p) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hX0.le hY0.le, ex, ey]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ### The optimal cost as a recursion over lists -/

noncomputable def srV (c : ℝ) : ℝ → List (ℝ × ℝ) → ℝ
  | x, [] => x
  | x, (B, y) :: l => min (srV c (x + B + y) l) (c * x * srV c y l / B)

def srPos (l : List (ℝ × ℝ)) : Prop := ∀ q ∈ l, 0 < q.1 ∧ 0 < q.2

noncomputable def srS (p : ℝ) (l : List (ℝ × ℝ)) : ℝ := (l.map (fun q => q.2 ^ (1 / p))).sum

noncomputable def srT (l : List (ℝ × ℝ)) : ℝ := (l.map (fun q => q.1 + q.2)).sum

lemma srPos_cons {B y : ℝ} {l : List (ℝ × ℝ)} : srPos ((B, y) :: l) ↔ (0 < B ∧ 0 < y) ∧ srPos l := by
  simp [srPos]

lemma srPos_append {l₁ l₂ : List (ℝ × ℝ)} : srPos (l₁ ++ l₂) ↔ srPos l₁ ∧ srPos l₂ := by
  simp only [srPos, List.mem_append, or_imp, forall_and]
  exact and_and_and_comm

lemma srS_cons (p B y : ℝ) (l : List (ℝ × ℝ)) : srS p ((B, y) :: l) = y ^ (1 / p) + srS p l := by
  simp [srS]

lemma srS_append (p : ℝ) (l₁ l₂ : List (ℝ × ℝ)) : srS p (l₁ ++ l₂) = srS p l₁ + srS p l₂ := by
  simp [srS]

lemma srT_cons (B y : ℝ) (l : List (ℝ × ℝ)) : srT ((B, y) :: l) = B + y + srT l := by
  simp [srT]

lemma srS_nonneg (p : ℝ) (l : List (ℝ × ℝ)) (hl : srPos l) : 0 ≤ srS p l := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact Real.rpow_nonneg (hl q hq).2.le _

lemma srT_nonneg (l : List (ℝ × ℝ)) (hl : srPos l) : 0 ≤ srT l := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  have := hl q hq
  linarith

lemma srV_pos (c : ℝ) (hc : 0 < c) (l : List (ℝ × ℝ)) (hl : srPos l) :
    ∀ x, 0 < x → 0 < srV c x l := by
  induction l with
  | nil => intro x hx; exact hx
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    obtain ⟨⟨hB, hy⟩, hl'⟩ := srPos_cons.1 hl
    intro x hx
    have h1 := ih hl' (x + B + y) (by positivity)
    have h2 := ih hl' y hy
    exact lt_min h1 (by positivity)

lemma srV_mono (c : ℝ) (hc : 0 < c) (l : List (ℝ × ℝ)) (hl : srPos l) :
    ∀ x x', x ≤ x' → srV c x l ≤ srV c x' l := by
  induction l with
  | nil => intro x x' hx; exact hx
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    obtain ⟨⟨hB, hy⟩, hl'⟩ := srPos_cons.1 hl
    intro x x' hx
    have h2 := srV_pos c hc l hl' y hy
    apply min_le_min (ih hl' _ _ (by linarith))
    apply div_le_div_of_nonneg_right _ hB.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le) h2.le

lemma srV_cont (c : ℝ) (l : List (ℝ × ℝ)) : Continuous (fun x => srV c x l) := by
  induction l with
  | nil => exact continuous_id
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    simp only [srV]
    apply Continuous.min
    · exact ih.comp ((continuous_id.add continuous_const).add continuous_const)
    · exact ((continuous_const.mul continuous_id).mul continuous_const).div_const _

lemma srV_append_le (c : ℝ) (l₁ l₂ : List (ℝ × ℝ)) :
    ∀ x, srV c x (l₁ ++ l₂) ≤ srV c (x + srT l₁) l₂ := by
  induction l₁ with
  | nil => intro x; simp [srT]
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    intro x
    refine (min_le_left _ _).trans ((ih _).trans (le_of_eq ?_))
    rw [srT_cons]; congr 1; ring

lemma srV_split (c : ℝ) (hc : 0 < c) (B y : ℝ) (l₂ : List (ℝ × ℝ)) (hB : 0 < B) (hy : 0 < y)
    (hl₂ : srPos l₂) (l₁ : List (ℝ × ℝ)) (hl₁ : srPos l₁) :
    ∀ x, 0 < x → srV c x (l₁ ++ (B, y) :: l₂) ≤ c * srV c x l₁ * srV c y l₂ / B := by
  have hv := srV_pos c hc l₂ hl₂ y hy
  induction l₁ with
  | nil => intro x _; exact min_le_right _ _
  | cons q l ih =>
    obtain ⟨B1, y1⟩ := q
    obtain ⟨⟨hB1, hy1⟩, hl'⟩ := srPos_cons.1 hl₁
    intro x hx
    rcases le_total (srV c (x + B1 + y1) l) (c * x * srV c y1 l / B1) with h | h
    · have e : srV c x ((B1, y1) :: l) = srV c (x + B1 + y1) l := min_eq_left h
      rw [e]
      exact (min_le_left _ _).trans (ih hl' _ (by positivity))
    · have e : srV c x ((B1, y1) :: l) = c * x * srV c y1 l / B1 := min_eq_right h
      rw [e]
      refine (min_le_right _ _).trans ?_
      have h2 := ih hl' y1 hy1
      calc c * x * srV c y1 (l ++ (B, y) :: l₂) / B1
          ≤ c * x * (c * srV c y1 l * srV c y l₂ / B) / B1 := by
            apply div_le_div_of_nonneg_right _ hB1.le
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by field_simp

/-- the first block of an optimal selection -/
lemma srV_ext (c : ℝ) (hc : 0 < c) (l : List (ℝ × ℝ)) (hl : srPos l) :
    ∀ x, 0 < x → ∃ l₁ rest, l = l₁ ++ rest ∧ ∀ w l₀, 0 < w → srPos l₀ →
      srV c w l₀ < x + srT l₁ → srV c w (l₀ ++ rest) < srV c x l := by
  induction l with
  | nil =>
    intro x _
    refine ⟨[], [], rfl, fun w l₀ _ _ h => ?_⟩
    simpa [srT, srV] using h
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    obtain ⟨⟨hB, hy⟩, hl'⟩ := srPos_cons.1 hl
    intro x hx
    rcases le_total (srV c (x + B + y) l) (c * x * srV c y l / B) with h | h
    · have e : srV c x ((B, y) :: l) = srV c (x + B + y) l := min_eq_left h
      obtain ⟨l₁, rest, hlr, hh⟩ := ih hl' (x + B + y) (by positivity)
      refine ⟨(B, y) :: l₁, rest, by rw [hlr]; rfl, fun w l₀ hw hl₀ hlt => ?_⟩
      rw [e]
      apply hh w l₀ hw hl₀
      rw [srT_cons] at hlt
      linarith
    · have e : srV c x ((B, y) :: l) = c * x * srV c y l / B := min_eq_right h
      refine ⟨[], (B, y) :: l, rfl, fun w l₀ hw hl₀ hlt => ?_⟩
      rw [e]
      refine (srV_split c hc B y l hB hy hl' l₀ hl₀ w hw).trans_lt ?_
      have hv := srV_pos c hc l hl' y hy
      have : srV c w l₀ < x := by simpa [srT] using hlt
      apply div_lt_div_of_pos_right _ hB
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left this hc) hv

def srIH (p c : ℝ) (n : ℕ) : Prop := ∀ l : List (ℝ × ℝ), l.length < n → srPos l → ∀ x, 0 < x →
  srV c x l ≤ (x ^ (1 / p) + srS p l) ^ p

lemma srV_goodA (p c : ℝ) (hp : 0 < p) (hc : 0 < c) (x B1 y1 B2 y2 : ℝ) (l : List (ℝ × ℝ))
    (IH : srIH p c (l.length + 2)) (hx : 0 < x)
    (hl : srPos ((B1, y1) :: (B2, y2) :: l))
    (h : srV c (y1 + B2 + y2) l ≤ c * y1 * srV c y2 l / B2) :
    srV c x ((B1, y1) :: (B2, y2) :: l) ≤
      (x ^ (1 / p) + srS p ((B1, y1) :: (B2, y2) :: l)) ^ p := by
  obtain ⟨⟨hB1, hy1⟩, hl2⟩ := srPos_cons.1 hl
  obtain ⟨⟨hB2, hy2⟩, hl3⟩ := srPos_cons.1 hl2
  obtain ⟨l₁, rest, rfl, hext⟩ := srV_ext c hc l hl3 (y1 + B2 + y2) (by positivity)
  obtain ⟨hp1, hpr⟩ := srPos_append.1 hl3
  have hbl : srPos ((B2, y2) :: l₁) := srPos_cons.2 ⟨⟨hB2, hy2⟩, hp1⟩
  have hT := srT_nonneg _ hbl
  set y' := y1 + srT ((B2, y2) :: l₁) with hy'
  have hy'0 : 0 < y' := by positivity
  have hb : y' ≤ srV c y1 ((B2, y2) :: l₁) := by
    by_contra hcon
    push Not at hcon
    have h1 := hext y1 ((B2, y2) :: l₁) hy1 hbl (by rw [hy', srT_cons] at hcon; linarith)
    have e : srV c y1 ((B2, y2) :: l₁ ++ rest) = srV c (y1 + B2 + y2) (l₁ ++ rest) :=
      min_eq_left h
    rw [e] at h1
    exact lt_irrefl _ h1
  have h2 := hb.trans (IH ((B2, y2) :: l₁) (by simp) hbl y1 hy1)
  have hS1 := srS_nonneg p _ hbl
  have hSr := srS_nonneg p _ hpr
  have h3 : y' ^ (1 / p) ≤ y1 ^ (1 / p) + srS p ((B2, y2) :: l₁) :=
    sr_root_le p _ _ hp hy'0.le (by positivity) h2
  have h4 : srV c x ((B1, y1) :: (B2, y2) :: (l₁ ++ rest)) ≤ srV c x ((B1, y') :: rest) := by
    apply min_le_min
    · refine (srV_append_le c ((B2, y2) :: l₁) rest (x + B1 + y1)).trans (le_of_eq ?_)
      congr 1; rw [hy']; ring
    · apply div_le_div_of_nonneg_right _ hB1.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact srV_append_le c ((B2, y2) :: l₁) rest y1
  refine h4.trans ((IH ((B1, y') :: rest) (by simp)
    (srPos_cons.2 ⟨⟨hB1, hy'0⟩, hpr⟩) x hx).trans ?_)
  apply Real.rpow_le_rpow _ _ hp.le
  · rw [srS_cons]; positivity
  · rw [srS_cons, srS_cons, srS_cons, srS_append]
    rw [srS_cons] at h3
    linarith

lemma srV_goodB (p c : ℝ) (hp : 0 < p) (hc : 0 < c) (x B1 y1 B2 y2 : ℝ) (l : List (ℝ × ℝ))
    (h2pt : min (x + B1 + y1) (c * x * y1 / B1) ≤ (x ^ (1 / p) + y1 ^ (1 / p)) ^ p)
    (IH : srIH p c (l.length + 2)) (hx : 0 < x)
    (hl : srPos ((B1, y1) :: (B2, y2) :: l))
    (h : x + B1 + y1 ≤ c * x * y1 / B1) :
    srV c x ((B1, y1) :: (B2, y2) :: l) ≤
      (x ^ (1 / p) + srS p ((B1, y1) :: (B2, y2) :: l)) ^ p := by
  obtain ⟨⟨hB1, hy1⟩, hl2⟩ := srPos_cons.1 hl
  rw [min_eq_left h] at h2pt
  have h3 : (x + B1 + y1) ^ (1 / p) ≤ x ^ (1 / p) + y1 ^ (1 / p) :=
    sr_root_le p _ _ hp (by positivity) (by positivity) h2pt
  have hS := srS_nonneg p _ hl2
  refine (min_le_left _ _).trans ((IH ((B2, y2) :: l) (by simp) hl2 _ (by positivity)).trans ?_)
  apply Real.rpow_le_rpow (by positivity) _ hp.le
  rw [srS_cons p B1]
  linarith

lemma srV_core (p c : ℝ) (hp : 0 < p) (hc : 0 < c)
    (h2 : ∀ x y B, 0 < x → 0 < y → 0 < B →
      min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p) :
    ∀ n, srIH p c n := by
  intro n
  induction n with
  | zero => intro l h; simp at h
  | succ n ih =>
    intro l hlen hl x hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlen with hlt | heq
    · exact ih l hlt hl x hx
    match l, heq, hl with
    | [], _, _ => simpa [srV, srS] using (sr_rr p x hp hx.le).ge
    | [(B, y)], _, hl =>
      obtain ⟨⟨hB, hy⟩, _⟩ := srPos_cons.1 hl
      have := h2 x y B hx hy hB
      simpa [srV, srS] using this
    | (B1, y1) :: (B2, y2) :: l, heq, hl =>
      obtain ⟨⟨hB1, hy1⟩, hl2⟩ := srPos_cons.1 hl
      obtain ⟨⟨hB2, hy2⟩, hl3⟩ := srPos_cons.1 hl2
      have IH : srIH p c (l.length + 2) := by
        have : l.length + 2 = n := by simpa using heq
        rw [this]; exact ih
      by_cases hA : srV c (y1 + B2 + y2) l ≤ c * y1 * srV c y2 l / B2
      · exact srV_goodA p c hp hc x B1 y1 B2 y2 l IH hx hl hA
      by_cases hB : x + B1 + y1 ≤ c * x * y1 / B1
      · exact srV_goodB p c hp hc x B1 y1 B2 y2 l (h2 x y1 B1 hx hy1 hB1) IH hx hl hB
      push Not at hA hB
      have hv2 := srV_pos c hc l hl3 y2 hy2
      set v := srV c y2 l with hv
      -- it suffices to find a better pair of checkpoints
      have key : ∀ P R : ℝ, 0 < P → 0 < R → P * R = B1 * B2 → B1 + B2 ≤ P + R →
          c * y1 * v / R ≤ srV c (y1 + R + y2) l → c * x * y1 / P ≤ x + P + y1 →
          (srV c (y1 + R + y2) l ≤ c * y1 * v / R ∨ x + P + y1 ≤ c * x * y1 / P) →
          srV c x ((B1, y1) :: (B2, y2) :: l) ≤
            (x ^ (1 / p) + srS p ((B1, y1) :: (B2, y2) :: l)) ^ p := by
        intro P R hP hR hPR hs k1 k2 k3
        have hl' : srPos ((P, y1) :: (R, y2) :: l) :=
          srPos_cons.2 ⟨⟨hP, hy1⟩, srPos_cons.2 ⟨⟨hR, hy2⟩, hl3⟩⟩
        have hle : srV c x ((P, y1) :: (R, y2) :: l) ≤
            (x ^ (1 / p) + srS p ((B1, y1) :: (B2, y2) :: l)) ^ p := by
          have e : srS p ((B1, y1) :: (B2, y2) :: l) = srS p ((P, y1) :: (R, y2) :: l) := by
            simp only [srS_cons]
          rw [e]
          rcases k3 with k3 | k3
          · exact srV_goodA p c hp hc x P y1 R y2 l IH hx hl' k3
          · exact srV_goodB p c hp hc x P y1 R y2 l (h2 x y1 P hx hy1 hP) IH hx hl' k3
        refine le_trans ?_ hle
        have t1 : srV c x ((B1, y1) :: (B2, y2) :: l) ≤ srV c (x + B1 + y1 + B2 + y2) l :=
          (min_le_left _ _).trans (min_le_left _ _)
        have t2 : srV c x ((B1, y1) :: (B2, y2) :: l) ≤ c * x * (c * y1 * v / B2) / B1 := by
          refine (min_le_right _ _).trans ?_
          apply div_le_div_of_nonneg_right _ hB1.le
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        have e2 : c * x * (c * y1 * v / B2) / B1 = c * x * (c * y1 * v / R) / P := by
          rw [mul_div_assoc', mul_div_assoc', div_div, div_div, mul_comm R P, hPR, mul_comm B2 B1]
        rw [e2] at t2
        refine le_min (le_min ?_ ?_) ?_
        · exact t1.trans (srV_mono c hc l hl3 _ _ (by linarith))
        · refine t2.trans ?_
          have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ c * v / R by positivity)
          calc _ = c * v / R * (c * x * y1 / P) := by field_simp
            _ ≤ _ := this
            _ = _ := by ring
        · refine t2.trans ?_
          apply div_le_div_of_nonneg_right _ hP.le
          exact mul_le_mul_of_nonneg_left (le_min k1 le_rfl) (by positivity)
      have hVcont := srV_cont c l
      rcases le_total B2 B1 with hBB | hBB
      · -- increase B1, decrease B2
        set M := srV c (y1 + B2 + y2) l with hM
        set U := M / (c * y1 * v / B2) with hU
        have hq0 : 0 < c * y1 * v / B2 := by positivity
        have hU1 : 1 ≤ U := by rw [hU, le_div_iff₀ hq0]; linarith
        have hcont : ContinuousOn
            (fun u : ℝ => srV c (y1 + B2 / u + y2) l - c * y1 * v / B2 * u) (Set.Icc 1 U) := by
          apply ContinuousOn.sub
          · apply hVcont.comp_continuousOn
            apply ContinuousOn.add _ continuousOn_const
            apply continuousOn_const.add
            exact continuousOn_const.div continuousOn_id
              (fun u hu => (lt_of_lt_of_le one_pos hu.1).ne')
          · exact continuousOn_const.mul continuousOn_id
        have hivt := intermediate_value_Icc' hU1 hcont
        have h0 : (0:ℝ) ∈ Set.Icc (srV c (y1 + B2 / U + y2) l - c * y1 * v / B2 * U)
            (srV c (y1 + B2 / 1 + y2) l - c * y1 * v / B2 * 1) := by
          constructor
          · have e : c * y1 * v / B2 * U = M := by rw [hU]; field_simp
            rw [e]
            have : B2 / U ≤ B2 := div_le_self hB2.le hU1
            have := srV_mono c hc l hl3 (y1 + B2 / U + y2) (y1 + B2 + y2) (by linarith)
            linarith
          · rw [div_one, mul_one]; linarith
        obtain ⟨u, hu, hue⟩ := hivt h0
        have hu0 : 0 < u := by linarith [hu.1]
        have hueq : srV c (y1 + B2 / u + y2) l = c * y1 * v / (B2 / u) := by
          have : c * y1 * v / (B2 / u) = c * y1 * v / B2 * u := by field_simp
          rw [this]
          simp only at hue
          linarith
        have hu1 := hu.1
        refine key (B1 * u) (B2 / u) (by positivity) (by positivity) (by field_simp) ?_
          hueq.ge ?_ (Or.inl hueq.le)
        · have h5 : B2 / u ≤ B2 := div_le_self hB2.le hu1
          have h6 : B1 * u + B2 / u - (B1 + B2) = (u - 1) * (B1 - B2 / u) := by field_simp; ring
          have h7 : 0 ≤ (u - 1) * (B1 - B2 / u) := mul_nonneg (by linarith) (by linarith)
          linarith
        · have h5 : B1 ≤ B1 * u := by nlinarith
          have h6 : c * x * y1 / (B1 * u) ≤ c * x * y1 / B1 :=
            div_le_div_of_nonneg_left (by positivity) hB1 h5
          linarith
      · -- decrease B1, increase B2
        set U := (x + B1 + y1) * B1 / (c * x * y1) with hU
        have hq0 : 0 < c * x * y1 := by positivity
        have hB' : c * x * y1 < (x + B1 + y1) * B1 := by rwa [div_lt_iff₀ hB1] at hB
        have hU1 : 1 ≤ U := by rw [hU, le_div_iff₀ hq0]; linarith
        have hU0 : 0 < U := by linarith
        have hcont : ContinuousOn
            (fun u : ℝ => (x + B1 / u + y1) * (B1 / u) - c * x * y1) (Set.Icc 1 U) := by
          have hd : ContinuousOn (fun u : ℝ => B1 / u) (Set.Icc 1 U) :=
            continuousOn_const.div continuousOn_id
              (fun u hu => (lt_of_lt_of_le one_pos hu.1).ne')
          exact (((continuousOn_const.add hd).add continuousOn_const).mul hd).sub continuousOn_const
        have hivt := intermediate_value_Icc' hU1 hcont
        have h0 : (0:ℝ) ∈ Set.Icc ((x + B1 / U + y1) * (B1 / U) - c * x * y1)
            ((x + B1 / 1 + y1) * (B1 / 1) - c * x * y1) := by
          constructor
          · have e : (x + B1 + y1) * (B1 / U) = c * x * y1 := by rw [hU]; field_simp
            have h5 : B1 / U ≤ B1 := div_le_self hB1.le hU1
            have := mul_le_mul_of_nonneg_right (show x + B1 / U + y1 ≤ x + B1 + y1 by linarith)
              (show 0 ≤ B1 / U by positivity)
            linarith
          · rw [div_one]; linarith
        obtain ⟨u, hu, hue⟩ := hivt h0
        have hu0 : 0 < u := by linarith [hu.1]
        have hu1 := hu.1
        have hueq : x + B1 / u + y1 = c * x * y1 / (B1 / u) := by
          rw [eq_div_iff (by positivity)]
          simp only at hue
          linarith
        refine key (B1 / u) (B2 * u) (by positivity) (by positivity) (by field_simp) ?_
          ?_ hueq.ge (Or.inr hueq.le)
        · have h5 : B1 / u ≤ B1 := div_le_self hB1.le hu1
          have h6 : B1 / u + B2 * u - (B1 + B2) = (u - 1) * (B2 - B1 / u) := by field_simp; ring
          have h7 : 0 ≤ (u - 1) * (B2 - B1 / u) := mul_nonneg (by linarith) (by linarith)
          linarith
        · have h5 : B2 ≤ B2 * u := by nlinarith
          have h6 : c * y1 * v / (B2 * u) ≤ c * y1 * v / B2 :=
            div_le_div_of_nonneg_left (by positivity) hB2 h5
          have := srV_mono c hc l hl3 (y1 + B2 + y2) (y1 + B2 * u + y2) (by linarith)
          linarith

lemma srV_bound (p c : ℝ) (hp : 0 < p) (hc : 0 < c)
    (h2 : ∀ x y B, 0 < x → 0 < y → 0 < B →
      min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p)
    (l : List (ℝ × ℝ)) (hl : srPos l) (x : ℝ) (hx : 0 < x) :
    srV c x l ≤ (x ^ (1 / p) + srS p l) ^ p :=
  srV_core p c hp hc h2 (l.length + 1) l (Nat.lt_succ_self _) hl x hx

lemma sr_pOf (c : ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) : 5 / 4 ≤ pOf c ∧ pOf c < 2 ∧
    c = 2 ^ pOf c * (2 ^ pOf c - 2) := by
  have hs1 : (7:ℝ) / 5 ≤ Real.sqrt (1 + c) := by
    apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have hs2 : Real.sqrt (1 + c) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hpos : 0 < 1 + Real.sqrt (1 + c) := by linarith
  have e : (2:ℝ) ^ pOf c = 1 + Real.sqrt (1 + c) :=
    Real.rpow_logb two_pos (by norm_num) hpos
  refine ⟨?_, ?_, ?_⟩
  · unfold pOf
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
    have h1 : (2:ℝ) ^ (5/4:ℝ) ≤ 12 / 5 := by
      have h : ((2:ℝ) ^ (5/4:ℝ)) ^ 4 = 32 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hcon
      push Not at hcon
      have := pow_lt_pow_left₀ hcon (by norm_num) (show 4 ≠ 0 by norm_num)
      rw [h] at this
      norm_num at this
    linarith
  · unfold pOf
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
    norm_num
    linarith
  · rw [e]
    have := Real.sq_sqrt (show 0 ≤ 1 + c by linarith)
    nlinarith

/-! ### Finite sets of checkpoints -/

lemma sr_tail_succ (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 r) :
    costTail (r + 1) g B T = costTail r g B T + (g (r + 1) + B (r + 1)) := by
  unfold costTail
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Icc_succ_top (by omega), if_pos]
  intro t ht
  have := (Finset.mem_Icc.1 (hT ht)).2
  omega

lemma sr_tail_zero (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hT : r ∈ T) :
    costTail r g B T = 0 := by
  unfold costTail
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_filter, Finset.mem_Icc] at hi
  have := hi.2 r hT
  omega

lemma sr_tail_nonneg (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ)
    (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j) :
    0 ≤ costTail r g B T := by
  unfold costTail
  apply Finset.sum_nonneg
  intro i hi
  have hi' := (Finset.mem_filter.1 hi).1
  exact add_nonneg (hg i hi') (hB i hi')

lemma sr_tail_decomp (g B : ℕ → ℝ) (U : Finset ℕ) (t : ℕ) (hU : U ⊆ Finset.Icc 1 t) (s : ℕ)
    (hs : t + 1 ≤ s) :
    costTail s g B U = costTail t g B U + (g (t + 1) + B (t + 1)) +
      costTail s g B (insert (t + 1) U) := by
  induction s, hs using Nat.le_induction with
  | base => rw [sr_tail_succ t g B U hU, sr_tail_zero _ g B _ (Finset.mem_insert_self _ _), add_zero]
  | succ s hs ih =>
    rw [sr_tail_succ s g B U (hU.trans (Finset.Icc_subset_Icc_right (by omega))),
      sr_tail_succ s g B (insert (t + 1) U), ih]
    · ring
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_Icc.2 ⟨by omega, hs⟩
      · have := Finset.mem_Icc.1 (hU hx)
        exact Finset.mem_Icc.2 ⟨this.1, by omega⟩

/-- the gap sum at a new last checkpoint -/
lemma sr_sT_top (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 r) :
    sTilde g B (insert (r + 1) T) (r + 1) = g (r + 1) + costTail r g B T := by
  unfold sTilde costTail
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, by omega⟩, fun t ht => h3 t (Or.inr ht) ?_⟩
    have := (Finset.mem_Icc.1 (hT ht)).2
    omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, by omega⟩, fun t ht h4 => ?_⟩
    rcases ht with rfl | ht
    · omega
    · exact h3 t ht

/-- gap sums only see the selected positions below; and only from the last one on -/
lemma sr_sT_congr (g B : ℕ → ℝ) (T T' : Finset ℕ) (j t : ℕ) (htj : t < j) (ht : t ∈ T) (ht' : t ∈ T')
    (h : ∀ x, t < x → x < j → (x ∈ T ↔ x ∈ T')) : sTilde g B T j = sTilde g B T' j := by
  unfold sTilde
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine and_congr_right (fun hi => ?_)
  constructor
  · intro H x hx hxj
    by_cases hxt : t < x
    · exact H x ((h x hxt hxj).2 hx) hxj
    · have := H t ht htj
      omega
  · intro H x hx hxj
    by_cases hxt : t < x
    · exact H x ((h x hxt hxj).1 hx) hxj
    · have := H t ht' htj
      omega

lemma sr_sT_congr' (g B : ℕ → ℝ) (T T' : Finset ℕ) (j : ℕ)
    (h : ∀ x, x < j → (x ∈ T ↔ x ∈ T')) : sTilde g B T j = sTilde g B T' j := by
  unfold sTilde
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine and_congr_right (fun hi => ?_)
  constructor
  · intro H x hx hxj; exact H x ((h x hxj).2 hx) hxj
  · intro H x hx hxj; exact H x ((h x hxj).1 hx) hxj

lemma sr_P_insert (a c : ℝ) (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 r) :
    costP a c g B (insert (r + 1) T) =
      costP a c g B T * (B (r + 1) / (c * (a + (g (r + 1) + costTail r g B T)))) := by
  have hn : r + 1 ∉ T := fun h => by have := (Finset.mem_Icc.1 (hT h)).2; omega
  unfold costP
  rw [Finset.prod_insert hn, sr_sT_top r g B T hT, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [sr_sT_congr' g B (insert (r + 1) T) T j]
  intro x hx
  have := (Finset.mem_Icc.1 (hT hj)).2
  rw [Finset.mem_insert]
  constructor
  · rintro (h | h)
    · omega
    · exact h
  · exact Or.inr

lemma sr_sT_nonneg (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (j : ℕ) (hj : j ∈ Finset.Icc 1 r)
    (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j) :
    0 ≤ sTilde g B T j := by
  unfold sTilde
  refine add_nonneg (hg j hj) (Finset.sum_nonneg ?_)
  intro i hi
  have hi' := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
  have hi2 : i ∈ Finset.Icc 1 r :=
    Finset.mem_Icc.2 ⟨hi'.1, hi'.2.le.trans (Finset.mem_Icc.1 hj).2⟩
  exact add_nonneg (hg i hi2) (hB i hi2)

lemma sr_P_pos (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ)
    (hT : IsCostAdmissible r B T)
    (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j) :
    0 < costP a c g B T := by
  unfold costP
  apply Finset.prod_pos
  intro j hj
  have := sr_sT_nonneg r g B T j (hT.1 hj) hg hB
  have := hT.2 j hj
  positivity

/-- partial sums of the roots -/
noncomputable def srM (a p : ℝ) (g : ℕ → ℝ) (k r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ioc k r, (a + g i) ^ (1 / p)

lemma srM_succ (a p : ℝ) (g : ℕ → ℝ) (k r : ℕ) (h : k ≤ r) :
    srM a p g k (r + 1) = srM a p g k r + (a + g (r + 1)) ^ (1 / p) := by
  unfold srM; rw [Finset.sum_Ioc_succ_top h]

lemma srM_add (a p : ℝ) (g : ℕ → ℝ) (k j r : ℕ) (h : k ≤ j) (h2 : j ≤ r) :
    srM a p g k j + srM a p g j r = srM a p g k r := by
  unfold srM; exact Finset.sum_Ioc_consecutive _ h h2

lemma srM_nonneg (a p : ℝ) (ha : 0 < a) (g : ℕ → ℝ) (k r r' : ℕ) (hr : r ≤ r')
    (hg : ∀ j ∈ Finset.Icc 1 r', 0 ≤ g j) : 0 ≤ srM a p g k r := by
  unfold srM
  apply Finset.sum_nonneg
  intro i hi
  have := Finset.mem_Ioc.1 hi
  have := hg i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  positivity

lemma sr_bridge (a c p : ℝ) (ha : 0 < a) (hc : 0 < c) (hp : 1 ≤ p) (g B : ℕ → ℝ) (R : ℕ)
    (hg : ∀ j ∈ Finset.Icc 1 R, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 R, 0 ≤ B j)
    (k : ℕ) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀) (ht : costTail k g B T₀ = 0)
    (r : ℕ) (hkr : k ≤ r) : r ≤ R →
    ∃ (e : ℝ) (l : List (ℝ × ℝ)), 0 ≤ e ∧ srPos l ∧ ∀ Λ : ℝ, 0 < Λ →
      (Λ + e) ^ (1 / p) + srS p l ≤ Λ ^ (1 / p) + srM a p g k r ∧
      ∃ U, IsCostAdmissible r B U ∧
        costQ a c Λ r g B U ≤ c / costP a c g B T₀ * srV c (Λ + e) l := by
  have hp0 : 0 < p := by linarith
  induction r, hkr using Nat.le_induction with
  | base =>
    intro _
    refine ⟨0, [], le_rfl, by simp [srPos], fun Λ hΛ => ⟨by simp [srS, srM], T₀, hT₀, ?_⟩⟩
    unfold costQ
    rw [ht]
    simp only [add_zero, srV]
    exact le_of_eq (by ring)
  | succ r hkr ih =>
    intro hrR
    obtain ⟨e, l, he, hl, IH⟩ := ih (by omega)
    have hmem : r + 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.2 ⟨by omega, hrR⟩
    have hg1 := hg _ hmem
    have hB1 := hB _ hmem
    have hgr : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j :=
      fun j hj => hg j (Finset.Icc_subset_Icc_right (by omega) hj)
    have hBr : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j :=
      fun j hj => hB j (Finset.Icc_subset_Icc_right (by omega) hj)
    have hkR : ∀ j ∈ Finset.Icc 1 k, 0 ≤ g j :=
      fun j hj => hg j (Finset.Icc_subset_Icc_right (by omega) hj)
    have hkB : ∀ j ∈ Finset.Icc 1 k, 0 ≤ B j :=
      fun j hj => hB j (Finset.Icc_subset_Icc_right (by omega) hj)
    have hP0 := sr_P_pos a c ha hc k g B T₀ hT₀ hkR hkB
    have adm : ∀ U, IsCostAdmissible r B U → IsCostAdmissible (r + 1) B U := fun U hU =>
      ⟨hU.1.trans (Finset.Icc_subset_Icc_right (by omega)), hU.2⟩
    -- not selecting `r + 1`
    have skip : ∀ Λ U, IsCostAdmissible r B U →
        costQ a c Λ (r + 1) g B U ≤ costQ a c (Λ + B (r + 1) + (a + g (r + 1))) r g B U := by
      intro Λ U hU
      have hP := sr_P_pos a c ha hc r g B U hU hgr hBr
      unfold costQ
      rw [sr_tail_succ r g B U hU.1]
      apply div_le_div_of_nonneg_right _ hP.le
      apply mul_le_mul_of_nonneg_left _ hc.le
      linarith
    rcases hB1.eq_or_lt with hB0 | hB0
    · refine ⟨a + g (r + 1) + e, l, by positivity, hl, fun Λ hΛ => ?_⟩
      obtain ⟨h1, U, hU, h2⟩ := IH (Λ + (a + g (r + 1))) (by positivity)
      constructor
      · rw [srM_succ a p g k r hkr]
        have := Real.rpow_add_le_add_rpow hΛ.le (show 0 ≤ a + g (r + 1) by positivity)
          (show 0 ≤ 1 / p by positivity) ((div_le_one hp0).2 hp)
        have e1 : Λ + (a + g (r + 1) + e) = Λ + (a + g (r + 1)) + e := by ring
        rw [e1]; linarith
      · refine ⟨U, adm U hU, (skip Λ U hU).trans ?_⟩
        have e1 : Λ + (a + g (r + 1) + e) = Λ + (a + g (r + 1)) + e := by ring
        rw [e1, ← hB0, add_zero]
        exact h2
    · refine ⟨0, (B (r + 1), a + g (r + 1) + e) :: l, le_rfl,
        srPos_cons.2 ⟨⟨hB0, by positivity⟩, hl⟩, fun Λ hΛ => ?_⟩
      have hag : 0 < a + g (r + 1) := by positivity
      constructor
      · obtain ⟨h1, _⟩ := IH (a + g (r + 1)) hag
        rw [srM_succ a p g k r hkr, srS_cons, add_zero]
        linarith
      · rw [add_zero]
        rcases le_total (srV c (Λ + B (r + 1) + (a + g (r + 1) + e)) l)
          (c * Λ * srV c (a + g (r + 1) + e) l / B (r + 1)) with h | h
        · have e1 : srV c Λ ((B (r + 1), a + g (r + 1) + e) :: l) = _ := min_eq_left h
          rw [e1]
          obtain ⟨_, U, hU, h2⟩ := IH (Λ + B (r + 1) + (a + g (r + 1))) (by positivity)
          refine ⟨U, adm U hU, (skip Λ U hU).trans ?_⟩
          rw [show Λ + B (r + 1) + (a + g (r + 1) + e) = Λ + B (r + 1) + (a + g (r + 1)) + e by ring]
          exact h2
        · have e1 : srV c Λ ((B (r + 1), a + g (r + 1) + e) :: l) = _ := min_eq_right h
          rw [e1]
          obtain ⟨_, U, hU, h2⟩ := IH (a + g (r + 1)) hag
          have hP := sr_P_pos a c ha hc r g B U hU hgr hBr
          have hTl := sr_tail_nonneg r g B U hgr hBr
          refine ⟨insert (r + 1) U, ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
            · exact (adm U hU).1 hx
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hB0
            · exact hU.2 x hx
          · have e2 : costQ a c Λ (r + 1) g B (insert (r + 1) U) =
                c * Λ / B (r + 1) * costQ a c (a + g (r + 1)) r g B U := by
              unfold costQ
              rw [sr_tail_zero _ g B _ (Finset.mem_insert_self _ _), sr_P_insert a c r g B U hU.1]
              have : a + (g (r + 1) + costTail r g B U) = a + g (r + 1) + costTail r g B U := by ring
              rw [this]
              have h3 : 0 < a + g (r + 1) + costTail r g B U := by positivity
              field_simp
              ring
            rw [e2]
            calc _ ≤ c * Λ / B (r + 1) * (c / costP a c g B T₀ * srV c (a + g (r + 1) + e) l) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = _ := by ring

lemma sr_br_final (a c p : ℝ) (ha : 0 < a) (hc : 0 < c) (hp : 1 ≤ p)
    (h2 : ∀ x y B, 0 < x → 0 < y → 0 < B →
      min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p)
    (g B : ℕ → ℝ) (r : ℕ)
    (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j)
    (k : ℕ) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀) (ht : costTail k g B T₀ = 0)
    (hkr : k ≤ r) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ U, IsCostAdmissible r B U ∧ costQ a c Λ r g B U ≤
      c / costP a c g B T₀ * (Λ ^ (1 / p) + srM a p g k r) ^ p := by
  obtain ⟨e, l, he, hl, H⟩ := sr_bridge a c p ha hc hp g B r hg hB k T₀ hT₀ ht r hkr le_rfl
  obtain ⟨h1, U, hU, h3⟩ := H Λ hΛ
  refine ⟨U, hU, h3.trans ?_⟩
  have hP0 := sr_P_pos a c ha hc k g B T₀ hT₀
    (fun j hj => hg j (Finset.Icc_subset_Icc_right hkr hj))
    (fun j hj => hB j (Finset.Icc_subset_Icc_right hkr hj))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (srV_bound p c (by linarith) hc h2 l hl (Λ + e) (by positivity)).trans ?_
  have hS := srS_nonneg p l hl
  exact Real.rpow_le_rpow (by positivity) h1 (by linarith)

/-! ### Consequences of maximality -/

lemma sr_amgm (A M : ℝ) (n : ℕ) (hA : 0 < A) (hM : 0 ≤ M) :
    A ^ (n + 1) * M ≤ (((n + 1) * A + M) / (n + 2)) ^ (n + 2) := by
  have hn : (0:ℝ) < n + 2 := by positivity
  set G := ((n + 1) * A + M) / ((n:ℝ) + 2) with hG
  have hG0 : 0 ≤ G := by positivity
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ G / A - 1 by
    have : 0 ≤ G / A := by positivity
    linarith) (n + 2)
  have e1 : 1 + ((n + 2 : ℕ):ℝ) * (G / A - 1) = M / A := by
    rw [hG]; push_cast; field_simp; ring
  have e2 : 1 + (G / A - 1) = G / A := by ring
  rw [e1, e2, div_pow] at h
  have hA2 : 0 < A ^ (n + 2) := by positivity
  rw [le_div_iff₀ hA2] at h
  calc _ = M / A * A ^ (n + 2) := by field_simp; ring
    _ ≤ _ := h

/-- basic data for the block -/
structure SrData (a c p : ℝ) (g B : ℕ → ℝ) (r : ℕ) : Prop where
  ha : 0 < a
  hc : 0 < c
  hp : 1 ≤ p
  h2 : ∀ x y B, 0 < x → 0 < y → 0 < B →
      min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p
  hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j
  hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j

lemma SrData.mono {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) {s : ℕ} (hs : s ≤ r) :
    SrData a c p g B s :=
  ⟨H.ha, H.hc, H.hp, H.h2, fun j hj => H.hg j (Finset.Icc_subset_Icc_right hs hj),
    fun j hj => H.hB j (Finset.Icc_subset_Icc_right hs hj)⟩

lemma srAdm_mono {B : ℕ → ℝ} {U : Finset ℕ} {s r : ℕ} (hs : s ≤ r) (h : IsCostAdmissible s B U) :
    IsCostAdmissible r B U := ⟨h.1.trans (Finset.Icc_subset_Icc_right hs), h.2⟩

lemma srAdm_insert {B : ℕ → ℝ} {U : Finset ℕ} {s : ℕ} (h : IsCostAdmissible s B U)
    (hB : 0 < B (s + 1)) : IsCostAdmissible (s + 1) B (insert (s + 1) U) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    · exact Finset.Icc_subset_Icc_right (by omega) (h.1 hx)
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hB
    · exact h.2 x hx

lemma sr_P_insert' {a c p : ℝ} {g B : ℕ → ℝ} {s : ℕ} (H : SrData a c p g B (s + 1)) (U : Finset ℕ)
    (hU : IsCostAdmissible s B U) :
    costP a c g B (insert (s + 1) U) = B (s + 1) / costQ a c (a + g (s + 1)) s g B U := by
  have H' := H.mono (Nat.le_succ s)
  have hP := sr_P_pos a c H.ha H.hc s g B U hU H'.hg H'.hB
  have hT := sr_tail_nonneg s g B U H'.hg H'.hB
  have hg1 := H.hg (s + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  have h1 := H.ha
  have h2 := H.hc
  rw [sr_P_insert a c s g B U hU.1]
  unfold costQ
  have e : a + (g (s + 1) + costTail s g B U) = a + g (s + 1) + costTail s g B U := by ring
  rw [e]
  have : 0 < a + g (s + 1) + costTail s g B U := by positivity
  field_simp

lemma sr_Q_pos {a c p : ℝ} {g B : ℕ → ℝ} {s : ℕ} (H : SrData a c p g B s) (U : Finset ℕ)
    (hU : IsCostAdmissible s B U) (Λ : ℝ) (hΛ : 0 < Λ) : 0 < costQ a c Λ s g B U := by
  have hP := sr_P_pos a c H.ha H.hc s g B U hU H.hg H.hB
  have hT := sr_tail_nonneg s g B U H.hg H.hB
  have := H.hc
  unfold costQ; positivity

lemma srM_pos_of_mem {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (k s : ℕ)
    (hks : k ≤ s) (hs : s + 1 ≤ r) : 0 < srM a p g k (s + 1) := by
  rw [srM_succ a p g k s hks]
  have h1 := srM_nonneg a p H.ha g k s r (by omega) H.hg
  have h2 := H.hg (s + 1) (Finset.mem_Icc.2 ⟨by omega, hs⟩)
  have := H.ha
  positivity

lemma sr_chainC {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r)
    (k : ℕ) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀) (ht : costTail k g B T₀ = 0) (n : ℕ) :
    ∀ s, k ≤ s → s ≤ r → ∀ J : Finset ℕ, J.card = n → J ⊆ Finset.Ioc k s → (∀ j ∈ J, 0 < B j) →
      ∀ Λ : ℝ, 0 < Λ → ∃ U, IsCostAdmissible s B U ∧
        costQ a c Λ s g B U * ∏ j ∈ J, B j ≤ c / costP a c g B T₀ * c ^ n *
          (((Λ ^ (1 / p) + srM a p g k s) / (n + 1)) ^ (n + 1)) ^ p := by
  have hp0 : 0 < p := by linarith [H.hp]
  have hc := H.hc
  induction n with
  | zero =>
    intro s hks hsr J hJ _ _ Λ hΛ
    have H' := H.mono hsr
    obtain ⟨U, hU, h⟩ := sr_br_final a c p H.ha H.hc H.hp H.h2 g B s H'.hg H'.hB k T₀ hT₀ ht hks Λ hΛ
    refine ⟨U, hU, ?_⟩
    rw [Finset.card_eq_zero.1 hJ]
    simpa using h
  | succ n ih =>
    intro s hks hsr J hJ hJs hJB Λ hΛ
    have hne : J.Nonempty := Finset.card_pos.1 (by omega)
    set j := J.max' hne with hj
    have hjJ : j ∈ J := Finset.max'_mem _ _
    have hjs := Finset.mem_Ioc.1 (hJs hjJ)
    obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hBj := hJB j hjJ
    rw [hi] at hBj hjJ hjs
    have Hi := H.mono (show i + 1 ≤ r by omega)
    have Hs := H.mono hsr
    have hgi := H.hg (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have ha := H.ha
    have hag : 0 < a + g (i + 1) := by positivity
    obtain ⟨U', hU', hQ'⟩ := ih i (by omega) (by omega) (J.erase (i + 1))
      (by rw [Finset.card_erase_of_mem hjJ, hJ]; omega)
      (by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
        have h1 := Finset.mem_Ioc.1 (hJs hx2)
        have h2 := J.le_max' x hx2
        rw [← hj, hi] at h2
        exact Finset.mem_Ioc.2 ⟨h1.1, by omega⟩)
      (fun x hx => hJB x (Finset.mem_erase.1 hx).2) (a + g (i + 1)) hag
    have hq := sr_Q_pos (Hi.mono (Nat.le_succ i)) U' hU' _ hag
    have hP1 := sr_P_insert' Hi U' hU'
    obtain ⟨U, hU, hQ⟩ := sr_br_final a c p H.ha H.hc H.hp H.h2 g B s Hs.hg Hs.hB (i + 1)
      (insert (i + 1) U') (srAdm_insert hU' hBj)
      (sr_tail_zero _ g B _ (Finset.mem_insert_self _ _)) (by omega) Λ hΛ
    refine ⟨U, hU, ?_⟩
    rw [hP1] at hQ
    set q' := costQ a c (a + g (i + 1)) i g B U'
    set P0 := costP a c g B T₀
    rw [add_comm ((a + g (i + 1)) ^ (1 / p)), ← srM_succ a p g k i (by omega)] at hQ'
    have hM1 := srM_pos_of_mem H k i (by omega) (by omega)
    set M1 := srM a p g k (i + 1) with hM1e
    have hM2' := srM_nonneg a p H.ha g (i + 1) s r hsr H.hg
    set M2 := Λ ^ (1 / p) + srM a p g (i + 1) s with hM2
    have hM20 : 0 ≤ M2 := by positivity
    have hMM : M1 + M2 = Λ ^ (1 / p) + srM a p g k s := by
      rw [← srM_add a p g k (i + 1) s (by omega) (by omega), hM2, hM1e]; ring
    rw [← hMM, ← Finset.mul_prod_erase J B hjJ]
    set Pw := ∏ x ∈ J.erase (i + 1), B x with hPw
    have hPw0 : 0 ≤ Pw := Finset.prod_nonneg (fun x hx => (hJB x (Finset.mem_erase.1 hx).2).le)
    have hAM := sr_amgm (M1 / (n + 1)) M2 n (by positivity) hM20
    have e3 : ((n:ℝ) + 1) * (M1 / (n + 1)) + M2 = M1 + M2 := by field_simp
    rw [e3] at hAM
    have hAM2 := Real.rpow_le_rpow (by positivity) hAM hp0.le
    rw [Real.mul_rpow (by positivity) hM20] at hAM2
    have e4 : (((n + 1 : ℕ):ℝ) + 1) = n + 2 := by push_cast; ring
    rw [e4]
    have hP0 : 0 < c / P0 := by
      have := sr_P_pos a c H.ha H.hc k g B T₀ hT₀ (H.mono (hks.trans hsr)).hg
        (H.mono (hks.trans hsr)).hB
      positivity
    have hM2p : 0 ≤ M2 ^ p := by positivity
    calc costQ a c Λ s g B U * (B (i + 1) * Pw)
        ≤ c / (B (i + 1) / q') * M2 ^ p * (B (i + 1) * Pw) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = c * M2 ^ p * (q' * Pw) := by field_simp
      _ ≤ c * M2 ^ p * (c / P0 * c ^ n * ((M1 / (n + 1)) ^ (n + 1)) ^ p) :=
          mul_le_mul_of_nonneg_left hQ' (by positivity)
      _ = c / P0 * c ^ (n + 1) * (((M1 / (n + 1)) ^ (n + 1)) ^ p * M2 ^ p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAM2 (by positivity)

lemma sr_chain_min {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r)
    (k : ℕ) (hkr : k ≤ r) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀)
    (ht : costTail k g B T₀ = 0)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T₀)
    (J : Finset ℕ) (hJ : J.Nonempty) (hJs : J ⊆ Finset.Ioc k r) (hJB : ∀ j ∈ J, 0 < B j) :
    ∃ j ∈ J, B j ≤ c * srM a p g k r ^ p * (1 / (J.card : ℝ) ^ p) := by
  have hp0 : 0 < p := by linarith [H.hp]
  have hc := H.hc
  obtain ⟨n, hn⟩ : ∃ n, J.card = n + 1 := ⟨J.card - 1, by have := Finset.card_pos.2 hJ; omega⟩
  set j := J.max' hJ with hj
  have hjJ : j ∈ J := Finset.max'_mem _ _
  have hjs := Finset.mem_Ioc.1 (hJs hjJ)
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hBj := hJB j hjJ
  rw [hi] at hBj hjJ hjs
  have Hi := H.mono (show i + 1 ≤ r by omega)
  have hgi := H.hg (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have ha := H.ha
  have hag : 0 < a + g (i + 1) := by positivity
  obtain ⟨U', hU', hQ'⟩ := sr_chainC H k T₀ hT₀ ht n i (by omega) (by omega) (J.erase (i + 1))
    (by rw [Finset.card_erase_of_mem hjJ, hn]; omega)
    (by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
      have h1 := Finset.mem_Ioc.1 (hJs hx2)
      have h2 := J.le_max' x hx2
      rw [← hj, hi] at h2
      exact Finset.mem_Ioc.2 ⟨h1.1, by omega⟩)
    (fun x hx => hJB x (Finset.mem_erase.1 hx).2) (a + g (i + 1)) hag
  have hq := sr_Q_pos (Hi.mono (Nat.le_succ i)) U' hU' _ hag
  have hP1 := sr_P_insert' Hi U' hU'
  have hm := hmax _ (srAdm_mono (show i + 1 ≤ r by omega) (srAdm_insert hU' hBj))
  rw [hP1, div_le_iff₀ hq] at hm
  have hP0 : 0 < costP a c g B T₀ := sr_P_pos a c H.ha H.hc k g B T₀ hT₀ (H.mono hkr).hg
    (H.mono hkr).hB
  set q' := costQ a c (a + g (i + 1)) i g B U'
  set P0 := costP a c g B T₀
  rw [add_comm ((a + g (i + 1)) ^ (1 / p)), ← srM_succ a p g k i (by omega)] at hQ'
  have hM1 := srM_pos_of_mem H k i (by omega) (by omega)
  have hM1le : srM a p g k (i + 1) ≤ srM a p g k r := by
    rw [← srM_add a p g k (i + 1) r (by omega) (by omega)]
    have := srM_nonneg a p H.ha g (i + 1) r r le_rfl H.hg
    linarith
  set M1 := srM a p g k (i + 1)
  set M := srM a p g k r
  by_contra hcon
  push Not at hcon
  rw [hn] at hcon
  have e5 : c * M ^ p * (1 / ((n + 1 : ℕ):ℝ) ^ p) = c * (M / (n + 1)) ^ p := by
    rw [Real.div_rpow (by linarith) (by positivity)]; push_cast; ring
  rw [e5] at hcon
  have hM0 : 0 < M := hM1.trans_le hM1le
  set A := c * (M / ((n:ℝ) + 1)) ^ p with hA
  have hA0 : 0 < A := by positivity
  have h1 : A ^ (n + 1) < ∏ x ∈ J, B x := by
    rw [← hn, ← Finset.prod_const]
    exact Finset.prod_lt_prod_of_nonempty (fun _ _ => hA0) hcon hJ
  rw [← Finset.mul_prod_erase J B hjJ] at h1
  set Pw := ∏ x ∈ J.erase (i + 1), B x
  have hPw0 : 0 ≤ Pw := Finset.prod_nonneg (fun x hx => (hJB x (Finset.mem_erase.1 hx).2).le)
  have h2 : B (i + 1) * Pw ≤ A ^ (n + 1) := by
    calc B (i + 1) * Pw ≤ P0 * q' * Pw := mul_le_mul_of_nonneg_right hm hPw0
      _ = P0 * (q' * Pw) := by ring
      _ ≤ P0 * (c / P0 * c ^ n * ((M1 / (n + 1)) ^ (n + 1)) ^ p) :=
          mul_le_mul_of_nonneg_left hQ' hP0.le
      _ = c ^ (n + 1) * ((M1 / (n + 1)) ^ (n + 1)) ^ p := by
          have hcp : P0 * (c / P0) = c := by field_simp
          generalize ((M1 / ((n:ℝ) + 1)) ^ (n + 1)) ^ p = X
          calc _ = P0 * (c / P0) * c ^ n * X := by ring
            _ = _ := by rw [hcp]; ring
      _ ≤ c ^ (n + 1) * ((M / (n + 1)) ^ (n + 1)) ^ p := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow (by positivity) _ hp0.le
          apply pow_le_pow_left₀ (by positivity)
          exact div_le_div_of_nonneg_right hM1le (by positivity)
      _ = A ^ (n + 1) := by
          rw [hA, mul_pow]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm]
  linarith

lemma sr_sum_sorted (p A : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    ∀ s : Finset ℕ, s.card = n →
      (∀ J ⊆ s, J.Nonempty → ∃ j ∈ J, f j ≤ A * (1 / (J.card : ℝ) ^ p)) →
      ∑ j ∈ s, f j ≤ A * ∑ i ∈ Finset.range n, 1 / ((i + 1 : ℕ) : ℝ) ^ p := by
  induction n with
  | zero => intro s hs _; simp [Finset.card_eq_zero.1 hs]
  | succ n ih =>
    intro s hs h
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨j, hj, hjf⟩ := h s subset_rfl hne
    rw [hs] at hjf
    have h2 := ih (s.erase j) (by rw [Finset.card_erase_of_mem hj, hs]; omega)
      (fun J hJ hJn => h J (hJ.trans (Finset.erase_subset _ _)) hJn)
    rw [← Finset.add_sum_erase s f hj, Finset.sum_range_succ, mul_add]
    linarith

/-- the absolute constant `∑ n^{-5/4}` -/
noncomputable def srZ : ℝ := ∑' i : ℕ, 1 / ((i + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)

lemma srZ_summable : Summable (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) :=
  (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ) ^ (5 / 4 : ℝ)) 1).2
    (Real.summable_one_div_nat_rpow.2 (by norm_num))

lemma srZ_nonneg : 0 ≤ srZ := tsum_nonneg (fun i => by positivity)

lemma srZ_le (p : ℝ) (hp : 5 / 4 ≤ p) (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / ((i + 1 : ℕ) : ℝ) ^ p ≤ srZ := by
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_))
    (srZ_summable.sum_le_tsum (Finset.range n) (fun i _ => by positivity))
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]) hp

lemma sr_tail_sum {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (hp : 5 / 4 ≤ p)
    (k : ℕ) (hkr : k ≤ r) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀)
    (ht : costTail k g B T₀ = 0)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T₀) :
    ∑ j ∈ Finset.Ioc k r, B j ≤ c * srM a p g k r ^ p * srZ := by
  classical
  have hM := srM_nonneg a p H.ha g k r r le_rfl H.hg
  have hc := H.hc
  have h0 : ∑ j ∈ (Finset.Ioc k r).filter (fun j => 0 < B j), B j = ∑ j ∈ Finset.Ioc k r, B j := by
    apply Finset.sum_filter_of_ne
    intro x hx hne
    have := Finset.mem_Ioc.1 hx
    exact lt_of_le_of_ne (H.hB x (Finset.mem_Icc.2 ⟨by omega, this.2⟩)) (Ne.symm hne)
  rw [← h0]
  refine (sr_sum_sorted p (c * srM a p g k r ^ p) B _ _ rfl (fun J hJ hJn => ?_)).trans ?_
  · exact sr_chain_min H k hkr T₀ hT₀ ht hmax J hJn (hJ.trans (Finset.filter_subset _ _))
      (fun j hj => (Finset.mem_filter.1 (hJ hj)).2)
  · exact mul_le_mul_of_nonneg_left (srZ_le p hp _) (by positivity)

/-! ### Cutting a selection at a checkpoint -/

lemma sr_cut (a c : ℝ) (g B : ℕ → ℝ) (T : Finset ℕ) (t : ℕ) :
    ∃ R : ℝ, (∀ W : Finset ℕ, t ∈ W → (∀ x ∈ W, x ≤ t) →
      costP a c g B (W ∪ T.filter (fun x => t < x)) = costP a c g B W * R) ∧
      R = ∏ j ∈ T.filter (fun x => t < x),
        B j / (c * (a + sTilde g B ({t} ∪ T.filter (fun x => t < x)) j)) := by
  refine ⟨_, fun W ht hW => ?_, rfl⟩
  unfold costP
  rw [Finset.prod_union]
  · congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      rw [sr_sT_congr' g B _ W j]
      intro x hx
      have := hW j hj
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h)
        · exact h
        · omega
      · exact Or.inl
    · apply Finset.prod_congr rfl
      intro j hj
      have htj := (Finset.mem_filter.1 hj).2
      rw [sr_sT_congr g B _ ({t} ∪ T.filter (fun x => t < x)) j t htj
        (Finset.mem_union_left _ ht) (by simp)]
      intro x hx _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · have := hW x h; omega
        · exact Or.inr h
      · rintro (h | h)
        · omega
        · exact Or.inr h
  · rw [Finset.disjoint_left]
    intro x hx hx2
    have := hW x hx
    have := (Finset.mem_filter.1 hx2).2
    omega

lemma sr_max_cut {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (T : Finset ℕ)
    (hT : IsCostAdmissible r B T)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T)
    (t : ℕ) (ht : t ∈ T) (W : Finset ℕ) (hW : IsCostAdmissible t B W) (htW : t ∈ W) :
    costP a c g B W ≤ costP a c g B (T.filter (fun x => x ≤ t)) := by
  obtain ⟨R, hR, hRe⟩ := sr_cut a c g B T t
  have htr := (Finset.mem_Icc.1 (hT.1 ht)).2
  have hR0 : 0 < R := by
    rw [hRe]
    apply Finset.prod_pos
    intro j hj
    have hjT := (Finset.mem_filter.1 hj).1
    have h1 := hT.2 j hjT
    have h2 := sr_sT_nonneg r g B ({t} ∪ T.filter (fun x => t < x)) j (hT.1 hjT) H.hg H.hB
    have := H.ha
    have := H.hc
    positivity
  have e1 := hR W htW (fun x hx => (Finset.mem_Icc.1 (hW.1 hx)).2)
  have e2 := hR (T.filter (fun x => x ≤ t)) (Finset.mem_filter.2 ⟨ht, le_rfl⟩)
    (fun x hx => (Finset.mem_filter.1 hx).2)
  have e3 : T.filter (fun x => x ≤ t) ∪ T.filter (fun x => t < x) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases le_or_gt x t with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
  rw [e3] at e2
  have hadm : IsCostAdmissible r B (W ∪ T.filter (fun x => t < x)) := by
    refine ⟨?_, ?_⟩
    · apply Finset.union_subset (hW.1.trans (Finset.Icc_subset_Icc_right htr))
      exact (Finset.filter_subset _ _).trans hT.1
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hW.2 x h
      · exact hT.2 x (Finset.mem_filter.1 h).1
  have h3 := hmax _ hadm
  rw [e1, e2] at h3
  exact le_of_mul_le_mul_right h3 hR0

lemma sr_filter_le (T : Finset ℕ) (i : ℕ) (hi : i + 1 ∈ T) :
    T.filter (fun x => x ≤ i + 1) = insert (i + 1) (T.filter (fun x => x ≤ i)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : x = i + 1
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hi, le_rfl⟩
    · exact ⟨h1, by omega⟩

lemma sr_adm_filter {B : ℕ → ℝ} {r : ℕ} {T : Finset ℕ} (hT : IsCostAdmissible r B T) (i : ℕ) :
    IsCostAdmissible i B (T.filter (fun x => x ≤ i)) := by
  refine ⟨fun x hx => ?_, fun x hx => hT.2 x (Finset.mem_filter.1 hx).1⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hT.1 h1)).1, h2⟩

/-- last selected position (or `0`) -/
def srLast (U : Finset ℕ) : ℕ := U.sup id

lemma srLast_le {U : Finset ℕ} {x : ℕ} (hx : x ∈ U) : x ≤ srLast U := Finset.le_sup (f := id) hx

lemma srLast_mem {U : Finset ℕ} (hU : U.Nonempty) : srLast U ∈ U := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup U hU id
  unfold srLast; rw [h]; exact hx

lemma srLast_bd {U : Finset ℕ} {s : ℕ} (hU : ∀ x ∈ U, x ≤ s) : srLast U ≤ s :=
  Finset.sup_le hU

lemma srLast_adm {B : ℕ → ℝ} {r : ℕ} {U : Finset ℕ} (hU : IsCostAdmissible r B U) :
    IsCostAdmissible (srLast U) B U :=
  ⟨fun _ hx => Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hU.1 hx)).1, srLast_le hx⟩, hU.2⟩

lemma srLast_tail (g B : ℕ → ℝ) (U : Finset ℕ) : costTail (srLast U) g B U = 0 := by
  rcases U.eq_empty_or_nonempty with rfl | h
  · simp [srLast, costTail]
  · exact sr_tail_zero _ g B U (srLast_mem h)

lemma sr_sT_filter (g B : ℕ → ℝ) (T : Finset ℕ) (i : ℕ) :
    sTilde g B T (i + 1) = g (i + 1) + costTail i g B (T.filter (fun x => x ≤ i)) := by
  unfold sTilde costTail
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, fun t ht => h3 t ht.1 (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, fun t ht h4 => h3 t ⟨ht, by omega⟩⟩

lemma sr_gap {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (T : Finset ℕ)
    (hT : IsCostAdmissible r B T)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T)
    (i : ℕ) (hi : i + 1 ∈ T) :
    a + sTilde g B T (i + 1) ≤
      srM a p g (srLast (T.filter (fun x => x ≤ i))) (i + 1) ^ p := by
  have hir := (Finset.mem_Icc.1 (hT.1 hi)).2
  have Hi := H.mono hir
  have Hi' := H.mono (show i ≤ r by omega)
  have hA := sr_adm_filter hT i
  set T' := T.filter (fun x => x ≤ i) with hT'
  have hk : srLast T' ≤ i := srLast_bd (fun x hx => (Finset.mem_filter.1 hx).2)
  have hag : 0 < a + g (i + 1) := by
    have := H.hg (i + 1) (hT.1 hi); have := H.ha; positivity
  obtain ⟨U, hU, hQ⟩ := sr_br_final a c p H.ha H.hc H.hp H.h2 g B i Hi'.hg Hi'.hB (srLast T') T'
    (srLast_adm hA) (srLast_tail g B T') hk (a + g (i + 1)) hag
  have hBi := hT.2 _ hi
  have h1 := sr_max_cut H T hT hmax (i + 1) hi (insert (i + 1) U) (srAdm_insert hU hBi)
    (Finset.mem_insert_self _ _)
  rw [sr_filter_le T i hi, sr_P_insert' Hi U hU, sr_P_insert' Hi T' hA] at h1
  have q1 := sr_Q_pos Hi' U hU _ hag
  have q2 := sr_Q_pos Hi' T' hA _ hag
  have h2 : costQ a c (a + g (i + 1)) i g B T' ≤ costQ a c (a + g (i + 1)) i g B U := by
    rw [div_le_div_iff₀ q1 q2] at h1
    exact le_of_mul_le_mul_left h1 hBi
  have h3 := h2.trans hQ
  have hP := sr_P_pos a c H.ha H.hc i g B T' hA Hi'.hg Hi'.hB
  have hc := H.hc
  rw [sr_sT_filter, ← add_assoc]
  have h4 : costQ a c (a + g (i + 1)) i g B T' =
      c / costP a c g B T' * (a + g (i + 1) + costTail i g B T') := by unfold costQ; ring
  rw [h4, add_comm ((a + g (i + 1)) ^ (1 / p)), ← srM_succ a p g _ i hk] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

lemma sr_gap_sum {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (T : Finset ℕ)
    (hT : IsCostAdmissible r B T)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T) :
    ∀ s ≤ r, ∑ t ∈ T.filter (fun x => x ≤ s), (a + sTilde g B T t) ≤ srM a p g 0 s ^ p := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hsr
    rcases (T.filter (fun x => x ≤ s)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]
      exact Real.rpow_nonneg (srM_nonneg a p H.ha g 0 s r hsr H.hg) _
    · have ht := srLast_mem h
      set t := srLast (T.filter (fun x => x ≤ s)) with hte
      obtain ⟨htT, hts⟩ := Finset.mem_filter.1 ht
      have ht1 := (Finset.mem_Icc.1 (hT.1 htT)).1
      obtain ⟨i, hi⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
      rw [hi] at htT hts
      have e1 : T.filter (fun x => x ≤ s) = insert (i + 1) (T.filter (fun x => x ≤ i)) := by
        rw [← sr_filter_le T i htT]
        ext x
        simp only [Finset.mem_filter]
        refine and_congr_right (fun hx => ⟨fun h1 => ?_, fun h1 => by omega⟩)
        have := srLast_le (Finset.mem_filter.2 ⟨hx, h1⟩ : x ∈ T.filter (fun x => x ≤ s))
        omega
      set T' := T.filter (fun x => x ≤ i) with hT'
      have hk : srLast T' ≤ i := srLast_bd (fun x hx => (Finset.mem_filter.1 hx).2)
      have e2 : T' = T.filter (fun x => x ≤ srLast T') := by
        ext x
        constructor
        · intro hx
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, srLast_le hx⟩
        · intro hx
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨h1, h2.trans hk⟩
      have h1 := ih (srLast T') (by omega) (by omega)
      rw [← e2] at h1
      have h2 := sr_gap H T hT hmax i htT
      rw [← hT'] at h2
      rw [e1, Finset.sum_insert (by simp [hT'])]
      have m1 := srM_nonneg a p H.ha g 0 (srLast T') r (by omega) H.hg
      have m2 := srM_nonneg a p H.ha g (srLast T') (i + 1) r (by omega) H.hg
      have m3 := srM_nonneg a p H.ha g (i + 1) s r hsr H.hg
      have h3 := Real.add_rpow_le_rpow_add m1 m2 H.hp
      rw [srM_add a p g 0 _ _ (Nat.zero_le _) (by omega)] at h3
      have h4 : srM a p g 0 (i + 1) ^ p ≤ srM a p g 0 s ^ p := by
        apply Real.rpow_le_rpow _ _ (by linarith [H.hp])
        · rw [← srM_add a p g 0 _ (i + 1) (Nat.zero_le (srLast T')) (by omega)]; linarith
        · rw [← srM_add a p g 0 (i + 1) s (Nat.zero_le _) hts]; linarith
      linarith

/-! ### Translation to the score of a block -/

noncomputable def srG (w : ℝ) (h : ℕ → ℝ) (j : ℕ) : ℝ := min (h j) 8 + if j = 1 then w else 0

noncomputable def srB (h : ℕ → ℝ) (j : ℕ) : ℝ := max (h j - 8) 0

lemma srGB (w : ℝ) (h : ℕ → ℝ) (j : ℕ) : srG w h j + srB h j = h j + if j = 1 then w else 0 := by
  unfold srG srB
  rcases le_total (h j) 8 with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h1, max_eq_left (by linarith)]; ring

lemma srB_pos (h : ℕ → ℝ) (j : ℕ) : 0 < srB h j ↔ 8 < h j := by
  unfold srB; rw [lt_max_iff]; constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (lt_irrefl _)
  · intro h; left; linarith

lemma srB_eq (h : ℕ → ℝ) (j : ℕ) (hj : 8 < h j) : srB h j = h j - 8 :=
  max_eq_left (by linarith)

lemma srAdm_iff (r : ℕ) (h : ℕ → ℝ) (T : Finset ℕ) :
    IsAdmissible r h T ↔ IsCostAdmissible r (srB h) T := by
  unfold IsAdmissible IsCostAdmissible
  simp only [srB_pos]

lemma srG_nonneg (w : ℝ) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) :
    ∀ j ∈ Finset.Icc 1 r, 0 ≤ srG w h j := by
  intro j hj
  unfold srG
  have := le_min (hh j hj) (show (0:ℝ) ≤ 8 by norm_num)
  split_ifs <;> linarith

lemma sr_sT_gap (r : ℕ) (w : ℝ) (h : ℕ → ℝ) (T : Finset ℕ) (hT : IsAdmissible r h T) (t : ℕ)
    (ht : t ∈ T) : sTilde (srG w h) (srB h) T t = gapSum w h T t + 8 := by
  have ht8 := hT.2 t ht
  have ht1 := (Finset.mem_Icc.1 (hT.1 ht)).1
  unfold sTilde gapSum
  simp only [srGB, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_Ico]
  have e : srG w h t = 8 + if t = 1 then w else 0 := by unfold srG; rw [min_eq_right ht8.le]
  rw [e]
  by_cases h1 : t = 1
  · have h2 : ¬ ∃ t' ∈ T, t' < t := by
      rintro ⟨x, hx, hxt⟩
      have := (Finset.mem_Icc.1 (hT.1 hx)).1
      omega
    rw [if_pos h1, if_neg h2, if_neg (by omega)]
    ring
  · rw [if_neg h1]
    by_cases h2 : ∃ t' ∈ T, t' < t
    · rw [if_pos h2, if_neg]
      · ring
      · rintro ⟨_, h3⟩
        obtain ⟨x, hx, hxt⟩ := h2
        have := h3 x hx hxt
        have := (Finset.mem_Icc.1 (hT.1 hx)).1
        omega
    · rw [if_neg h2, if_pos]
      · ring
      · refine ⟨⟨le_rfl, by omega⟩, fun x hx hxt => absurd ⟨x, hx, hxt⟩ h2⟩

lemma sr_score_eq (a c w : ℝ) (r : ℕ) (h : ℕ → ℝ) (T : Finset ℕ) (hT : IsAdmissible r h T) :
    score a c w h T = costP a c (srG w h) (srB h) T := by
  unfold score costP
  apply Finset.prod_congr rfl
  intro t ht
  rw [sr_sT_gap r w h T hT t ht, srB_eq h t (hT.2 t ht), ← add_assoc]

lemma sr_max_iff (a c w : ℝ) (r : ℕ) (h : ℕ → ℝ) (T : Finset ℕ)
    (hT : IsMaximizing a c w r h T) : IsCostAdmissible r (srB h) T ∧
      ∀ U, IsCostAdmissible r (srB h) U →
        costP a c (srG w h) (srB h) U ≤ costP a c (srG w h) (srB h) T := by
  refine ⟨(srAdm_iff r h T).1 hT.1, fun U hU => ?_⟩
  have hU' := (srAdm_iff r h U).2 hU
  rw [← sr_score_eq a c w r h U hU', ← sr_score_eq a c w r h T hT.1]
  exact hT.2 U hU'

lemma sr_data (a c w : ℝ) (r : ℕ) (h : ℕ → ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (ha : 8 ≤ a)
    (hw : 0 ≤ w) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) :
    SrData a c (pOf c) (srG w h) (srB h) r := by
  obtain ⟨hp1, hp2, hpc⟩ := sr_pOf c hc1 hc2
  exact ⟨by linarith, by linarith, by linarith,
    fun x y B hx hy hB => sr_min2 (pOf c) c (by linarith) hp2 (by linarith) hpc x y B hx hy hB,
    srG_nonneg w hw r h hh, fun j _ => le_max_right _ _⟩

lemma sr_rpow_add4 (p x y : ℝ) (hp0 : 0 < p) (hp : p ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 4 * (x ^ p + y ^ p) := by
  wlog h : y ≤ x generalizing x y
  · have := this y x hy hx (le_of_not_ge h)
    rw [add_comm x y, add_comm (x ^ p)]; exact this
  have h1 : (x + y) ^ p ≤ (2 * x) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp0.le
  have h2 : (2 * x) ^ p = 2 ^ p * x ^ p := Real.mul_rpow two_pos.le hx
  have h3 : (2:ℝ) ^ p ≤ 4 := by
    calc (2:ℝ) ^ p ≤ 2 ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hp
      _ = 4 := by norm_num
  have h4 : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  have h5 : 0 ≤ y ^ p := Real.rpow_nonneg hy p
  rw [h2] at h1
  nlinarith

lemma srM_bound (a p w : ℝ) (ha : 8 ≤ a) (hp1 : 1 ≤ p) (hp : p ≤ 2) (hw : 0 ≤ w) (r m : ℕ)
    (hrm : r ≤ m) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (k : ℕ) :
    srM a p (srG w h) k r ^ p ≤ 8 * a * (m:ℝ) ^ p + if k = 0 then 4 * w else 0 := by
  have hp0 : 0 < p := by linarith
  have hroot : (0:ℝ) ≤ 1 / p := by positivity
  have hroot1 : 1 / p ≤ 1 := (div_le_one hp0).2 hp1
  have hA : 0 ≤ (a + 8) ^ (1 / p) := by positivity
  have hW : 0 ≤ w ^ (1 / p) := by positivity
  set X := (m:ℝ) * (a + 8) ^ (1 / p) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXp : X ^ p ≤ 2 * a * (m:ℝ) ^ p := by
    rw [hX, Real.mul_rpow (by positivity) hA, sr_rr p _ hp0 (by linarith)]
    have : 0 ≤ (m:ℝ) ^ p := by positivity
    nlinarith
  have hWp : (w ^ (1 / p)) ^ p = w := sr_rr p w hp0 hw
  have hM := srM_nonneg a p (by linarith) (srG w h) k r r le_rfl (srG_nonneg w hw r h hh)
  -- termwise bound
  have hterm : ∀ i ∈ Finset.Ioc k r, (a + srG w h i) ^ (1 / p) ≤
      (a + 8) ^ (1 / p) + if i = 1 then w ^ (1 / p) else 0 := by
    intro i hi
    have hi' := Finset.mem_Ioc.1 hi
    have h1 := hh i (Finset.mem_Icc.2 ⟨by omega, hi'.2⟩)
    have h2 := le_min h1 (show (0:ℝ) ≤ 8 by norm_num)
    have h3 := min_le_right (h i) 8
    unfold srG
    split_ifs with h4
    · rw [← add_assoc]
      refine (Real.rpow_add_le_add_rpow (by linarith) hw hroot hroot1).trans ?_
      have := Real.rpow_le_rpow (by linarith) (show a + min (h i) 8 ≤ a + 8 by linarith) hroot
      linarith
    · rw [add_zero, add_zero]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hroot
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', Nat.card_Ioc, nsmul_eq_mul]
    at hsum
  have hcard : ((r - k : ℕ):ℝ) * (a + 8) ^ (1 / p) ≤ X := by
    apply mul_le_mul_of_nonneg_right _ hA
    exact_mod_cast (Nat.sub_le r k).trans hrm
  have ham : 0 ≤ a * (m:ℝ) ^ p := by positivity
  split_ifs with hk
  · have h5 : srM a p (srG w h) k r ≤ X + w ^ (1 / p) := by
      have : (if 1 ∈ Finset.Ioc k r then w ^ (1 / p) else 0) ≤ w ^ (1 / p) := by
        split_ifs <;> linarith
      unfold srM; linarith
    refine (Real.rpow_le_rpow hM h5 hp0.le).trans ((sr_rpow_add4 p _ _ hp0 hp hX0 hW).trans ?_)
    rw [hWp]; linarith
  · have h5 : srM a p (srG w h) k r ≤ X := by
      rw [if_neg (by rw [Finset.mem_Ioc]; omega)] at hsum
      unfold srM; linarith
    refine (Real.rpow_le_rpow hM h5 hp0.le).trans ?_
    linarith

lemma sr_tail_set (r k : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hk : k = srLast T) :
    costTail r g B T = ∑ i ∈ Finset.Ioc k r, (g i + B i) := by
  unfold costTail
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [hk]; simp [srLast]; omega
    · rw [hk]; exact h3 _ (srLast_mem hT)
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, h2⟩, fun t ht => ?_⟩
    have := srLast_le ht
    omega

lemma sr_41 (a c : ℝ) (ha : 8 ≤ a) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (m r : ℕ) (hm : 1 ≤ m)
    (hr : 1 ≤ r) (hrm : r ≤ m) (w : ℝ) (hw : 0 ≤ w) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hT : IsMaximizing a c w r h T) :
    (T = ∅ → w + ∑ j ∈ Finset.Icc 1 r, h j ≤ (17 + 16 * srZ) * (w + a * (m:ℝ) ^ pOf c)) ∧
    c * ∑ t ∈ T, (a + gapSum w h T t + 8) ≤ (17 + 16 * srZ) * (w + a * (m:ℝ) ^ pOf c) ∧
    (T.Nonempty → tailSum r h T ≤ (17 + 16 * srZ) * a * (m:ℝ) ^ pOf c) := by
  obtain ⟨hp1, hp2, hpc⟩ := sr_pOf c hc1 hc2
  have H := sr_data a c w r h hc1 hc2 ha hw hh
  obtain ⟨hadm, hmax⟩ := sr_max_iff a c w r h T hT
  have hZ := srZ_nonneg
  set p := pOf c
  set Am := a * (m:ℝ) ^ p with hAm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (m:ℝ) ≤ (m:ℝ) ^ p := by
    calc (m:ℝ) = (m:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hAm8 : 8 * (m:ℝ) ≤ Am := by rw [hAm]; nlinarith
  have hAm0 : 0 ≤ Am := by linarith
  have hZA := mul_nonneg hZ hAm0
  have hZw := mul_nonneg hZ hw
  -- the tail
  set k := srLast T with hk
  have hkr : k ≤ r := srLast_bd (fun x hx => (Finset.mem_Icc.1 (hadm.1 hx)).2)
  have htail := sr_tail_sum H hp1 k hkr T (srLast_adm hadm) (srLast_tail _ _ T) hmax
  have hMb := srM_bound a p w ha (by linarith) hp2.le hw r m hrm h hh k
  have hMn : 0 ≤ srM a p (srG w h) k r ^ p :=
    Real.rpow_nonneg (srM_nonneg a p H.ha _ k r r le_rfl H.hg) _
  have hGs : ∑ i ∈ Finset.Ioc k r, srG w h i ≤ 8 * m + if k = 0 then w else 0 := by
    have h1 : ∀ i ∈ Finset.Ioc k r, srG w h i ≤ 8 + if i = 1 then w else 0 := by
      intro i _
      have := min_le_right (h i) 8
      unfold srG; linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', Nat.card_Ioc, nsmul_eq_mul]
      at h2
    have h3 : ((r - k : ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.sub_le r k).trans hrm
    by_cases hk0 : k = 0
    · rw [if_pos hk0]
      have : (if 1 ∈ Finset.Ioc k r then w else 0) ≤ w := by split_ifs <;> linarith
      linarith
    · rw [if_neg hk0]
      rw [if_neg (by rw [Finset.mem_Ioc]; omega)] at h2
      linarith
  have hct : c * srM a p (srG w h) k r ^ p * srZ ≤
      2 * (8 * a * (m:ℝ) ^ p + if k = 0 then 4 * w else 0) * srZ := by
    apply mul_le_mul_of_nonneg_right _ hZ
    exact mul_le_mul hc2 hMb hMn (by norm_num)
  have e8 : 8 * a * (m:ℝ) ^ p = 8 * Am := by rw [hAm]; ring
  rw [e8] at hct
  have hTe := sr_tail_set r k (srG w h) (srB h) T hk
  rw [Finset.sum_add_distrib] at hTe
  refine ⟨?_, ?_, ?_⟩
  · intro hT0
    have hk0 : k = 0 := by rw [hk, hT0]; rfl
    rw [if_pos hk0] at hct hGs
    have e : ∑ i ∈ Finset.Ioc k r, (srG w h i + srB h i) = w + ∑ j ∈ Finset.Icc 1 r, h j := by
      simp only [srGB, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq', if_pos (by rw [Finset.mem_Ioc]; omega), hk0, add_comm]
      rfl
    rw [← e, Finset.sum_add_distrib]
    nlinarith
  · have h1 := sr_gap_sum H T hadm hmax r le_rfl
    have e : T.filter (fun x => x ≤ r) = T :=
      Finset.filter_true_of_mem (fun x hx => (Finset.mem_Icc.1 (hadm.1 hx)).2)
    rw [e] at h1
    have h2 : ∑ t ∈ T, (a + sTilde (srG w h) (srB h) T t) = ∑ t ∈ T, (a + gapSum w h T t + 8) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [sr_sT_gap r w h T hT.1 t ht]; ring
    rw [h2] at h1
    have h3 := srM_bound a p w ha (by linarith) hp2.le hw r m hrm h hh 0
    rw [if_pos rfl, e8] at h3
    have h4 : 0 ≤ ∑ t ∈ T, (a + gapSum w h T t + 8) := by
      rw [← h2]
      apply Finset.sum_nonneg
      intro t ht
      have := sr_sT_nonneg r _ _ T t (hadm.1 ht) H.hg H.hB
      linarith
    have h5 := mul_le_mul_of_nonneg_right hc2 h4
    nlinarith
  · intro hTn
    have hk1 : k ≠ 0 := by
      have := (Finset.mem_Icc.1 (hadm.1 (srLast_mem hTn))).1
      omega
    rw [if_neg hk1] at hct hGs
    have e : tailSum r h T = costTail r (srG w h) (srB h) T := by
      unfold tailSum costTail
      apply Finset.sum_congr rfl
      intro i hi
      rw [srGB, if_neg, add_zero]
      rintro rfl
      have h1 := (Finset.mem_filter.1 hi).2 k (srLast_mem hTn)
      omega
    rw [e, hTe, mul_assoc, ← hAm]
    nlinarith

lemma sr_41b (a c : ℝ) (ha : 8 ≤ a) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (r : ℕ)
    (w : ℝ) (hw : 0 ≤ w) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hT : IsMaximizing a c w r h T) :
    (∀ t ∈ T, ∀ t' ∈ T, t < t' → (∀ u ∈ T, ¬ (t < u ∧ u < t')) →
      1 / (h t - 8) ≤ 2 / (a + gapSum w h T t + 8) + 2 / (a + gapSum w h T t' + 8)) ∧
    (∀ t ∈ T, (∀ u ∈ T, u ≤ t) → c * (a + gapSum w h T t + 8) ≤ h t - 8) := by
  have H := sr_data a c w r h hc1 hc2 ha hw hh
  obtain ⟨hadm, hmax⟩ := sr_max_iff a c w r h T hT
  have hc0 := H.hc
  have hgap : ∀ t ∈ T, a + gapSum w h T t + 8 = a + sTilde (srG w h) (srB h) T t := by
    intro t ht; rw [sr_sT_gap r w h T hT.1 t ht]; ring
  constructor
  · intro t ht t' ht' htt hcons
    rw [hgap t ht, hgap t' ht', ← srB_eq h t (hT.1.2 t ht)]
    have ht1 := (Finset.mem_Icc.1 (hadm.1 ht)).1
    have htr := (Finset.mem_Icc.1 (hadm.1 ht')).2
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i, t' = i + 1 := ⟨t' - 1, by omega⟩
    have hx0 := sr_sT_nonneg r _ _ T (i + 1) (hadm.1 ht) H.hg H.hB
    have hx0' := sr_sT_nonneg r _ _ T (i' + 1) (hadm.1 ht') H.hg H.hB
    have ea := sr_sT_filter (srG w h) (srB h) T i
    have eb := sr_sT_filter (srG w h) (srB h) T i'
    have Hi := H.mono htr
    set g := srG w h
    set B := srB h
    have hAi := sr_adm_filter hadm i
    have hAi' := sr_adm_filter hadm i'
    have ef : T.filter (fun x => x ≤ i') = insert (i + 1) (T.filter (fun x => x ≤ i)) := by
      rw [← sr_filter_le T i ht]
      ext x
      simp only [Finset.mem_filter]
      refine and_congr_right (fun hx => ⟨fun h1 => ?_, fun h1 => by omega⟩)
      by_contra h2
      exact hcons x hx ⟨by omega, by omega⟩
    set U := T.filter (fun x => x ≤ i)
    have hBi := hadm.2 _ ht
    have hBi' := hadm.2 _ ht'
    have hUi' : IsCostAdmissible i' B U := srAdm_mono (by omega) hAi
    have h1 := sr_max_cut H T hadm hmax (i' + 1) ht' (insert (i' + 1) U)
      (srAdm_insert hUi' hBi') (Finset.mem_insert_self _ _)
    rw [sr_filter_le T i' ht', ef, sr_P_insert a c i' g B U hUi'.1,
      sr_P_insert a c i' g B _ (ef ▸ hAi'.1), sr_P_insert a c i g B U hAi.1,
      sr_tail_decomp g B U i hAi.1 i' (by omega), ← ef, ← ea, ← eb] at h1
    have hP := sr_P_pos a c H.ha hc0 i g B U hAi (H.mono (by omega)).hg (H.mono (by omega)).hB
    have ha0 := H.ha
    set P := costP a c g B U
    set x := a + sTilde g B T (i + 1) with hx
    set x' := a + sTilde g B T (i' + 1) with hx'
    set b := B (i + 1)
    set b' := B (i' + 1)
    have hxp : 0 < x := by positivity
    have hxp' : 0 < x' := by positivity
    have hgi' : 0 ≤ g (i' + 1) := H.hg _ (hadm.1 ht')
    have hgi : 0 ≤ g (i + 1) := H.hg _ (hadm.1 ht)
    have et : a + (g (i' + 1) + (costTail i g B U + (g (i + 1) + b) +
        costTail i' g B (T.filter (fun x => x ≤ i')))) = x + x' + b - a := by
      rw [hx, hx', ea, eb]; ring
    rw [et] at h1
    have hxa : a ≤ x := by rw [hx]; linarith
    have hs : 0 < x + x' + b - a := by linarith
    have h2 : c * x * x' ≤ b * (x + x' + b - a) := by
      rw [mul_assoc P, div_mul_div_comm] at h1
      have h3 := le_of_mul_le_mul_left h1 hP
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
      have h4 : b' * c * (c * x * x') ≤ b' * c * (b * (x + x' + b - a)) := by linarith
      exact le_of_mul_le_mul_left h4 (by positivity)
    have h3 : x * x' ≤ 2 * b * (x + x') := by
      by_contra hcon
      push Not at hcon
      have h5 : x * x' ≤ c * x * x' := by
        have := mul_pos hxp hxp'
        nlinarith
      have h6 : b * b ≤ b * x := by
        apply mul_le_mul_of_nonneg_left _ hBi.le
        by_contra h7
        push Not at h7
        nlinarith [mul_pos hxp hxp', mul_pos hBi hxp', mul_pos hxp hxp]
      have h7 : b * b ≤ b * x' := by
        apply mul_le_mul_of_nonneg_left _ hBi.le
        by_contra h7
        push Not at h7
        nlinarith [mul_pos hxp hxp', mul_pos hBi hxp, mul_pos hxp' hxp']
      nlinarith [mul_pos hBi ha0]
    rw [div_add_div _ _ hxp.ne' hxp'.ne', div_le_div_iff₀ hBi (by positivity)]
    linarith
  · intro t ht hlast
    rw [hgap t ht, ← srB_eq h t (hT.1.2 t ht)]
    have ht1 := (Finset.mem_Icc.1 (hadm.1 ht)).1
    have htr := (Finset.mem_Icc.1 (hadm.1 ht)).2
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    have hx0 := sr_sT_nonneg r _ _ T (i + 1) (hadm.1 ht) H.hg H.hB
    have hBi := hadm.2 _ ht
    have ea := sr_sT_filter (srG w h) (srB h) T i
    have hAi := sr_adm_filter hadm i
    have eT : T = insert (i + 1) (T.filter (fun x => x ≤ i)) := by
      rw [← sr_filter_le T i ht]
      exact (Finset.filter_true_of_mem hlast).symm
    have h1 := hmax _ (srAdm_mono (show i ≤ r by omega) hAi)
    have eP : costP a c (srG w h) (srB h) T = costP a c (srG w h) (srB h) (T.filter (fun x => x ≤ i)) *
        (srB h (i + 1) / (c * (a + sTilde (srG w h) (srB h) T (i + 1)))) := by
      conv_lhs => rw [eT]
      rw [sr_P_insert a c i _ _ _ hAi.1, ← ea]
    rw [eP] at h1
    have hP := sr_P_pos a c H.ha hc0 i _ _ _ hAi (H.mono (by omega)).hg (H.mono (by omega)).hB
    have ha0 := H.ha
    have h2 : 1 ≤ srB h (i + 1) / (c * (a + sTilde (srG w h) (srB h) T (i + 1))) := by
      by_contra hcon
      push Not at hcon
      nlinarith
    rwa [one_le_div (by positivity)] at h2

theorem lemma_4_1 :
    ∃ Cb : ℝ, ∀ a c : ℝ, 8 ≤ a → 1 ≤ c → c ≤ 2 → ∀ m r : ℕ, 1 ≤ m → 1 ≤ r → r ≤ m →
      ∀ w : ℝ, 0 ≤ w → ∀ h : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) →
        (IsMaximizing a c w r h ∅ →
          w + ∑ j ∈ Finset.Icc 1 r, h j ≤ Cb * (w + a * (m : ℝ) ^ pOf c)) ∧
        ∀ T : Finset ℕ, T.Nonempty → IsMaximizing a c w r h T →
          (c * ∑ t ∈ T, (a + gapSum w h T t + 8) ≤ Cb * (w + a * (m : ℝ) ^ pOf c) ∧
            tailSum r h T ≤ Cb * a * (m : ℝ) ^ pOf c) ∧
          (∀ t ∈ T, ∀ t' ∈ T, t < t' → (∀ u ∈ T, ¬ (t < u ∧ u < t')) →
            1 / (h t - 8) ≤ 2 / (a + gapSum w h T t + 8) + 2 / (a + gapSum w h T t' + 8)) ∧
          (∀ t ∈ T, (∀ u ∈ T, u ≤ t) → c * (a + gapSum w h T t + 8) ≤ h t - 8) := by
  refine ⟨17 + 16 * srZ, fun a c ha hc1 hc2 m r hm hr hrm w hw h hh => ⟨fun hT => ?_, fun T hTn hT => ?_⟩⟩
  · exact (sr_41 a c ha hc1 hc2 m r hm hr hrm w hw h hh ∅ hT).1 rfl
  · obtain ⟨_, h2, h3⟩ := sr_41 a c ha hc1 hc2 m r hm hr hrm w hw h hh T hT
    obtain ⟨h4, h5⟩ := sr_41b a c ha hc1 hc2 r w hw h hh T hT
    exact ⟨⟨h2, h3 hTn⟩, h4, h5⟩

end P_lemma_4_1

namespace P_lemma_4_2
open SilverRateSC

lemma s4_chi (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) :
    0 < chiGap κ hs ∧ chiGap κ hs ≤ 1 ∧ 1 - hs.sum / κ ≤ chiGap κ hs := by
  induction hs with
  | nil => simp [chiGap]
  | cons h hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, b⟩ := hh h List.mem_cons_self
    have c1 : 0 ≤ h / κ := div_nonneg a hκ.le
    have c2 : h / κ < 1 := (div_lt_one hκ).2 b
    have e : chiGap κ (h :: hs) = (1 - h / κ) * chiGap κ hs := by simp [chiGap]
    rw [e]
    refine ⟨mul_pos (by linarith) i1, by nlinarith, ?_⟩
    rw [List.sum_cons, add_div]
    nlinarith

lemma s4_step (κ : ℝ) (hκ : 4 ≤ κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (b ℓ D : ℝ)
    (hb : 0 < b) (hℓ : 0 ≤ ℓ) (hD : 0 < D) (hsum : hs.sum / κ ≤ 1 / 4)
    (hq : hs.sum / κ * (ℓ / D) ≤ 1 / 4) :
    0 < etaGap κ hs ℓ D ∧ 0 ≤ (repairStep κ hs b ℓ D).1 ∧ 0 < (repairStep κ hs b ℓ D).2 ∧
    3 / 64 * (b / (2 + hs.sum)) ≤ (repairStep κ hs b ℓ D).2 / D ∧
    (repairStep κ hs b ℓ D).1 / (repairStep κ hs b ℓ D).2 ≤ 2 * hs.sum / b := by
  have hκ0 : 0 < κ := by linarith
  have hs0 : 0 ≤ hs.sum := List.sum_nonneg (fun x hx => (hh x hx).1)
  obtain ⟨c1, c2, c3⟩ := s4_chi κ hκ0 hs hh
  have hr : 0 ≤ ℓ / D := by positivity
  have hη : 1 / 2 ≤ etaGap κ hs ℓ D := by
    unfold etaGap
    have : (1 - chiGap κ hs) * (ℓ / D) ≤ hs.sum / κ * (ℓ / D) :=
      mul_le_mul_of_nonneg_right (by linarith) hr
    have e : (1 - chiGap κ hs) * ℓ / D = (1 - chiGap κ hs) * (ℓ / D) := by ring
    rw [e]; linarith
  set χ := chiGap κ hs with hχ
  set η := etaGap κ hs ℓ D with hηe
  set s := hs.sum
  have hk1 : (κ - 1) * (1 - χ) ≤ s := by
    have : (κ - 1) * (1 - χ) ≤ κ * (s / κ) := by nlinarith
    rwa [mul_div_cancel₀ _ hκ0.ne'] at this
  have hk0 : 0 ≤ (κ - 1) * (1 - χ) := mul_nonneg (by linarith) (by linarith)
  have hk2 : 3 / 4 ≤ 1 - 1 / κ := by
    have : 1 / κ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hκ
    linarith
  have hη0 : 0 < η := by linarith
  have hδ : deltaH κ hs ℓ D = D * η / (2 + (κ - 1) * (1 - χ)) := rfl
  have hδ0 : 0 < deltaH κ hs ℓ D := by rw [hδ]; positivity
  have h2 : (repairStep κ hs b ℓ D).2 =
      D * ((1 - 1 / κ) * b * χ * η / (2 * (2 + (κ - 1) * (1 - χ)))) := rfl
  have h1 : (repairStep κ hs b ℓ D).1 = (κ - 1) * (1 - χ) * deltaH κ hs ℓ D / 2 := rfl
  have hk3 : 0 < 1 - 1 / κ := by linarith
  have h2p : 0 < (repairStep κ hs b ℓ D).2 := by rw [h2]; positivity
  refine ⟨hη0, by rw [h1]; positivity, h2p, ?_, ?_⟩
  · rw [h2, mul_div_cancel_left₀ _ hD.ne']
    have e : 3 / 64 * (b / (2 + s)) = 3 / 32 * b / (2 * (2 + s)) := by field_simp; ring
    rw [e]
    apply div_le_div₀ (by positivity)
    · have a1 : 3 / 4 * (3 / 4) ≤ (1 - 1 / κ) * χ :=
        mul_le_mul hk2 (by linarith) (by norm_num) hk3.le
      have a2 : 3 / 4 * (3 / 4) * (1 / 2) ≤ (1 - 1 / κ) * χ * η :=
        mul_le_mul a1 hη (by norm_num) (by positivity)
      calc 3 / 32 * b ≤ (1 - 1 / κ) * χ * η * b := by nlinarith
        _ = _ := by ring
    · positivity
    · linarith
  · rw [div_le_div_iff₀ h2p hb, h1, h2, hδ]
    set K := 2 + (κ - 1) * (1 - χ) with hK
    have hK0 : 0 < K := by positivity
    have e1 : (κ - 1) * (1 - χ) * (D * η / K) / 2 * b = (D * η * b / (2 * K)) * ((κ - 1) * (1 - χ)) := by
      field_simp
    have e2 : 2 * s * (D * ((1 - 1 / κ) * b * χ * η / (2 * K))) =
        (D * η * b / (2 * K)) * (s * (2 * ((1 - 1 / κ) * χ))) := by field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have a1 : 3 / 4 * (3 / 4) ≤ (1 - 1 / κ) * χ :=
      mul_le_mul hk2 (by linarith) (by norm_num) hk3.le
    nlinarith

lemma s4_list_sum (h : ℕ → ℝ) (a n : ℕ) :
    ((List.range' a n).map h).sum = ∑ i ∈ Finset.Ico a (a + n), h i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih, ← add_assoc,
      Finset.sum_Ico_succ_top (by omega)]
    simp

lemma s4_gap (h : ℕ → ℝ) (ts : List ℕ) (i : ℕ) (hlt : ckpt ts (i - 1) < ckpt ts i) :
    (gapList h ts i).sum = ∑ j ∈ Finset.Ioo (ckpt ts (i - 1)) (ckpt ts i), h j := by
  unfold gapList
  rw [s4_list_sum]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Ioo]
  omega

lemma s4_gap_mem (h : ℕ → ℝ) (ts : List ℕ) (i : ℕ) (x : ℝ) (hx : x ∈ gapList h ts i) :
    ∃ j, ckpt ts (i - 1) < j ∧ j < ckpt ts i ∧ x = h j := by
  unfold gapList at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range'_1] at hj
  exact ⟨j, by omega, by omega, rfl⟩

set_option maxHeartbeats 1000000 in
theorem lemma_4_2 (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ ξ₀ c₀ : ℝ, 0 < ξ₀ ∧ ξ₀ < 1 ∧ 0 < c₀ ∧
      ∀ κ S₀ : ℝ, 4 ≤ κ → 1 ≤ S₀ → S₀ ≤ ξ₀ * κ / C₀ →
      ∀ (r : ℕ) (h : ℕ → ℝ), (∀ t ∈ Finset.Icc 1 r, 0 ≤ h t) →
        S₀ ≤ ∑ t ∈ Finset.Icc 1 r, h t → ∑ t ∈ Finset.Icc 1 r, h t ≤ C₀ * S₀ →
      ∀ ts : List ℕ, IsRepairSelection S₀ r h ts →
      ∀ ℓ₁ D₁ : ℝ, 0 ≤ ℓ₁ → 0 < D₁ → ℓ₁ / D₁ ≤ 32 * C₀ →
        (∀ i ∈ Finset.Icc 1 ts.length,
          0 < etaGap κ (gapList h ts i) (repairChain κ h ts ℓ₁ D₁ (i - 1)).1
            (repairChain κ h ts ℓ₁ D₁ (i - 1)).2 ∧
          0 < (repairChain κ h ts ℓ₁ D₁ i).2) ∧
        c₀ * ((r : ℝ) + 1) ^ (-4 : ℤ) ≤ (repairChain κ h ts ℓ₁ D₁ ts.length).2 / D₁ ∧
        (repairChain κ h ts ℓ₁ D₁ ts.length).1 / (repairChain κ h ts ℓ₁ D₁ ts.length).2 ≤
          32 * C₀ ∧
        ∑ t ∈ Finset.Icc (ckpt ts ts.length + 1) r, h t ≤ S₀ / 4 := by
  have hC0 : 0 < C₀ := by linarith
  refine ⟨1 / (200 * C₀), 1 / (100000000 * C₀), by positivity, ?_, by positivity, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  intro κ S₀ hκ hS1 hSκ r h hh hS2 hS3 ts hts ℓ₁ D₁ hℓ hD hℓD
  have hκ0 : 0 < κ := by linarith
  have hS0 : 0 < S₀ := by linarith
  set S := ∑ t ∈ Finset.Icc 1 r, h t with hSdef
  -- `S ≤ κ / (200 C₀)`
  have hSκ' : 200 * C₀ * S ≤ κ := by
    rw [le_div_iff₀ hC0, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hSκ
    nlinarith
  have hSpos : 0 < S := by linarith
  -- subsums
  have hsub : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 r → 0 ≤ ∑ t ∈ A, h t ∧ ∑ t ∈ A, h t ≤ S :=
    fun A hA => ⟨Finset.sum_nonneg (fun t ht => hh t (hA ht)),
      Finset.sum_le_sum_of_subset_of_nonneg hA (fun t ht _ => hh t ht)⟩
  have hhκ : ∀ t ∈ Finset.Icc 1 r, h t < κ := by
    intro t ht
    have := Finset.single_le_sum hh ht
    nlinarith
  have hr1 : 1 ≤ r := by
    by_contra hcon
    have : r = 0 := by omega
    rw [hSdef, this] at hSpos
    simp at hSpos
  have hr1' : (1:ℝ) ≤ r := by exact_mod_cast hr1
  -- the suffix
  have hj1 : 1 ≤ suffixStart S₀ r h := by
    apply Nat.le_findGreatest hr1
    linarith
  have htail : ∀ t, suffixStart S₀ r h ≤ t → ∑ x ∈ Finset.Icc (t + 1) r, h x ≤ S₀ / 4 := by
    intro t ht
    rcases Nat.lt_or_ge r (suffixStart S₀ r h + 1) with h1 | h1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · have h2 := Nat.findGreatest_is_greatest (P := fun j => S₀ / 8 < ∑ t ∈ Finset.Icc j r, h t)
        (n := r) (k := suffixStart S₀ r h + 1) (Nat.lt_succ_self _) h1
      push Not at h2
      have h3 : ∑ x ∈ Finset.Icc (t + 1) r, h x ≤ ∑ x ∈ Finset.Icc (suffixStart S₀ r h + 1) r, h x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Icc_subset_Icc_left (by omega)
        · intro x hx _
          have := Finset.mem_Icc.1 hx
          exact hh x (Finset.mem_Icc.2 ⟨by omega, this.2⟩)
      linarith
  have hpow : ((r:ℝ) + 1) ^ (-4 : ℤ) = 1 / ((r:ℝ) + 1) ^ 4 := by
    rw [zpow_neg]; norm_cast; rw [one_div]
  rw [hpow]
  have hgapS : ∀ ts : List ℕ, ∀ i, ckpt ts (i - 1) < ckpt ts i → ckpt ts i ≤ r →
      0 ≤ (gapList h ts i).sum ∧ (gapList h ts i).sum ≤ S ∧
        ∀ x ∈ gapList h ts i, 0 ≤ x ∧ x < κ := by
    intro ts i h1 h2
    have hA : Finset.Ioo (ckpt ts (i - 1)) (ckpt ts i) ⊆ Finset.Icc 1 r := by
      intro x hx
      have := Finset.mem_Ioo.1 hx
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [s4_gap h ts i h1]
    refine ⟨(hsub _ hA).1, (hsub _ hA).2, fun x hx => ?_⟩
    obtain ⟨j, j1, j2, rfl⟩ := s4_gap_mem h ts i x hx
    have hj : j ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    exact ⟨hh j hj, hhκ j hj⟩
  -- the first gap
  have hfirst : ∀ s, 0 ≤ s → s ≤ S → s / κ ≤ 1 / 4 ∧ s / κ * (ℓ₁ / D₁) ≤ 1 / 4 := by
    intro s hs0 hs
    have a1 : s / κ ≤ 1 / (200 * C₀) := by
      rw [div_le_div_iff₀ hκ0 (by positivity)]; nlinarith
    have a2 : 1 / (200 * C₀) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine ⟨a1.trans a2, ?_⟩
    calc s / κ * (ℓ₁ / D₁) ≤ 1 / (200 * C₀) * (32 * C₀) :=
          mul_le_mul a1 hℓD (by positivity) (by positivity)
      _ = 32 / 200 := by field_simp
      _ ≤ 1 / 4 := by norm_num
  have hS3' : 2 + S ≤ 3 * C₀ * S₀ := by nlinarith
  rcases hts with ⟨_, t, rfl, ht1, ht2, ht3⟩ | ⟨_, t₁, t₂, rfl, h12, ht1, ht2, hb1, hb2, hs2⟩
  · have e1 : ckpt [t] 1 = t := by simp [ckpt]
    have e0 : ckpt [t] (1 - 1) = 0 := by simp [ckpt]
    obtain ⟨g1, g2, g3⟩ := hgapS [t] 1 (by rw [e0, e1]; omega) (by rw [e1]; exact ht2)
    set s := (gapList h [t] 1).sum with hs
    have hb : 0 < h t := by linarith
    obtain ⟨k1, k2, k3, k4, k5⟩ := s4_step κ hκ (gapList h [t] 1) g3 (h t) ℓ₁ D₁ hb hℓ hD
      (hfirst s g1 g2).1 (hfirst s g1 g2).2
    have ec : repairChain κ h [t] ℓ₁ D₁ 1 = repairStep κ (gapList h [t] 1) (h t) ℓ₁ D₁ := by
      simp only [repairChain, zero_add, e1]
    simp only [List.length_singleton]
    rw [ec, e1]
    refine ⟨fun i hi => ?_, ?_, ?_, htail t ht1⟩
    · have : i = 1 := by have := Finset.mem_Icc.1 hi; omega
      subst this
      rw [ec]
      exact ⟨k1, k3⟩
    · refine le_trans ?_ k4
      rw [← hs]
      have a1 : 1 / (48 * C₀) ≤ h t / (2 + s) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have a2 : 1 / ((r:ℝ) + 1) ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by linarith)
      calc 1 / (100000000 * C₀) * (1 / ((r:ℝ) + 1) ^ 4) ≤ 1 / (100000000 * C₀) * 1 :=
            mul_le_mul_of_nonneg_left a2 (by positivity)
        _ ≤ 3 / 64 * (1 / (48 * C₀)) := by
            rw [mul_one, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ ≤ _ := by linarith
    · refine k5.trans ?_
      rw [← hs, div_le_iff₀ hb]
      nlinarith
  · have e0 : ckpt [t₁, t₂] (1 - 1) = 0 := by simp [ckpt]
    have e1 : ckpt [t₁, t₂] 1 = t₁ := by simp [ckpt]
    have e1' : ckpt [t₁, t₂] (2 - 1) = t₁ := by simp [ckpt]
    have e2 : ckpt [t₁, t₂] 2 = t₂ := by simp [ckpt]
    obtain ⟨g1, g2, g3⟩ := hgapS [t₁, t₂] 1 (by rw [e0, e1]; omega) (by rw [e1]; omega)
    obtain ⟨g1', g2', g3'⟩ := hgapS [t₁, t₂] 2 (by rw [e1', e2]; omega) (by rw [e2]; omega)
    have hsg := s4_gap h [t₁, t₂] 2 (by rw [e1', e2]; omega)
    rw [e1', e2] at hsg
    rw [← hsg] at hs2
    set s := (gapList h [t₁, t₂] 1).sum with hs
    set s' := (gapList h [t₁, t₂] 2).sum with hs'
    have hB0 : 0 < S₀ / (64 * (r:ℝ) ^ 2) := by positivity
    have hb1' : 0 < h t₁ := by linarith
    have hb2' : 0 < h t₂ := by linarith
    obtain ⟨k1, k2, k3, k4, k5⟩ := s4_step κ hκ (gapList h [t₁, t₂] 1) g3 (h t₁) ℓ₁ D₁ hb1' hℓ hD
      (hfirst s g1 g2).1 (hfirst s g1 g2).2
    set st := repairStep κ (gapList h [t₁, t₂] 1) (h t₁) ℓ₁ D₁ with hst
    have hs2a : s' ≤ h t₁ := hs2.trans (min_le_left _ _)
    have hs2b : s' ≤ h t₂ := hs2.trans (min_le_right _ _)
    have hq2 : s' / κ * (st.1 / st.2) ≤ 1 / 4 := by
      rw [← hs] at k5
      calc s' / κ * (st.1 / st.2) ≤ h t₁ / κ * (2 * s / h t₁) :=
            mul_le_mul (div_le_div_of_nonneg_right hs2a hκ0.le) k5 (by positivity) (by positivity)
        _ = 2 * (s / κ) := by field_simp
        _ ≤ 1 / 4 := by
            have : s / κ ≤ 1 / 8 := by rw [div_le_div_iff₀ hκ0 (by norm_num)]; nlinarith
            linarith
    obtain ⟨m1, m2, m3, m4, m5⟩ := s4_step κ hκ (gapList h [t₁, t₂] 2) g3' (h t₂) st.1 st.2 hb2'
      k2 k3 (hfirst s' g1' g2').1 hq2
    have ec : repairChain κ h [t₁, t₂] ℓ₁ D₁ 1 = st := by
      simp only [repairChain, zero_add, e1]; rfl
    have ec2 : repairChain κ h [t₁, t₂] ℓ₁ D₁ 2 =
        repairStep κ (gapList h [t₁, t₂] 2) (h t₂) st.1 st.2 := by
      rw [← ec]; simp only [repairChain, zero_add, Nat.reduceAdd, e2, e1]
    set st2 := repairStep κ (gapList h [t₁, t₂] 2) (h t₂) st.1 st.2 with hst2
    have el : [t₁, t₂].length = 2 := rfl
    rw [el, ec2, e2]
    refine ⟨fun i hi => ?_, ?_, ?_, htail t₂ (by omega)⟩
    · have hi' := Finset.mem_Icc.1 hi
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · rw [ec]; exact ⟨k1, k3⟩
      · rw [ec2]
        have : (2 - 1 : ℕ) = 1 := rfl
        rw [this, ec]
        exact ⟨m1, m3⟩
    · rw [← hs] at k4
      rw [← hs'] at m4
      have hr2 : (1:ℝ) ≤ (r:ℝ) ^ 2 := one_le_pow₀ hr1'
      have a1 : 1 / (192 * C₀ * (r:ℝ) ^ 2) ≤ h t₁ / (2 + s) := by
        rw [div_le_iff₀ (by positivity)] at hb1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have b1 : 1 * (2 + s) ≤ 3 * C₀ * S₀ := by linarith
        have b2 : 3 * C₀ * S₀ ≤ 3 * C₀ * (h t₁ * (64 * (r:ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
        calc _ ≤ _ := b1.trans b2
          _ = _ := by ring
      have a2 : 1 / (129 * (r:ℝ) ^ 2) ≤ h t₂ / (2 + s') := by
        rw [div_le_iff₀ (by positivity)] at hb2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : h t₂ ≤ h t₂ * (r:ℝ) ^ 2 := le_mul_of_one_le_right hb2'.le hr2
        linarith
      have a3 : 3 / 64 * (1 / (192 * C₀ * (r:ℝ) ^ 2)) ≤ st.2 / D₁ := by linarith
      have a4 : 3 / 64 * (1 / (129 * (r:ℝ) ^ 2)) ≤ st2.2 / st.2 := by linarith
      have e5 : st2.2 / D₁ = st.2 / D₁ * (st2.2 / st.2) := by field_simp
      rw [e5]
      refine le_trans ?_ (mul_le_mul a3 a4 (by positivity) (by positivity))
      have e6 : 3 / 64 * (1 / (192 * C₀ * (r:ℝ) ^ 2)) * (3 / 64 * (1 / (129 * (r:ℝ) ^ 2))) =
          9 / (101449728 * C₀ * (r:ℝ) ^ 4) := by field_simp; norm_num
      rw [e6, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have e7 : (r:ℝ) ^ 4 ≤ ((r:ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      have e8 : 0 < (r:ℝ) ^ 4 := by positivity
      have e9 := mul_le_mul_of_nonneg_left e7 hC0.le
      have e10 : 0 < C₀ * ((r:ℝ) + 1) ^ 4 := by positivity
      generalize ((r:ℝ) + 1) ^ 4 = Q at e9 e10 ⊢
      linarith
    · refine m5.trans ?_
      rw [← hs', div_le_iff₀ hb2']
      have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ C₀ by linarith) hb2'.le
      linarith

end P_lemma_4_2

namespace P_lemma_A_2
open SilverRateSC

/-! ### Backward construction of the gap trajectory -/

noncomputable def arW (κ β τ lam h : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1 + h / κ * (lam + τ / β + β) + (1 - 1 / κ) * h / 2 * β,
    y.2 - h / κ * (τ + β) - (1 - 1 / κ) * h / 2 * β)

noncomputable def arE (β : ℝ) (y : ℝ × ℝ) : ℝ :=
  max β ((1 + β) * y.2 / Real.sqrt (y.1 ^ 2 + y.2 ^ 2))

noncomputable def arX (β e : ℝ) : ℝ := Real.sqrt ((1 + β) ^ 2 - e ^ 2)

noncomputable def arStep (κ β τ lam h : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (((arW κ β τ lam h y).1 + (1 - 1 / κ) * h / 2 * arX β (arE β (arW κ β τ lam h y))) / (1 - h / κ),
    ((arW κ β τ lam h y).2 + (1 - 1 / κ) * h / 2 * arE β (arW κ β τ lam h y)) / (1 - h / κ))

noncomputable def arY (κ β τ lam : ℝ) : List ℝ → ℝ × ℝ
  | [] => (0, 1 + β)
  | h :: t => arStep κ β τ lam h (arY κ β τ lam t)

noncomputable def arEe (κ β τ lam : ℝ) : List ℝ → ℝ
  | [] => 1 + β
  | h :: t => arE β (arW κ β τ lam h (arY κ β τ lam t))

def arNrm (β a b e : ℝ) : Prop :=
  ∃ t l : ℝ, 0 ≤ t ∧ 0 ≤ l ∧ a = t * arX β e ∧ b = t * e - l ∧ l * (e - β) = 0

lemma arE_ge (β : ℝ) (y : ℝ × ℝ) : β ≤ arE β y := le_max_left _ _

lemma arE_le (β : ℝ) (hβ : 0 < β) (y : ℝ × ℝ) : arE β y ≤ 1 + β := by
  refine max_le (by linarith) ?_
  have h1 : y.2 ≤ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by
    apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg y.1]
  have h2 := Real.sqrt_nonneg (y.1 ^ 2 + y.2 ^ 2)
  apply div_le_of_le_mul₀ h2 (by linarith)
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

lemma arX_nonneg (β e : ℝ) : 0 ≤ arX β e := Real.sqrt_nonneg _

lemma arX_sq (β e : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h2 : e ≤ 1 + β) :
    arX β e ^ 2 = (1 + β) ^ 2 - e ^ 2 := by
  unfold arX; rw [Real.sq_sqrt]; nlinarith

lemma arX_anti (β e e' : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h : e ≤ e') : arX β e' ≤ arX β e := by
  unfold arX; apply Real.sqrt_le_sqrt; nlinarith

lemma arX_top (β : ℝ) : arX β (1 + β) = 0 := by unfold arX; simp

/-- the direction bound for the cosine -/
lemma ar_cos (a b a' b' : ℝ) (ha : 0 ≤ a) (haa : a ≤ a') (hbb : b' ≤ b) (hb : 0 < b') :
    b' / Real.sqrt (a' ^ 2 + b' ^ 2) ≤ b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hb0 : 0 < b := by linarith
  have h1 : 0 < Real.sqrt (a' ^ 2 + b' ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ h1 h2]
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h3 : b' ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb.le hbb 2
  have h4 : a ^ 2 ≤ a' ^ 2 := pow_le_pow_left₀ ha haa 2
  have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
  nlinarith

lemma arE_mono (β : ℝ) (hβ : 0 < β) (y y' : ℝ × ℝ) (ha : 0 ≤ y.1) (haa : y.1 ≤ y'.1)
    (hbb : y'.2 ≤ y.2) : arE β y' ≤ arE β y := by
  unfold arE
  rcases le_or_gt y'.2 0 with h | h
  · refine max_le (le_max_left _ _) ?_
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _)) hβ.le
    nlinarith
  · apply max_le_max le_rfl
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ar_cos _ _ _ _ ha haa hbb h) (by linarith)

lemma arNrm_w (β : ℝ) (hβ : 0 < β) (y : ℝ × ℝ) (ha : 0 ≤ y.1) (hpos : 0 < y.1 ^ 2 + y.2 ^ 2) :
    arNrm β y.1 y.2 (arE β y) := by
  set a := y.1 with hae
  set b := y.2 with hbe
  set n := Real.sqrt (a ^ 2 + b ^ 2) with hn
  have hn0 : 0 < n := Real.sqrt_pos.2 hpos
  have hn2 : n ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hR : 0 < 1 + β := by linarith
  rcases le_total β ((1 + β) * b / n) with h | h
  · have e : arE β y = (1 + β) * b / n := max_eq_right h
    have ex : arX β (arE β y) = (1 + β) * a / n := by
      rw [e]
      unfold arX
      have : (1 + β) ^ 2 - ((1 + β) * b / n) ^ 2 = ((1 + β) * a / n) ^ 2 := by
        rw [div_pow, div_pow]
        field_simp
        rw [hn2]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    refine ⟨n / (1 + β), 0, by positivity, le_rfl, ?_, ?_, by ring⟩
    · rw [ex]; field_simp
    · rw [e]; field_simp; ring
  · have e : arE β y = β := max_eq_left h
    rw [e]
    have hX2 := arX_sq β β hβ le_rfl (by linarith)
    have hX0 : 0 < arX β β := by
      unfold arX; apply Real.sqrt_pos.2; nlinarith
    set X := arX β β with hX
    have h3 : (1 + β) * b ≤ β * n := by rwa [div_le_iff₀ hn0] at h
    have h4 : b * X ≤ β * a := by
      rcases le_or_gt b 0 with hb | hb
      · nlinarith [mul_nonneg hβ.le ha, mul_nonneg (neg_nonneg.2 hb) hX0.le]
      · refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
        have h5 := pow_le_pow_left₀ (by positivity) h3 2
        rw [mul_pow, mul_pow, hn2] at h5
        rw [mul_pow, mul_pow, hX2]
        nlinarith
    refine ⟨a / X, a / X * β - b, by positivity, ?_, ?_, by ring, by ring⟩
    · have : a / X * β - b = (β * a - b * X) / X := by field_simp
      rw [this]; exact div_nonneg (by linarith) hX0.le
    · change a = a / X * X
      field_simp

lemma arE_le_nrm (β : ℝ) (hβ : 0 < β) (y : ℝ × ℝ) (e : ℝ) (he1 : β ≤ e) (he2 : e ≤ 1 + β)
    (hpos : 0 < y.1 ^ 2 + y.2 ^ 2) (h : arNrm β y.1 y.2 e) : arE β y ≤ e := by
  obtain ⟨t, l, ht, hl, ha, hb, hle⟩ := h
  refine max_le he1 ?_
  have hn0 : 0 < Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := Real.sqrt_pos.2 hpos
  rw [div_le_iff₀ hn0]
  have hX2 := arX_sq β e hβ he1 he2
  have he0 : 0 < e := hβ.trans_le he1
  rcases le_or_gt y.2 0 with hb0 | hb0
  · have : 0 ≤ e * Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by positivity
    nlinarith
  · refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
    have h1 : y.2 ≤ t * e := by linarith
    have h2 : y.2 ^ 2 ≤ (t * e) ^ 2 := pow_le_pow_left₀ hb0.le h1 2
    have h3 : y.2 ^ 2 * arX β e ^ 2 ≤ (t * e) ^ 2 * arX β e ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h4 : y.1 ^ 2 = t ^ 2 * arX β e ^ 2 := by rw [ha]; ring
    nlinarith

structure ArH (κ β : ℝ) (hs : List ℝ) : Prop where
  hκ : 1 < κ
  hβ : 0 < β
  hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ

lemma ArH.tail {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) : ArH κ β t :=
  ⟨H.hκ, H.hβ, fun x hx => H.hh x (List.mem_cons_of_mem _ hx)⟩

lemma ArH.head {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) :
    0 ≤ h ∧ 0 ≤ h / κ ∧ 0 < 1 - h / κ ∧ 0 ≤ (1 - 1 / κ) * h / 2 ∧ 0 < 1 - 1 / κ := by
  have hκ0 : 0 < κ := by linarith [H.hκ]
  obtain ⟨a, b⟩ := H.hh h List.mem_cons_self
  have h1 := (div_lt_one hκ0).2 b
  have h2 : 0 < 1 - 1 / κ := by have := (div_lt_one hκ0).2 H.hκ; linarith
  exact ⟨a, by positivity, by linarith, by positivity, h2⟩

lemma arEe_bd {κ β : ℝ} (hβ : 0 < β) (τ lam : ℝ) (l : List ℝ) :
    β ≤ arEe κ β τ lam l ∧ arEe κ β τ lam l ≤ 1 + β := by
  cases l with
  | nil => exact ⟨by simp [arEe], le_rfl⟩
  | cons h t => exact ⟨arE_ge _ _, arE_le _ hβ _⟩

lemma arY_nn {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    0 ≤ (arY κ β τ lam l).1 ∧ 0 < (arY κ β τ lam l).1 ^ 2 + (arY κ β τ lam l).2 ^ 2 := by
  induction l with
  | nil => have := H.hβ; simp only [arY]; exact ⟨le_rfl, by positivity⟩
  | cons h t ih =>
    obtain ⟨i1, i2⟩ := ih H.tail
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    have hβ := H.hβ
    have hX := arX_nonneg β (arE β (arW κ β τ lam h (arY κ β τ lam t)))
    have hw : 0 ≤ (arW κ β τ lam h (arY κ β τ lam t)).1 := by simp only [arW]; positivity
    have ha : 0 ≤ (arY κ β τ lam (h :: t)).1 := by
      simp only [arY, arStep]; positivity
    refine ⟨ha, ?_⟩
    rcases h1.eq_or_lt with h0 | h0
    · subst h0
      simp only [arY, arStep, arW]
      simpa using i2
    · have h6 : 0 < (1 - 1 / κ) * h / 2 * β := by positivity
      have hw' : 0 < (arW κ β τ lam h (arY κ β τ lam t)).1 := by simp only [arW]; positivity
      have : 0 < (arY κ β τ lam (h :: t)).1 := by simp only [arY, arStep]; positivity
      positivity

lemma arW_nn {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) (τ lam : ℝ) (hτ : 0 ≤ τ)
    (hlam : 0 ≤ lam) :
    (arY κ β τ lam t).1 ≤ (arW κ β τ lam h (arY κ β τ lam t)).1 ∧
    (arW κ β τ lam h (arY κ β τ lam t)).2 ≤ (arY κ β τ lam t).2 ∧
    0 < (arW κ β τ lam h (arY κ β τ lam t)).1 ^ 2 + (arW κ β τ lam h (arY κ β τ lam t)).2 ^ 2 := by
  obtain ⟨i1, i2⟩ := arY_nn H.tail τ lam hτ hlam
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
  have hβ := H.hβ
  refine ⟨?_, ?_, ?_⟩
  · simp only [arW]
    have : 0 ≤ h / κ * (lam + τ / β + β) := by positivity
    have : 0 ≤ (1 - 1 / κ) * h / 2 * β := by positivity
    linarith
  · simp only [arW]
    have : 0 ≤ h / κ * (τ + β) := by positivity
    have : 0 ≤ (1 - 1 / κ) * h / 2 * β := by positivity
    linarith
  · rcases h1.eq_or_lt with h0 | h0
    · subst h0
      simp only [arW]
      simpa using i2
    · have h6 : 0 < (1 - 1 / κ) * h / 2 * β := by positivity
      have hw' : 0 < (arW κ β τ lam h (arY κ β τ lam t)).1 := by simp only [arW]; positivity
      positivity

lemma arNrm_Y {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    arNrm β (arY κ β τ lam l).1 (arY κ β τ lam l).2 (arEe κ β τ lam l) := by
  cases l with
  | nil => exact ⟨1, 0, zero_le_one, le_rfl, by simp [arY, arEe, arX_top], by simp [arY, arEe], by simp⟩
  | cons h t =>
    obtain ⟨i1, i2⟩ := arY_nn H.tail τ lam hτ hlam
    obtain ⟨w1, w2, w3⟩ := arW_nn H τ lam hτ hlam
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    obtain ⟨s, l, hs, hl, e1, e2, e3⟩ := arNrm_w β H.hβ _ (i1.trans w1) w3
    refine ⟨(s + (1 - 1 / κ) * h / 2) / (1 - h / κ), l / (1 - h / κ), by positivity, by positivity,
      ?_, ?_, ?_⟩
    · simp only [arY, arStep, arEe]
      rw [e1]
      ring
    · simp only [arY, arStep, arEe]
      conv_lhs => rw [e2]
      ring
    · simp only [arEe]
      rw [div_mul_eq_mul_div, e3, zero_div]

lemma arEe_mono {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) (τ lam : ℝ) (hτ : 0 ≤ τ)
    (hlam : 0 ≤ lam) : arEe κ β τ lam (h :: t) ≤ arEe κ β τ lam t := by
  obtain ⟨i1, i2⟩ := arY_nn H.tail τ lam hτ hlam
  obtain ⟨w1, w2, w3⟩ := arW_nn H τ lam hτ hlam
  have hb := arEe_bd (κ := κ) H.hβ τ lam t
  exact (arE_mono β H.hβ _ _ i1 w1 w2).trans
    (arE_le_nrm β H.hβ _ _ hb.1 hb.2 i2 (arNrm_Y H.tail τ lam hτ hlam))

/-- the step for the second coordinate, in terms of `Y = τ + β - b` -/
lemma arY_rec2 {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) (τ lam : ℝ) :
    (1 - h / κ) * (τ + β - (arY κ β τ lam (h :: t)).2) =
      (τ + β - (arY κ β τ lam t).2) - (1 - 1 / κ) * h / 2 * (arEe κ β τ lam (h :: t) - β) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
  have e : (1 - h / κ) * (arY κ β τ lam (h :: t)).2 =
      (arW κ β τ lam h (arY κ β τ lam t)).2 +
        (1 - 1 / κ) * h / 2 * arEe κ β τ lam (h :: t) := by
    simp only [arY, arStep, arEe]
    rw [mul_div_cancel₀ _ h3.ne']
  rw [mul_sub, e]
  simp only [arW]
  ring

lemma arY_rec1 {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) (τ lam : ℝ) :
    (1 - h / κ) * (arY κ β τ lam (h :: t)).1 = (arY κ β τ lam t).1 +
      h / κ * (lam + τ / β + β) +
        (1 - 1 / κ) * h / 2 * (β + arX β (arEe κ β τ lam (h :: t))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
  simp only [arY, arStep, arEe]
  rw [mul_div_cancel₀ _ h3.ne']
  simp only [arW]
  ring

/-- monotonicity in `τ` -/
lemma arY_mono {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (τ τ' lam : ℝ) (hτ : 0 ≤ τ) (hττ : τ ≤ τ')
    (hlam : 0 ≤ lam) : (arY κ β τ lam l).1 ≤ (arY κ β τ' lam l).1 ∧
      (arY κ β τ' lam l).2 ≤ (arY κ β τ lam l).2 := by
  induction l with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons h t ih =>
    obtain ⟨m1, m2⟩ := ih H.tail
    obtain ⟨i1, i2⟩ := arY_nn H.tail τ lam hτ hlam
    obtain ⟨w1, w2, w3⟩ := arW_nn H τ lam hτ hlam
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    have hβ := H.hβ
    have hdiv : τ / β ≤ τ' / β := div_le_div_of_nonneg_right hττ hβ.le
    have q1 : (arW κ β τ lam h (arY κ β τ lam t)).1 ≤ (arW κ β τ' lam h (arY κ β τ' lam t)).1 := by
      simp only [arW]
      have := mul_le_mul_of_nonneg_left (show lam + τ / β + β ≤ lam + τ' / β + β by linarith) h2
      linarith
    have q2 : (arW κ β τ' lam h (arY κ β τ' lam t)).2 ≤ (arW κ β τ lam h (arY κ β τ lam t)).2 := by
      simp only [arW]
      have := mul_le_mul_of_nonneg_left (show τ + β ≤ τ' + β by linarith) h2
      linarith
    have q3 := arE_mono β hβ _ _ (i1.trans w1) q1 q2
    have q4 := arX_anti β _ _ hβ (arE_ge β (arW κ β τ' lam h (arY κ β τ' lam t))) q3
    simp only [arY, arStep]
    constructor
    · apply div_le_div_of_nonneg_right _ h3.le
      have := mul_le_mul_of_nonneg_left q4 h4
      linarith
    · apply div_le_div_of_nonneg_right _ h3.le
      have := mul_le_mul_of_nonneg_left q3 h4
      linarith

/-- continuity on the quadrant of parameters -/
def arQ : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2}

lemma arW_cont {κ β h : ℝ} {f : ℝ × ℝ → ℝ × ℝ} (hf : ContinuousOn f arQ) :
    ContinuousOn (fun q : ℝ × ℝ => arW κ β q.1 q.2 h (f q)) arQ := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ => q.1) arQ := continuous_fst.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × ℝ => q.2) arQ := continuous_snd.continuousOn
  have f1 : ContinuousOn (fun q => (f q).1) arQ := continuous_fst.comp_continuousOn hf
  have f2 : ContinuousOn (fun q => (f q).2) arQ := continuous_snd.comp_continuousOn hf
  unfold arW
  apply ContinuousOn.prodMk
  · exact (f1.add (continuousOn_const.mul ((h2.add (h1.div_const _)).add continuousOn_const))).add
      continuousOn_const
  · exact (f2.sub (continuousOn_const.mul (h1.add continuousOn_const))).sub continuousOn_const

lemma arE_cont {β : ℝ} {f : ℝ × ℝ → ℝ × ℝ} (hf : ContinuousOn f arQ)
    (h0 : ∀ q ∈ arQ, 0 < (f q).1 ^ 2 + (f q).2 ^ 2) :
    ContinuousOn (fun q : ℝ × ℝ => arE β (f q)) arQ := by
  have f1 : ContinuousOn (fun q => (f q).1) arQ := continuous_fst.comp_continuousOn hf
  have f2 : ContinuousOn (fun q => (f q).2) arQ := continuous_snd.comp_continuousOn hf
  unfold arE
  refine (continuous_const.max continuous_id : Continuous fun x : ℝ => max β x).comp_continuousOn
    ((continuousOn_const.mul f2).div ((f1.pow 2).add (f2.pow 2)).sqrt ?_)
  intro q hq
  exact (Real.sqrt_pos.2 (h0 q hq)).ne'

lemma arX_cont {β : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f arQ) :
    ContinuousOn (fun q : ℝ × ℝ => arX β (f q)) arQ := by
  unfold arX
  exact (continuousOn_const.sub (hf.pow 2)).sqrt

lemma arY_cont {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) :
    ContinuousOn (fun q : ℝ × ℝ => arY κ β q.1 q.2 l) arQ := by
  induction l with
  | nil => exact continuousOn_const
  | cons h t ih =>
    have hW := arW_cont (κ := κ) (β := β) (h := h) (ih H.tail)
    have hE := arE_cont (β := β) hW (fun q hq => (arW_nn H q.1 q.2 hq.1 hq.2).2.2)
    have hX := arX_cont (β := β) hE
    have f1 := continuous_fst.comp_continuousOn hW
    have f2 := continuous_snd.comp_continuousOn hW
    simp only [arY]
    unfold arStep
    apply ContinuousOn.prodMk
    · exact (f1.add (continuousOn_const.mul hX)).div_const _
    · exact (f2.add (continuousOn_const.mul hE)).div_const _

lemma arEe_cont {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) :
    ContinuousOn (fun q : ℝ × ℝ => arEe κ β q.1 q.2 l) arQ := by
  cases l with
  | nil => exact continuousOn_const
  | cons h t =>
    exact arE_cont (β := β) (arW_cont (arY_cont H.tail))
      (fun q hq => (arW_nn H q.1 q.2 hq.1 hq.2).2.2)

/-! ### Choice of `τ` -/

lemma arY_low {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (lam : ℝ) :
    1 + β ≤ (arY κ β 1 lam l).2 := by
  induction l with
  | nil => exact le_rfl
  | cons h t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    have hr := arY_rec2 H 1 lam
    have hb := (arEe_bd (κ := κ) H.hβ 1 lam (h :: t)).1
    have := mul_nonneg h4 (sub_nonneg.2 hb)
    have h6 : (1 - h / κ) * (1 + β - (arY κ β 1 lam (h :: t)).2) ≤ 0 := by
      have := ih H.tail; linarith
    by_contra hcon
    push Not at hcon
    have := mul_pos h3 (sub_pos.2 hcon)
    linarith

lemma arY_high {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (τ lam : ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hτ : τ = 1 + (1 - 1 / κ) / 2 * l.sum + A) : A ≤ τ + β - (arY κ β τ lam l).2 := by
  induction l generalizing A with
  | nil => simp [arY, hτ]
  | cons h t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    have hr := arY_rec2 H τ lam
    have hb := (arEe_bd (κ := κ) H.hβ τ lam (h :: t)).2
    have h6 := mul_le_mul_of_nonneg_left (show arEe κ β τ lam (h :: t) - β ≤ 1 by linarith) h4
    have h7 := ih H.tail (A + (1 - 1 / κ) * h / 2) (by positivity)
      (by rw [hτ, List.sum_cons]; ring)
    have h8 : A ≤ (1 - h / κ) * (τ + β - (arY κ β τ lam (h :: t)).2) := by linarith
    by_contra hcon
    push Not at hcon
    have h9 := mul_lt_mul_of_pos_left hcon h3
    nlinarith

lemma ar_root {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ τ : ℝ, 1 ≤ τ ∧ τ ≤ 1 + (1 - 1 / κ) / 2 * l.sum ∧ (arY κ β τ lam l).2 = τ + β := by
  have hκ0 : 0 < κ := by linarith [H.hκ]
  have h2 : 0 < 1 - 1 / κ := by have := (div_lt_one hκ0).2 H.hκ; linarith
  have hs : 0 ≤ l.sum := List.sum_nonneg (fun x hx => (H.hh x hx).1)
  have hU : 1 ≤ 1 + (1 - 1 / κ) / 2 * l.sum := by
    have : 0 ≤ (1 - 1 / κ) / 2 * l.sum := by positivity
    linarith
  have hc : ContinuousOn (fun τ : ℝ => τ + β - (arY κ β τ lam l).2)
      (Set.Icc 1 (1 + (1 - 1 / κ) / 2 * l.sum)) := by
    apply (continuousOn_id.add continuousOn_const).sub
    have h3 := continuous_snd.comp_continuousOn (arY_cont H)
    refine h3.comp (f := fun τ : ℝ => (τ, lam))
      (continuousOn_id.prodMk continuousOn_const) ?_
    intro τ hτ
    exact ⟨by linarith [hτ.1], hlam⟩
  have h0 : (0:ℝ) ∈ Set.Icc (1 + β - (arY κ β 1 lam l).2)
      (1 + (1 - 1 / κ) / 2 * l.sum + β - (arY κ β (1 + (1 - 1 / κ) / 2 * l.sum) lam l).2) := by
    constructor
    · have := arY_low H lam; linarith
    · exact arY_high H _ lam 0 le_rfl (by ring)
  obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc hU hc h0
  refine ⟨τ, hτ.1, hτ.2, ?_⟩
  simp only at he
  linarith

lemma ar_choose {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Set.Ici 0) ∧ ∀ lam, 0 ≤ lam → 1 ≤ T lam ∧
      T lam ≤ 1 + (1 - 1 / κ) / 2 * l.sum ∧ (arY κ β (T lam) lam l).2 = T lam + β := by
  have hex : ∀ lam : ℝ, ∃ τ : ℝ, 0 ≤ lam → 1 ≤ τ ∧ τ ≤ 1 + (1 - 1 / κ) / 2 * l.sum ∧
      (arY κ β τ lam l).2 = τ + β := by
    intro lam
    by_cases h : 0 ≤ lam
    · obtain ⟨τ, h1⟩ := ar_root H lam h
      exact ⟨τ, fun _ => h1⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using hex
  refine ⟨T, ?_, hT⟩
  have hcl : ∀ τ : ℝ, 0 ≤ τ → ContinuousOn (fun lam : ℝ => τ + β - (arY κ β τ lam l).2)
      (Set.Ici 0) := by
    intro τ hτ
    apply continuousOn_const.sub
    have h3 := continuous_snd.comp_continuousOn (arY_cont H)
    refine h3.comp (f := fun lam : ℝ => (τ, lam)) (continuousOn_const.prodMk continuousOn_id) ?_
    intro lam hlam
    exact ⟨hτ, hlam⟩
  intro lam0 hl0
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨t1, t2, t3⟩ := hT lam0 hl0
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ2 : δ ≤ ε / 2 := min_le_left _ _
  have hup : 0 < T lam0 + δ + β - (arY κ β (T lam0 + δ) lam0 l).2 := by
    have := (arY_mono H (T lam0) (T lam0 + δ) lam0 (by linarith) (by linarith) hl0).2
    linarith
  have hlo : T lam0 - δ + β - (arY κ β (T lam0 - δ) lam0 l).2 < 0 := by
    have := (arY_mono H (T lam0 - δ) (T lam0) lam0 (by linarith) (by linarith) hl0).2
    linarith
  have e1 := (hcl (T lam0 + δ) (by linarith) lam0 hl0).eventually (lt_mem_nhds hup)
  have e2 := (hcl (T lam0 - δ) (by linarith) lam0 hl0).eventually (gt_mem_nhds hlo)
  filter_upwards [e1, e2, self_mem_nhdsWithin] with lam h1 h2 h3
  obtain ⟨s1, s2, s3⟩ := hT lam h3
  have u1 : T lam < T lam0 + δ := by
    by_contra hcon
    push Not at hcon
    have := (arY_mono H (T lam0 + δ) (T lam) lam (by linarith) hcon h3).2
    linarith
  have u2 : T lam0 - δ < T lam := by
    by_contra hcon
    push Not at hcon
    have := (arY_mono H (T lam) (T lam0 - δ) lam (by linarith) hcon h3).2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### The trajectory at the chosen `τ` -/

lemma ar_drop (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    hs.drop j = hs.getD j 0 :: hs.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]

lemma ArH.drop {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (j : ℕ) : ArH κ β (hs.drop j) :=
  ⟨H.hκ, H.hβ, fun x hx => H.hh x (List.mem_of_mem_drop hx)⟩

lemma ar_take_sum (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    (hs.take (j + 1)).sum = (hs.take j).sum + hs.getD j 0 := by
  rw [List.take_add_one, List.sum_append]
  simp [hj]

lemma ar_take_le {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (j : ℕ) :
    0 ≤ (hs.take j).sum ∧ (hs.take j).sum ≤ hs.sum := by
  have h1 : 0 ≤ (hs.take j).sum := List.sum_nonneg (fun x hx => (H.hh x (List.mem_of_mem_take hx)).1)
  have h2 : 0 ≤ (hs.drop j).sum := List.sum_nonneg (fun x hx => (H.hh x (List.mem_of_mem_drop hx)).1)
  have h3 := List.sum_append (l₁ := hs.take j) (l₂ := hs.drop j)
  rw [List.take_append_drop] at h3
  exact ⟨h1, by linarith⟩

lemma ar_fwd {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hroot : (arY κ β τ lam hs).2 = τ + β) (j : ℕ) (hj : j ≤ hs.length) :
    0 ≤ τ + β - (arY κ β τ lam (hs.drop j)).2 ∧
    τ + β - (arY κ β τ lam (hs.drop j)).2 ≤
      (1 - 1 / κ) / 2 * (hs.take j).sum * (arEe κ β τ lam (hs.drop j) - β) := by
  induction j with
  | zero => simp [hroot]
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hd := ar_drop hs j (by omega)
    have H' := H.drop j
    rw [hd] at H' i1 i2
    obtain ⟨h1, h2, h3, h4, h5⟩ := H'.head
    have hr := arY_rec2 H' τ lam
    have hb := (arEe_bd (κ := κ) H.hβ τ lam (hs.getD j 0 :: hs.drop (j + 1))).1
    have hm := arEe_mono H' τ lam hτ hlam
    have hs1 := (ar_take_le H (j + 1)).1
    rw [ar_take_sum hs j (by omega)] at hs1 ⊢
    have h6 := mul_nonneg h4 (sub_nonneg.2 hb)
    have h7 := mul_nonneg h3.le i1
    have h8 := mul_nonneg h2 i1
    refine ⟨by linarith, ?_⟩
    have h9 : 0 ≤ (1 - 1 / κ) / 2 * ((hs.take j).sum + hs.getD j 0) := by positivity
    have h10 := mul_le_mul_of_nonneg_left
      (show arEe κ β τ lam (hs.getD j 0 :: hs.drop (j + 1)) - β ≤
        arEe κ β τ lam (hs.drop (j + 1)) - β by linarith) h9
    refine le_trans ?_ h10
    linarith

lemma ar_inc {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hroot : (arY κ β τ lam hs).2 = τ + β) (hsκ : hs.sum / κ ≤ 1) (j : ℕ) (hj : j < hs.length) :
    (arY κ β τ lam (hs.drop (j + 1))).2 ≤ (arY κ β τ lam (hs.drop j)).2 := by
  have hκ0 : 0 < κ := by linarith [H.hκ]
  obtain ⟨i1, i2⟩ := ar_fwd H τ lam hτ hlam hroot j hj.le
  have hd := ar_drop hs j hj
  have H' := H.drop j
  rw [hd] at H' i1 i2 ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := H'.head
  have hr := arY_rec2 H' τ lam
  have hb := (arEe_bd (κ := κ) H.hβ τ lam (hs.getD j 0 :: hs.drop (j + 1))).1
  have hst := (ar_take_le H j)
  rw [div_le_one hκ0] at hsκ
  set q := arEe κ β τ lam (hs.getD j 0 :: hs.drop (j + 1)) - β with hq
  have hq0 : 0 ≤ q := by linarith
  set h := hs.getD j 0 with hhh
  set Y := τ + β - (arY κ β τ lam (h :: hs.drop (j + 1))).2 with hY
  have h6 : h / κ * Y ≤ (1 - 1 / κ) * h / 2 * q := by
    have h7 := mul_le_mul_of_nonneg_left i2 h2
    have h8 : (1 - 1 / κ) / 2 * (hs.take j).sum * q ≤ (1 - 1 / κ) / 2 * κ * q := by
      apply mul_le_mul_of_nonneg_right _ hq0
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 := mul_le_mul_of_nonneg_left h8 h2
    have h10 : h / κ * ((1 - 1 / κ) / 2 * κ * q) = (1 - 1 / κ) * h / 2 * q := by field_simp
    linarith
  have e : τ + β - (arY κ β τ lam (hs.drop (j + 1))).2 - Y = (1 - 1 / κ) * h / 2 * q - h / κ * Y := by
    linarith
  have : 0 ≤ τ + β - (arY κ β τ lam (hs.drop (j + 1))).2 - Y := by rw [e]; linarith
  linarith

lemma ar_ge {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hroot : (arY κ β τ lam hs).2 = τ + β) (hsκ : hs.sum / κ ≤ 1) :
    ∀ n j, j + n = hs.length → 1 + β ≤ (arY κ β τ lam (hs.drop j)).2 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [List.drop_of_length_le (by omega)]
    exact le_rfl
  | succ n ih =>
    intro j hj
    exact (ih (j + 1) (by omega)).trans (ar_inc H τ lam hτ hlam hroot hsκ j (by omega))

/-! ### The exponential bound on `τ` -/

lemma ar_psi_step (β k a b a' b' t ex e η α X Y : ℝ) (hβ : 0 < β)
    (hk : β * k = Real.sqrt 2 * (1 + β))
    (he : β < e) (hex : 0 ≤ ex) (hR : ex ^ 2 + e ^ 2 = (1 + β) ^ 2) (ht : 0 < t)
    (ha' : a' = t * ex) (hb' : b' = t * e) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hη : 0 ≤ η) (hα : 0 ≤ α)
    (h1 : a' = a + η * X + α * (β + ex)) (h2 : b' = b - η * Y + α * (e - β))
    (ha : 0 ≤ a) (hb : 0 < b) :
    Real.log (a' + b') + k * (b' / (a' + b')) ≤ Real.log (a + b) + k * (b / (a + b)) := by
  have he0 : 0 < e := hβ.trans he
  have hS0 : 0 < ex + e := by linarith
  have hM : 0 < a + b := by linarith
  have hM' : 0 < a' + b' := by rw [ha', hb']; positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hS : ex + e ≤ β * k := by
    rw [hk]
    refine (sq_le_sq₀ hS0.le (by positivity)).1 ?_
    rw [mul_pow, hsq]
    nlinarith [sq_nonneg (ex - e)]
  have hk0 : 0 < k := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hke : ex + e ≤ k * e := by nlinarith
  have hr : b' / (a' + b') = e / (ex + e) := by
    rw [ha', hb', ← mul_add, mul_div_mul_left _ _ ht.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hM' hM)
  rw [Real.log_div hM'.ne' hM.ne'] at hlog
  have hmain : ((a' + b') - (a + b)) * ((ex + e) - k * e) + k * (ex + e) * (b' - b) ≤ 0 := by
    have e1 : ((a' + b') - (a + b)) * ((ex + e) - k * e) + k * (ex + e) * (b' - b) =
        -(η * X * (k * e - (ex + e))) - η * Y * ((ex + e) + k * ex) -
          α * ((ex + e) * (β * k - (ex + e))) := by
      rw [h1, h2]; ring
    rw [e1]
    have q1 : 0 ≤ η * X * (k * e - (ex + e)) := mul_nonneg (by positivity) (by linarith)
    have q2 : 0 ≤ η * Y * ((ex + e) + k * ex) := by positivity
    have q3 : 0 ≤ α * ((ex + e) * (β * k - (ex + e))) :=
      mul_nonneg hα (mul_nonneg hS0.le (by linarith))
    linarith
  have hfin : (a' + b') / (a + b) - 1 + k * (e / (ex + e)) - k * (b / (a + b)) ≤ 0 := by
    have e2 : (a' + b') / (a + b) - 1 + k * (e / (ex + e)) - k * (b / (a + b)) =
        (((a' + b') - (a + b)) * ((ex + e) - k * e) + k * (ex + e) * (b' - b)) /
          ((a + b) * (ex + e)) := by
      have e3 : k * (ex + e) * (b' - b) + ((a' + b') - (a + b)) * (- (k * e)) =
          k * e * (a + b) - k * b * (ex + e) := by
        rw [ha', hb']; ring
      have e4 : ((a' + b') - (a + b)) * ((ex + e) - k * e) + k * (ex + e) * (b' - b) =
          ((a' + b') - (a + b)) * (ex + e) + (k * e * (a + b) - k * b * (ex + e)) := by
        rw [← e3]; ring
      rw [e4]
      field_simp
      ring
    rw [e2]
    exact div_nonpos_of_nonpos_of_nonneg hmain (by positivity)
  rw [hr]
  linarith

lemma ar_psi {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (τ lam k : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hk : β * k = Real.sqrt 2 * (1 + β))
    (hroot : (arY κ β τ lam hs).2 = τ + β) :
    ∀ n j, j + n = hs.length → β < arEe κ β τ lam (hs.drop j) →
      Real.log ((arY κ β τ lam (hs.drop j)).1 + (arY κ β τ lam (hs.drop j)).2) +
        k * ((arY κ β τ lam (hs.drop j)).2 /
          ((arY κ β τ lam (hs.drop j)).1 + (arY κ β τ lam (hs.drop j)).2)) ≤
        Real.log (1 + β) + k := by
  have hβ := H.hβ
  -- on the open arc the point is a positive multiple of the arc vector
  have harc : ∀ i, β < arEe κ β τ lam (hs.drop i) → ∃ t, 0 < t ∧
      (arY κ β τ lam (hs.drop i)).1 = t * arX β (arEe κ β τ lam (hs.drop i)) ∧
      (arY κ β τ lam (hs.drop i)).2 = t * arEe κ β τ lam (hs.drop i) := by
    intro i hi
    obtain ⟨t, l, ht, hl, e1, e2, e3⟩ := arNrm_Y (H.drop i) τ lam hτ hlam
    have hl0 : l = 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact h
      · linarith
    rw [hl0, sub_zero] at e2
    refine ⟨t, lt_of_le_of_ne ht ?_, e1, e2⟩
    intro h0
    have := (arY_nn (H.drop i) τ lam hτ hlam).2
    rw [e1, e2, ← h0] at this
    simp at this
  intro n
  induction n with
  | zero =>
    intro j hj _
    rw [List.drop_of_length_le (by omega)]
    simp only [arY, zero_add]
    rw [div_self (by linarith), mul_one]
  | succ n ih =>
    intro j hj he
    have hd := ar_drop hs j (by omega)
    have hm : arEe κ β τ lam (hs.drop j) ≤ arEe κ β τ lam (hs.drop (j + 1)) := by
      rw [hd]; exact arEe_mono (hd ▸ H.drop j) τ lam hτ hlam
    have he' := he.trans_le hm
    refine le_trans ?_ (ih (j + 1) (by omega) he')
    obtain ⟨t, ht, e1, e2⟩ := harc j he
    obtain ⟨t', ht', e1', e2'⟩ := harc (j + 1) he'
    have hY := (ar_fwd H τ lam hτ hlam hroot j (by omega)).1
    have hnn := (arY_nn (H.drop j) τ lam hτ hlam).1
    have hnn' := (arY_nn (H.drop (j + 1)) τ lam hτ hlam).1
    have hbd := arEe_bd (κ := κ) hβ τ lam (hs.drop j)
    have H' : ArH κ β (hs.getD j 0 :: hs.drop (j + 1)) := hd ▸ H.drop j
    obtain ⟨h1, h2, h3, h4, h5⟩ := H'.head
    have r1 := arY_rec1 H' τ lam
    have r2 := arY_rec2 H' τ lam
    rw [← hd] at r1 r2
    have hdiv : 0 ≤ τ / β := by positivity
    refine ar_psi_step β k _ _ _ _ t (arX β (arEe κ β τ lam (hs.drop j)))
      (arEe κ β τ lam (hs.drop j)) (hs.getD j 0 / κ) ((1 - 1 / κ) * hs.getD j 0 / 2)
      ((arY κ β τ lam (hs.drop j)).1 + (lam + τ / β + β))
      (τ + β - (arY κ β τ lam (hs.drop j)).2) hβ hk he (arX_nonneg _ _) ?_ ht e1 e2 ?_ hY h2 h4
      ?_ ?_ hnn' ?_
    · rw [arX_sq β _ hβ hbd.1 hbd.2]; ring
    · positivity
    · linarith
    · linarith
    · rw [e2']; exact mul_pos ht' (hβ.trans he')

set_option maxHeartbeats 1000000 in
lemma ar_tau_bound {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (hβ4 : β ≤ 1 / 4) (τ lam : ℝ)
    (hτ : 0 < τ) (hlam : 0 ≤ lam) (hroot : (arY κ β τ lam hs).2 = τ + β) :
    τ ≤ β * Real.exp ((Real.sqrt 2 * RBeta β - β) / β) := by
  classical
  have hβ := H.hβ
  set k := Real.sqrt 2 * (1 + β) / β with hkdef
  have hk : β * k = Real.sqrt 2 * (1 + β) := by rw [hkdef]; field_simp
  have hex : ∃ j, j ≤ hs.length ∧ β < arEe κ β τ lam (hs.drop j) :=
    ⟨hs.length, le_rfl, by rw [List.drop_length]; simp [arEe]⟩
  set j0 := Nat.find hex with hj0
  obtain ⟨hjm, hje⟩ := Nat.find_spec hex
  have hY0 : ∀ j ≤ j0, (arY κ β τ lam (hs.drop j)).2 = τ + β := by
    intro j
    induction j with
    | zero => intro _; simpa using hroot
    | succ j ih =>
      intro hj
      have ihj := ih (by omega)
      have hlt : j < hs.length := by omega
      have hnot := Nat.find_min hex (show j < j0 by omega)
      push Not at hnot
      have hbeq : arEe κ β τ lam (hs.drop j) = β :=
        le_antisymm (hnot hlt.le) (arEe_bd (κ := κ) hβ τ lam (hs.drop j)).1
      have hd := ar_drop hs j hlt
      have r2 := arY_rec2 (hd ▸ H.drop j : ArH κ β (hs.getD j 0 :: hs.drop (j + 1))) τ lam
      rw [← hd, ihj, hbeq] at r2
      linarith
  have hb0 := hY0 j0 le_rfl
  have hψ := ar_psi H τ lam k hτ.le hlam hk hroot (hs.length - j0) j0 (by omega) hje
  obtain ⟨t, l, ht, hl, e1, e2, e3⟩ := arNrm_Y (H.drop j0) τ lam hτ.le hlam
  have hl0 : l = 0 := by
    rcases mul_eq_zero.1 e3 with h | h
    · exact h
    · linarith
  rw [hl0, sub_zero] at e2
  have hbd := arEe_bd (κ := κ) hβ τ lam (hs.drop j0)
  set e := arEe κ β τ lam (hs.drop j0) with he
  have he0 : 0 < e := hβ.trans hje
  have hexl : arX β e ≤ arX β β := arX_anti β β e hβ le_rfl hbd.1
  have hX0 := arX_nonneg β e
  set a := (arY κ β τ lam (hs.drop j0)).1 with ha
  rw [hb0] at hψ e2
  set b := τ + β with hb
  have hbp : 0 < b := by positivity
  have hann : 0 ≤ a := by rw [e1]; positivity
  -- `x = (a+b)/b = (ex+e)/e`
  set x := (a + b) / b with hx
  have hx0 : 0 < x := by positivity
  have hxe : x = (arX β e + e) / e := by
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e2
      linarith
    rw [hx, e1, e2, ← mul_add, mul_div_mul_left _ _ ht0]
  have hcX : arX β β + β = cBeta β := by
    unfold arX cBeta
    have : (1 + β) ^ 2 - β ^ 2 = 1 + 2 * β := by ring
    rw [this]; ring
  have hcp : 0 < cBeta β := by rw [← hcX]; have := arX_nonneg β β; linarith
  set xs := cBeta β / β with hxs
  have hxs0 : 0 < xs := by positivity
  have hxle : x ≤ xs := by
    rw [hxe, hxs, ← hcX, div_le_div_iff₀ he0 hβ]
    have := mul_le_mul hexl hbd.1 hβ.le (arX_nonneg β β)
    linarith
  have hsq2 : (7:ℝ) / 5 ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have hcle : cBeta β ≤ 1 + 2 * β := by
    unfold cBeta
    have : Real.sqrt (1 + 2 * β) ≤ 1 + β := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hcge : 1 + β ≤ cBeta β := by
    unfold cBeta
    have : 1 ≤ Real.sqrt (1 + 2 * β) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  have hkc : cBeta β ≤ Real.sqrt 2 * (1 + β) := by
    have := mul_le_mul_of_nonneg_right hsq2 (show 0 ≤ 1 + β by linarith)
    linarith
  have hkx : xs ≤ k := by
    rw [hxs, hkdef]; exact div_le_div_of_nonneg_right hkc hβ.le
  have hk0 : 0 < k := hxs0.trans_le hkx
  have hr : b / (a + b) = 1 / x := by rw [hx, one_div_div]
  have hab : a + b = b * x := by rw [hx]; field_simp
  rw [hr, hab, Real.log_mul hbp.ne' hx0.ne'] at hψ
  -- `log x + k/x ≥ log xs + k/xs`
  have hfx : Real.log xs + k * (1 / xs) ≤ Real.log x + k * (1 / x) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hxs0 hx0)
    rw [Real.log_div hxs0.ne' hx0.ne'] at h1
    have h2 : k * (1 / x) - k * (1 / xs) = (k / xs) * (xs / x - 1) := by field_simp
    have h3 : 1 ≤ k / xs := (one_le_div hxs0).2 hkx
    have h4 : 0 ≤ xs / x - 1 := by
      have := (one_le_div hx0).2 hxle; linarith
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    linarith
  have hkxs : 1 ≤ k * (1 / xs) := by
    have : k * (1 / xs) = k / xs := by ring
    rw [this]; exact (one_le_div hxs0).2 hkx
  have hlogxs : Real.log xs = Real.log (cBeta β) - Real.log β := Real.log_div hcp.ne' hβ.ne'
  have hlogR : Real.log (1 + β) ≤ Real.log (cBeta β) := Real.log_le_log (by linarith) hcge
  have hlogb : Real.log b ≤ Real.log β + (k - 1) := by linarith
  have hτb : τ ≤ b := by linarith
  calc τ ≤ b := hτb
    _ = Real.exp (Real.log b) := (Real.exp_log hbp).symm
    _ ≤ Real.exp (Real.log β + (k - 1)) := Real.exp_le_exp.2 hlogb
    _ = β * Real.exp (k - 1) := by rw [Real.exp_add, Real.exp_log hβ]
    _ = _ := by
        congr 2
        rw [hkdef]; unfold RBeta; field_simp

/-! ### The projection onto `K` -/

lemma ar_nsq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma ar_K (β e : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h2 : e ≤ 1 + β) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ arcK β) :
    (g 0 - β) * arX β e - (g 1 - β) * e ≤ (1 + β) ^ 2 ∧ g 1 ≤ 0 := by
  have hX := arX_nonneg β e
  have hX2 := arX_sq β e hβ h1 h2
  have hsub : arcK β ⊆ {g | (g 0 - β) * arX β e - (g 1 - β) * e ≤ (1 + β) ^ 2 ∧ g 1 ≤ 0} := by
    unfold arcK
    apply convexHull_min
    · intro z hz
      rcases hz with hz | hz
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        have e1 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
        have e2 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
        change (_ - β) * arX β e - (_ - β) * e ≤ (1 + β) ^ 2 ∧ _ ≤ (0:ℝ)
        rw [e1, e2]
        refine ⟨by nlinarith, le_rfl⟩
      · obtain ⟨z1, z2, z3, z4⟩ := hz
        unfold RBeta at z1
        refine ⟨?_, z4⟩
        nlinarith [sq_nonneg (z 0 - β - arX β e), sq_nonneg (z 1 - β + e)]
    · intro x hx y hy a b ha hb hab
      obtain ⟨x1, x2⟩ := hx
      obtain ⟨y1, y2⟩ := hy
      have hb' : b = 1 - a := by linarith
      change ((a • x + b • y) 0 - β) * arX β e - ((a • x + b • y) 1 - β) * e ≤ (1 + β) ^ 2 ∧
        (a • x + b • y) 1 ≤ 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · have t1 := mul_le_mul_of_nonneg_left x1 ha
        have t2 := mul_le_mul_of_nonneg_left y1 hb
        subst hb'
        nlinarith
      · nlinarith [mul_nonneg ha (neg_nonneg.2 x2), mul_nonneg hb (neg_nonneg.2 y2)]
  exact hsub hg

lemma ar_arc (β e : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h2 : e ≤ 1 + β) :
    !₂[β + arX β e, β - e] ∈ arcPts β := by
  have hX := arX_nonneg β e
  have hX2 := arX_sq β e hβ h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RBeta]
    have a1 : (β + arX β e - β) ^ 2 = arX β e ^ 2 := by ring
    have a2 : (β - e - β) ^ 2 = e ^ 2 := by ring
    rw [a1, a2, hX2]; ring
  · simp only [Matrix.cons_val_zero]; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

lemma ar_proj (β a b e : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h2 : e ≤ 1 + β) (hn : arNrm β a b e)
    (hb : 1 + β ≤ b) :
    OrabonaOL.OGD.IsEuclideanProj (arcK β) !₂[β + a, β - b] !₂[β + arX β e, β - e] := by
  refine ⟨subset_convexHull ℝ _ (Or.inr (ar_arc β e hβ h1 h2)), fun g hg => ?_⟩
  obtain ⟨g1, g2⟩ := ar_K β e hβ h1 h2 hg
  obtain ⟨t, l, ht, hl, e1, e2, e3⟩ := hn
  have hX := arX_nonneg β e
  have hX2 := arX_sq β e hβ h1 h2
  have he0 : 0 < e := by linarith
  have ht1 : 1 ≤ t := by
    by_contra hcon
    push Not at hcon
    nlinarith
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [ar_nsq, ar_nsq]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set X := arX β e
  have k1 : 0 ≤ (t - 1) * ((1 + β) ^ 2 - ((g 0 - β) * X - (g 1 - β) * e)) :=
    mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ l * (-g 1) := mul_nonneg hl (by linarith)
  have k3 : (β + a - g 0) ^ 2 + (β - b - g 1) ^ 2 -
      ((β + a - (β + X)) ^ 2 + (β - b - (β - e)) ^ 2) =
      (g 0 - β - X) ^ 2 + (g 1 - β + e) ^ 2 +
        2 * ((t - 1) * ((1 + β) ^ 2 - ((g 0 - β) * X - (g 1 - β) * e))) + 2 * (l * (-g 1)) := by
    have e4 : l * e = l * β := by linarith
    have e5 : (1 + β) ^ 2 = X ^ 2 + e ^ 2 := by linarith
    rw [e5, e1, e2]
    linear_combination (-2 : ℝ) * e4
  nlinarith [sq_nonneg (g 0 - β - X), sq_nonneg (g 1 - β + e)]

lemma ar_sum_getD (hs : List ℝ) : ∑ i ∈ Finset.range hs.length, hs.getD i 0 = hs.sum := by
  induction hs with
  | nil => simp
  | cons h t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]; ring

lemma ar_sum_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f (j - 1) = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]; simp

theorem sr_A2 (κ β ℓ : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (hℓ : 0 ≤ ℓ) (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) :
    ∃ τ P : ℝ → ℝ, ContinuousOn τ (Set.Ioi 0) ∧ ContinuousOn P (Set.Ioi 0) ∧
      ∀ ρ : ℝ, 0 < ρ → 1 ≤ τ ρ ∧
        ∃ r v : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ j ∈ Finset.Icc 1 hs.length,
            r j + !₂[ℓ / ρ + τ ρ / β, τ ρ] =
              (1 - hs.getD (j - 1) 0 / κ) • (r (j - 1) + !₂[ℓ / ρ + τ ρ / β, τ ρ]) -
                ((1 - 1 / κ) * hs.getD (j - 1) 0 / 2) • v (j - 1)) ∧
          r hs.length = !₂[β, -1] ∧ v hs.length = !₂[β, -1] ∧ r 0 1 = -τ ρ ∧
          (∀ j ≤ hs.length, v j ∈ arcPts β ∧ OrabonaOL.OGD.IsEuclideanProj (arcK β) (r j) (v j) ∧
            β ≤ r j 0 ∧ -τ ρ ≤ r j 1 ∧ r j 1 ≤ -1) ∧
          P ρ = (1 - 1 / κ) / 2 * ∑ j ∈ Finset.Icc 1 hs.length,
            hs.getD (j - 1) 0 * (∏ l ∈ Finset.Ioc j hs.length, (1 - hs.getD (l - 1) 0 / κ)) *
              v (j - 1) 0 ∧
          P ρ ≤ (1 - 1 / κ) / 2 * cBeta β * hs.sum ∧
          τ ρ ≤ 1 + (1 - 1 / κ) / 2 * hs.sum ∧
          τ ρ ≤ β * Real.exp ((Real.sqrt 2 * RBeta β - β) / β) := by
  have hκ0 : 0 < κ := by linarith
  have H : ArH κ β hs := by
    refine ⟨by linarith, hβ0, fun h hm => ⟨hh h hm, ?_⟩⟩
    have h1 : h ≤ hs.sum := List.single_le_sum hh h hm
    rw [div_le_iff₀ hκ0] at hsκ
    linarith
  have hk2 : 0 < 1 - 1 / κ := by have := (div_lt_one hκ0).2 H.hκ; linarith
  obtain ⟨T, hTc, hT⟩ := ar_choose H
  have hlam : ∀ ρ : ℝ, 0 < ρ → 0 ≤ ℓ / ρ := fun ρ hρ => by positivity
  have hlc : ContinuousOn (fun ρ : ℝ => ℓ / ρ) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun ρ hρ => ne_of_gt hρ)
  have hτc : ContinuousOn (fun ρ : ℝ => T (ℓ / ρ)) (Set.Ioi 0) :=
    hTc.comp hlc (fun ρ hρ => hlam ρ hρ)
  refine ⟨fun ρ => T (ℓ / ρ), fun ρ => (1 - 1 / κ) / 2 * ∑ j ∈ Finset.Icc 1 hs.length,
      hs.getD (j - 1) 0 * (∏ l ∈ Finset.Ioc j hs.length, (1 - hs.getD (l - 1) 0 / κ)) *
        (β + arX β (arEe κ β (T (ℓ / ρ)) (ℓ / ρ) (hs.drop (j - 1)))), hτc, ?_, ?_⟩
  · apply continuousOn_const.mul
    apply continuousOn_finsetSum
    intro j _
    apply continuousOn_const.mul
    apply continuousOn_const.add
    have h1 := arX_cont (β := β) (arEe_cont (H.drop (j - 1)))
    exact h1.comp (f := fun ρ : ℝ => (T (ℓ / ρ), ℓ / ρ)) (hτc.prodMk hlc)
      (fun ρ hρ => ⟨by linarith [(hT _ (hlam ρ hρ)).1], hlam ρ hρ⟩)
  · intro ρ hρ
    obtain ⟨t1, t2, t3⟩ := hT _ (hlam ρ hρ)
    have hl := hlam ρ hρ
    simp only
    set lam := ℓ / ρ
    set τ := T lam
    have hτ0 : 0 ≤ τ := by linarith
    refine ⟨t1, fun j => !₂[β + (arY κ β τ lam (hs.drop j)).1, β - (arY κ β τ lam (hs.drop j)).2],
      fun j => !₂[β + arX β (arEe κ β τ lam (hs.drop j)), β - arEe κ β τ lam (hs.drop j)],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, t2, ?_⟩
    · intro j hj
      obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hd := ar_drop hs i (by omega)
      have H' : ArH κ β (hs.getD i 0 :: hs.drop (i + 1)) := hd ▸ H.drop i
      have r1 := arY_rec1 H' τ lam
      have r2 := arY_rec2 H' τ lam
      rw [← hd] at r1 r2
      ext x
      fin_cases x
      · simp
        simp at r1
        linarith
      · simp
        simp at r2
        linarith
    · simp [arY]
    · simp [arEe, arX_top]
    · simp [t3]
    · intro j hj
      obtain ⟨b1, b2⟩ := arEe_bd (κ := κ) hβ0 τ lam (hs.drop j)
      have hge := ar_ge H τ lam hτ0 hl t3 (by linarith) (hs.length - j) j (by omega)
      have hY := (ar_fwd H τ lam hτ0 hl t3 j hj).1
      have hnn := (arY_nn (H.drop j) τ lam hτ0 hl).1
      refine ⟨ar_arc β _ hβ0 b1 b2, ar_proj β _ _ _ hβ0 b1 b2 (arNrm_Y (H.drop j) τ lam hτ0 hl) hge,
        ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero]; linarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · simp only [Matrix.cons_val_zero]
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← ar_sum_getD hs, ← ar_sum_shift (fun i => hs.getD i 0), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
      have hget : ∀ i, i < hs.length → 0 ≤ hs.getD i 0 ∧ hs.getD i 0 < κ := by
        intro i hi
        rw [List.getD_eq_getElem _ _ hi]
        exact H.hh _ (List.getElem_mem _)
      have g1 := (hget (j - 1) (by omega)).1
      have hfac : ∀ l ∈ Finset.Ioc j hs.length, 0 ≤ 1 - hs.getD (l - 1) 0 / κ ∧
          1 - hs.getD (l - 1) 0 / κ ≤ 1 := by
        intro l hl
        obtain ⟨l1, l2⟩ := Finset.mem_Ioc.1 hl
        obtain ⟨u1, u2⟩ := hget (l - 1) (by omega)
        have u3 := (div_lt_one hκ0).2 u2
        have u4 : 0 ≤ hs.getD (l - 1) 0 / κ := by positivity
        constructor <;> linarith
      have p0 := Finset.prod_nonneg (fun l hl => (hfac l hl).1)
      have p1 := Finset.prod_le_one (fun l hl => (hfac l hl).1) (fun l hl => (hfac l hl).2)
      obtain ⟨b1, b2⟩ := arEe_bd (κ := κ) hβ0 τ lam (hs.drop (j - 1))
      have hx := arX_anti β β _ hβ0 le_rfl b1
      have hx0 := arX_nonneg β (arEe κ β τ lam (hs.drop (j - 1)))
      have hcX : arX β β + β = cBeta β := by
        unfold arX cBeta
        have : (1 + β) ^ 2 - β ^ 2 = 1 + 2 * β := by ring
        rw [this]; ring
      have hv : β + arX β (arEe κ β τ lam (hs.drop (j - 1))) ≤ cBeta β := by linarith
      calc _ ≤ hs.getD (j - 1) 0 * 1 * cBeta β := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left p1 g1) hv (by linarith) (by positivity)
        _ = _ := by ring
    · exact ar_tau_bound H hβ τ lam (by linarith) hl t3

theorem lemma_A_2 (κ β ℓ : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (hℓ : 0 ≤ ℓ) (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) :
    ∃ τ P : ℝ → ℝ, ContinuousOn τ (Set.Ioi 0) ∧ ContinuousOn P (Set.Ioi 0) ∧
      ∀ ρ : ℝ, 0 < ρ → 1 ≤ τ ρ ∧
        ∃ r v : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ j ∈ Finset.Icc 1 hs.length,
            r j + !₂[ℓ / ρ + τ ρ / β, τ ρ] =
              (1 - hs.getD (j - 1) 0 / κ) • (r (j - 1) + !₂[ℓ / ρ + τ ρ / β, τ ρ]) -
                ((1 - 1 / κ) * hs.getD (j - 1) 0 / 2) • v (j - 1)) ∧
          r hs.length = !₂[β, -1] ∧ v hs.length = !₂[β, -1] ∧ r 0 1 = -τ ρ ∧
          (∀ j ≤ hs.length, v j ∈ arcPts β ∧ OrabonaOL.OGD.IsEuclideanProj (arcK β) (r j) (v j) ∧
            β ≤ r j 0 ∧ -τ ρ ≤ r j 1 ∧ r j 1 ≤ -1) ∧
          P ρ = (1 - 1 / κ) / 2 * ∑ j ∈ Finset.Icc 1 hs.length,
            hs.getD (j - 1) 0 * (∏ l ∈ Finset.Ioc j hs.length, (1 - hs.getD (l - 1) 0 / κ)) *
              v (j - 1) 0 ∧
          P ρ ≤ (1 - 1 / κ) / 2 * cBeta β * hs.sum ∧
          τ ρ ≤ 1 + (1 - 1 / κ) / 2 * hs.sum ∧
          τ ρ ≤ β * Real.exp ((Real.sqrt 2 * RBeta β - β) / β) :=
  sr_A2 κ β ℓ hs hκ hβ0 hβ hℓ hh hsκ

end P_lemma_A_2

namespace P_lemma_3_1
open P_lemma_A_2 (lemma_A_2)
open scoped InnerProductSpace Pointwise

open SilverRateSC

lemma sr_grad {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ x y, Φ x + ⟪P x, y - x⟫_ℝ ≤ Φ y) (h2 : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin 2)) : HasGradientAt Φ (P x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds x hc] with y hy
  have hy' : ‖y - x‖ < c := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have a1 := h1 x y
  have a2 := h1 y x
  have a3 : ⟪P y, x - y⟫_ℝ = - ⟪P x, y - x⟫_ℝ - ⟪P y - P x, y - x⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right]; ring
  have a4 : ⟪P y - P x, y - x⟫_ℝ ≤ ‖y - x‖ * ‖y - x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h2 y x) (norm_nonneg _))
  have a5 := norm_nonneg (y - x)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

lemma sr_smooth {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ x y, Φ x + ⟪P x, y - x⟫_ℝ ≤ Φ y) (h2 : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖) :
    KatyushaNs.IsConvexLSmooth 1 Φ := by
  refine ⟨⟨convex_univ, ?_⟩, fun x => (sr_grad h1 h2 x).differentiableAt, ?_⟩
  · intro x _ y _ a b ha hb hab
    have e1 := mul_le_mul_of_nonneg_left (h1 (a • x + b • y) x) ha
    have e2 := mul_le_mul_of_nonneg_left (h1 (a • x + b • y) y) hb
    have e3 : a * ⟪P (a • x + b • y), x - (a • x + b • y)⟫_ℝ +
        b * ⟪P (a • x + b • y), y - (a • x + b • y)⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        module
      rw [this, inner_zero_right]
    simp only [smul_eq_mul]
    have e4 : Φ (a • x + b • y) = a * Φ (a • x + b • y) + b * Φ (a • x + b • y) := by
      rw [← add_mul, hab, one_mul]
    rw [e4]
    linarith
  · intro x y
    rw [(sr_grad h1 h2 x).gradient, (sr_grad h1 h2 y).gradient, one_mul]
    exact h2 x y

/-- the projection onto a compact convex nonempty set, by its variational inequality -/
lemma sr_proj {K : Set (EuclideanSpace ℝ (Fin 2))} (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hK0 : K.Nonempty) : ∃ P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0 := by
  have : ∀ x, ∃ p, p ∈ K ∧ ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0 := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_norm_eq_iInf_of_complete_convex hK0 hKc.isComplete hKcv x
    exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hKcv hp).1 hpe⟩
  choose P hP using this
  exact ⟨P, hP⟩

lemma sr_greatest {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) :
    IsGreatest ((fun g => ⟪g, x⟫_ℝ - ‖g‖ ^ 2 / 2) '' K) (⟪p, x⟫_ℝ - ‖p‖ ^ 2 / 2) := by
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have h := hv g hg
  have h2 : 0 ≤ ⟪g - p, g - p⟫_ℝ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right] at h h2
  simp only [← real_inner_self_eq_norm_sq]
  rw [real_inner_comm x g, real_inner_comm x p]
  rw [real_inner_comm p g] at h2
  linarith

lemma sr_env_eq {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) :
    envSupp K x = ⟪p, x⟫_ℝ - ‖p‖ ^ 2 / 2 := (sr_greatest hp hv).csSup_eq

lemma sr_env_ge {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ K) : ⟪g, x⟫_ℝ - ‖g‖ ^ 2 / 2 ≤ envSupp K x := by
  rw [sr_env_eq hp hv]
  exact (sr_greatest hp hv).2 ⟨g, hg, rfl⟩

lemma sr_nonexp {K : Set (EuclideanSpace ℝ (Fin 2))} {x y p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0)
    (hq : q ∈ K) (hw : ∀ w ∈ K, ⟪y - q, w - q⟫_ℝ ≤ 0) : ‖p - q‖ ≤ ‖x - y‖ := by
  have h1 := hv q hq
  have h2 := hw p hp
  have h3 : ‖p - q‖ * ‖p - q‖ ≤ ⟪x - y, p - q⟫_ℝ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    have e : ⟪x - y, p - q⟫_ℝ - ⟪p - q, p - q⟫_ℝ =
        - ⟪x - p, q - p⟫_ℝ - ⟪y - q, p - q⟫_ℝ := by
      rw [← neg_sub p q, inner_neg_right]
      simp only [inner_sub_left]
      ring
    linarith
  have h4 := real_inner_le_norm (x - y) (p - q)
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (h3.trans h4) h0

lemma sr_env_sub {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x y : EuclideanSpace ℝ (Fin 2)) :
    envSupp K (x - zo) + ⟪P (x - zo), y - x⟫_ℝ ≤ envSupp K (y - zo) := by
  have h := sr_env_ge (hP (y - zo)).1 (hP (y - zo)).2 (hP (x - zo)).1
  rw [sr_env_eq (hP (x - zo)).1 (hP (x - zo)).2]
  have e : ⟪P (x - zo), y - zo⟫_ℝ = ⟪P (x - zo), x - zo⟫_ℝ + ⟪P (x - zo), y - x⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  linarith

lemma sr_env_ne {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x y : EuclideanSpace ℝ (Fin 2)) :
    ‖P (x - zo) - P (y - zo)‖ ≤ ‖x - y‖ := by
  have := sr_nonexp (hP (x - zo)).1 (hP (x - zo)).2 (hP (y - zo)).1 (hP (y - zo)).2
  simpa using this

lemma sr_env_grad {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z => envSupp K (z - zo)) x = P (x - zo) :=
  (sr_grad (P := fun z => P (z - zo)) (sr_env_sub hP zo) (sr_env_ne hP zo) x).gradient

lemma sr_env_nonneg {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ envSupp K x := by
  have := sr_env_ge (hP x).1 (hP x).2 hK0
  simpa using this

lemma sr_inner (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [real_inner_comm]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

lemma sr_env_zero {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (zo : EuclideanSpace ℝ (Fin 2))
    (hq : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0)
    (θ ℓ : ℝ) (h1 : ∀ g ∈ K, -g 1 ≤ g 0 / θ) (h2 : 0 ≤ zo 1)
    (h3 : ℓ + zo 1 / θ ≤ zo 0) (X Y : ℝ) (hX : X ≤ ℓ) (hY : 0 ≤ Y) :
    envSupp K (!₂[X, Y] - zo) = 0 := by
  apply le_antisymm _ (sr_env_nonneg hP hK0 _)
  obtain ⟨hp, hv⟩ := hP (!₂[X, Y] - zo)
  rw [sr_env_eq hp hv]
  set p := P (!₂[X, Y] - zo)
  have : ⟪p, !₂[X, Y] - zo⟫_ℝ ≤ 0 := by
    rw [sr_inner]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨a, b⟩ := hq p hp
    have c := h1 p hp
    have e1 : p 0 * (X - zo 0) ≤ p 0 * (-(zo 1 / θ)) := mul_le_mul_of_nonneg_left (by linarith) a
    have e2 : -p 1 * zo 1 ≤ p 0 / θ * zo 1 := mul_le_mul_of_nonneg_right c h2
    have e3 : p 0 / θ * zo 1 = p 0 * (zo 1 / θ) := by ring
    nlinarith
  nlinarith [sq_nonneg ‖p‖]

lemma sr_env_flat {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (zo : EuclideanSpace ℝ (Fin 2)) (hq : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0)
    (h1 : ∀ g ∈ K, !₂[g 0, 0] ∈ K) (X Y : ℝ) (hY : zo 1 ≤ Y) :
    gradient (fun z => envSupp K (z - zo)) !₂[X, Y] 1 = 0 := by
  rw [sr_env_grad hP]
  obtain ⟨hp, hv⟩ := hP (!₂[X, Y] - zo)
  set p := P (!₂[X, Y] - zo)
  have := hv _ (h1 p hp)
  rw [sr_inner] at this
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  have h2 := (hq p hp).2
  nlinarith

lemma sr_chi_nil (κ : ℝ) : chiGap κ [] = 1 := by simp [chiGap]

lemma sr_chi_cons (κ h : ℝ) (hs : List ℝ) : chiGap κ (h :: hs) = (1 - h / κ) * chiGap κ hs := by
  simp [chiGap]

lemma sr_chi_append (κ : ℝ) (l₁ l₂ : List ℝ) :
    chiGap κ (l₁ ++ l₂) = chiGap κ l₁ * chiGap κ l₂ := by
  simp [chiGap]

lemma sr_chi_take_succ (κ : ℝ) (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    chiGap κ (hs.take (j + 1)) = chiGap κ (hs.take j) * (1 - hs.getD j 0 / κ) := by
  rw [List.take_add_one, sr_chi_append]
  simp [chiGap, hj]

lemma sr_chi_bounds (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) :
    0 < chiGap κ hs ∧ chiGap κ hs ≤ 1 ∧ 1 - hs.sum / κ ≤ chiGap κ hs := by
  induction hs with
  | nil => simp [chiGap]
  | cons h hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, b⟩ := hh h List.mem_cons_self
    have c1 : 0 ≤ h / κ := div_nonneg a hκ.le
    have c2 : h / κ < 1 := (div_lt_one hκ).2 b
    rw [sr_chi_cons]
    refine ⟨mul_pos (by linarith) i1, by nlinarith, ?_⟩
    rw [List.sum_cons, add_div]
    nlinarith

lemma sr_chi_take (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (j : ℕ) :
    chiGap κ hs ≤ chiGap κ (hs.take j) ∧ chiGap κ (hs.take j) ≤ 1 := by
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ hκ (hs.take j) (fun x hx => hh x (List.mem_of_mem_take hx))
  obtain ⟨b1, b2, _⟩ := sr_chi_bounds κ hκ (hs.drop j) (fun x hx => hh x (List.mem_of_mem_drop hx))
  refine ⟨?_, a2⟩
  have := sr_chi_append κ (hs.take j) (hs.drop j)
  rw [List.take_append_drop] at this
  rw [this]; nlinarith

lemma sr_getD_lt (hs : List ℝ) (b : ℝ) (j : ℕ) (hj : j < hs.length) :
    (hs ++ [b]).getD j 0 = hs.getD j 0 := by
  rw [List.getD_append _ _ _ _ hj]

lemma sr_getD_last (hs : List ℝ) (b : ℝ) : (hs ++ [b]).getD hs.length 0 = b := by
  simp

lemma sr_step0 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 0 = (1 - h / κ) * z 0 - (1 - 1 / κ) * h / 2 * gradient Φ z 0 + h * f := by
  simp [localStep]

lemma sr_step1 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 1 = (1 - h / κ) * z 1 - (1 - 1 / κ) * h / 2 * gradient Φ z 1 := by
  simp [localStep]

lemma sr_nsq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sr_inner]; ring

lemma bn_c {β : ℝ} (hβ : 0 < β) : 1 ≤ cBeta β ∧ β ≤ cBeta β ∧ (cBeta β - β) ^ 2 = 1 + 2 * β := by
  unfold cBeta
  have h1 : 1 ≤ Real.sqrt (1 + 2 * β) := Real.one_le_sqrt.mpr (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [add_sub_cancel_left, Real.sq_sqrt (by linarith)]

lemma bn_cone {β : ℝ} (hβ : 0 < β) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ arcK β) :
    0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 * β ≤ g 0 := by
  have hsub : arcK β ⊆ {g | 0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 * β ≤ g 0} := by
    unfold arcK
    apply convexHull_min
    · rintro z (hz | ⟨_, z2, z3, z4⟩)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        change (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0 ∧ -(0:ℝ) * β ≤ 0
        simp
      · exact ⟨by linarith, z4, by nlinarith⟩
    · rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ a b ha hb hab
      change 0 ≤ (a • x + b • y) 0 ∧ (a • x + b • y) 1 ≤ 0 ∧
        -(a • x + b • y) 1 * β ≤ (a • x + b • y) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, ?_, ?_⟩
      · nlinarith [mul_nonneg ha (neg_nonneg.2 x2), mul_nonneg hb (neg_nonneg.2 y2)]
      · have t1 := mul_le_mul_of_nonneg_left x3 ha
        have t2 := mul_le_mul_of_nonneg_left y3 hb
        linarith
  exact hsub hg

lemma bn_flat {β : ℝ} (hβ : 0 < β) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ arcK β) :
    !₂[g 0, 0] ∈ arcK β := by
  obtain ⟨c1, c2, c3⟩ := bn_c hβ
  have hcv : Convex ℝ (arcK β) := convex_convexHull ℝ _
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ arcK β := subset_convexHull ℝ _ (Or.inl rfl)
  have hc : !₂[cBeta β, 0] ∈ arcK β := by
    refine subset_convexHull ℝ _ (Or.inr ⟨?_, ?_, ?_, ?_⟩)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RBeta]
      rw [c3]; ring
    · simpa using c2
    · simp
    · simp
  have hsub : arcK β ⊆ {g | !₂[g 0, 0] ∈ arcK β} := by
    conv_lhs => unfold arcK
    apply convexHull_min
    · rintro z (hz | ⟨z1, z2, z3, z4⟩)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        have e : !₂[(0 : EuclideanSpace ℝ (Fin 2)) 0, 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
          ext i; fin_cases i <;> simp
        change !₂[(0 : EuclideanSpace ℝ (Fin 2)) 0, 0] ∈ arcK β
        rw [e]; exact h0
      · have hz : z 0 ≤ cBeta β := by
          have h1 : (z 0 - β) ^ 2 ≤ (cBeta β - β) ^ 2 := by
            rw [c3]; unfold RBeta at z1; nlinarith
          have := (sq_le_sq₀ (by linarith) (by linarith)).1 h1
          linarith
        have hcp : 0 < cBeta β := by linarith
        have t0 : 0 ≤ z 0 / cBeta β := div_nonneg (by linarith) hcp.le
        have t1 : z 0 / cBeta β ≤ 1 := (div_le_one hcp).2 hz
        have := hcv h0 hc (sub_nonneg.2 t1) t0 (by ring)
        have e : (1 - z 0 / cBeta β) • (0 : EuclideanSpace ℝ (Fin 2)) +
            (z 0 / cBeta β) • !₂[cBeta β, 0] = !₂[z 0, 0] := by
          ext i
          fin_cases i
          · simp [hcp.ne']
          · simp
        rw [e] at this
        exact this
    · intro x hx y hy a b ha hb hab
      have := hcv hx hy ha hb hab
      have e : a • !₂[x 0, 0] + b • !₂[y 0, 0] = !₂[(a • x + b • y) 0, 0] := by
        ext i; fin_cases i <;> simp
      rw [e] at this
      exact this
  exact hsub hg

lemma bn_cone' {β : ℝ} (hβ : 0 < β) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ closure (arcK β)) :
    0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 * β ≤ g 0 := by
  have c0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 := by fun_prop
  have c1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1 := by fun_prop
  have hcl : IsClosed {g : EuclideanSpace ℝ (Fin 2) | 0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 * β ≤ g 0} :=
    (isClosed_le continuous_const c0).inter ((isClosed_le c1 continuous_const).inter
      (isClosed_le (c1.neg.mul continuous_const) c0))
  exact closure_minimal (fun g hg => bn_cone hβ hg) hcl hg

lemma bn_flat' {β : ℝ} (hβ : 0 < β) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ closure (arcK β)) :
    !₂[g 0, 0] ∈ closure (arcK β) := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[z 0, (0:ℝ)] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have hsub : arcK β ⊆ (fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[z 0, (0:ℝ)] : EuclideanSpace ℝ (Fin 2))) ⁻¹' closure (arcK β) :=
    fun g hg => subset_closure (bn_flat hβ hg)
  exact closure_minimal hsub (isClosed_closure.preimage hc) hg

lemma bn_compact {β : ℝ} (hβ : 0 < β) : IsCompact (closure (arcK β)) := by
  apply Bornology.IsBounded.isCompact_closure
  unfold arcK
  rw [isBounded_convexHull]
  apply Bornology.isBounded_singleton.union
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := 2 + 2 * β)).subset ?_
    rintro z ⟨z1, z2, z3, z4⟩
    rw [mem_closedBall_zero_iff]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [sr_nsq]
    unfold RBeta at z1
    have h1 : z 0 - β ≤ 1 + β := by
      refine (sq_le_sq₀ (by linarith) (by linarith)).1 ?_
      nlinarith [sq_nonneg (z 1 - β)]
    nlinarith

/-- a nearest point satisfies the variational characterisation used for the gradient -/
lemma bn_proj {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) {x v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ K) (hm : ∀ y ∈ K, ‖x - v‖ ≤ ‖x - y‖) : P x = v := by
  have h1 := (hP x).2 v hv
  have h2 : ‖x - v‖ ^ 2 = ‖x - P x‖ ^ 2 - 2 * ⟪x - P x, v - P x⟫_ℝ + ‖v - P x‖ ^ 2 := by
    rw [← norm_sub_sq_real]; congr 2; abel
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hm _ (hP x).1) 2
  have h4 : ‖v - P x‖ ^ 2 ≤ 0 := by linarith
  have h5 : ‖v - P x‖ = 0 := by
    have := sq_nonneg ‖v - P x‖
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 this)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm

lemma bn_unroll (κ c : ℝ) (h u v : ℕ → ℝ) (m : ℕ)
    (hu : ∀ j ∈ Finset.Icc 1 m, u j = (1 - h (j - 1) / κ) * u (j - 1) - c * h (j - 1) * v (j - 1)) :
    u m = (∏ l ∈ Finset.Ioc 0 m, (1 - h (l - 1) / κ)) * u 0 -
      c * ∑ j ∈ Finset.Icc 1 m,
        h (j - 1) * (∏ l ∈ Finset.Ioc j m, (1 - h (l - 1) / κ)) * v (j - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have i1 := ih (fun j hj => hu j (Finset.mem_Icc.2
      ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2.trans (Nat.le_succ m)⟩))
    have i2 := hu (m + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [Nat.add_sub_cancel] at i2
    rw [Finset.sum_Icc_succ_top (by omega), Finset.prod_Ioc_succ_top (by omega)]
    have e : ∑ j ∈ Finset.Icc 1 m,
        h (j - 1) * (∏ l ∈ Finset.Ioc j (m + 1), (1 - h (l - 1) / κ)) * v (j - 1) =
        (1 - h m / κ) * ∑ j ∈ Finset.Icc 1 m,
        h (j - 1) * (∏ l ∈ Finset.Ioc j m, (1 - h (l - 1) / κ)) * v (j - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.prod_Ioc_succ_top (by have := (Finset.mem_Icc.1 hj).2; omega), Nat.add_sub_cancel]
      ring
    rw [e, i2, i1]
    simp only [Nat.add_sub_cancel, Finset.Ioc_self, Finset.prod_empty]
    ring

lemma bn_chi (κ : ℝ) (hs : List ℝ) (j : ℕ) (hj : j ≤ hs.length) :
    ∏ l ∈ Finset.Ioc 0 j, (1 - hs.getD (l - 1) 0 / κ) = chiGap κ (hs.take j) := by
  induction j with
  | zero => simp [chiGap]
  | succ j ih =>
    rw [Finset.prod_Ioc_succ_top (by omega), ih (by omega), sr_chi_take_succ κ hs j (by omega),
      Nat.add_sub_cancel]

set_option maxHeartbeats 2000000 in
theorem lemma_3_1 (κ β ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (hℓ : 0 ≤ ℓ) (hD : 0 < D) (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16)
    (hη : 0 < etaGap κ hs ℓ D) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ℓ' : ℝ), 0 ≤ ℓ' ∧ IsLocalComponent Φ ℓ ∧
      IsFlatAbove Φ ℓ' ∧
      ∀ b : ℝ, 8 < b →
        IsTransfer κ Φ hs b ℓ D ℓ' (fun _ => 0) ∧
        (b - 8) / (cBeta β * (aBeta β + hs.sum + 8)) * etaGap κ hs ℓ D * (1 - hs.sum / κ) ≤
          outExcess κ Φ hs b ℓ D ℓ' (fun _ => 0) / D ∧
        ℓ' / outExcess κ Φ hs b ℓ D ℓ' (fun _ => 0) ≤ 4 * (hs.sum + 2) / (b - 8) := by
  have hκ0 : 0 < κ := by linarith
  have hs0 : 0 ≤ hs.sum := List.sum_nonneg hh
  have hsum16 : hs.sum ≤ κ / 16 := by rw [div_le_iff₀ hκ0] at hsκ; linarith
  have hhκ : ∀ h ∈ hs, 0 ≤ h ∧ h < κ := by
    intro h hm
    have h1 : h ≤ hs.sum := List.single_le_sum hh h hm
    exact ⟨hh h hm, by linarith⟩
  obtain ⟨c1, c2, c3⟩ := bn_c hβ0
  obtain ⟨χ0, χ1, _⟩ := sr_chi_bounds κ hκ0 hs hhκ
  set θ := 1 - 1 / κ with hθ
  have hκi : 1 / κ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hκ
  have hκi0 : 0 < 1 / κ := by positivity
  have hθ1 : 3 / 4 ≤ θ := by rw [hθ]; linarith
  have hθ2 : θ ≤ 1 := by rw [hθ]; linarith
  obtain ⟨τ, P, hτc, hPc, hA⟩ := lemma_A_2 κ β ℓ hs hκ hβ0 hβ hℓ hh hsκ
  rw [← hθ] at hA
  have hget : ∀ i, 0 ≤ hs.getD i 0 ∧ hs.getD i 0 < κ := by
    intro i
    by_cases hi : i < hs.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hhκ _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨le_rfl, hκ0⟩
  have hP0 : ∀ ρ, 0 < ρ → 0 ≤ P ρ := by
    intro ρ hρ
    obtain ⟨_, r, v, _, _, _, _, hv, hPe, _⟩ := hA ρ hρ
    rw [hPe]
    apply mul_nonneg (by linarith)
    apply Finset.sum_nonneg
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
    have q1 := (hv (j - 1) (by omega)).1.2.1
    refine mul_nonneg (mul_nonneg (hget _).1 (Finset.prod_nonneg ?_)) (by linarith)
    intro l _
    have := (div_lt_one hκ0).2 (hget (l - 1)).2
    linarith
  have hDη : 0 < D * etaGap κ hs ℓ D := mul_pos hD hη
  -- choice of the scale
  obtain ⟨ρ, hρ, hG⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * (τ ρ / β + β + P ρ) = D * etaGap κ hs ℓ D := by
    set U := (1 + θ / 2 * hs.sum) / β + β + θ / 2 * cBeta β * hs.sum with hU
    have hθs : 0 ≤ θ / 2 * hs.sum := by positivity
    have hU1 : 1 / β ≤ U := by
      have a1 : 1 / β ≤ (1 + θ / 2 * hs.sum) / β := by
        apply div_le_div_of_nonneg_right _ hβ0.le; linarith
      have a2 : 0 ≤ θ / 2 * cBeta β * hs.sum := by positivity
      linarith
    have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU1
    set ρ₀ := D * etaGap κ hs ℓ D / U with hρ₀
    set ρ₁ := D * etaGap κ hs ℓ D * β with hρ₁
    have h00 : 0 < ρ₀ := by positivity
    have h01 : ρ₀ ≤ ρ₁ := by
      rw [hρ₀, hρ₁, div_le_iff₀ hU0]
      have : 1 ≤ β * U := by
        have := mul_le_mul_of_nonneg_left hU1 hβ0.le
        rwa [mul_one_div_cancel hβ0.ne'] at this
      nlinarith
    have hsub : Set.Icc ρ₀ ρ₁ ⊆ Set.Ioi 0 := fun x hx => h00.trans_le hx.1
    have hc : ContinuousOn (fun ρ => ρ * (τ ρ / β + β + P ρ)) (Set.Icc ρ₀ ρ₁) :=
      continuousOn_id.mul ((((hτc.mono hsub).div_const _).add continuousOn_const).add
        (hPc.mono hsub))
    have hlo : ρ₀ * (τ ρ₀ / β + β + P ρ₀) ≤ D * etaGap κ hs ℓ D := by
      obtain ⟨_, _, _, _, _, _, _, _, _, q1, q2, _⟩ := hA ρ₀ h00
      have q3 : τ ρ₀ / β ≤ (1 + θ / 2 * hs.sum) / β := div_le_div_of_nonneg_right q2 hβ0.le
      calc _ ≤ ρ₀ * U := mul_le_mul_of_nonneg_left (by linarith) h00.le
        _ = _ := by rw [hρ₀]; field_simp
    have hhi : D * etaGap κ hs ℓ D ≤ ρ₁ * (τ ρ₁ / β + β + P ρ₁) := by
      have h1p : 0 < ρ₁ := h00.trans_le h01
      have q1 := (hA ρ₁ h1p).1
      have q3 : 1 / β ≤ τ ρ₁ / β := div_le_div_of_nonneg_right q1 hβ0.le
      have q4 := hP0 ρ₁ h1p
      calc _ = ρ₁ * (1 / β) := by rw [hρ₁]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h1p.le
    obtain ⟨ρ, hm, he⟩ := intermediate_value_Icc h01 hc ⟨hlo, hhi⟩
    exact ⟨ρ, hsub hm, he⟩
  obtain ⟨t1, r, v, hrec, hrm, hvm, hr0, hrv, hPe, hPu, hτ1, hτ2⟩ := hA ρ hρ
  set T := τ ρ with hT
  set K := ρ • closure (arcK β) with hK
  set w : EuclideanSpace ℝ (Fin 2) := !₂[ℓ / ρ + T / β, T] with hw
  set zo := ρ • w with hzo
  have hKc : IsCompact K := (bn_compact hβ0).smul ρ
  have hKcv : Convex ℝ K := (convex_convexHull ℝ _).closure.smul ρ
  have hK0' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (arcK β) :=
    subset_closure (subset_convexHull ℝ _ (Or.inl rfl))
  have hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := ⟨0, hK0', smul_zero ρ⟩
  obtain ⟨Q, hQ⟩ := sr_proj hKc hKcv ⟨0, hK0⟩
  have hcone : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 ≤ g 0 / β := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨g1, g2, g3⟩ := bn_cone' hβ0 hg
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨by positivity, by nlinarith [mul_nonneg hρ.le (neg_nonneg.2 g2)], ?_⟩
    rw [le_div_iff₀ hβ0]
    have := mul_le_mul_of_nonneg_left g3 hρ.le
    linarith
  have hflat : ∀ g ∈ K, !₂[g 0, 0] ∈ K := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨_, bn_flat' hβ0 hg, ?_⟩
    ext i; fin_cases i <;> simp
  have zo0 : zo 0 = ℓ + ρ * T / β := by
    rw [hzo, hw]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp
  have zo1 : zo 1 = ρ * T := by
    rw [hzo, hw]; simp
  have hzo1 : 0 ≤ zo 1 := by rw [zo1]; positivity
  set Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => envSupp K (z - zo) with hΦ
  have hgr : ∀ z, gradient Φ z = Q (z - zo) := fun z => sr_env_grad hQ zo z
  have hQv : ∀ j ≤ hs.length, Q (ρ • r j) = ρ • v j := by
    intro j hj
    obtain ⟨_, ⟨p1, p2⟩, _⟩ := hrv j hj
    apply bn_proj hQ (Set.smul_mem_smul_set (subset_closure p1))
    rintro _ ⟨g, hg, rfl⟩
    have hcl : IsClosed {g : EuclideanSpace ℝ (Fin 2) | ‖r j - v j‖ ≤ ‖r j - g‖} :=
      isClosed_le continuous_const (continuous_const.sub continuous_id).norm
    have : ‖r j - v j‖ ≤ ‖r j - g‖ := closure_minimal (fun g hg => p2 g hg) hcl hg
    change ‖ρ • r j - ρ • v j‖ ≤ ‖ρ • r j - ρ • g‖
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  refine ⟨Φ, zo 1, hzo1, ⟨fun z => sr_env_nonneg hQ hK0 _,
    sr_smooth (P := fun z => Q (z - zo)) (sr_env_sub hQ zo) (sr_env_ne hQ zo), ?_, ?_⟩, ?_, ?_⟩
  · intro z; rw [hgr]; exact (hcone _ (hQ _).1).2.1
  · intro X Y hX hY
    refine sr_env_zero hQ hK0 zo (fun g hg => ⟨(hcone g hg).1, (hcone g hg).2.1⟩) β ℓ
      (fun g hg => (hcone g hg).2.2) hzo1 ?_ X Y hX hY
    rw [zo0, zo1]
  · intro X Y hY
    exact sr_env_flat hQ zo (fun g hg => ⟨(hcone g hg).1, (hcone g hg).2.1⟩) hflat X Y hY
  intro b hb
  -- the starting point
  have hun := bn_unroll κ (θ / 2) (fun i => hs.getD i 0) (fun j => (r j + w) 0) (fun j => v j 0)
    hs.length (by
      intro j hj
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (hrec j hj)
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
      simp only
      rw [this]; ring)
  simp only at hun
  rw [bn_chi κ hs hs.length le_rfl, List.take_length, ← hPe, hrm] at hun
  have hstart : ρ • (r 0 + w) = !₂[ℓ + D, 0] := by
    have e0 : (r 0 + w) 0 = (ℓ + D) / ρ := by
      have e1 : (!₂[β, (-1:ℝ)] + w) 0 = β + (ℓ / ρ + T / β) := by simp [hw]
      rw [e1] at hun
      have e2 : D * etaGap κ hs ℓ D = chiGap κ hs * (ℓ + D) - ℓ := by
        unfold etaGap; field_simp; ring
      rw [e2] at hG
      have e3 : chiGap κ hs * (r 0 + w) 0 = chiGap κ hs * ((ℓ + D) / ρ) := by
        rw [← mul_div_assoc, eq_div_iff hρ.ne']
        have e4 : ρ * (ℓ / ρ) = ℓ := by field_simp
        have e5 : chiGap κ hs * (r 0 + w) 0 = β + (ℓ / ρ + T / β) + P ρ := by linarith
        rw [e5]
        linear_combination hG + e4
      exact mul_left_cancel₀ χ0.ne' e3
    have e1 : (r 0 + w) 1 = 0 := by simp [hw, hr0]
    ext i
    fin_cases i
    · change ρ * (r 0 + w) 0 = ℓ + D
      rw [e0]; field_simp
    · change ρ * (r 0 + w) 1 = 0
      rw [e1, mul_zero]
  have htr : ∀ j ≤ hs.length,
      localIter κ Φ (hs ++ [b]) (fun _ => 0) !₂[ℓ + D, 0] j = ρ • (r j + w) := by
    intro j
    induction j with
    | zero => intro _; exact hstart.symm
    | succ j ih =>
      intro hj
      have e := hrec (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩)
      rw [Nat.add_sub_cancel] at e
      have e2 : ρ • (r j + w) - zo = ρ • r j := by rw [hzo, smul_add, add_sub_cancel_right]
      have e3 : !₂[hs.getD j 0 * 0, 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
        ext i; fin_cases i <;> simp
      rw [localIter, ih (by omega), sr_getD_lt hs b j (by omega)]
      unfold localStep
      rw [hgr, e2, hQv j (by omega), e, e3, ← hθ]
      module
  -- the checkpoint step
  have hout : outExcess κ Φ hs b ℓ D (zo 1) (fun _ => 0) =
      ρ * (θ * b / 2 - 1 - b / κ * (T - 1)) := by
    unfold outExcess
    have e2 : ρ • (r hs.length + w) - zo = ρ • r hs.length := by
      rw [hzo, smul_add, add_sub_cancel_right]
    rw [localIter, htr hs.length le_rfl, sr_getD_last, sr_step1, hgr, e2, hQv _ le_rfl, hrm, hvm,
      zo1, ← hθ]
    simp [hw]
    ring
  have hx0 : 0 ≤ hs.sum / κ := by positivity
  have hbr : ρ * (θ / 2 * (1 - hs.sum / κ) * (b - 8)) ≤
      outExcess κ Φ hs b ℓ D (zo 1) (fun _ => 0) := by
    rw [hout]
    apply mul_le_mul_of_nonneg_left _ hρ.le
    have k1 : b / κ * (T - 1) ≤ b / κ * (θ / 2 * hs.sum) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k2 : b / κ * (θ / 2 * hs.sum) = θ * b / 2 * (hs.sum / κ) := by ring
    have k3 : (3:ℝ) / 4 * (15 / 16) ≤ θ * (1 - hs.sum / κ) :=
      mul_le_mul hθ1 (by linarith) (by norm_num) (by linarith)
    have k4 : θ / 2 * (1 - hs.sum / κ) * (b - 8) =
        θ * b / 2 - θ * b / 2 * (hs.sum / κ) - 4 * (θ * (1 - hs.sum / κ)) := by ring
    rw [k4, ← k2]
    linarith
  have hb8 : 0 < b - 8 := by linarith
  have h1x : 15 / 16 ≤ 1 - hs.sum / κ := by linarith
  have hOp : 0 < outExcess κ Φ hs b ℓ D (zo 1) (fun _ => 0) := by
    refine lt_of_lt_of_le ?_ hbr
    have : 0 < 1 - hs.sum / κ := by linarith
    positivity
  refine ⟨⟨fun j hj => ?_, hOp⟩, ?_, ?_⟩
  · obtain ⟨_, _, q1, q2, q3⟩ := hrv j hj
    rw [htr j hj]
    have e0 : (ρ • (r j + w)) 0 = ℓ + ρ * (r j 0 + T / β) := by
      have ew : w 0 = ℓ / ρ + T / β := by simp [hw]
      have e4 : ρ * (ℓ / ρ) = ℓ := by field_simp
      change ρ * (r j 0 + w 0) = _
      rw [ew, show ρ * (r j 0 + (ℓ / ρ + T / β)) = ρ * (ℓ / ρ) + ρ * (r j 0 + T / β) by ring, e4]
    have e1 : (ρ • (r j + w)) 1 = ρ * (r j 1 + T) := by simp [hw]; ring
    rw [e0, e1, zo1]
    refine ⟨?_, mul_nonneg hρ.le (by linarith), mul_le_mul_of_nonneg_left (by linarith) hρ.le⟩
    have : 0 ≤ ρ * (r j 0 + T / β) := by
      apply mul_nonneg hρ.le
      have : 0 ≤ T / β := by positivity
      linarith
    linarith
  · rw [le_div_iff₀ hD]
    set E := Real.exp ((Real.sqrt 2 * RBeta β - β) / β) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have ha : aBeta β = 8 + 4 * β + 4 * E := rfl
    have hTE : T / β ≤ E := by rw [div_le_iff₀ hβ0]; linarith
    have hGle : T / β + β + P ρ ≤ θ / 2 * (cBeta β * (aBeta β + hs.sum + 8)) := by
      have k1 : (3:ℝ) / 8 * (aBeta β + 8) ≤ θ / 2 * cBeta β * (aBeta β + 8) := by
        apply mul_le_mul_of_nonneg_right _ (by rw [ha]; positivity)
        have := mul_le_mul (show (3:ℝ) / 8 ≤ θ / 2 by linarith) c1 zero_le_one (by linarith)
        linarith
      have e : θ / 2 * (cBeta β * (aBeta β + hs.sum + 8)) =
          θ / 2 * cBeta β * (aBeta β + 8) + θ / 2 * cBeta β * hs.sum := by ring
      rw [e]
      rw [ha] at k1 ⊢
      linarith
    have hden : 0 < cBeta β * (aBeta β + hs.sum + 8) := by rw [ha]; positivity
    calc _ = (b - 8) * (1 - hs.sum / κ) * (D * etaGap κ hs ℓ D) /
          (cBeta β * (aBeta β + hs.sum + 8)) := by ring
      _ ≤ ρ * (θ / 2 * (1 - hs.sum / κ) * (b - 8)) := by
          rw [div_le_iff₀ hden, ← hG]
          have h2 : 0 ≤ (b - 8) * (1 - hs.sum / κ) * ρ :=
            mul_nonneg (mul_nonneg hb8.le (by linarith)) hρ.le
          have := mul_le_mul_of_nonneg_left hGle h2
          linarith
      _ ≤ _ := hbr
  · rw [div_le_div_iff₀ hOp hb8, zo1]
    have k1 : ρ * ((b - 8) * (45 / 128)) ≤ ρ * (θ / 2 * (1 - hs.sum / κ) * (b - 8)) := by
      apply mul_le_mul_of_nonneg_left _ hρ.le
      have : (45:ℝ) / 128 ≤ θ / 2 * (1 - hs.sum / κ) := by
        have := mul_le_mul (show (3:ℝ) / 8 ≤ θ / 2 by linarith) h1x (by norm_num) (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right this hb8.le
      linarith
    have k2 := k1.trans hbr
    have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 4 * (hs.sum + 2) by linarith)
    refine le_trans ?_ k3
    have k4 : T ≤ 1 + hs.sum / 2 := by
      have := mul_le_mul_of_nonneg_right hθ2 hs0
      linarith
    have k5 : 0 ≤ ρ * (b - 8) := by positivity
    have k6 := mul_le_mul_of_nonneg_left (show T ≤ 45 / 32 * (hs.sum + 2) by linarith) k5
    linarith

end P_lemma_3_1

namespace P_lemma_5_1
open P_lemma_3_1 (lemma_3_1)
open P_lemma_3_2 (lemma_3_2)
open P_lemma_3_3 (lemma_3_3)
open SilverRateSC

lemma sr_chi_nil (κ : ℝ) : chiGap κ [] = 1 := by simp [chiGap]

lemma sr_chi_cons (κ h : ℝ) (hs : List ℝ) : chiGap κ (h :: hs) = (1 - h / κ) * chiGap κ hs := by
  simp [chiGap]

lemma sr_chi_append (κ : ℝ) (l₁ l₂ : List ℝ) :
    chiGap κ (l₁ ++ l₂) = chiGap κ l₁ * chiGap κ l₂ := by
  simp [chiGap]

lemma sr_chi_take_succ (κ : ℝ) (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    chiGap κ (hs.take (j + 1)) = chiGap κ (hs.take j) * (1 - hs.getD j 0 / κ) := by
  rw [List.take_add_one, sr_chi_append]
  simp [chiGap, hj]

lemma sr_chi_bounds (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) :
    0 < chiGap κ hs ∧ chiGap κ hs ≤ 1 ∧ 1 - hs.sum / κ ≤ chiGap κ hs := by
  induction hs with
  | nil => simp [chiGap]
  | cons h hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, b⟩ := hh h List.mem_cons_self
    have c1 : 0 ≤ h / κ := div_nonneg a hκ.le
    have c2 : h / κ < 1 := (div_lt_one hκ).2 b
    rw [sr_chi_cons]
    refine ⟨mul_pos (by linarith) i1, by nlinarith, ?_⟩
    rw [List.sum_cons, add_div]
    nlinarith

/-! ### Enumeration of the checkpoint set -/

/-- the `(n+1)`-st checkpoint -/
def tsn (T : Finset ℕ) (n : ℕ) : ℕ := (T.sort (· ≤ ·)).getD n 0

lemma tsn_mem (T : Finset ℕ) (n : ℕ) (hn : n < T.card) : tsn T n ∈ T := by
  have h : n < (T.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
  unfold tsn
  rw [List.getD_eq_getElem _ _ h]
  exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem h)

lemma tsn_lt (T : Finset ℕ) (m n : ℕ) (hmn : m < n) (hn : n < T.card) : tsn T m < tsn T n := by
  have h : n < (T.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
  unfold tsn
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (hmn.trans h)]
  exact (Finset.sortedLT_sort T).getElem_lt_getElem_of_lt hmn

lemma tsn_ex (T : Finset ℕ) (t : ℕ) (ht : t ∈ T) : ∃ n < T.card, tsn T n = t := by
  have h := (Finset.mem_sort (α := ℕ) (· ≤ ·)).2 ht
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem h
  refine ⟨n, by rwa [Finset.length_sort] at hn, ?_⟩
  unfold tsn
  rw [List.getD_eq_getElem _ _ hn, he]

lemma tsn_le (T : Finset ℕ) (m n : ℕ) (hm : m < T.card) (h : tsn T m < tsn T n) (hn : n < T.card) :
    m < n := by
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h1 | h1
  · subst h1; omega
  · have := tsn_lt T n m h1 hm; omega

lemma tsn_image (T : Finset ℕ) : (Finset.range T.card).image (tsn T) = T := by
  ext t
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact tsn_mem T n hn
  · intro ht; exact tsn_ex T t ht

lemma tsn_inj (T : Finset ℕ) : Set.InjOn (tsn T) (Finset.range T.card) := by
  intro m hm n hn h
  have hm' := Finset.mem_range.1 hm
  have hn' := Finset.mem_range.1 hn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have := tsn_lt T m n h1 hn'; omega
  · have := tsn_lt T n m h1 hm'; omega

lemma tsn_sum (T : Finset ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.range T.card, F (tsn T n) = ∑ t ∈ T, F t := by
  conv_rhs => rw [← tsn_image T]
  rw [Finset.sum_image (tsn_inj T)]

lemma tsn_prod (T : Finset ℕ) (F : ℕ → ℝ) :
    ∏ n ∈ Finset.range T.card, F (tsn T n) = ∏ t ∈ T, F t := by
  conv_rhs => rw [← tsn_image T]
  rw [Finset.prod_image (tsn_inj T)]

lemma ts_range_sum (h : ℕ → ℝ) (s n : ℕ) :
    ((List.range' s n).map h).sum = ∑ j ∈ Finset.Ico s (s + n), h j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih, ← add_assoc,
      Finset.sum_Ico_succ_top (by omega)]
    simp

lemma ts_ckpt (T : Finset ℕ) (n : ℕ) : ckpt (T.sort (· ≤ ·)) (n + 1) = tsn T n := by
  simp [ckpt, tsn]

/-- the `(n+1)`-st gap, the first one preceded by the incoming tail -/
noncomputable def tsg (wl : List ℝ) (h : ℕ → ℝ) (T : Finset ℕ) (n : ℕ) : List ℝ :=
  (if n = 0 then wl else []) ++ gapList h (T.sort (· ≤ ·)) (n + 1)

lemma tsg_sum (wl : List ℝ) (r : ℕ) (h : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 r) (n : ℕ)
    (hn : n < T.card) : (tsg wl h T n).sum = gapSum wl.sum h T (tsn T n) := by
  have h1 : 1 ≤ tsn T n := (Finset.mem_Icc.1 (hT (tsn_mem T n hn))).1
  unfold tsg gapSum gapList
  rw [List.sum_append, ts_range_sum, ts_ckpt, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have hno : ∀ t' ∈ T, ¬ t' < tsn T 0 := by
      intro t' ht' hlt
      obtain ⟨m, hm, rfl⟩ := tsn_ex T t' ht'
      exact absurd (tsn_le T m 0 hm hlt hn) (Nat.not_lt_zero m)
    rw [if_pos rfl, if_neg (by push Not; intro t' ht'; exact not_lt.1 (hno t' ht'))]
    congr 1
    have e0 : ckpt (T.sort (· ≤ ·)) 0 = 0 := by simp [ckpt]
    rw [e0]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨⟨by omega, by omega⟩, fun t' ht' hlt => absurd hlt (hno t' ht')⟩
    · rintro ⟨⟨h2, h3⟩, _⟩
      exact ⟨by omega, by omega⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hmem := tsn_mem T m (by omega)
    have hlt := tsn_lt T m (m + 1) (by omega) hn
    rw [if_neg (by omega), if_pos ⟨_, hmem, hlt⟩, List.sum_nil, zero_add, zero_add, ts_ckpt]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨⟨by omega, by omega⟩, fun t' ht' hlt' => ?_⟩
      obtain ⟨q, hq, rfl⟩ := tsn_ex T t' ht'
      have hqm := tsn_le T q (m + 1) hq hlt' hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hqm with h4 | h4
      · have := tsn_lt T q m h4 (by omega); omega
      · subst h4; omega
    · rintro ⟨⟨h2, h3⟩, h4⟩
      have := h4 _ hmem hlt
      exact ⟨by omega, by omega⟩

/-! ### The exchange inequalities -/

lemma ts_gap_nonneg (w : ℝ) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j)
    (T : Finset ℕ) (t : ℕ) (ht : t ≤ r) : 0 ≤ gapSum w h T t := by
  unfold gapSum
  apply add_nonneg
  · split_ifs
    · exact le_rfl
    · exact hw
  · apply Finset.sum_nonneg
    intro j hj
    have := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
    exact hh j (Finset.mem_Icc.2 ⟨this.1, by omega⟩)

lemma ts_gap_congr (w : ℝ) (h : ℕ → ℝ) (T T' : Finset ℕ) (t : ℕ)
    (hTT : ∀ x, x < t → (x ∈ T ↔ x ∈ T')) : gapSum w h T t = gapSum w h T' t := by
  unfold gapSum
  have e1 : (∃ t' ∈ T, t' < t) ↔ (∃ t' ∈ T', t' < t) :=
    ⟨fun ⟨x, h1, h2⟩ => ⟨x, (hTT x h2).1 h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, (hTT x h2).2 h1, h2⟩⟩
  congr 1
  · by_cases hx : ∃ t' ∈ T, t' < t
    · rw [if_pos hx, if_pos (e1.1 hx)]
    · rw [if_neg hx, if_neg (fun h' => hx (e1.2 h'))]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro j _
    exact ⟨fun h1 x hx hxt => h1 x ((hTT x hxt).2 hx) hxt,
      fun h1 x hx hxt => h1 x ((hTT x hxt).1 hx) hxt⟩

/-- the gap sum of a later checkpoint is unchanged when `t` is removed and some selected `u`
lies strictly between -/
lemma ts_gap_erase (w : ℝ) (h : ℕ → ℝ) (T : Finset ℕ) (t u x : ℕ) (hu : u ∈ T) (htu : t < u)
    (hux : u < x) : gapSum w h (T.erase t) x = gapSum w h T x := by
  have huT : u ∈ T.erase t := Finset.mem_erase.2 ⟨by omega, hu⟩
  unfold gapSum
  rw [if_pos ⟨u, huT, hux⟩, if_pos ⟨u, hu, hux⟩]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro j _
  constructor
  · intro h1 y hy hyx
    by_cases hyt : y = t
    · have := h1 u huT hux; omega
    · exact h1 y (Finset.mem_erase.2 ⟨hyt, hy⟩) hyx
  · intro h1 y hy hyx
    exact h1 y (Finset.mem_erase.1 hy).2 hyx

lemma ts_gap_succ (w : ℝ) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j)
    (T : Finset ℕ) (t u : ℕ) (hT : T ⊆ Finset.Icc 1 r) (ht : t ∈ T) (hu : u ∈ T) (htu : t < u)
    (hs : ∀ x ∈ T, x < u → x ≤ t) :
    gapSum w h (T.erase t) u ≤ gapSum w h T t + h t + gapSum w h T u := by
  have hur := (Finset.mem_Icc.1 (hT hu)).2
  have ht1 := (Finset.mem_Icc.1 (hT ht)).1
  have e0 : (if ∃ t' ∈ T.erase t, t' < u then 0 else w) = (if ∃ t' ∈ T, t' < t then 0 else w) := by
    by_cases hx : ∃ t' ∈ T, t' < t
    · obtain ⟨x, hx1, hx2⟩ := hx
      rw [if_pos ⟨x, Finset.mem_erase.2 ⟨by omega, hx1⟩, by omega⟩, if_pos ⟨x, hx1, hx2⟩]
    · rw [if_neg hx, if_neg]
      rintro ⟨x, hx1, hx2⟩
      obtain ⟨hx3, hx4⟩ := Finset.mem_erase.1 hx1
      have := hs x hx4 hx2
      exact hx ⟨x, hx4, by omega⟩
  unfold gapSum
  rw [e0, if_pos (⟨t, ht, htu⟩ : ∃ t' ∈ T, t' < u)]
  set S1 := (Finset.Ico 1 t).filter (fun j => ∀ t' ∈ T, t' < t → t' < j) with hS1
  set S2 := (Finset.Ico 1 u).filter (fun j => ∀ t' ∈ T, t' < u → t' < j) with hS2
  have hnn : ∀ j ∈ S1 ∪ ({t} ∪ S2), 0 ≤ h j := by
    intro j hj
    apply hh
    simp only [hS1, hS2, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    omega
  have hsub : (Finset.Ico 1 u).filter (fun j => ∀ t' ∈ T.erase t, t' < u → t' < j) ⊆
      S1 ∪ ({t} ∪ S2) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
    simp only [hS1, hS2, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_singleton]
    rcases lt_trichotomy j t with h5 | h5 | h5
    · exact Or.inl ⟨⟨h3, h5⟩, fun x hx hxt =>
        h2 x (Finset.mem_erase.2 ⟨by omega, hx⟩) (by omega)⟩
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr ⟨⟨h3, h4⟩, fun x hx hxu => by have := hs x hx hxu; omega⟩)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn j hj)
  have h2 : ∑ j ∈ S1 ∪ ({t} ∪ S2), h j = ∑ j ∈ S1, h j + (h t + ∑ j ∈ S2, h j) := by
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · rw [Finset.disjoint_left]
      intro j hj hj2
      rw [Finset.mem_singleton] at hj
      subst hj
      have := (Finset.mem_filter.1 hj2).2 j ht htu
      omega
    · rw [Finset.disjoint_left]
      intro j hj hj2
      have h3 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2
      rcases Finset.mem_union.1 hj2 with h4 | h4
      · rw [Finset.mem_singleton] at h4; omega
      · have := (Finset.mem_filter.1 h4).2 t ht htu; omega
  linarith

lemma ts_adm_erase {r : ℕ} {h : ℕ → ℝ} {T : Finset ℕ} (hT : IsAdmissible r h T) (t : ℕ) :
    IsAdmissible r h (T.erase t) :=
  ⟨(Finset.erase_subset _ _).trans hT.1, fun x hx => hT.2 x (Finset.mem_erase.1 hx).2⟩

/-- the last checkpoint is worth keeping -/
lemma ts_exch_last (a c w : ℝ) (ha : 0 < a) (hc : 0 < c) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hmax : IsMaximizing a c w r h T)
    (t : ℕ) (ht : t ∈ T) (hl : ∀ x ∈ T, x ≤ t) : c * (a + gapSum w h T t + 8) ≤ h t - 8 := by
  have hpos : ∀ x ∈ T, 0 < (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    intro x hx
    have h1 := hmax.1.2 x hx
    have h2 := ts_gap_nonneg w hw r h hh T x (Finset.mem_Icc.1 (hmax.1.1 hx)).2
    have : 0 < h x - 8 := by linarith
    positivity
  have h1 := hmax.2 _ (ts_adm_erase hmax.1 t)
  unfold score at h1
  rw [← Finset.mul_prod_erase T _ ht] at h1
  have e : ∏ x ∈ T.erase t, (h x - 8) / (c * (a + gapSum w h (T.erase t) x + 8)) =
      ∏ x ∈ T.erase t, (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    apply Finset.prod_congr rfl
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    have := hl x hx2
    rw [ts_gap_congr w h (T.erase t) T x]
    intro y hy
    rw [Finset.mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [e] at h1
  have hP : 0 < ∏ x ∈ T.erase t, (h x - 8) / (c * (a + gapSum w h T x + 8)) :=
    Finset.prod_pos (fun x hx => hpos x (Finset.mem_erase.1 hx).2)
  have h2 : 1 ≤ (h t - 8) / (c * (a + gapSum w h T t + 8)) := by
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hP
    linarith
  have h3 := ts_gap_nonneg w hw r h hh T t (Finset.mem_Icc.1 (hmax.1.1 ht)).2
  rwa [one_le_div (by positivity)] at h2

/-- exchange inequality for two consecutive checkpoints `t < u` -/
lemma ts_exch (a c w : ℝ) (ha : 0 < a) (hc : 1 ≤ c) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hmax : IsMaximizing a c w r h T)
    (t u : ℕ) (ht : t ∈ T) (hu : u ∈ T) (htu : t < u) (hs : ∀ x ∈ T, x < u → x ≤ t) :
    (a + gapSum w h T t + 8) * (a + gapSum w h T u + 8) ≤
      (h t - 8) * ((h t - 8) + (a + gapSum w h T t + 8) + (a + gapSum w h T u + 8)) := by
  have hc0 : 0 < c := by linarith
  have hgn : ∀ S : Finset ℕ, ∀ x ∈ T, 0 ≤ gapSum w h S x := fun S x hx =>
    ts_gap_nonneg w hw r h hh S x (Finset.mem_Icc.1 (hmax.1.1 hx)).2
  have hpos : ∀ x ∈ T, 0 < (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    intro x hx
    have h1 := hmax.1.2 x hx
    have h2 := hgn T x hx
    have : 0 < h x - 8 := by linarith
    positivity
  have h1 := hmax.2 _ (ts_adm_erase hmax.1 t)
  unfold score at h1
  have huT : u ∈ T.erase t := Finset.mem_erase.2 ⟨by omega, hu⟩
  rw [← Finset.mul_prod_erase T _ ht, ← Finset.mul_prod_erase (T.erase t) _ huT,
    ← Finset.mul_prod_erase (T.erase t) _ huT] at h1
  have e : ∏ x ∈ (T.erase t).erase u, (h x - 8) / (c * (a + gapSum w h (T.erase t) x + 8)) =
      ∏ x ∈ (T.erase t).erase u, (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    apply Finset.prod_congr rfl
    intro x hx
    obtain ⟨hx1, hx3⟩ := Finset.mem_erase.1 hx
    obtain ⟨hx2, hx4⟩ := Finset.mem_erase.1 hx3
    rcases Nat.lt_or_gt_of_ne hx1 with h5 | h5
    · have := hs x hx4 h5
      rw [ts_gap_congr w h (T.erase t) T x]
      intro y hy
      rw [Finset.mem_erase]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    · rw [ts_gap_erase w h T t u x hu htu h5]
  rw [e, ← mul_assoc] at h1
  have hP : 0 < ∏ x ∈ (T.erase t).erase u, (h x - 8) / (c * (a + gapSum w h T x + 8)) :=
    Finset.prod_pos (fun x hx => hpos x (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2)
  have h2 := le_of_mul_le_mul_right h1 hP
  have hsu := ts_gap_succ w r h hh T t u hmax.1.1 ht hu htu hs
  have g1 := hgn T t ht
  have g2 := hgn T u hu
  have g3 := hgn (T.erase t) u hu
  have b1 := hmax.1.2 t ht
  have b2 := hmax.1.2 u hu
  set A := a + gapSum w h T t + 8 with hA
  set B := a + gapSum w h T u + 8 with hB
  set C := a + gapSum w h (T.erase t) u + 8 with hC
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hC0 : 0 < C := by positivity
  have x1 : 0 < h t - 8 := by linarith
  have x2 : 0 < h u - 8 := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  have h3 : c * A * B ≤ (h t - 8) * C := by
    have h4 : ((h u - 8) * c) * (c * A * B) ≤ ((h u - 8) * c) * ((h t - 8) * C) := by linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  have h5 : A * B ≤ c * A * B := by
    have : 0 ≤ (c - 1) * (A * B) := mul_nonneg (by linarith) (by positivity)
    linarith
  have h6 : C ≤ (h t - 8) + A + B := by linarith
  exact (h5.trans h3).trans (mul_le_mul_of_nonneg_left h6 x1.le)

/-! ### The recursion of the local pairs -/

/-- the shifted sequence, `0` at `0` -/
def tsh (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => A n

lemma tsh_sum (A : ℕ → ℝ) (k : ℕ) (hA : ∀ n < k, 0 ≤ A n) :
    ∀ n ≤ k, ∑ j ∈ Finset.range n, tsh A j ≤ ∑ j ∈ Finset.range n, A j := by
  have : ∀ n, n + 1 ≤ k → ∑ j ∈ Finset.range (n + 1), tsh A j = ∑ j ∈ Finset.range n, A j := by
    intro n _
    rw [Finset.sum_range_succ']; simp [tsh]
  intro n hn
  cases n with
  | zero => simp
  | succ n =>
    rw [this n hn, Finset.sum_range_succ]
    have := hA n (by omega)
    linarith

lemma ts_ratio (A B x s t : ℝ) (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) (hsB : s ≤ B) (hs : 0 ≤ s)
    (htA : t ≤ A) (ht : 0 ≤ t) (h : A * B ≤ x * (x + A + B)) : s * (4 * t / x) ≤ 8 * A + 4 * B := by
  have h1 : s * (4 * t / x) = 4 * (s * t / x) := by ring
  have h2 : s * t / x ≤ 2 * A + B := by
    rw [div_le_iff₀ hx]
    have h3 : s * t ≤ B * A := mul_le_mul hsB htA ht hB.le
    rcases le_total A x with h4 | h4
    · nlinarith
    · nlinarith
  rw [h1]; linarith

lemma ts_core (k : ℕ) (κ R a : ℝ) (hκ : 0 < κ) (hR : 0 ≤ R) (ha : 0 < a)
    (s x F η L D : ℕ → ℝ) (hs : ∀ n < k, 0 ≤ s n) (hx : ∀ n < k, 0 < x n) (hF : ∀ n < k, 0 ≤ F n)
    (hL0 : 0 ≤ L 0) (hD0 : 0 < D 0) (hLR : L 0 / D 0 ≤ R)
    (hη : ∀ n < k, 0 ≤ L n → 0 < D n → 1 - s n / κ * (1 + L n / D n) ≤ η n)
    (hstep : ∀ n < k, 0 ≤ L n → 0 < D n → s n / κ ≤ 1 / 16 → 0 < η n →
      0 ≤ L (n + 1) ∧ 0 < D (n + 1) ∧
      (if n = 0 then 1 / 4 else 1) * (F n * (η n * (1 - s n / κ))) ≤ D (n + 1) / D n ∧
      L (n + 1) / D (n + 1) ≤ 4 * (s n + 2) / x n)
    (hex : ∀ n, n + 1 < k → (a + s n + 8) * (a + s (n + 1) + 8) ≤
      x n * (x n + (a + s n + 8) + (a + s (n + 1) + 8)))
    (hsum : (1 + R) * ∑ j ∈ Finset.range k, (a + s j + 8) ≤ κ / 128) :
    (∀ n < k, 0 < η n) ∧ (∀ n ≤ k, 0 ≤ L n ∧ 0 < D n ∧
      (if n = 0 then 1 else 1 / 4) * ((∏ j ∈ Finset.range n, F j) * (7 / 8)) ≤ D n / D 0 ∧
      (0 < n → L n / D n ≤ 4 * (s (n - 1) + 2) / x (n - 1))) := by
  set A : ℕ → ℝ := fun n => a + s n + 8 with hA
  have hAp : ∀ n < k, 0 < A n := fun n hn => by have := hs n hn; simp only [hA]; positivity
  have hS0 : ∀ n ≤ k, 0 ≤ ∑ j ∈ Finset.range n, A j := fun n hn =>
    Finset.sum_nonneg (fun j hj => (hAp j (by have := Finset.mem_range.1 hj; omega)).le)
  have hSk : ∀ n ≤ k, ∑ j ∈ Finset.range n, A j ≤ ∑ j ∈ Finset.range k, A j := fun n hn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn)
      (fun j hj _ => (hAp j (Finset.mem_range.1 hj)).le)
  have hSκ : (∑ j ∈ Finset.range k, A j) * (1 + R) ≤ κ / 128 := by linarith
  set e : ℕ → ℝ := fun n => (8 * tsh A n + 6 * (1 + R) * A n) / κ with he
  have htp : ∀ n < k, 0 ≤ tsh A n := by
    intro n hn
    cases n with
    | zero => exact le_rfl
    | succ n => exact (hAp n (by omega)).le
  have hep : ∀ n < k, 0 ≤ e n := fun n hn => by
    have := htp n hn; have := (hAp n hn).le; simp only [he]; positivity
  have hes : ∀ n ≤ k, ∑ j ∈ Finset.range n, e j ≤ 1 / 8 := by
    intro n hn
    have h1 : ∑ j ∈ Finset.range n, e j = (8 * ∑ j ∈ Finset.range n, tsh A j +
        6 * (1 + R) * ∑ j ∈ Finset.range n, A j) / κ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [h1, div_le_iff₀ hκ]
    have h2 := tsh_sum A k (fun n hn => (hAp n hn).le) n hn
    have h3 := hSk n hn
    have h4 := hS0 n hn
    have h5 : ∑ j ∈ Finset.range n, A j ≤ (∑ j ∈ Finset.range k, A j) * (1 + R) := by
      nlinarith [mul_nonneg hR (hS0 k le_rfl)]
    have h6 : (∑ j ∈ Finset.range n, A j) * (1 + R) ≤ (∑ j ∈ Finset.range k, A j) * (1 + R) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  -- the local estimate
  have hloc : ∀ n < k, 0 ≤ L n → 0 < D n → (n = 0 ∨ L n / D n ≤ 4 * (s (n - 1) + 2) / x (n - 1)) →
      1 - e n ≤ η n * (1 - s n / κ) ∧ 0 < η n ∧ s n / κ ≤ 1 / 16 := by
    intro n hn hl hd hr
    have hsn := hs n hn
    have hAn := hAp n hn
    have hρ : 0 ≤ L n / D n := by positivity
    have hsA : s n ≤ A n := by simp only [hA]; linarith
    have key : s n * (1 + L n / D n) ≤ 8 * tsh A n + 5 * (1 + R) * A n := by
      cases n with
      | zero =>
        have h1 : s 0 * (1 + L 0 / D 0) ≤ A 0 * (1 + R) :=
          mul_le_mul hsA (by linarith) (by linarith) hAn.le
        have h2 : 0 ≤ (1 + R) * A 0 := by positivity
        simp only [tsh]; linarith
      | succ m =>
        have hr' : L (m + 1) / D (m + 1) ≤ 4 * (s m + 2) / x m := by
          rcases hr with h | h
          · omega
          · simpa using h
        have h1 := ts_ratio (A m) (A (m + 1)) (x m) (s (m + 1)) (s m + 2) (hAp m (by omega)) hAn
          (hx m (by omega)) hsA hsn (by simp only [hA]; linarith)
          (by have := hs m (by omega); linarith) (hex m hn)
        have h2 := mul_le_mul_of_nonneg_left hr' hsn
        have h3 : 0 ≤ R * A (m + 1) := by positivity
        simp only [tsh]; linarith
    have h1 := hη n hn hl hd
    have hAt : A n ≤ ∑ j ∈ Finset.range k, A j :=
      Finset.single_le_sum (f := A) (fun j hj => (hAp j (Finset.mem_range.1 hj)).le)
        (Finset.mem_range.2 hn)
    have hsk : s n / κ ≤ 1 / 128 := by
      rw [div_le_iff₀ hκ]
      have : ∑ j ∈ Finset.range k, A j ≤ (∑ j ∈ Finset.range k, A j) * (1 + R) := by
        nlinarith [mul_nonneg hR (hS0 k le_rfl)]
      linarith
    have hs0 : 0 ≤ s n / κ := by positivity
    have h2 : s n / κ * (1 + L n / D n) ≤ (8 * tsh A n + 5 * (1 + R) * A n) / κ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right key hκ.le
    set q := (8 * tsh A n + 5 * (1 + R) * A n) / κ with hq
    have h3 : q + s n / κ ≤ e n := by
      rw [hq, ← add_div]
      apply div_le_div_of_nonneg_right _ hκ.le
      have : 0 ≤ R * A n := by positivity
      linarith
    have h4 : e n ≤ 1 / 8 := by
      have h5 := hes k le_rfl
      have := Finset.single_le_sum (f := e) (fun j hj => hep j (Finset.mem_range.1 hj))
        (Finset.mem_range.2 hn)
      linarith
    have hq0 : 0 ≤ q := by
      have := htp n hn
      rw [hq]; positivity
    have hη1 : 1 - q ≤ η n := by linarith
    refine ⟨?_, by linarith, by linarith⟩
    have h6 : (1 - q) * (1 - s n / κ) ≤ η n * (1 - s n / κ) :=
      mul_le_mul_of_nonneg_right hη1 (by linarith)
    nlinarith [mul_nonneg hq0 hs0]
  have hmain : ∀ n ≤ k, 0 ≤ L n ∧ 0 < D n ∧
      (if n = 0 then 1 else 1 / 4) * ((∏ j ∈ Finset.range n, F j) *
        (1 - ∑ j ∈ Finset.range n, e j)) ≤ D n / D 0 ∧
      (0 < n → L n / D n ≤ 4 * (s (n - 1) + 2) / x (n - 1)) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨hL0, hD0, by simp [hD0.ne'], fun h => absurd h (lt_irrefl _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      obtain ⟨l1, l2, l3⟩ := hloc n (by omega) i1 i2 (by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inl h
        · exact Or.inr (i4 h))
      obtain ⟨p1, p2, p3, p4⟩ := hstep n (by omega) i1 i2 l3 l2
      refine ⟨p1, p2, ?_, fun _ => by simpa using p4⟩
      rw [Finset.prod_range_succ, Finset.sum_range_succ, if_neg (by omega)]
      have hE := hes n (by omega)
      have hE0 : 0 ≤ ∑ j ∈ Finset.range n, e j :=
        Finset.sum_nonneg (fun j hj => hep j (by have := Finset.mem_range.1 hj; omega))
      have hen := hep n (by omega)
      have hen1 : e n ≤ 1 / 8 := by
        have := hes (n + 1) hn
        rw [Finset.sum_range_succ] at this; linarith
      have hFn := hF n (by omega)
      have hPi : 0 ≤ ∏ j ∈ Finset.range n, F j :=
        Finset.prod_nonneg (fun j hj => hF j (by have := Finset.mem_range.1 hj; omega))
      set E := ∑ j ∈ Finset.range n, e j
      set Pw := ∏ j ∈ Finset.range n, F j
      have e1 : D (n + 1) / D 0 = (D n / D 0) * (D (n + 1) / D n) := by
        field_simp
      have p3' : (if n = 0 then (1:ℝ) / 4 else 1) * (F n * (1 - e n)) ≤ D (n + 1) / D n := by
        refine le_trans ?_ p3
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1 hFn)
        split_ifs <;> norm_num
      have h1 := mul_le_mul i3 p3'
        (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg hFn (by linarith))) (by positivity)
      rw [e1]
      refine le_trans ?_ h1
      have e2 : (if n = 0 then (1:ℝ) else 1 / 4) * (if n = 0 then (1:ℝ) / 4 else 1) = 1 / 4 := by
        split_ifs <;> norm_num
      have e3 : (if n = 0 then (1:ℝ) else 1 / 4) * (Pw * (1 - E)) *
          ((if n = 0 then (1:ℝ) / 4 else 1) * (F n * (1 - e n))) =
          1 / 4 * (Pw * F n * ((1 - E) * (1 - e n))) := by
        calc _ = ((if n = 0 then (1:ℝ) else 1 / 4) * (if n = 0 then (1:ℝ) / 4 else 1)) *
              (Pw * F n * ((1 - E) * (1 - e n))) := by ring
          _ = _ := by rw [e2]
      rw [e3]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hPi hFn)
      nlinarith [mul_nonneg hE0 hen]
  constructor
  · intro n hn
    obtain ⟨i1, i2, _, i4⟩ := hmain n hn.le
    exact (hloc n hn i1 i2 (by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inl h
        · exact Or.inr (i4 h))).2.1
  · intro n hn
    obtain ⟨i1, i2, i3, i4⟩ := hmain n hn
    refine ⟨i1, i2, le_trans ?_ i3, i4⟩
    apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> norm_num)
    apply mul_le_mul_of_nonneg_left _
      (Finset.prod_nonneg (fun j hj => hF j (by have := Finset.mem_range.1 hj; omega)))
    linarith [hes n hn]

lemma ts_bridge_const (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) (hη : 0 < etaGap κ hs ℓ D) (b : ℝ)
    (hb : 0 < b) (ℓ' : ℝ) (f f' : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (hf' : ∀ j, 0 ≤ f' j) :
    outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D ℓ' f =
      outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D ℓ' f' := by
  have hκ0 : 0 < κ := by linarith
  have hhκ : ∀ h ∈ hs, 0 ≤ h ∧ h < κ := by
    intro h hm
    have h1 : h ≤ hs.sum := List.single_le_sum hh h hm
    rw [div_le_iff₀ hκ0] at hsκ
    exact ⟨hh h hm, by linarith⟩
  have h3 := (lemma_3_3 κ ℓ D hs hκ hℓ hD hh hsκ hη).2.2.2
  have h2 := (lemma_3_2 κ ℓ D hs (by linarith) hℓ hD hhκ hη).2 b hb
  have e1 := (h2 f hf).2.1
  have e2 := (h2 f' hf').2.1
  rw [← e2, div_left_inj' hD.ne'] at e1
  unfold outExcess at e1 ⊢
  rw [h3 b f hf _ le_rfl, h3 b f' hf' _ le_rfl]
  linarith

theorem lemma_5_1 (κ β : ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4) (wl : List ℝ)
    (hwl : ∀ x ∈ wl, 0 ≤ x) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j)
    (T : Finset ℕ) (hT : T.Nonempty) (hmax : IsMaximizing (aBeta β) (cBeta β) wl.sum r h T)
    (R ℓ₁ D₁ : ℝ) (hR : 0 ≤ R) (hℓ₁ : 0 ≤ ℓ₁) (hD₁ : 0 < D₁) (hℓD : ℓ₁ / D₁ ≤ R)
    (h19 : cBeta β / κ * ∑ t ∈ T, (aBeta β + gapSum wl.sum h T t + 8) ≤ 1 / (128 * (R + 1))) :
    ∃ (ℓ D : ℕ → ℝ) (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      ℓ 1 = ℓ₁ ∧ D 1 = D₁ ∧
      (∀ i ∈ Finset.Icc 1 T.card, 0 < etaGap κ
          ((if i = 1 then wl else []) ++ gapList h (T.sort (· ≤ ·)) i) (ℓ i) (D i)) ∧
      Φ 1 = bridgePhi κ (wl ++ gapList h (T.sort (· ≤ ·)) 1) (ℓ 1) (D 1) ∧
      ℓ 2 = bridgeEll κ (wl ++ gapList h (T.sort (· ≤ ·)) 1) (ℓ 1) (D 1) ∧
      (∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        IsTransfer κ (Φ 1) (wl ++ gapList h (T.sort (· ≤ ·)) 1) (h (ckpt (T.sort (· ≤ ·)) 1))
            (ℓ 1) (D 1) (ℓ 2) f ∧
        outExcess κ (Φ 1) (wl ++ gapList h (T.sort (· ≤ ·)) 1) (h (ckpt (T.sort (· ≤ ·)) 1))
            (ℓ 1) (D 1) (ℓ 2) f = D 2) ∧
      (∀ i ∈ Finset.Icc 2 T.card,
        0 ≤ ℓ (i + 1) ∧ IsLocalComponent (Φ i) (ℓ i) ∧ IsFlatAbove (Φ i) (ℓ (i + 1)) ∧
        IsTransfer κ (Φ i) (gapList h (T.sort (· ≤ ·)) i) (h (ckpt (T.sort (· ≤ ·)) i))
            (ℓ i) (D i) (ℓ (i + 1)) (fun _ => 0) ∧
        outExcess κ (Φ i) (gapList h (T.sort (· ≤ ·)) i) (h (ckpt (T.sort (· ≤ ·)) i))
            (ℓ i) (D i) (ℓ (i + 1)) (fun _ => 0) = D (i + 1)) ∧
      score (aBeta β) (cBeta β) wl.sum h T / 8 ≤ D (T.card + 1) / D 1 ∧
      ℓ (T.card + 1) / D (T.card + 1) ≤ 4 := by
  classical
  have hκ0 : 0 < κ := by linarith
  have c1 : 1 ≤ cBeta β := by
    unfold cBeta
    have h1 : 1 ≤ Real.sqrt (1 + 2 * β) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  have ha : 8 ≤ aBeta β := by
    unfold aBeta
    have := Real.exp_pos ((Real.sqrt 2 * RBeta β - β) / β)
    linarith
  set a := aBeta β
  set c := cBeta β
  have hw : 0 ≤ wl.sum := List.sum_nonneg hwl
  have hk : 0 < T.card := Finset.card_pos.2 hT
  set g : ℕ → List ℝ := tsg wl h T with hg
  set b : ℕ → ℝ := fun n => h (tsn T n) with hbdef
  set s : ℕ → ℝ := fun n => (g n).sum with hsdef
  have hsg : ∀ n < T.card, s n = gapSum wl.sum h T (tsn T n) :=
    fun n hn => tsg_sum wl r h T hmax.1.1 n hn
  have htr : ∀ n < T.card, 1 ≤ tsn T n ∧ tsn T n ≤ r := fun n hn =>
    Finset.mem_Icc.1 (hmax.1.1 (tsn_mem T n hn))
  have hs0 : ∀ n < T.card, 0 ≤ s n := fun n hn => by
    rw [hsg n hn]; exact ts_gap_nonneg _ hw r h hh T _ (htr n hn).2
  have hb8 : ∀ n < T.card, 0 < b n - 8 := fun n hn => by
    have := hmax.1.2 _ (tsn_mem T n hn); simp only [hbdef]; linarith
  have hgl : ∀ n < T.card, ∀ x ∈ g n, 0 ≤ x := by
    intro n hn x hx
    rw [hg] at hx
    unfold tsg at hx
    rcases List.mem_append.1 hx with hx | hx
    · by_cases h0 : n = 0
      · rw [if_pos h0] at hx; exact hwl x hx
      · rw [if_neg h0] at hx; simp at hx
    · unfold gapList at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      rw [ts_ckpt, List.mem_range'_1] at hj
      have := (htr n hn).2
      exact hh j (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hSum : ∑ j ∈ Finset.range T.card, (a + s j + 8) =
      ∑ t ∈ T, (a + gapSum wl.sum h T t + 8) := by
    rw [← tsn_sum T (fun t => a + gapSum wl.sum h T t + 8)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsg j (Finset.mem_range.1 hj)]
  rw [← hSum] at h19
  have hSpos : 0 ≤ ∑ j ∈ Finset.range T.card, (a + s j + 8) :=
    Finset.sum_nonneg (fun j hj => by have := hs0 j (Finset.mem_range.1 hj); linarith)
  have hsum : (1 + R) * ∑ j ∈ Finset.range T.card, (a + s j + 8) ≤ κ / 128 := by
    set S := ∑ j ∈ Finset.range T.card, (a + s j + 8)
    have h1 : S ≤ c * S := by nlinarith
    have h2 : c / κ * S = c * S / κ := by ring
    rw [h2, div_le_div_iff₀ hκ0 (by positivity)] at h19
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ R + 1 by linarith)]
  have hsmall : ∀ n < T.card, s n / κ ≤ 1 / 16 := by
    intro n hn
    have h1 : a + s n + 8 ≤ ∑ j ∈ Finset.range T.card, (a + s j + 8) :=
      Finset.single_le_sum (f := fun j => a + s j + 8)
        (fun j hj => by have := hs0 j (Finset.mem_range.1 hj); change 0 ≤ a + s j + 8; linarith)
        (Finset.mem_range.2 hn)
    have h2 : 0 ≤ R * ∑ j ∈ Finset.range T.card, (a + s j + 8) := mul_nonneg hR hSpos
    rw [div_le_iff₀ hκ0]
    linarith
  -- the bending components
  have hex : ∀ (n : ℕ) (p : ℝ × ℝ), ∃ q : (EuclideanSpace ℝ (Fin 2) → ℝ) × ℝ,
      n < T.card → 0 ≤ p.1 → 0 < p.2 → 0 < etaGap κ (g n) p.1 p.2 →
        0 ≤ q.2 ∧ IsLocalComponent q.1 p.1 ∧ IsFlatAbove q.1 q.2 ∧
        IsTransfer κ q.1 (g n) (b n) p.1 p.2 q.2 (fun _ => 0) ∧
        (b n - 8) / (c * (a + s n + 8)) * etaGap κ (g n) p.1 p.2 * (1 - s n / κ) ≤
          outExcess κ q.1 (g n) (b n) p.1 p.2 q.2 (fun _ => 0) / p.2 ∧
        q.2 / outExcess κ q.1 (g n) (b n) p.1 p.2 q.2 (fun _ => 0) ≤ 4 * (s n + 2) / (b n - 8) := by
    intro n p
    by_cases hc : n < T.card ∧ 0 ≤ p.1 ∧ 0 < p.2 ∧ 0 < etaGap κ (g n) p.1 p.2
    · obtain ⟨h1, h2, h3, h4⟩ := hc
      obtain ⟨Φ, ℓ', q1, q2, q3, q4⟩ := lemma_3_1 κ β p.1 p.2 (g n) hκ hβ0 hβ h2 h3 (hgl n h1)
        (hsmall n h1) h4
      obtain ⟨q5, q6, q7⟩ := q4 (b n) (by have := hb8 n h1; linarith)
      exact ⟨(Φ, ℓ'), fun _ _ _ _ => ⟨q1, q2, q3, q5, q6, q7⟩⟩
    · exact ⟨(fun _ => 0, 0), fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc⟩
  choose S hS using hex
  let st : ℕ → ℝ × ℝ := fun n => Nat.rec (ℓ₁, D₁) (fun n p => if n = 0 then
      (bridgeEll κ (g 0) p.1 p.2, outExcess κ (bridgePhi κ (g 0) p.1 p.2) (g 0) (b 0) p.1 p.2
        (bridgeEll κ (g 0) p.1 p.2) (fun _ => 0))
    else ((S n p).2, outExcess κ (S n p).1 (g n) (b n) p.1 p.2 (S n p).2 (fun _ => 0))) n
  have st0 : st 0 = (ℓ₁, D₁) := rfl
  have st1 : st 1 = (bridgeEll κ (g 0) ℓ₁ D₁, outExcess κ (bridgePhi κ (g 0) ℓ₁ D₁) (g 0) (b 0)
      ℓ₁ D₁ (bridgeEll κ (g 0) ℓ₁ D₁) (fun _ => 0)) := rfl
  have stS : ∀ n, n ≠ 0 → st (n + 1) = ((S n (st n)).2, outExcess κ (S n (st n)).1 (g n) (b n)
      (st n).1 (st n).2 (S n (st n)).2 (fun _ => 0)) := fun n hn => if_neg hn
  clear_value st
  have hb0 := hb8 0 hk
  have hs00 := hs0 0 hk
  have hexch : ∀ n, n + 1 < T.card → (a + s n + 8) * (a + s (n + 1) + 8) ≤
      (b n - 8) * ((b n - 8) + (a + s n + 8) + (a + s (n + 1) + 8)) := by
    intro n hn
    rw [hsg n (by omega), hsg (n + 1) hn]
    refine ts_exch a c _ (by linarith) c1 hw r h hh T hmax _ _ (tsn_mem T n (by omega))
      (tsn_mem T (n + 1) hn) (tsn_lt T _ _ (by omega) hn) ?_
    intro x hx hxu
    obtain ⟨m, hm, rfl⟩ := tsn_ex T x hx
    have := tsn_le T m (n + 1) hm hxu hn
    rcases Nat.lt_succ_iff_lt_or_eq.1 this with h4 | h4
    · exact (tsn_lt T m n h4 (by omega)).le
    · subst h4; exact le_rfl
  obtain ⟨cη, cm⟩ := ts_core T.card κ R a hκ0 hR (by linarith) s (fun n => b n - 8)
    (fun n => (b n - 8) / (c * (a + s n + 8)))
    (fun n => etaGap κ (g n) (st n).1 (st n).2) (fun n => (st n).1) (fun n => (st n).2) hs0 hb8
    (fun n hn => by have := hs0 n hn; have := (hb8 n hn).le; positivity)
    (by simp only [st0]; exact hℓ₁) (by simp only [st0]; exact hD₁) (by simp only [st0]; exact hℓD)
    (by
      intro n hn hL hD
      try simp only at hL hD ⊢
      obtain ⟨x0, x1, x2⟩ := sr_chi_bounds κ hκ0 (g n) (by
        intro x hx
        have h1 : x ≤ (g n).sum := List.single_le_sum (hgl n hn) x hx
        have h2 := hsmall n hn
        rw [div_le_iff₀ hκ0] at h2
        exact ⟨hgl n hn x hx, by simp only [hsdef] at h2; linarith⟩)
      have hρ : 0 ≤ (st n).1 / (st n).2 := by positivity
      unfold etaGap
      have x3 : 1 - chiGap κ (g n) ≤ s n / κ := by simp only [hsdef]; linarith
      have := mul_le_mul_of_nonneg_right x3 (show 0 ≤ 1 + (st n).1 / (st n).2 by linarith)
      have e : (1 - chiGap κ (g n)) * (st n).1 / (st n).2 =
        (1 - chiGap κ (g n)) * ((st n).1 / (st n).2) := by ring
      rw [e]; linarith)
    (by
      intro n hn hL hD hsn hη
      try simp only at hL hD hη ⊢
      by_cases h0 : n = 0
      · subst h0
        rw [st0] at hη ⊢
        simp only at hη
        rw [zero_add, st1, if_pos rfl]
        simp only
        obtain ⟨_, _, q3, _⟩ := lemma_3_3 κ ℓ₁ D₁ (g 0) hκ hℓ₁ hD₁ (hgl 0 hk) (hsmall 0 hk) hη
        obtain ⟨q4, q5, q6⟩ := q3 (b 0) (by linarith) (fun _ => 0) (fun _ => le_rfl)
        refine ⟨by unfold bridgeEll; positivity, q4.2, le_trans ?_ q5, q6.trans ?_⟩
        · have x1 : (b 0 - 8) / (c * (a + s 0 + 8)) ≤ (b 0 - 4) / (s 0 + 2) := by
            apply div_le_div₀ (by linarith) (by linarith) (by linarith)
            nlinarith
          have x2 : etaGap κ (g 0) ℓ₁ D₁ * (1 - s 0 / κ) ≤ etaGap κ (g 0) ℓ₁ D₁ := by
            have : 0 ≤ s 0 / κ := by positivity
            nlinarith
          have x3 : 0 ≤ (b 0 - 4) / (s 0 + 2) := div_nonneg (by linarith) (by linarith)
          have x4 := mul_le_mul x1 x2 (mul_nonneg hη.le (by linarith)) x3
          have x5 : 1 / 4 * etaGap κ (g 0) ℓ₁ D₁ * ((b 0 - 4) / ((g 0).sum + 2)) =
            1 / 4 * ((b 0 - 4) / (s 0 + 2) * etaGap κ (g 0) ℓ₁ D₁) := by
            simp only [hsdef]; ring
          rw [x5]
          exact mul_le_mul_of_nonneg_left x4 (by norm_num)
        · change 2 * (s 0 + 2) / (b 0 - 4) ≤ _
          exact div_le_div₀ (by linarith) (by linarith) hb0 (by linarith)
      · rw [if_neg h0, stS n h0]
        obtain ⟨q1, _, _, q4, q5, q6⟩ := hS n (st n) hn hL hD hη
        refine ⟨q1, q4.2, ?_, q6⟩
        rw [one_mul, ← mul_assoc]
        exact q5)
    hexch hsum
  have g0 : g 0 = wl ++ gapList h (T.sort (· ≤ ·)) 1 := by
    simp only [hg, tsg, if_true, zero_add]
  have gn : ∀ n, n ≠ 0 → g n = gapList h (T.sort (· ≤ ·)) (n + 1) := by
    intro n hn
    simp only [hg, tsg, if_neg hn, List.nil_append]
  have hη0 := cη 0 hk
  simp only [st0] at hη0
  refine ⟨fun i => (st (i - 1)).1, fun i => (st (i - 1)).2,
    fun i => if i = 1 then bridgePhi κ (g 0) ℓ₁ D₁ else (S (i - 1) (st (i - 1))).1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.sub_self, st0]
  · simp only [Nat.sub_self, st0]
  · intro i hi
    obtain ⟨i1, i2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have := cη n (by omega)
    simp only [Nat.add_sub_cancel]
    have e : (if n + 1 = 1 then wl else []) ++ gapList h (T.sort (· ≤ ·)) (n + 1) = g n := by
      simp only [hg, tsg, Nat.add_eq_right]
    rw [e]; exact this
  · simp only [Nat.sub_self, st0, if_true, g0]
  · simp only [Nat.sub_self, st0, Nat.add_one_sub_one, st1, g0]
  · intro f hf
    have e2 : (2:ℕ) - 1 = 1 := rfl
    simp only [Nat.sub_self, st0, if_true, e2, st1]
    rw [← g0]
    have e3 : h (ckpt (T.sort (· ≤ ·)) 1) = b 0 := by rw [← zero_add 1, ts_ckpt]
    rw [e3]
    obtain ⟨_, _, q3, _⟩ := lemma_3_3 κ ℓ₁ D₁ (g 0) hκ hℓ₁ hD₁ (hgl 0 hk) (hsmall 0 hk) hη0
    refine ⟨(q3 (b 0) (by linarith) f hf).1, ?_⟩
    exact ts_bridge_const κ ℓ₁ D₁ (g 0) hκ hℓ₁ hD₁ (hgl 0 hk) (hsmall 0 hk) hη0 (b 0) (by linarith)
      _ f _ hf (fun _ => le_rfl)
  · intro i hi
    obtain ⟨i1, i2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hn0 : n ≠ 0 := by omega
    have hn1 : n + 1 ≠ 1 := by omega
    obtain ⟨m1, m2, _, _⟩ := cm n (by omega)
    obtain ⟨q1, q2, q3, q4, _, _⟩ := hS n (st n) (by omega) m1 m2 (cη n (by omega))
    simp only [Nat.add_sub_cancel, if_neg hn1]
    rw [ts_ckpt, ← gn n hn0, stS n hn0]
    exact ⟨q1, q2, q3, q4, rfl⟩
  · obtain ⟨_, _, m3, _⟩ := cm T.card le_rfl
    rw [if_neg hk.ne'] at m3
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    refine le_trans ?_ m3
    have e : score a c wl.sum h T =
        ∏ j ∈ Finset.range T.card, (b j - 8) / (c * (a + s j + 8)) := by
      unfold score
      rw [← tsn_prod T (fun t => (h t - 8) / (c * (a + gapSum wl.sum h T t + 8)))]
      apply Finset.prod_congr rfl
      intro j hj
      rw [hsg j (Finset.mem_range.1 hj)]
    rw [e]
    have : 0 ≤ ∏ j ∈ Finset.range T.card, (b j - 8) / (c * (a + s j + 8)) := by
      apply Finset.prod_nonneg
      intro j hj
      have h1 := hs0 j (Finset.mem_range.1 hj)
      have h2 := (hb8 j (Finset.mem_range.1 hj)).le
      positivity
    linarith
  · obtain ⟨_, _, _, m4⟩ := cm T.card le_rfl
    simp only [Nat.add_sub_cancel]
    refine (m4 hk).trans ?_
    have hn : T.card - 1 < T.card := by omega
    have hb' := hb8 _ hn
    have hs' := hs0 _ hn
    have hl := ts_exch_last a c _ (by linarith) (by linarith) hw r h hh T hmax _
      (tsn_mem T _ hn) (by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := tsn_ex T x hx
        rcases Nat.lt_or_ge m (T.card - 1) with h4 | h4
        · exact (tsn_lt T m _ h4 hn).le
        · have : m = T.card - 1 := by omega
          rw [this])
    rw [← hsg _ hn] at hl
    rw [div_le_iff₀ hb']
    change _ ≤ b (T.card - 1) - 8 at hl
    have : a + s (T.card - 1) + 8 ≤ c * (a + s (T.card - 1) + 8) := by nlinarith
    linarith

end P_lemma_5_1

namespace P_proposition_5_3
open P_lemma_3_2 (lemma_3_2)
open P_lemma_3_3 (lemma_3_3)
open P_lemma_4_1 (lemma_4_1)
open P_lemma_4_2 (lemma_4_2)
open P_lemma_5_1 (lemma_5_1)
open scoped InnerProductSpace

open SilverRateSC

lemma sr_chi_nil (κ : ℝ) : chiGap κ [] = 1 := by simp [chiGap]

lemma sr_chi_cons (κ h : ℝ) (hs : List ℝ) : chiGap κ (h :: hs) = (1 - h / κ) * chiGap κ hs := by
  simp [chiGap]

lemma sr_chi_append (κ : ℝ) (l₁ l₂ : List ℝ) :
    chiGap κ (l₁ ++ l₂) = chiGap κ l₁ * chiGap κ l₂ := by
  simp [chiGap]

lemma sr_chi_take_succ (κ : ℝ) (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    chiGap κ (hs.take (j + 1)) = chiGap κ (hs.take j) * (1 - hs.getD j 0 / κ) := by
  rw [List.take_add_one, sr_chi_append]
  simp [chiGap, hj]

lemma sr_chi_bounds (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) :
    0 < chiGap κ hs ∧ chiGap κ hs ≤ 1 ∧ 1 - hs.sum / κ ≤ chiGap κ hs := by
  induction hs with
  | nil => simp [chiGap]
  | cons h hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, b⟩ := hh h List.mem_cons_self
    have c1 : 0 ≤ h / κ := div_nonneg a hκ.le
    have c2 : h / κ < 1 := (div_lt_one hκ).2 b
    rw [sr_chi_cons]
    refine ⟨mul_pos (by linarith) i1, by nlinarith, ?_⟩
    rw [List.sum_cons, add_div]
    nlinarith

lemma sr_chi_take (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (j : ℕ) :
    chiGap κ hs ≤ chiGap κ (hs.take j) ∧ chiGap κ (hs.take j) ≤ 1 := by
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ hκ (hs.take j) (fun x hx => hh x (List.mem_of_mem_take hx))
  obtain ⟨b1, b2, _⟩ := sr_chi_bounds κ hκ (hs.drop j) (fun x hx => hh x (List.mem_of_mem_drop hx))
  refine ⟨?_, a2⟩
  have := sr_chi_append κ (hs.take j) (hs.drop j)
  rw [List.take_append_drop] at this
  rw [this]; nlinarith

lemma sr_getD_lt (hs : List ℝ) (b : ℝ) (j : ℕ) (hj : j < hs.length) :
    (hs ++ [b]).getD j 0 = hs.getD j 0 := by
  rw [List.getD_append _ _ _ _ hj]

lemma sr_getD_last (hs : List ℝ) (b : ℝ) : (hs ++ [b]).getD hs.length 0 = b := by
  simp

lemma sr_step0 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 0 = (1 - h / κ) * z 0 - (1 - 1 / κ) * h / 2 * gradient Φ z 0 + h * f := by
  simp [localStep]

lemma sr_step1 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 1 = (1 - h / κ) * z 1 - (1 - 1 / κ) * h / 2 * gradient Φ z 1 := by
  simp [localStep]

/-! ### Global assembly of the local components -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def gX (Φ : ℕ → E2 → ℝ) (K : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < K then gradient (Φ k) !₂[x k, x (k + 1)] 0 else 0

noncomputable def gY (Φ : ℕ → E2 → ℝ) (K : ℕ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if k < K then gradient (Φ k) !₂[x k, x (k + 1)] 1 else 0

lemma gYs (Φ : ℕ → E2 → ℝ) (K : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    gY Φ K x (k + 1) = if k < K then gradient (Φ k) !₂[x k, x (k + 1)] 1 else 0 := rfl

noncomputable def gStep (κ : ℝ) (Φ : ℕ → E2 → ℝ) (K : ℕ) (h : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - h / κ) * x k - (1 - 1 / κ) * h / 2 * (gX Φ K x k + gY Φ K x k)

noncomputable def gTr (κ : ℝ) (Φ : ℕ → E2 → ℝ) (K : ℕ) (H : List ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | j + 1 => gStep κ Φ K (H.getD j 0) (gTr κ Φ K H j)

def GC (Φ : E2 → ℝ) : Prop :=
  (∀ z, 0 ≤ Φ z) ∧ KatyushaNs.IsConvexLSmooth 1 Φ ∧ (∀ z, gradient Φ z 1 ≤ 0) ∧ Φ !₂[0, 0] = 0

/-- the schedule `H` is consumed by a chain of components ending with the pair `(ℓ, D)` -/
def Good (κ : ℝ) (H : List ℝ) (ℓ D : ℝ) (fl : Prop) : Prop :=
  ∃ (K : ℕ) (Φ : ℕ → E2 → ℝ), (∀ i < K, GC (Φ i)) ∧ gTr κ Φ K H H.length K = ℓ + D ∧
    (∀ j ≤ H.length, ∀ k, K < k → gTr κ Φ K H j k = 0) ∧
    (∀ j < H.length, gTr κ Φ K H j K ≤ ℓ) ∧
    (fl → K = 0 ∨ (0 < K ∧ IsFlatAbove (Φ (K - 1)) ℓ))

lemma good_nil (κ : ℝ) : Good κ [] 0 1 True := by
  refine ⟨0, fun _ _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i), by simp [gTr], ?_, ?_,
    fun _ => Or.inl rfl⟩
  · intro j hj k hk
    have : j = 0 := by simpa using hj
    subst this
    simp only [gTr]
    rw [if_neg (by omega)]
  · intro j hj; simp at hj

lemma gl_zero (Φ : E2 → ℝ) (h0 : ∀ z, 0 ≤ Φ z) (z : E2) (hz : Φ z = 0) : gradient Φ z = 0 := by
  have hm : IsLocalMin Φ z := Filter.Eventually.of_forall (fun y => by rw [hz]; exact h0 y)
  unfold gradient
  rw [hm.fderiv_eq_zero, map_zero]

lemma gY_nonpos {Φ : ℕ → E2 → ℝ} {K : ℕ} (h : ∀ i < K, GC (Φ i)) (x : ℕ → ℝ) (k : ℕ) :
    gY Φ K x k ≤ 0 := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [gYs]
    split_ifs with h1
    · exact (h k h1).2.2.1 _
    · exact le_rfl

lemma gStep_upd (κ : ℝ) (Φs : ℕ → E2 → ℝ) (K : ℕ) (Φ : E2 → ℝ) (x : ℕ → ℝ) (h : ℝ)
    (hz : gradient Φ !₂[x K, x (K + 1)] = 0) :
    gStep κ (Function.update Φs K Φ) (K + 1) h x = gStep κ Φs K h x := by
  funext k
  have e1 : gX (Function.update Φs K Φ) (K + 1) x k = gX Φs K x k := by
    unfold gX
    rcases lt_trichotomy k K with h1 | h1 | h1
    · rw [if_pos (by omega), if_pos h1, Function.update_of_ne (by omega)]
    · subst h1
      rw [if_pos (by omega), if_neg (by omega), Function.update_self, hz]; rfl
    · rw [if_neg (by omega), if_neg (by omega)]
  have e2 : gY (Function.update Φs K Φ) (K + 1) x k = gY Φs K x k := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [gYs, gYs]
      rcases lt_trichotomy k K with h1 | h1 | h1
      · rw [if_pos (by omega), if_pos h1, Function.update_of_ne (by omega)]
      · subst h1
        rw [if_pos (by omega), if_neg (by omega), Function.update_self, hz]; rfl
      · rw [if_neg (by omega), if_neg (by omega)]
  unfold gStep
  rw [e1, e2]

lemma gl_getD_l (H G : List ℝ) (j : ℕ) (hj : j < H.length) : (H ++ G).getD j 0 = H.getD j 0 :=
  List.getD_append _ _ _ _ hj

lemma gl_getD_r (H G : List ℝ) (i : ℕ) : (H ++ G).getD (H.length + i) 0 = G.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

lemma good_snoc {κ : ℝ} {H : List ℝ} {ℓ D : ℝ} {fl : Prop} (hκ : 1 ≤ κ) (hG : Good κ H ℓ D fl)
    (hℓ : 0 ≤ ℓ) (Φ : E2 → ℝ) (g : List ℝ) (b ℓ' D' : ℝ) (fl' : Prop)
    (hC : IsLocalComponent Φ ℓ) (hℓ' : 0 ≤ ℓ') (hfl : fl' → IsFlatAbove Φ ℓ')
    (hT : (∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → IsTransfer κ Φ g b ℓ D ℓ' f ∧
        outExcess κ Φ g b ℓ D ℓ' f = D') ∨
      (fl ∧ IsTransfer κ Φ g b ℓ D ℓ' (fun _ => 0) ∧ outExcess κ Φ g b ℓ D ℓ' (fun _ => 0) = D')) :
    Good κ (H ++ (g ++ [b])) ℓ' D' fl' := by
  obtain ⟨K, Φs, h1, h2, h3, h4, h5⟩ := hG
  have hκ0 : 0 < κ := by linarith
  have hθ : 0 ≤ (1 - 1 / κ) / 2 := by
    have : 1 / κ ≤ 1 := by rw [div_le_one hκ0]; exact hκ
    linarith
  obtain ⟨c1, c2, c3, c4⟩ := hC
  set Ψ := Function.update Φs K Φ with hΨ
  have hΨK : Ψ K = Φ := Function.update_self _ _ _
  have hΨn : ∀ i, i ≠ K → Ψ i = Φs i := fun i hi => Function.update_of_ne hi _ _
  have hGC : ∀ i < K + 1, GC (Ψ i) := by
    intro i hi
    by_cases h : i = K
    · rw [h, hΨK]; exact ⟨c1, c2, c3, c4 0 0 hℓ le_rfl⟩
    · rw [hΨn i h]; exact h1 i (by omega)
  set G := g ++ [b] with hGdef
  have hGl : G.length = g.length + 1 := by simp [hGdef]
  have key2 : ∀ j ≤ H.length, gTr κ Ψ (K + 1) (H ++ G) j = gTr κ Φs K H j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [gTr]
      rw [ih (by omega), gl_getD_l H G j (by omega)]
      apply gStep_upd
      rw [h3 j (by omega) (K + 1) (by omega)]
      exact gl_zero Φ c1 _ (c4 _ _ (h4 j (by omega)) le_rfl)
  set y : ℕ → ℕ → ℝ := fun i => gTr κ Ψ (K + 1) (H ++ G) (H.length + i) with hy
  have hy0 : y 0 = gTr κ Φs K H H.length := key2 _ le_rfl
  have hyS : ∀ i, y (i + 1) = gStep κ Ψ (K + 1) (G.getD i 0) (y i) := by
    intro i
    change gTr κ Ψ (K + 1) (H ++ G) (H.length + i + 1) = _
    simp only [gTr]
    rw [gl_getD_r]
  obtain ⟨f, hf1, hf2, hf3⟩ : ∃ f : ℕ → ℝ, IsTransfer κ Φ g b ℓ D ℓ' f ∧
      outExcess κ Φ g b ℓ D ℓ' f = D' ∧ ∀ i ≤ g.length,
        y i K = localIter κ Φ G f !₂[ℓ + D, 0] i 0 →
        -((1 - 1 / κ) / 2 * gY Ψ (K + 1) (y i) K) = f (i + 1) := by
    rcases hT with hT | ⟨hfl0, hT1, hT2⟩
    · set f : ℕ → ℝ := fun i => -((1 - 1 / κ) / 2 * gY Ψ (K + 1) (y (i - 1)) K) with hf
      have := hT f (fun j => by
        have := mul_nonneg hθ (neg_nonneg.2 (gY_nonpos hGC (y (j - 1)) K))
        simp only [hf]; linarith)
      exact ⟨f, this.1, this.2, fun i _ _ => rfl⟩
    · refine ⟨fun _ => 0, hT1, hT2, fun i hi hyi => ?_⟩
      have hge := (hT1.1 i hi).1
      rw [← hyi] at hge
      have : gY Ψ (K + 1) (y i) K = 0 := by
        rcases h5 hfl0 with h | ⟨h, h'⟩
        · subst h; rfl
        · obtain ⟨K1, rfl⟩ : ∃ K1, K = K1 + 1 := ⟨K - 1, by omega⟩
          rw [gYs, if_pos (by omega), hΨn K1 (by omega)]
          exact h' _ _ hge
      rw [this]; ring
  set L := localIter κ Φ G f !₂[ℓ + D, 0] with hL
  have claim : ∀ i ≤ g.length + 1, y i K = L i 0 ∧ y i (K + 1) = L i 1 ∧
      ∀ k, K + 1 < k → y i k = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hy0]
      refine ⟨by rw [h2]; rfl, by rw [h3 _ le_rfl _ (by omega)]; rfl,
        fun k hk => h3 _ le_rfl _ (by omega)⟩
    | succ i ih =>
      intro hi
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have hfi := hf3 i (by omega) i1
      have eL : L i = !₂[y i K, y i (K + 1)] := by
        ext t; fin_cases t
        · simpa using i1.symm
        · simpa using i2.symm
      have eS : L (i + 1) = localStep κ Φ (G.getD i 0) (f (i + 1)) (L i) := rfl
      rw [hyS, eS, sr_step0, sr_step1, ← i1, ← i2, eL]
      refine ⟨?_, ?_, ?_⟩
      · unfold gStep
        have : gX Ψ (K + 1) (y i) K = gradient Φ !₂[y i K, y i (K + 1)] 0 := by
          unfold gX; rw [if_pos (by omega), hΨK]
        rw [this, ← hfi]; ring
      · unfold gStep
        have e1 : gX Ψ (K + 1) (y i) (K + 1) = 0 := by unfold gX; rw [if_neg (by omega)]
        have e2 : gY Ψ (K + 1) (y i) (K + 1) = gradient Φ !₂[y i K, y i (K + 1)] 1 := by
          rw [gYs, if_pos (by omega), hΨK]
        rw [e1, e2, zero_add]
      · intro k hk
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        unfold gStep gX
        rw [gYs, if_neg (by omega), if_neg (by omega), i3 _ hk]; ring
  refine ⟨K + 1, Ψ, hGC, ?_, ?_, ?_, fun h => Or.inr ⟨by omega, ?_⟩⟩
  · rw [List.length_append, hGl]
    change y (g.length + 1) (K + 1) = _
    rw [(claim _ le_rfl).2.1, ← hf2]
    unfold outExcess
    ring
  · intro j hj k hk
    rw [List.length_append, hGl] at hj
    rcases le_total j H.length with h | h
    · rw [key2 j h]; exact h3 j h k (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (claim i (by omega)).2.2 k hk
  · intro j hj
    rw [List.length_append, hGl] at hj
    rcases le_total j H.length with h | h
    · rw [key2 j h, h3 j h _ (by omega)]; exact hℓ'
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      change y i (K + 1) ≤ _
      rw [(claim i (by omega)).2.1]
      exact (hf1.1 i (by omega)).2.2
  · rw [Nat.add_sub_cancel, hΨK]; exact hfl h

/-! ### The global function -/

def hat {K : ℕ} (x : EuclideanSpace ℝ (Fin (K + 1))) (k : ℕ) : ℝ :=
  if h : k < K + 1 then x ⟨k, h⟩ else 0

lemma hat_fin {K : ℕ} (x : EuclideanSpace ℝ (Fin (K + 1))) (k : Fin (K + 1)) :
    hat x (k : ℕ) = x k := by
  unfold hat; rw [dif_pos k.2]

lemma hat_sub {K : ℕ} (x y : EuclideanSpace ℝ (Fin (K + 1))) (k : ℕ) :
    hat (x - y) k = hat x k - hat y k := by
  unfold hat; split_ifs <;> simp

lemma hat_inner {K : ℕ} (x y : EuclideanSpace ℝ (Fin (K + 1))) :
    ⟪x, y⟫_ℝ = ∑ k ∈ Finset.range (K + 1), hat x k * hat y k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => hat x k * hat y k) (K + 1), PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [hat_fin, hat_fin]
  simp [mul_comm]

lemma hat_nsq {K : ℕ} (x : EuclideanSpace ℝ (Fin (K + 1))) :
    ‖x‖ ^ 2 = ∑ k ∈ Finset.range (K + 1), hat x k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hat_inner]
  exact Finset.sum_congr rfl (fun _ _ => (sq _).symm)

noncomputable def gS (Φ : ℕ → E2 → ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin (K + 1))) :
    EuclideanSpace ℝ (Fin (K + 1)) :=
  WithLp.toLp 2 (fun k : Fin (K + 1) => gX Φ K (hat x) k + gY Φ K (hat x) k)

lemma hat_gS (Φ : ℕ → E2 → ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin (K + 1))) (k : ℕ) :
    hat (gS Φ K x) k = gX Φ K (hat x) k + gY Φ K (hat x) k := by
  unfold hat
  split_ifs with h
  · rfl
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold gX
    rw [gYs, if_neg (by omega), if_neg (by omega), add_zero]

noncomputable def gG (κ : ℝ) (Φ : ℕ → E2 → ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin (K + 1))) :
    EuclideanSpace ℝ (Fin (K + 1)) := (1 / κ) • x + ((1 - 1 / κ) / 2) • gS Φ K x

noncomputable def gF (κ : ℝ) (Φ : ℕ → E2 → ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin (K + 1))) : ℝ :=
  ‖x‖ ^ 2 / (2 * κ) + (1 - 1 / κ) / 2 *
    ∑ i ∈ Finset.range K, Φ i !₂[hat x i, hat x (i + 1)]

lemma gl_sum (Φ : ℕ → E2 → ℝ) (K : ℕ) (x v : ℕ → ℝ) :
    ∑ k ∈ Finset.range (K + 1), (gX Φ K x k + gY Φ K x k) * v k =
      ∑ i ∈ Finset.range K, (gradient (Φ i) !₂[x i, x (i + 1)] 0 * v i +
        gradient (Φ i) !₂[x i, x (i + 1)] 1 * v (i + 1)) := by
  have e1 : ∑ k ∈ Finset.range (K + 1), gX Φ K x k * v k =
      ∑ i ∈ Finset.range K, gradient (Φ i) !₂[x i, x (i + 1)] 0 * v i := by
    rw [Finset.sum_range_succ]
    have : gX Φ K x K = 0 := by unfold gX; rw [if_neg (lt_irrefl _)]
    rw [this, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    unfold gX; rw [if_pos (Finset.mem_range.1 hi)]
  have e2 : ∑ k ∈ Finset.range (K + 1), gY Φ K x k * v k =
      ∑ i ∈ Finset.range K, gradient (Φ i) !₂[x i, x (i + 1)] 1 * v (i + 1) := by
    rw [Finset.sum_range_succ']
    have : gY Φ K x 0 = 0 := rfl
    rw [this, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [gYs, if_pos (Finset.mem_range.1 hi)]
  rw [Finset.sum_add_distrib, ← e1, ← e2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- gradient inequality for a differentiable convex function -/
lemma gl_cvx {Φ : E2 → ℝ} (hc : ConvexOn ℝ Set.univ Φ) (hd : Differentiable ℝ Φ) (u w : E2) :
    Φ u + ⟪gradient Φ u, w - u⟫_ℝ ≤ Φ w := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u + t • (w - u)) (w - u) t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const (w - u)).const_add u
  have hg : ConvexOn ℝ Set.univ (fun t : ℝ => Φ (u + t • (w - u))) := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb hab
    have := hc.2 (Set.mem_univ (u + s • (w - u))) (Set.mem_univ (u + t • (w - u))) ha hb hab
    have e : a • (u + s • (w - u)) + b • (u + t • (w - u)) =
        u + (a • s + b • t) • (w - u) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [smul_eq_mul]
      module
    rw [e] at this
    exact this
  have h0 : HasDerivAt (fun t : ℝ => Φ (u + t • (w - u))) (⟪gradient Φ u, w - u⟫_ℝ) 0 := by
    have h1 : HasGradientAt Φ (gradient Φ u) (u + (0:ℝ) • (w - u)) := by
      rw [zero_smul, add_zero]; exact (hd u).hasGradientAt
    have h2 := h1.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hline 0)
    exact h2.congr_deriv (by simp)
  have h1 := hg.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos h0
  rw [slope_def_field] at h1
  simp only [sub_zero, div_one, one_smul, zero_smul, add_zero, add_sub_cancel] at h1
  linarith

lemma gl_grad {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h1 : ∀ x y, F x + ⟪P x, y - x⟫_ℝ ≤ F y) (h2 : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin d)) : HasGradientAt F (P x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds x hc] with y hy
  have hy' : ‖y - x‖ < c := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have a1 := h1 x y
  have a2 := h1 y x
  have a3 : ⟪P y, x - y⟫_ℝ = - ⟪P x, y - x⟫_ℝ - ⟪P y - P x, y - x⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right]; ring
  have a4 : ⟪P y - P x, y - x⟫_ℝ ≤ ‖y - x‖ * ‖y - x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h2 y x) (norm_nonneg _))
  have a5 := norm_nonneg (y - x)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

lemma gl_in2 (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [real_inner_comm]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

lemma gl_nsq2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, gl_in2]; ring

lemma gF_strong {κ : ℝ} (hκ : 1 ≤ κ) {Φ : ℕ → E2 → ℝ} {K : ℕ} (hΦ : ∀ i < K, GC (Φ i))
    (x y : EuclideanSpace ℝ (Fin (K + 1))) :
    gF κ Φ K x + ⟪gG κ Φ K x, y - x⟫_ℝ + κ⁻¹ / 2 * ‖y - x‖ ^ 2 ≤ gF κ Φ K y := by
  have hκ0 : 0 < κ := by linarith
  have hθ : 0 ≤ (1 - 1 / κ) / 2 := by
    have : 1 / κ ≤ 1 := by rw [div_le_one hκ0]; exact hκ
    linarith
  have e1 : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [← norm_add_sq_real]; congr 2; abel
  have e2 : ⟪gS Φ K x, y - x⟫_ℝ = ∑ i ∈ Finset.range K,
      ⟪gradient (Φ i) !₂[hat x i, hat x (i + 1)],
        !₂[hat y i, hat y (i + 1)] - !₂[hat x i, hat x (i + 1)]⟫_ℝ := by
    rw [hat_inner]
    simp only [hat_gS]
    rw [gl_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [gl_in2, hat_sub, hat_sub]
    simp
  have e3 : ∑ i ∈ Finset.range K, Φ i !₂[hat x i, hat x (i + 1)] + ⟪gS Φ K x, y - x⟫_ℝ ≤
      ∑ i ∈ Finset.range K, Φ i !₂[hat y i, hat y (i + 1)] := by
    rw [e2, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨_, ⟨k1, k2, _⟩, _⟩ := hΦ i (Finset.mem_range.1 hi)
    exact gl_cvx k1 k2 _ _
  have e4 := mul_le_mul_of_nonneg_left e3 hθ
  unfold gF gG
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, e1]
  have e5 : (‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2) / (2 * κ) =
      ‖x‖ ^ 2 / (2 * κ) + 1 / κ * ⟪x, y - x⟫_ℝ + κ⁻¹ / 2 * ‖y - x‖ ^ 2 := by
    field_simp
  rw [e5]
  linarith

lemma gG_lip {κ : ℝ} (hκ : 1 ≤ κ) {Φ : ℕ → E2 → ℝ} {K : ℕ} (hΦ : ∀ i < K, GC (Φ i))
    (x y : EuclideanSpace ℝ (Fin (K + 1))) : ‖gG κ Φ K x - gG κ Φ K y‖ ≤ ‖x - y‖ := by
  have hκ0 : 0 < κ := by linarith
  have hθ : 0 ≤ (1 - 1 / κ) / 2 := by
    have : 1 / κ ≤ 1 := by rw [div_le_one hκ0]; exact hκ
    linarith
  have hS : ‖gS Φ K x - gS Φ K y‖ ≤ 2 * ‖x - y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, hat_nsq, hat_nsq]
    simp only [hat_sub, hat_gS]
    set X := hat x
    set Y := hat y
    have b1 : ∀ k ∈ Finset.range (K + 1), (gX Φ K X k + gY Φ K X k - (gX Φ K Y k + gY Φ K Y k)) ^ 2 ≤
        2 * (gX Φ K X k - gX Φ K Y k) ^ 2 + 2 * (gY Φ K X k - gY Φ K Y k) ^ 2 := by
      intro k _
      nlinarith [sq_nonneg ((gX Φ K X k - gX Φ K Y k) - (gY Φ K X k - gY Φ K Y k))]
    refine (Finset.sum_le_sum b1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ'
      (fun k => 2 * (gY Φ K X k - gY Φ K Y k) ^ 2)]
    have z1 : ∀ Z : ℕ → ℝ, gX Φ K Z K = 0 := fun Z => by unfold gX; rw [if_neg (lt_irrefl _)]
    have z2 : ∀ Z : ℕ → ℝ, gY Φ K Z 0 = 0 := fun Z => rfl
    rw [z1, z1, z2, z2, sub_zero, zero_pow two_ne_zero, mul_zero, add_zero, add_zero,
      ← Finset.sum_add_distrib]
    have b2 : ∀ i ∈ Finset.range K, 2 * (gX Φ K X i - gX Φ K Y i) ^ 2 +
        2 * (gY Φ K X (i + 1) - gY Φ K Y (i + 1)) ^ 2 ≤
        2 * (X i - Y i) ^ 2 + 2 * (X (i + 1) - Y (i + 1)) ^ 2 := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      obtain ⟨_, ⟨_, _, k3⟩, _⟩ := hΦ i hi'
      have h1 := k3 !₂[X i, X (i + 1)] !₂[Y i, Y (i + 1)]
      rw [one_mul] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [gl_nsq2, gl_nsq2] at h2
      unfold gX
      rw [gYs, gYs, if_pos hi', if_pos hi', if_pos hi', if_pos hi']
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h2 ⊢
      linarith
    refine (Finset.sum_le_sum b2).trans ?_
    rw [Finset.sum_add_distrib]
    have b3 : ∑ i ∈ Finset.range K, 2 * (X i - Y i) ^ 2 ≤
        2 * ∑ k ∈ Finset.range (K + 1), (X k - Y k) ^ 2 := by
      rw [Finset.sum_range_succ, ← Finset.mul_sum]
      nlinarith [sq_nonneg (X K - Y K)]
    have b4 : ∑ i ∈ Finset.range K, 2 * (X (i + 1) - Y (i + 1)) ^ 2 ≤
        2 * ∑ k ∈ Finset.range (K + 1), (X k - Y k) ^ 2 := by
      rw [Finset.sum_range_succ', ← Finset.mul_sum]
      nlinarith [sq_nonneg (X 0 - Y 0)]
    linarith
  have e : gG κ Φ K x - gG κ Φ K y =
      (1 / κ) • (x - y) + ((1 - 1 / κ) / 2) • (gS Φ K x - gS Φ K y) := by
    unfold gG; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ, Real.norm_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left hS hθ
  linarith

lemma gF_S1 {κ : ℝ} (hκ : 1 ≤ κ) {Φ : ℕ → E2 → ℝ} {K : ℕ} (hΦ : ∀ i < K, GC (Φ i)) :
    HighResODE.NAGSC.IsS1 (gF κ Φ K) κ⁻¹ 1 ∧ ∀ x, gradient (gF κ Φ K) x = gG κ Φ K x := by
  have hκ0 : 0 < κ := by linarith
  have h1 : ∀ x y, gF κ Φ K x + ⟪gG κ Φ K x, y - x⟫_ℝ ≤ gF κ Φ K y := by
    intro x y
    have := gF_strong hκ hΦ x y
    have : 0 ≤ κ⁻¹ / 2 * ‖y - x‖ ^ 2 := by positivity
    linarith
  have hg := gl_grad h1 (gG_lip hκ hΦ)
  have hgr : ∀ x, gradient (gF κ Φ K) x = gG κ Φ K x := fun x => (hg x).gradient
  refine ⟨⟨⟨one_pos, fun x => (hg x).differentiableAt, ?_, ?_⟩, by positivity,
    inv_le_one_of_one_le₀ hκ, ?_⟩, hgr⟩
  · intro x y; rw [hgr]; exact h1 x y
  · intro x y; rw [hgr, hgr, one_mul]; exact gG_lip hκ hΦ x y
  · intro x y; rw [hgr]; exact gF_strong hκ hΦ x y

lemma gl_take (H : List ℝ) (j : ℕ) (hj : j < H.length) :
    H.take (j + 1) = H.take j ++ [H.getD j 0] := by
  rw [List.take_add_one]; simp [hj]

lemma gl_run {κ : ℝ} (hκ : 1 ≤ κ) {Φ : ℕ → E2 → ℝ} {K : ℕ} (hΦ : ∀ i < K, GC (Φ i)) (H : List ℝ) :
    ∀ j ≤ H.length, hat (SilverRateLB.gdRun (gF κ Φ K) (H.take j)
      (EuclideanSpace.single (0 : Fin (K + 1)) (1:ℝ))) = gTr κ Φ K H j := by
  have hκ0 : 0 < κ := by linarith
  intro j
  induction j with
  | zero =>
    intro _
    funext k
    simp only [List.take_zero, SilverRateLB.gdRun, List.foldl_nil, gTr]
    unfold hat
    split_ifs with h1 h2 h2
    · subst h2; simp
    · simp only [EuclideanSpace.single_apply]
      rw [if_neg]
      intro h3; apply h2; simpa using congrArg Fin.val h3
    · omega
    · rfl
  | succ j ih =>
    intro hj
    have hi := ih (by omega)
    rw [gl_take H j (by omega)]
    set z := SilverRateLB.gdRun (gF κ Φ K) (H.take j) (EuclideanSpace.single (0 : Fin (K + 1)) (1:ℝ))
      with hz
    have e : SilverRateLB.gdRun (gF κ Φ K) (H.take j ++ [H.getD j 0])
        (EuclideanSpace.single (0 : Fin (K + 1)) (1:ℝ)) =
        z - (H.getD j 0) • gradient (gF κ Φ K) z := by
      rw [hz]; unfold SilverRateLB.gdRun; rw [List.foldl_append]; rfl
    rw [e, (gF_S1 hκ hΦ).2]
    funext k
    simp only [gTr]
    rw [← hi]
    unfold gStep
    rw [← hat_gS]
    unfold gG hat
    split_ifs with h1
    · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    · ring

lemma good_final {κ : ℝ} {H : List ℝ} {ℓ D : ℝ} {fl : Prop} (hκ : 1 ≤ κ) (hG : Good κ H ℓ D fl)
    (hℓ : 0 ≤ ℓ) (hD : 0 < D) (tl : List ℝ) (htl : ∀ x ∈ tl, 0 ≤ x) (hs : tl.sum / κ ≤ 1 / 2) :
    ENNReal.ofReal (D ^ 2 / 4) ≤ worstDist κ (H ++ tl) := by
  have hκ0 : 0 < κ := by linarith
  have hθ : 0 ≤ (1 - 1 / κ) / 2 := by
    have : 1 / κ ≤ 1 := by rw [div_le_one hκ0]; exact hκ
    linarith
  obtain ⟨K, Φ, h1, h2, h3, _, _⟩ := hG
  have htk : ∀ x ∈ tl, 0 ≤ x ∧ x < κ := by
    intro x hx
    have h1 : x ≤ tl.sum := List.single_le_sum htl x hx
    rw [div_le_iff₀ hκ0] at hs
    exact ⟨htl x hx, by linarith⟩
  have key2 : ∀ j ≤ H.length, gTr κ Φ K (H ++ tl) j = gTr κ Φ K H j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [gTr]
      rw [ih (by omega), gl_getD_l H tl j (by omega)]
  have hy : ∀ i ≤ tl.length, chiGap κ (tl.take i) * (ℓ + D) ≤
      gTr κ Φ K (H ++ tl) (H.length + i) K := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.add_zero, key2 _ le_rfl, h2]; simp [chiGap]
    | succ i ih =>
      intro hi
      have hi' := ih (by omega)
      change _ ≤ gTr κ Φ K (H ++ tl) (H.length + i + 1) K
      simp only [gTr]
      rw [gl_getD_r, sr_chi_take_succ κ tl i (by omega)]
      set z := gTr κ Φ K (H ++ tl) (H.length + i)
      have hh : 0 ≤ tl.getD i 0 ∧ tl.getD i 0 < κ := by
        rw [List.getD_eq_getElem _ _ (by omega : i < tl.length)]
        exact htk _ (List.getElem_mem _)
      have hh1 := (div_lt_one hκ0).2 hh.2
      unfold gStep
      have e1 : gX Φ K z K = 0 := by unfold gX; rw [if_neg (lt_irrefl _)]
      have e2 := gY_nonpos h1 z K
      rw [e1, zero_add]
      have e3 : 0 ≤ (1 - 1 / κ) / 2 * tl.getD i 0 * (-gY Φ K z K) :=
        mul_nonneg (mul_nonneg hθ hh.1) (by linarith)
      have e4 := mul_le_mul_of_nonneg_left hi' (show 0 ≤ 1 - tl.getD i 0 / κ by linarith)
      have e5 : (1 - 1 / κ) * tl.getD i 0 / 2 * gY Φ K z K =
        -((1 - 1 / κ) / 2 * tl.getD i 0 * (-gY Φ K z K)) := by ring
      rw [e5]
      linarith
  have hfin := hy tl.length le_rfl
  rw [List.take_length] at hfin
  obtain ⟨_, _, x3⟩ := sr_chi_bounds κ hκ0 tl htk
  have hhalf : D / 2 ≤ gTr κ Φ K (H ++ tl) (H.length + tl.length) K := by
    have : 1 / 2 * (ℓ + D) ≤ chiGap κ tl * (ℓ + D) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  set x0 := EuclideanSpace.single (0 : Fin (K + 1)) (1:ℝ) with hx0
  have hrun := gl_run hκ h1 (H ++ tl) (H ++ tl).length le_rfl
  rw [List.take_length, List.length_append] at hrun
  have hn0 : ‖x0‖ = 1 := by rw [hx0]; simp
  have hne : x0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hn0; exact zero_ne_one hn0
  have hF0 : gF κ Φ K 0 = 0 := by
    unfold gF
    have : ∑ i ∈ Finset.range K, Φ i !₂[hat (0 : EuclideanSpace ℝ (Fin (K + 1))) i,
        hat (0 : EuclideanSpace ℝ (Fin (K + 1))) (i + 1)] = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have e : ∀ k, hat (0 : EuclideanSpace ℝ (Fin (K + 1))) k = 0 := by
        intro k; unfold hat; split_ifs <;> rfl
      rw [e, e]; exact (h1 i (Finset.mem_range.1 hi)).2.2.2
    rw [this]; simp
  have hmin : ∀ y, gF κ Φ K 0 ≤ gF κ Φ K y := by
    intro y
    rw [hF0]
    unfold gF
    have : 0 ≤ ∑ i ∈ Finset.range K, Φ i !₂[hat y i, hat y (i + 1)] :=
      Finset.sum_nonneg (fun i hi => (h1 i (Finset.mem_range.1 hi)).1 _)
    have : 0 ≤ (1 - 1 / κ) / 2 * ∑ i ∈ Finset.range K, Φ i !₂[hat y i, hat y (i + 1)] :=
      mul_nonneg hθ this
    positivity
  unfold worstDist
  refine le_iSup_of_le (K + 1) (le_iSup_of_le (gF κ Φ K) (le_iSup_of_le (gF_S1 hκ h1).1
    (le_iSup_of_le 0 (le_iSup_of_le hmin (le_iSup_of_le x0 (le_iSup_of_le hne ?_))))))
  apply ENNReal.ofReal_le_ofReal
  rw [sub_zero, sub_zero, hn0, one_pow, div_one, hat_nsq, hrun]
  have h4 : gTr κ Φ K (H ++ tl) (H.length + tl.length) K ^ 2 ≤
      ∑ k ∈ Finset.range (K + 1), gTr κ Φ K (H ++ tl) (H.length + tl.length) k ^ 2 :=
    Finset.single_le_sum (f := fun k => gTr κ Φ K (H ++ tl) (H.length + tl.length) k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self K))
  refine le_trans ?_ h4
  have := pow_le_pow_left₀ (by linarith : 0 ≤ D / 2) hhalf 2
  linarith

/-! ### Enumeration of the checkpoint set -/

/-- the `(n+1)`-st checkpoint -/
def tsn (T : Finset ℕ) (n : ℕ) : ℕ := (T.sort (· ≤ ·)).getD n 0

lemma tsn_mem (T : Finset ℕ) (n : ℕ) (hn : n < T.card) : tsn T n ∈ T := by
  have h : n < (T.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
  unfold tsn
  rw [List.getD_eq_getElem _ _ h]
  exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem h)

lemma tsn_lt (T : Finset ℕ) (m n : ℕ) (hmn : m < n) (hn : n < T.card) : tsn T m < tsn T n := by
  have h : n < (T.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
  unfold tsn
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (hmn.trans h)]
  exact (Finset.sortedLT_sort T).getElem_lt_getElem_of_lt hmn

lemma tsn_ex (T : Finset ℕ) (t : ℕ) (ht : t ∈ T) : ∃ n < T.card, tsn T n = t := by
  have h := (Finset.mem_sort (α := ℕ) (· ≤ ·)).2 ht
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem h
  refine ⟨n, by rwa [Finset.length_sort] at hn, ?_⟩
  unfold tsn
  rw [List.getD_eq_getElem _ _ hn, he]

lemma tsn_le (T : Finset ℕ) (m n : ℕ) (hm : m < T.card) (h : tsn T m < tsn T n) (hn : n < T.card) :
    m < n := by
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h1 | h1
  · subst h1; omega
  · have := tsn_lt T n m h1 hm; omega

lemma tsn_image (T : Finset ℕ) : (Finset.range T.card).image (tsn T) = T := by
  ext t
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact tsn_mem T n hn
  · intro ht; exact tsn_ex T t ht

lemma tsn_inj (T : Finset ℕ) : Set.InjOn (tsn T) (Finset.range T.card) := by
  intro m hm n hn h
  have hm' := Finset.mem_range.1 hm
  have hn' := Finset.mem_range.1 hn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have := tsn_lt T m n h1 hn'; omega
  · have := tsn_lt T n m h1 hm'; omega

lemma tsn_sum (T : Finset ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.range T.card, F (tsn T n) = ∑ t ∈ T, F t := by
  conv_rhs => rw [← tsn_image T]
  rw [Finset.sum_image (tsn_inj T)]

lemma tsn_prod (T : Finset ℕ) (F : ℕ → ℝ) :
    ∏ n ∈ Finset.range T.card, F (tsn T n) = ∏ t ∈ T, F t := by
  conv_rhs => rw [← tsn_image T]
  rw [Finset.prod_image (tsn_inj T)]

lemma ts_range_sum (h : ℕ → ℝ) (s n : ℕ) :
    ((List.range' s n).map h).sum = ∑ j ∈ Finset.Ico s (s + n), h j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih, ← add_assoc,
      Finset.sum_Ico_succ_top (by omega)]
    simp

lemma ts_ckpt (T : Finset ℕ) (n : ℕ) : ckpt (T.sort (· ≤ ·)) (n + 1) = tsn T n := by
  simp [ckpt, tsn]

/-- the `(n+1)`-st gap, the first one preceded by the incoming tail -/
noncomputable def tsg (wl : List ℝ) (h : ℕ → ℝ) (T : Finset ℕ) (n : ℕ) : List ℝ :=
  (if n = 0 then wl else []) ++ gapList h (T.sort (· ≤ ·)) (n + 1)

lemma tsg_sum (wl : List ℝ) (r : ℕ) (h : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 r) (n : ℕ)
    (hn : n < T.card) : (tsg wl h T n).sum = gapSum wl.sum h T (tsn T n) := by
  have h1 : 1 ≤ tsn T n := (Finset.mem_Icc.1 (hT (tsn_mem T n hn))).1
  unfold tsg gapSum gapList
  rw [List.sum_append, ts_range_sum, ts_ckpt, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have hno : ∀ t' ∈ T, ¬ t' < tsn T 0 := by
      intro t' ht' hlt
      obtain ⟨m, hm, rfl⟩ := tsn_ex T t' ht'
      exact absurd (tsn_le T m 0 hm hlt hn) (Nat.not_lt_zero m)
    rw [if_pos rfl, if_neg (by push Not; intro t' ht'; exact not_lt.1 (hno t' ht'))]
    congr 1
    have e0 : ckpt (T.sort (· ≤ ·)) 0 = 0 := by simp [ckpt]
    rw [e0]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨⟨by omega, by omega⟩, fun t' ht' hlt => absurd hlt (hno t' ht')⟩
    · rintro ⟨⟨h2, h3⟩, _⟩
      exact ⟨by omega, by omega⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hmem := tsn_mem T m (by omega)
    have hlt := tsn_lt T m (m + 1) (by omega) hn
    rw [if_neg (by omega), if_pos ⟨_, hmem, hlt⟩, List.sum_nil, zero_add, zero_add, ts_ckpt]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨⟨by omega, by omega⟩, fun t' ht' hlt' => ?_⟩
      obtain ⟨q, hq, rfl⟩ := tsn_ex T t' ht'
      have hqm := tsn_le T q (m + 1) hq hlt' hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hqm with h4 | h4
      · have := tsn_lt T q m h4 (by omega); omega
      · subst h4; omega
    · rintro ⟨⟨h2, h3⟩, h4⟩
      have := h4 _ hmem hlt
      exact ⟨by omega, by omega⟩

/-! ### The exchange inequalities -/

lemma ts_gap_nonneg (w : ℝ) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j)
    (T : Finset ℕ) (t : ℕ) (ht : t ≤ r) : 0 ≤ gapSum w h T t := by
  unfold gapSum
  apply add_nonneg
  · split_ifs
    · exact le_rfl
    · exact hw
  · apply Finset.sum_nonneg
    intro j hj
    have := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
    exact hh j (Finset.mem_Icc.2 ⟨this.1, by omega⟩)

lemma ts_gap_congr (w : ℝ) (h : ℕ → ℝ) (T T' : Finset ℕ) (t : ℕ)
    (hTT : ∀ x, x < t → (x ∈ T ↔ x ∈ T')) : gapSum w h T t = gapSum w h T' t := by
  unfold gapSum
  have e1 : (∃ t' ∈ T, t' < t) ↔ (∃ t' ∈ T', t' < t) :=
    ⟨fun ⟨x, h1, h2⟩ => ⟨x, (hTT x h2).1 h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, (hTT x h2).2 h1, h2⟩⟩
  congr 1
  · by_cases hx : ∃ t' ∈ T, t' < t
    · rw [if_pos hx, if_pos (e1.1 hx)]
    · rw [if_neg hx, if_neg (fun h' => hx (e1.2 h'))]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro j _
    exact ⟨fun h1 x hx hxt => h1 x ((hTT x hxt).2 hx) hxt,
      fun h1 x hx hxt => h1 x ((hTT x hxt).1 hx) hxt⟩

/-- the gap sum of a later checkpoint is unchanged when `t` is removed and some selected `u`
lies strictly between -/
lemma ts_gap_erase (w : ℝ) (h : ℕ → ℝ) (T : Finset ℕ) (t u x : ℕ) (hu : u ∈ T) (htu : t < u)
    (hux : u < x) : gapSum w h (T.erase t) x = gapSum w h T x := by
  have huT : u ∈ T.erase t := Finset.mem_erase.2 ⟨by omega, hu⟩
  unfold gapSum
  rw [if_pos ⟨u, huT, hux⟩, if_pos ⟨u, hu, hux⟩]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro j _
  constructor
  · intro h1 y hy hyx
    by_cases hyt : y = t
    · have := h1 u huT hux; omega
    · exact h1 y (Finset.mem_erase.2 ⟨hyt, hy⟩) hyx
  · intro h1 y hy hyx
    exact h1 y (Finset.mem_erase.1 hy).2 hyx

lemma ts_gap_succ (w : ℝ) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j)
    (T : Finset ℕ) (t u : ℕ) (hT : T ⊆ Finset.Icc 1 r) (ht : t ∈ T) (hu : u ∈ T) (htu : t < u)
    (hs : ∀ x ∈ T, x < u → x ≤ t) :
    gapSum w h (T.erase t) u ≤ gapSum w h T t + h t + gapSum w h T u := by
  have hur := (Finset.mem_Icc.1 (hT hu)).2
  have ht1 := (Finset.mem_Icc.1 (hT ht)).1
  have e0 : (if ∃ t' ∈ T.erase t, t' < u then 0 else w) = (if ∃ t' ∈ T, t' < t then 0 else w) := by
    by_cases hx : ∃ t' ∈ T, t' < t
    · obtain ⟨x, hx1, hx2⟩ := hx
      rw [if_pos ⟨x, Finset.mem_erase.2 ⟨by omega, hx1⟩, by omega⟩, if_pos ⟨x, hx1, hx2⟩]
    · rw [if_neg hx, if_neg]
      rintro ⟨x, hx1, hx2⟩
      obtain ⟨hx3, hx4⟩ := Finset.mem_erase.1 hx1
      have := hs x hx4 hx2
      exact hx ⟨x, hx4, by omega⟩
  unfold gapSum
  rw [e0, if_pos (⟨t, ht, htu⟩ : ∃ t' ∈ T, t' < u)]
  set S1 := (Finset.Ico 1 t).filter (fun j => ∀ t' ∈ T, t' < t → t' < j) with hS1
  set S2 := (Finset.Ico 1 u).filter (fun j => ∀ t' ∈ T, t' < u → t' < j) with hS2
  have hnn : ∀ j ∈ S1 ∪ ({t} ∪ S2), 0 ≤ h j := by
    intro j hj
    apply hh
    simp only [hS1, hS2, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    omega
  have hsub : (Finset.Ico 1 u).filter (fun j => ∀ t' ∈ T.erase t, t' < u → t' < j) ⊆
      S1 ∪ ({t} ∪ S2) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
    simp only [hS1, hS2, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_singleton]
    rcases lt_trichotomy j t with h5 | h5 | h5
    · exact Or.inl ⟨⟨h3, h5⟩, fun x hx hxt =>
        h2 x (Finset.mem_erase.2 ⟨by omega, hx⟩) (by omega)⟩
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr ⟨⟨h3, h4⟩, fun x hx hxu => by have := hs x hx hxu; omega⟩)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn j hj)
  have h2 : ∑ j ∈ S1 ∪ ({t} ∪ S2), h j = ∑ j ∈ S1, h j + (h t + ∑ j ∈ S2, h j) := by
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · rw [Finset.disjoint_left]
      intro j hj hj2
      rw [Finset.mem_singleton] at hj
      subst hj
      have := (Finset.mem_filter.1 hj2).2 j ht htu
      omega
    · rw [Finset.disjoint_left]
      intro j hj hj2
      have h3 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2
      rcases Finset.mem_union.1 hj2 with h4 | h4
      · rw [Finset.mem_singleton] at h4; omega
      · have := (Finset.mem_filter.1 h4).2 t ht htu; omega
  linarith

lemma ts_adm_erase {r : ℕ} {h : ℕ → ℝ} {T : Finset ℕ} (hT : IsAdmissible r h T) (t : ℕ) :
    IsAdmissible r h (T.erase t) :=
  ⟨(Finset.erase_subset _ _).trans hT.1, fun x hx => hT.2 x (Finset.mem_erase.1 hx).2⟩

/-- the last checkpoint is worth keeping -/
lemma ts_exch_last (a c w : ℝ) (ha : 0 < a) (hc : 0 < c) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hmax : IsMaximizing a c w r h T)
    (t : ℕ) (ht : t ∈ T) (hl : ∀ x ∈ T, x ≤ t) : c * (a + gapSum w h T t + 8) ≤ h t - 8 := by
  have hpos : ∀ x ∈ T, 0 < (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    intro x hx
    have h1 := hmax.1.2 x hx
    have h2 := ts_gap_nonneg w hw r h hh T x (Finset.mem_Icc.1 (hmax.1.1 hx)).2
    have : 0 < h x - 8 := by linarith
    positivity
  have h1 := hmax.2 _ (ts_adm_erase hmax.1 t)
  unfold score at h1
  rw [← Finset.mul_prod_erase T _ ht] at h1
  have e : ∏ x ∈ T.erase t, (h x - 8) / (c * (a + gapSum w h (T.erase t) x + 8)) =
      ∏ x ∈ T.erase t, (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    apply Finset.prod_congr rfl
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    have := hl x hx2
    rw [ts_gap_congr w h (T.erase t) T x]
    intro y hy
    rw [Finset.mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [e] at h1
  have hP : 0 < ∏ x ∈ T.erase t, (h x - 8) / (c * (a + gapSum w h T x + 8)) :=
    Finset.prod_pos (fun x hx => hpos x (Finset.mem_erase.1 hx).2)
  have h2 : 1 ≤ (h t - 8) / (c * (a + gapSum w h T t + 8)) := by
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hP
    linarith
  have h3 := ts_gap_nonneg w hw r h hh T t (Finset.mem_Icc.1 (hmax.1.1 ht)).2
  rwa [one_le_div (by positivity)] at h2

/-- exchange inequality for two consecutive checkpoints `t < u` -/
lemma ts_exch (a c w : ℝ) (ha : 0 < a) (hc : 1 ≤ c) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hmax : IsMaximizing a c w r h T)
    (t u : ℕ) (ht : t ∈ T) (hu : u ∈ T) (htu : t < u) (hs : ∀ x ∈ T, x < u → x ≤ t) :
    (a + gapSum w h T t + 8) * (a + gapSum w h T u + 8) ≤
      (h t - 8) * ((h t - 8) + (a + gapSum w h T t + 8) + (a + gapSum w h T u + 8)) := by
  have hc0 : 0 < c := by linarith
  have hgn : ∀ S : Finset ℕ, ∀ x ∈ T, 0 ≤ gapSum w h S x := fun S x hx =>
    ts_gap_nonneg w hw r h hh S x (Finset.mem_Icc.1 (hmax.1.1 hx)).2
  have hpos : ∀ x ∈ T, 0 < (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    intro x hx
    have h1 := hmax.1.2 x hx
    have h2 := hgn T x hx
    have : 0 < h x - 8 := by linarith
    positivity
  have h1 := hmax.2 _ (ts_adm_erase hmax.1 t)
  unfold score at h1
  have huT : u ∈ T.erase t := Finset.mem_erase.2 ⟨by omega, hu⟩
  rw [← Finset.mul_prod_erase T _ ht, ← Finset.mul_prod_erase (T.erase t) _ huT,
    ← Finset.mul_prod_erase (T.erase t) _ huT] at h1
  have e : ∏ x ∈ (T.erase t).erase u, (h x - 8) / (c * (a + gapSum w h (T.erase t) x + 8)) =
      ∏ x ∈ (T.erase t).erase u, (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    apply Finset.prod_congr rfl
    intro x hx
    obtain ⟨hx1, hx3⟩ := Finset.mem_erase.1 hx
    obtain ⟨hx2, hx4⟩ := Finset.mem_erase.1 hx3
    rcases Nat.lt_or_gt_of_ne hx1 with h5 | h5
    · have := hs x hx4 h5
      rw [ts_gap_congr w h (T.erase t) T x]
      intro y hy
      rw [Finset.mem_erase]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    · rw [ts_gap_erase w h T t u x hu htu h5]
  rw [e, ← mul_assoc] at h1
  have hP : 0 < ∏ x ∈ (T.erase t).erase u, (h x - 8) / (c * (a + gapSum w h T x + 8)) :=
    Finset.prod_pos (fun x hx => hpos x (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2)
  have h2 := le_of_mul_le_mul_right h1 hP
  have hsu := ts_gap_succ w r h hh T t u hmax.1.1 ht hu htu hs
  have g1 := hgn T t ht
  have g2 := hgn T u hu
  have g3 := hgn (T.erase t) u hu
  have b1 := hmax.1.2 t ht
  have b2 := hmax.1.2 u hu
  set A := a + gapSum w h T t + 8 with hA
  set B := a + gapSum w h T u + 8 with hB
  set C := a + gapSum w h (T.erase t) u + 8 with hC
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hC0 : 0 < C := by positivity
  have x1 : 0 < h t - 8 := by linarith
  have x2 : 0 < h u - 8 := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  have h3 : c * A * B ≤ (h t - 8) * C := by
    have h4 : ((h u - 8) * c) * (c * A * B) ≤ ((h u - 8) * c) * ((h t - 8) * C) := by linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  have h5 : A * B ≤ c * A * B := by
    have : 0 ≤ (c - 1) * (A * B) := mul_nonneg (by linarith) (by positivity)
    linarith
  have h6 : C ≤ (h t - 8) + A + B := by linarith
  exact (h5.trans h3).trans (mul_le_mul_of_nonneg_left h6 x1.le)

/-! ### The recursion of the local pairs -/

/-- the shifted sequence, `0` at `0` -/
def tsh (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => A n

lemma tsh_sum (A : ℕ → ℝ) (k : ℕ) (hA : ∀ n < k, 0 ≤ A n) :
    ∀ n ≤ k, ∑ j ∈ Finset.range n, tsh A j ≤ ∑ j ∈ Finset.range n, A j := by
  have : ∀ n, n + 1 ≤ k → ∑ j ∈ Finset.range (n + 1), tsh A j = ∑ j ∈ Finset.range n, A j := by
    intro n _
    rw [Finset.sum_range_succ']; simp [tsh]
  intro n hn
  cases n with
  | zero => simp
  | succ n =>
    rw [this n hn, Finset.sum_range_succ]
    have := hA n (by omega)
    linarith

lemma ts_ratio (A B x s t : ℝ) (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) (hsB : s ≤ B) (hs : 0 ≤ s)
    (htA : t ≤ A) (ht : 0 ≤ t) (h : A * B ≤ x * (x + A + B)) : s * (4 * t / x) ≤ 8 * A + 4 * B := by
  have h1 : s * (4 * t / x) = 4 * (s * t / x) := by ring
  have h2 : s * t / x ≤ 2 * A + B := by
    rw [div_le_iff₀ hx]
    have h3 : s * t ≤ B * A := mul_le_mul hsB htA ht hB.le
    rcases le_total A x with h4 | h4
    · nlinarith
    · nlinarith
  rw [h1]; linarith

lemma ts_core (k : ℕ) (κ R a : ℝ) (hκ : 0 < κ) (hR : 0 ≤ R) (ha : 0 < a)
    (s x F η L D : ℕ → ℝ) (hs : ∀ n < k, 0 ≤ s n) (hx : ∀ n < k, 0 < x n) (hF : ∀ n < k, 0 ≤ F n)
    (hL0 : 0 ≤ L 0) (hD0 : 0 < D 0) (hLR : L 0 / D 0 ≤ R)
    (hη : ∀ n < k, 0 ≤ L n → 0 < D n → 1 - s n / κ * (1 + L n / D n) ≤ η n)
    (hstep : ∀ n < k, 0 ≤ L n → 0 < D n → s n / κ ≤ 1 / 16 → 0 < η n →
      0 ≤ L (n + 1) ∧ 0 < D (n + 1) ∧
      (if n = 0 then 1 / 4 else 1) * (F n * (η n * (1 - s n / κ))) ≤ D (n + 1) / D n ∧
      L (n + 1) / D (n + 1) ≤ 4 * (s n + 2) / x n)
    (hex : ∀ n, n + 1 < k → (a + s n + 8) * (a + s (n + 1) + 8) ≤
      x n * (x n + (a + s n + 8) + (a + s (n + 1) + 8)))
    (hsum : (1 + R) * ∑ j ∈ Finset.range k, (a + s j + 8) ≤ κ / 128) :
    (∀ n < k, 0 < η n) ∧ (∀ n ≤ k, 0 ≤ L n ∧ 0 < D n ∧
      (if n = 0 then 1 else 1 / 4) * ((∏ j ∈ Finset.range n, F j) * (7 / 8)) ≤ D n / D 0 ∧
      (0 < n → L n / D n ≤ 4 * (s (n - 1) + 2) / x (n - 1))) := by
  set A : ℕ → ℝ := fun n => a + s n + 8 with hA
  have hAp : ∀ n < k, 0 < A n := fun n hn => by have := hs n hn; simp only [hA]; positivity
  have hS0 : ∀ n ≤ k, 0 ≤ ∑ j ∈ Finset.range n, A j := fun n hn =>
    Finset.sum_nonneg (fun j hj => (hAp j (by have := Finset.mem_range.1 hj; omega)).le)
  have hSk : ∀ n ≤ k, ∑ j ∈ Finset.range n, A j ≤ ∑ j ∈ Finset.range k, A j := fun n hn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn)
      (fun j hj _ => (hAp j (Finset.mem_range.1 hj)).le)
  have hSκ : (∑ j ∈ Finset.range k, A j) * (1 + R) ≤ κ / 128 := by linarith
  set e : ℕ → ℝ := fun n => (8 * tsh A n + 6 * (1 + R) * A n) / κ with he
  have htp : ∀ n < k, 0 ≤ tsh A n := by
    intro n hn
    cases n with
    | zero => exact le_rfl
    | succ n => exact (hAp n (by omega)).le
  have hep : ∀ n < k, 0 ≤ e n := fun n hn => by
    have := htp n hn; have := (hAp n hn).le; simp only [he]; positivity
  have hes : ∀ n ≤ k, ∑ j ∈ Finset.range n, e j ≤ 1 / 8 := by
    intro n hn
    have h1 : ∑ j ∈ Finset.range n, e j = (8 * ∑ j ∈ Finset.range n, tsh A j +
        6 * (1 + R) * ∑ j ∈ Finset.range n, A j) / κ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [h1, div_le_iff₀ hκ]
    have h2 := tsh_sum A k (fun n hn => (hAp n hn).le) n hn
    have h3 := hSk n hn
    have h4 := hS0 n hn
    have h5 : ∑ j ∈ Finset.range n, A j ≤ (∑ j ∈ Finset.range k, A j) * (1 + R) := by
      nlinarith [mul_nonneg hR (hS0 k le_rfl)]
    have h6 : (∑ j ∈ Finset.range n, A j) * (1 + R) ≤ (∑ j ∈ Finset.range k, A j) * (1 + R) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  -- the local estimate
  have hloc : ∀ n < k, 0 ≤ L n → 0 < D n → (n = 0 ∨ L n / D n ≤ 4 * (s (n - 1) + 2) / x (n - 1)) →
      1 - e n ≤ η n * (1 - s n / κ) ∧ 0 < η n ∧ s n / κ ≤ 1 / 16 := by
    intro n hn hl hd hr
    have hsn := hs n hn
    have hAn := hAp n hn
    have hρ : 0 ≤ L n / D n := by positivity
    have hsA : s n ≤ A n := by simp only [hA]; linarith
    have key : s n * (1 + L n / D n) ≤ 8 * tsh A n + 5 * (1 + R) * A n := by
      cases n with
      | zero =>
        have h1 : s 0 * (1 + L 0 / D 0) ≤ A 0 * (1 + R) :=
          mul_le_mul hsA (by linarith) (by linarith) hAn.le
        have h2 : 0 ≤ (1 + R) * A 0 := by positivity
        simp only [tsh]; linarith
      | succ m =>
        have hr' : L (m + 1) / D (m + 1) ≤ 4 * (s m + 2) / x m := by
          rcases hr with h | h
          · omega
          · simpa using h
        have h1 := ts_ratio (A m) (A (m + 1)) (x m) (s (m + 1)) (s m + 2) (hAp m (by omega)) hAn
          (hx m (by omega)) hsA hsn (by simp only [hA]; linarith)
          (by have := hs m (by omega); linarith) (hex m hn)
        have h2 := mul_le_mul_of_nonneg_left hr' hsn
        have h3 : 0 ≤ R * A (m + 1) := by positivity
        simp only [tsh]; linarith
    have h1 := hη n hn hl hd
    have hAt : A n ≤ ∑ j ∈ Finset.range k, A j :=
      Finset.single_le_sum (f := A) (fun j hj => (hAp j (Finset.mem_range.1 hj)).le)
        (Finset.mem_range.2 hn)
    have hsk : s n / κ ≤ 1 / 128 := by
      rw [div_le_iff₀ hκ]
      have : ∑ j ∈ Finset.range k, A j ≤ (∑ j ∈ Finset.range k, A j) * (1 + R) := by
        nlinarith [mul_nonneg hR (hS0 k le_rfl)]
      linarith
    have hs0 : 0 ≤ s n / κ := by positivity
    have h2 : s n / κ * (1 + L n / D n) ≤ (8 * tsh A n + 5 * (1 + R) * A n) / κ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right key hκ.le
    set q := (8 * tsh A n + 5 * (1 + R) * A n) / κ with hq
    have h3 : q + s n / κ ≤ e n := by
      rw [hq, ← add_div]
      apply div_le_div_of_nonneg_right _ hκ.le
      have : 0 ≤ R * A n := by positivity
      linarith
    have h4 : e n ≤ 1 / 8 := by
      have h5 := hes k le_rfl
      have := Finset.single_le_sum (f := e) (fun j hj => hep j (Finset.mem_range.1 hj))
        (Finset.mem_range.2 hn)
      linarith
    have hq0 : 0 ≤ q := by
      have := htp n hn
      rw [hq]; positivity
    have hη1 : 1 - q ≤ η n := by linarith
    refine ⟨?_, by linarith, by linarith⟩
    have h6 : (1 - q) * (1 - s n / κ) ≤ η n * (1 - s n / κ) :=
      mul_le_mul_of_nonneg_right hη1 (by linarith)
    nlinarith [mul_nonneg hq0 hs0]
  have hmain : ∀ n ≤ k, 0 ≤ L n ∧ 0 < D n ∧
      (if n = 0 then 1 else 1 / 4) * ((∏ j ∈ Finset.range n, F j) *
        (1 - ∑ j ∈ Finset.range n, e j)) ≤ D n / D 0 ∧
      (0 < n → L n / D n ≤ 4 * (s (n - 1) + 2) / x (n - 1)) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨hL0, hD0, by simp [hD0.ne'], fun h => absurd h (lt_irrefl _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      obtain ⟨l1, l2, l3⟩ := hloc n (by omega) i1 i2 (by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inl h
        · exact Or.inr (i4 h))
      obtain ⟨p1, p2, p3, p4⟩ := hstep n (by omega) i1 i2 l3 l2
      refine ⟨p1, p2, ?_, fun _ => by simpa using p4⟩
      rw [Finset.prod_range_succ, Finset.sum_range_succ, if_neg (by omega)]
      have hE := hes n (by omega)
      have hE0 : 0 ≤ ∑ j ∈ Finset.range n, e j :=
        Finset.sum_nonneg (fun j hj => hep j (by have := Finset.mem_range.1 hj; omega))
      have hen := hep n (by omega)
      have hen1 : e n ≤ 1 / 8 := by
        have := hes (n + 1) hn
        rw [Finset.sum_range_succ] at this; linarith
      have hFn := hF n (by omega)
      have hPi : 0 ≤ ∏ j ∈ Finset.range n, F j :=
        Finset.prod_nonneg (fun j hj => hF j (by have := Finset.mem_range.1 hj; omega))
      set E := ∑ j ∈ Finset.range n, e j
      set Pw := ∏ j ∈ Finset.range n, F j
      have e1 : D (n + 1) / D 0 = (D n / D 0) * (D (n + 1) / D n) := by
        field_simp
      have p3' : (if n = 0 then (1:ℝ) / 4 else 1) * (F n * (1 - e n)) ≤ D (n + 1) / D n := by
        refine le_trans ?_ p3
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1 hFn)
        split_ifs <;> norm_num
      have h1 := mul_le_mul i3 p3'
        (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg hFn (by linarith))) (by positivity)
      rw [e1]
      refine le_trans ?_ h1
      have e2 : (if n = 0 then (1:ℝ) else 1 / 4) * (if n = 0 then (1:ℝ) / 4 else 1) = 1 / 4 := by
        split_ifs <;> norm_num
      have e3 : (if n = 0 then (1:ℝ) else 1 / 4) * (Pw * (1 - E)) *
          ((if n = 0 then (1:ℝ) / 4 else 1) * (F n * (1 - e n))) =
          1 / 4 * (Pw * F n * ((1 - E) * (1 - e n))) := by
        calc _ = ((if n = 0 then (1:ℝ) else 1 / 4) * (if n = 0 then (1:ℝ) / 4 else 1)) *
              (Pw * F n * ((1 - E) * (1 - e n))) := by ring
          _ = _ := by rw [e2]
      rw [e3]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hPi hFn)
      nlinarith [mul_nonneg hE0 hen]
  constructor
  · intro n hn
    obtain ⟨i1, i2, _, i4⟩ := hmain n hn.le
    exact (hloc n hn i1 i2 (by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inl h
        · exact Or.inr (i4 h))).2.1
  · intro n hn
    obtain ⟨i1, i2, i3, i4⟩ := hmain n hn
    refine ⟨i1, i2, le_trans ?_ i3, i4⟩
    apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> norm_num)
    apply mul_le_mul_of_nonneg_left _
      (Finset.prod_nonneg (fun j hj => hF j (by have := Finset.mem_range.1 hj; omega)))
    linarith [hes n hn]

/-! ### Existence of a repair selection -/

lemma sel_gaps (h : ℕ → ℝ) (x : ℝ) (lo r : ℕ) (hh : ∀ j ∈ Finset.Icc lo r, 0 ≤ h j)
    (A : Finset ℕ) : A ⊆ Finset.Icc lo r → A.Nonempty →
      (∀ t ∈ A, ∀ t' ∈ A, t < t' → (∀ u ∈ A, ¬ (t < u ∧ u < t')) →
        x ≤ ∑ j ∈ Finset.Ioo t t', h j) →
      ((A.card : ℝ) - 1) * x ≤
        ∑ j ∈ (Finset.Icc lo r).filter (fun j => j ∉ A ∧ ∃ t ∈ A, j < t), h j := by
  classical
  induction A using Finset.induction_on_max with
  | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
  | insert t s hs ih =>
    intro hsub _ hc
    have hts : t ∉ s := fun h => lt_irrefl _ (hs t h)
    have ht := Finset.mem_Icc.1 (hsub (Finset.mem_insert_self t s))
    rw [Finset.card_insert_of_notMem hts]
    rcases s.eq_empty_or_nonempty with h0 | h0
    · subst h0
      simp only [Finset.card_empty, Nat.zero_add, Nat.cast_one, sub_self, zero_mul]
      exact Finset.sum_nonneg (fun j hj => hh j (Finset.mem_filter.1 hj).1)
    · have h1 := ih (fun y hy => hsub (Finset.mem_insert_of_mem hy)) h0 (by
        intro a ha b hb hab hu
        refine hc a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab ?_
        intro u hu' ⟨h2, h3⟩
        rcases Finset.mem_insert.1 hu' with h4 | h4
        · have := hs b hb; omega
        · exact hu u h4 ⟨h2, h3⟩)
      set M := s.max' h0 with hM
      have hMs : M ∈ s := Finset.max'_mem _ _
      have hMt := hs M hMs
      have hMlo := Finset.mem_Icc.1 (hsub (Finset.mem_insert_of_mem hMs))
      have h2 := hc M (Finset.mem_insert_of_mem hMs) t (Finset.mem_insert_self _ _) hMt (by
        intro u hu ⟨h3, h4⟩
        rcases Finset.mem_insert.1 hu with h5 | h5
        · omega
        · have := s.le_max' u h5; omega)
      have hdis : Disjoint ((Finset.Icc lo r).filter (fun j => j ∉ s ∧ ∃ t ∈ s, j < t))
          (Finset.Ioo M t) := by
        rw [Finset.disjoint_left]
        intro j hj hj2
        obtain ⟨_, _, u, hu, hju⟩ := Finset.mem_filter.1 hj
        have := s.le_max' u hu
        have := (Finset.mem_Ioo.1 hj2).1
        omega
      have hss : (Finset.Icc lo r).filter (fun j => j ∉ s ∧ ∃ t ∈ s, j < t) ∪ Finset.Ioo M t ⊆
          (Finset.Icc lo r).filter (fun j => j ∉ insert t s ∧ ∃ u ∈ insert t s, j < u) := by
        intro j hj
        rcases Finset.mem_union.1 hj with hj | hj
        · obtain ⟨k1, k2, u, hu, hju⟩ := Finset.mem_filter.1 hj
          have := hs u hu
          refine Finset.mem_filter.2 ⟨k1, ?_, u, Finset.mem_insert_of_mem hu, hju⟩
          rw [Finset.mem_insert]; push Not
          exact ⟨by omega, k2⟩
        · obtain ⟨k1, k2⟩ := Finset.mem_Ioo.1 hj
          refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_, t,
            Finset.mem_insert_self _ _, k2⟩
          rw [Finset.mem_insert]; push Not
          refine ⟨by omega, fun hjs => ?_⟩
          have := s.le_max' j hjs
          omega
      have h3 := Finset.sum_le_sum_of_subset_of_nonneg hss
        (fun j hj _ => hh j (Finset.mem_filter.1 hj).1)
      rw [Finset.sum_union hdis] at h3
      push_cast
      linarith

lemma sel_exists (S₀ : ℝ) (hS : 0 < S₀) (r : ℕ) (h : ℕ → ℝ) (lo : ℕ) (hlo : 1 ≤ lo)
    (hh : ∀ j ∈ Finset.Icc lo r, 0 ≤ h j) (hsum : S₀ / 8 < ∑ t ∈ Finset.Icc lo r, h t)
    (hsm : ∀ t ∈ Finset.Icc lo r, h t < S₀ / 16) :
    ∃ t₁ t₂, t₁ < t₂ ∧ lo ≤ t₁ ∧ t₂ ≤ r ∧ S₀ / (64 * (r : ℝ) ^ 2) ≤ h t₁ ∧
      S₀ / (64 * (r : ℝ) ^ 2) ≤ h t₂ ∧ ∑ t ∈ Finset.Ioo t₁ t₂, h t ≤ min (h t₁) (h t₂) := by
  classical
  by_contra hno
  set I := Finset.Icc lo r with hI
  have hIne : I.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sum_empty] at hsum
    linarith
  have hIr : I.card ≤ r := by rw [hI, Nat.card_Icc]; omega
  have hr1 : 1 ≤ r := (Finset.card_pos.2 hIne).trans_le hIr
  have hr1' : (1:ℝ) ≤ r := by exact_mod_cast hr1
  have hr0 : (0:ℝ) < r := by linarith
  -- a maximal element of a set is at least the average
  have havg : ∀ B : Finset ℕ, B ⊆ I → ∀ u, (∀ v ∈ B, h v ≤ h u) → 0 ≤ h u →
      ∑ v ∈ B, h v ≤ r * h u := by
    intro B hB u hu h0
    have h1 := Finset.sum_le_card_nsmul B h (h u) hu
    rw [nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ h0)
    exact_mod_cast (Finset.card_le_card hB).trans hIr
  have hclaim : ∀ k : ℕ, ∃ A ⊆ I, A.card = k + 1 ∧ (∀ t ∈ A, ∀ u ∈ I \ A, h u ≤ h t) ∧
      (∀ t ∈ A, S₀ / (64 * (r : ℝ) ^ 2) ≤ h t) ∧ S₀ / (16 * ((k:ℝ) + 1)) < ∑ u ∈ I \ A, h u := by
    intro k
    induction k with
    | zero =>
      obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image I h hIne
      refine ⟨{u}, Finset.singleton_subset_iff.2 hu, by simp, ?_, ?_, ?_⟩
      · intro t ht v hv
        rw [Finset.mem_singleton.1 ht]; exact hmax v (Finset.mem_sdiff.1 hv).1
      · intro t ht
        rw [Finset.mem_singleton.1 ht]
        have h1 := havg I subset_rfl u hmax (hh u hu)
        rw [div_le_iff₀ (by positivity)]
        have h2 : (r:ℝ) ≤ (r:ℝ) ^ 2 := by nlinarith
        have h3 := mul_le_mul_of_nonneg_right h2 (hh u hu)
        nlinarith
      · have h1 := Finset.sum_sdiff (f := h) (Finset.singleton_subset_iff.2 hu)
        rw [Finset.sum_singleton] at h1
        have h2 := hsm u hu
        simp only [Nat.cast_zero, zero_add, mul_one]
        linarith
    | succ k ih =>
      obtain ⟨A, hAI, hAc, hA1, hA2, hA3⟩ := ih
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hτ : 0 < S₀ / (16 * ((k:ℝ) + 1)) := by positivity
      have hne : (I \ A).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sum_empty] at hA3
        linarith
      obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (I \ A) h hne
      obtain ⟨huI, huA⟩ := Finset.mem_sdiff.1 hu
      have hhu := hh u huI
      have hkr : ((k:ℝ) + 1) ≤ r := by
        have := (Finset.card_le_card hAI).trans hIr
        rw [hAc] at this; exact_mod_cast this
      have hθ : S₀ / (64 * (r : ℝ) ^ 2) ≤ h u := by
        have h1 := havg (I \ A) Finset.sdiff_subset u hmax hhu
        have h2 := hA3.trans_le h1
        rw [div_lt_iff₀ (by positivity)] at h2
        rw [div_le_iff₀ (by positivity)]
        have h3 : (r:ℝ) * h u * (16 * ((k:ℝ) + 1)) ≤ (r:ℝ) * h u * (16 * r) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h4 : 0 ≤ h u * (r:ℝ) ^ 2 := by positivity
        nlinarith
      have hge : ∀ t ∈ insert u A, h u ≤ h t := by
        intro t ht
        rcases Finset.mem_insert.1 ht with h1 | h1
        · rw [h1]
        · exact hA1 t h1 u hu
      have hsubI : insert u A ⊆ I := Finset.insert_subset huI hAI
      have hsd : I \ insert u A ⊆ I \ A :=
        Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert _ _)
      have hg := sel_gaps h (h u) lo r hh (insert u A) hsubI (Finset.insert_nonempty _ _) (by
        intro t ht t' ht' htt _
        by_contra hcon
        push Not at hcon
        apply hno
        refine ⟨t, t', htt, (Finset.mem_Icc.1 (hsubI ht)).1, (Finset.mem_Icc.1 (hsubI ht')).2,
          hθ.trans (hge t ht), hθ.trans (hge t' ht'), ?_⟩
        exact hcon.le.trans (le_min (hge t ht) (hge t' ht')))
      have hg2 : ∑ j ∈ (Finset.Icc lo r).filter (fun j => j ∉ insert u A ∧ ∃ t ∈ insert u A, j < t),
          h j ≤ ∑ j ∈ I \ insert u A, h j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨h1, h2, _⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_sdiff.2 ⟨h1, h2⟩
        · intro j hj _
          exact hh j (Finset.mem_sdiff.1 hj).1
      rw [Finset.card_insert_of_notMem huA, hAc] at hg
      have hsplit : ∑ j ∈ I \ A, h j = h u + ∑ j ∈ I \ insert u A, h j := by
        have e : I \ A = insert u (I \ insert u A) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases h3 : j = u
            · exact Or.inl h3
            · exact Or.inr ⟨h1, by push Not; exact ⟨h3, h2⟩⟩
          · rintro (h1 | ⟨h1, h2⟩)
            · rw [h1]; exact ⟨huI, huA⟩
            · push Not at h2; exact ⟨h1, h2.2⟩
        rw [e, Finset.sum_insert]
        simp
      refine ⟨insert u A, hsubI, by rw [Finset.card_insert_of_notMem huA, hAc], ?_, ?_, ?_⟩
      · intro t ht v hv
        exact (hmax v (hsd hv)).trans (hge t ht)
      · intro t ht; exact hθ.trans (hge t ht)
      · rw [hsplit] at hA3
        set τ := ∑ j ∈ I \ insert u A, h j
        push_cast at hg ⊢
        have h1 : ((k:ℝ) + 1) * h u ≤ τ := by linarith
        rw [div_lt_iff₀ (by positivity)] at hA3 ⊢
        nlinarith
  obtain ⟨A, hA, hAc, _⟩ := hclaim I.card
  have := Finset.card_le_card hA
  omega

lemma sel_rule (S₀ : ℝ) (hS : 0 < S₀) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j)
    (o : ℕ) (hor : o + 1 ≤ r) (hnew : S₀ / 8 < ∑ t ∈ Finset.Icc (o + 1) r, h t) :
    ∃ ts, IsRepairSelection S₀ r h ts ∧ o + 1 ≤ suffixStart S₀ r h := by
  classical
  have h1 : o + 1 ≤ suffixStart S₀ r h := by
    unfold suffixStart; exact Nat.le_findGreatest hor hnew
  have h2 : S₀ / 8 < ∑ t ∈ Finset.Icc (suffixStart S₀ r h) r, h t := by
    unfold suffixStart
    exact Nat.findGreatest_spec (P := fun j => S₀ / 8 < ∑ t ∈ Finset.Icc j r, h t) hor hnew
  by_cases hc : ∃ t, suffixStart S₀ r h ≤ t ∧ t ≤ r ∧ S₀ / 16 ≤ h t
  · obtain ⟨t, a1, a2, a3⟩ := hc
    exact ⟨[t], Or.inl ⟨⟨t, a1, a2, a3⟩, t, rfl, a1, a2, a3⟩, h1⟩
  · obtain ⟨t₁, t₂, a1, a2, a3, a4, a5, a6⟩ := sel_exists S₀ hS r h (suffixStart S₀ r h) (by omega)
      (fun j hj => hh j (Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hj).1; omega,
        (Finset.mem_Icc.1 hj).2⟩)) h2 (by
        intro t ht
        by_contra hcon
        push Not at hcon
        exact hc ⟨t, (Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2, hcon⟩)
    exact ⟨[t₁, t₂], Or.inr ⟨hc, t₁, t₂, rfl, a1, a2, a3, a4, a5, a6⟩, h1⟩

/-! ### Lists and segments -/

/-- entries of a list at 1-based positions -/
noncomputable def pos (W : List ℝ) (j : ℕ) : ℝ := W.getD (j - 1) 0

lemma pos_nonneg {W : List ℝ} (hW : ∀ x ∈ W, 0 ≤ x) (j : ℕ) : 0 ≤ pos W j := by
  unfold pos
  by_cases h : j - 1 < W.length
  · rw [List.getD_eq_getElem _ _ h]; exact hW _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]

lemma pos_le_sum {W : List ℝ} (hW : ∀ x ∈ W, 0 ≤ x) (j : ℕ) : pos W j ≤ W.sum := by
  unfold pos
  by_cases h : j - 1 < W.length
  · rw [List.getD_eq_getElem _ _ h]; exact List.single_le_sum hW _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact List.sum_nonneg hW

lemma pos_drop_sum (W : List ℝ) : ∀ n s, s + n = W.length →
    ∑ j ∈ Finset.Icc (s + 1) W.length, pos W j = (W.drop s).sum := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [List.drop_of_length_le (by omega), Finset.Icc_eq_empty (by omega)]; simp
  | succ n ih =>
    intro s hs
    have h1 := ih (s + 1) (by omega)
    have e : Finset.Icc (s + 1) W.length = insert (s + 1) (Finset.Icc (s + 1 + 1) W.length) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp), h1, List.drop_eq_getElem_cons (by omega : s < W.length),
      List.sum_cons]
    congr 1
    unfold pos
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega)]

lemma pos_sum (W : List ℝ) : ∑ j ∈ Finset.Icc 1 W.length, pos W j = W.sum := by
  have := pos_drop_sum W W.length 0 (by omega)
  simpa using this

lemma pos_seg0 (W : List ℝ) (s n : ℕ) (hn : s + n ≤ W.length) :
    W.take s ++ (List.range' (s + 1) n).map (pos W) = W.take (s + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, ← List.append_assoc, ih (by omega), ← add_assoc,
      gl_take W (s + n) (by omega)]
    have e : pos W (s + 1 + n) = W.getD (s + n) 0 := by
      have e2 : s + 1 + n - 1 = s + n := by omega
      unfold pos; rw [e2]
    rw [List.map_cons, List.map_nil, e]

lemma pos_seg (W : List ℝ) (s t : ℕ) (hst : s < t) (ht : t ≤ W.length) :
    W.take s ++ ((List.range' (s + 1) (t - s - 1)).map (pos W) ++ [pos W t]) = W.take t := by
  obtain ⟨n, rfl⟩ : ∃ n, t = s + n + 1 := ⟨t - s - 1, by omega⟩
  have e : s + n + 1 - s - 1 = n := by omega
  rw [e, ← List.append_assoc, pos_seg0 W s n (by omega), gl_take W (s + n) (by omega)]
  simp [pos]

lemma good_congr {κ : ℝ} {H H' : List ℝ} {ℓ D : ℝ} {fl : Prop} (h : Good κ H ℓ D fl)
    (e : H = H') : Good κ H' ℓ D fl := e ▸ h

/-! ### Extension by the chain of a block -/

lemma good_51 {κ : ℝ} (hκ : 4 ≤ κ) {Hc : List ℝ} {ℓ₁ D₁ : ℝ} {fl : Prop}
    (hG : Good κ Hc ℓ₁ D₁ fl) (hℓ₁ : 0 ≤ ℓ₁) (hD₁ : 0 < D₁) (wl Bk : List ℝ) (T : Finset ℕ)
    (hT : T.Nonempty) (hTs : T ⊆ Finset.Icc 1 Bk.length)
    (hnn : ∀ x ∈ wl ++ gapList (pos Bk) (T.sort (· ≤ ·)) 1, 0 ≤ x)
    (hsm : (wl ++ gapList (pos Bk) (T.sort (· ≤ ·)) 1).sum / κ ≤ 1 / 16)
    (hb1 : 4 < pos Bk (ckpt (T.sort (· ≤ ·)) 1))
    (ℓ D : ℕ → ℝ) (Φ : ℕ → E2 → ℝ) (a1 : ℓ 1 = ℓ₁) (a2 : D 1 = D₁)
    (a3 : 0 < etaGap κ (wl ++ gapList (pos Bk) (T.sort (· ≤ ·)) 1) ℓ₁ D₁)
    (a4 : Φ 1 = bridgePhi κ (wl ++ gapList (pos Bk) (T.sort (· ≤ ·)) 1) (ℓ 1) (D 1))
    (a5 : ℓ 2 = bridgeEll κ (wl ++ gapList (pos Bk) (T.sort (· ≤ ·)) 1) (ℓ 1) (D 1))
    (a6 : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        IsTransfer κ (Φ 1) (wl ++ gapList (pos Bk) (T.sort (· ≤ ·)) 1)
            (pos Bk (ckpt (T.sort (· ≤ ·)) 1)) (ℓ 1) (D 1) (ℓ 2) f ∧
        outExcess κ (Φ 1) (wl ++ gapList (pos Bk) (T.sort (· ≤ ·)) 1)
            (pos Bk (ckpt (T.sort (· ≤ ·)) 1)) (ℓ 1) (D 1) (ℓ 2) f = D 2)
    (a7 : ∀ i ∈ Finset.Icc 2 T.card,
        0 ≤ ℓ (i + 1) ∧ IsLocalComponent (Φ i) (ℓ i) ∧ IsFlatAbove (Φ i) (ℓ (i + 1)) ∧
        IsTransfer κ (Φ i) (gapList (pos Bk) (T.sort (· ≤ ·)) i)
            (pos Bk (ckpt (T.sort (· ≤ ·)) i))
            (ℓ i) (D i) (ℓ (i + 1)) (fun _ => 0) ∧
        outExcess κ (Φ i) (gapList (pos Bk) (T.sort (· ≤ ·)) i)
            (pos Bk (ckpt (T.sort (· ≤ ·)) i))
            (ℓ i) (D i) (ℓ (i + 1)) (fun _ => 0) = D (i + 1)) :
    Good κ (Hc ++ (wl ++ Bk.take (tsn T (T.card - 1)))) (ℓ (T.card + 1)) (D (T.card + 1)) True ∧
      0 ≤ ℓ (T.card + 1) := by
  have hk : 0 < T.card := Finset.card_pos.2 hT
  have htr : ∀ n < T.card, 1 ≤ tsn T n ∧ tsn T n ≤ Bk.length := fun n hn =>
    Finset.mem_Icc.1 (hTs (tsn_mem T n hn))
  have hmain : ∀ n < T.card, Good κ (Hc ++ (wl ++ Bk.take (tsn T n))) (ℓ (n + 2)) (D (n + 2)) True ∧
      0 ≤ ℓ (n + 2) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [zero_add]
      rw [a1, a2] at a4 a5 a6
      have hl2 : 0 ≤ ℓ 2 := by rw [a5]; unfold bridgeEll; positivity
      obtain ⟨b1, b2, _⟩ := lemma_3_3 κ ℓ₁ D₁ _ hκ hℓ₁ hD₁ hnn hsm a3
      refine ⟨good_congr (good_snoc (by linarith) hG hℓ₁ (Φ 1)
        (wl ++ gapList (pos Bk) (T.sort (· ≤ ·)) 1) (pos Bk (ckpt (T.sort (· ≤ ·)) 1)) (ℓ 2) (D 2)
        True (by rw [a4]; exact b1) hl2 (fun _ => by rw [a4, a5]; exact b2) (Or.inl a6)) ?_, hl2⟩
      have e0 : ckpt (T.sort (· ≤ ·)) 0 = 0 := by simp [ckpt]
      have e := pos_seg Bk 0 (tsn T 0) (htr 0 hk).1 (htr 0 hk).2
      rw [← e, List.take_zero, List.nil_append]
      unfold gapList
      rw [Nat.sub_self, e0, ← ts_ckpt T 0, zero_add]
      simp only [List.append_assoc]
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨c1, c2, c3, c4, c5⟩ := a7 (n + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      refine ⟨good_congr (good_snoc (by linarith) i1 i2 (Φ (n + 2))
        (gapList (pos Bk) (T.sort (· ≤ ·)) (n + 2)) (pos Bk (ckpt (T.sort (· ≤ ·)) (n + 2)))
        (ℓ (n + 3)) (D (n + 3)) True c2 c1 (fun _ => c3) (Or.inr ⟨trivial, c4, c5⟩)) ?_, c1⟩
      have e := pos_seg Bk (tsn T n) (tsn T (n + 1)) (tsn_lt T n (n + 1) (by omega) hn)
        (htr (n + 1) hn).2
      rw [← e]
      unfold gapList
      have e1 : n + 2 - 1 = n + 1 := by omega
      rw [e1, ts_ckpt T n, ts_ckpt T (n + 1)]
      simp only [List.append_assoc]
  have := hmain (T.card - 1) (by omega)
  have e : T.card - 1 + 2 = T.card + 1 := by omega
  rwa [e] at this

/-! ### Extension by a repair -/

lemma good_rep {κ S₀ : ℝ} (hκ : 4 ≤ κ) {Hc : List ℝ} {ℓ₁ D₁ : ℝ} {fl : Prop}
    (hG : Good κ Hc ℓ₁ D₁ fl) (hℓ₁ : 0 ≤ ℓ₁) (hD₁ : 0 < D₁) (W : List ℝ)
    (hW : ∀ x ∈ W, 0 ≤ x) (hWκ : W.sum < κ) (hS : 0 < S₀) (ts : List ℕ)
    (hts : IsRepairSelection S₀ W.length (pos W) ts) (hst : 1 ≤ suffixStart S₀ W.length (pos W))
    (hη : ∀ i ∈ Finset.Icc 1 ts.length,
          0 < etaGap κ (gapList (pos W) ts i) (repairChain κ (pos W) ts ℓ₁ D₁ (i - 1)).1
            (repairChain κ (pos W) ts ℓ₁ D₁ (i - 1)).2 ∧
          0 < (repairChain κ (pos W) ts ℓ₁ D₁ i).2) :
    (∃ fl', Good κ (Hc ++ W.take (ckpt ts ts.length)) (repairChain κ (pos W) ts ℓ₁ D₁ ts.length).1
      (repairChain κ (pos W) ts ℓ₁ D₁ ts.length).2 fl') ∧
      0 ≤ (repairChain κ (pos W) ts ℓ₁ D₁ ts.length).1 ∧
      0 < (repairChain κ (pos W) ts ℓ₁ D₁ ts.length).2 ∧
      suffixStart S₀ W.length (pos W) ≤ ckpt ts ts.length ∧ ckpt ts ts.length ≤ W.length := by
  have hκ0 : 0 < κ := by linarith
  have hck : (∀ i < ts.length, ckpt ts i < ckpt ts (i + 1) ∧ ckpt ts (i + 1) ≤ W.length ∧
      0 < pos W (ckpt ts (i + 1))) ∧ suffixStart S₀ W.length (pos W) ≤ ckpt ts ts.length ∧
      ckpt ts ts.length ≤ W.length := by
    rcases hts with ⟨_, t, rfl, a1, a2, a3⟩ | ⟨_, t₁, t₂, rfl, a0, a1, a2, a3, a4, _⟩
    · refine ⟨?_, by simpa [ckpt] using a1, by simpa [ckpt] using a2⟩
      intro i hi
      have : i = 0 := by simpa using hi
      subst this
      simp only [ckpt, if_true, zero_add, one_ne_zero, if_false, Nat.sub_self, List.getD_cons_zero]
      exact ⟨by omega, a2, by linarith⟩
    · have hr : 1 ≤ W.length := by omega
      have hr' : (0:ℝ) < W.length := by exact_mod_cast hr
      have hθ : 0 < S₀ / (64 * (W.length : ℝ) ^ 2) := by positivity
      refine ⟨?_, by simp [ckpt]; omega, by simpa [ckpt] using a2⟩
      intro i hi
      have : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases this with rfl | rfl
      · simp only [ckpt, if_true, zero_add, one_ne_zero, if_false, Nat.sub_self,
          List.getD_cons_zero]
        exact ⟨by omega, by omega, by linarith⟩
      · simp [ckpt]
        exact ⟨a0, a2, by linarith⟩
  obtain ⟨k1, k2, k3⟩ := hck
  have hgap : ∀ i, ∀ x ∈ gapList (pos W) ts i, 0 ≤ x ∧ x < κ := by
    intro i x hx
    unfold gapList at hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨pos_nonneg hW j, (pos_le_sum hW j).trans_lt hWκ⟩
  have hmain : ∀ i ≤ ts.length, (∃ fl', Good κ (Hc ++ W.take (ckpt ts i))
      (repairChain κ (pos W) ts ℓ₁ D₁ i).1 (repairChain κ (pos W) ts ℓ₁ D₁ i).2 fl') ∧
      0 ≤ (repairChain κ (pos W) ts ℓ₁ D₁ i).1 ∧ 0 < (repairChain κ (pos W) ts ℓ₁ D₁ i).2 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨⟨fl, good_congr hG (by simp [ckpt])⟩, hℓ₁, hD₁⟩
    | succ i ih =>
      intro hi
      obtain ⟨⟨fl', i1⟩, i2, i3⟩ := ih (by omega)
      obtain ⟨m1, m2, m3⟩ := k1 i (by omega)
      obtain ⟨n1, n2⟩ := hη (i + 1) (Finset.mem_Icc.2 ⟨by omega, hi⟩)
      rw [Nat.add_sub_cancel] at n1
      set ℓ := (repairChain κ (pos W) ts ℓ₁ D₁ i).1 with hℓ
      set D := (repairChain κ (pos W) ts ℓ₁ D₁ i).2 with hD
      set gs := gapList (pos W) ts (i + 1) with hgs
      set b := pos W (ckpt ts (i + 1)) with hb
      obtain ⟨p1, p2⟩ := lemma_3_2 κ ℓ D gs (by linarith) i2 i3 (hgap _) n1
      have ch : repairChain κ (pos W) ts ℓ₁ D₁ (i + 1) = (repairEll κ gs ℓ D,
          D * ((1 - 1 / κ) * b * chiGap κ gs * etaGap κ gs ℓ D /
            (2 * (2 + (κ - 1) * (1 - chiGap κ gs))))) := rfl
      have hell : 0 ≤ repairEll κ gs ℓ D := by
        obtain ⟨_, x1, _⟩ := sr_chi_bounds κ hκ0 gs (hgap _)
        have y1 : 0 ≤ (κ - 1) * (1 - chiGap κ gs) := mul_nonneg (by linarith) (by linarith)
        unfold repairEll deltaH
        positivity
      rw [ch] at n2 ⊢
      refine ⟨⟨False, good_congr (good_snoc (by linarith) i1 i2 (repairPhi κ gs ℓ D) gs b
        (repairEll κ gs ℓ D) _ False p1 hell (fun h => h.elim) (Or.inl (fun f hf => ?_))) ?_⟩,
        hell, n2⟩
      · obtain ⟨q1, q2, _⟩ := p2 b m3 f hf
        refine ⟨q1, ?_⟩
        rw [(div_eq_iff i3.ne').1 q2, mul_comm]
      · have e := pos_seg W (ckpt ts i) (ckpt ts (i + 1)) m1 m2
        rw [← e, hgs, hb]
        unfold gapList
        rw [Nat.add_sub_cancel]
        simp only [List.append_assoc]
  obtain ⟨r1, r2, r3⟩ := hmain ts.length le_rfl
  exact ⟨r1, r2, r3, k2, k3⟩

/-! ### The state after some blocks -/

def St (κ S₀ R q : ℝ) (m : ℕ) (H : List ℝ) (B : ℕ) : Prop :=
  ∃ (Hc old new : List ℝ) (ℓ D : ℝ) (fl : Prop) (u v : ℕ), H = Hc ++ (old ++ new) ∧
    Good κ Hc ℓ D fl ∧ 0 ≤ ℓ ∧ 0 < D ∧ ℓ / D ≤ R ∧ old.sum ≤ S₀ / 4 ∧ (old ++ new).sum < S₀ ∧
    old.length ≤ u * m ∧ new.length ≤ v * m ∧
    q ^ B * ((m : ℝ) + 1) ^ (4 * u + 8 * v) ≤ D * ((m : ℝ) + 1) ^ (8 * B)

lemma sr_exists_max (a c w : ℝ) (r : ℕ) (h : ℕ → ℝ) : ∃ T, IsMaximizing a c w r h T := by
  classical
  obtain ⟨T, hT, hm⟩ := Finset.exists_max_image
    ((Finset.Icc 1 r).powerset.filter (fun T => IsAdmissible r h T)) (score a c w h)
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ⟨by simp, by simp⟩⟩⟩
  refine ⟨T, (Finset.mem_filter.1 hT).2, fun T' hT' => hm T' ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT'.1, hT'⟩

set_option maxHeartbeats 2000000 in
lemma St_step {κ β S₀ Cb c0 q : ℝ} {m : ℕ} (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (hm : 1 ≤ m) (hS1 : 1 ≤ S₀) (hCb : 1 ≤ Cb) (ha8 : 8 ≤ aBeta β) (hc1 : 1 ≤ cBeta β)
    (h41 : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      ∀ w : ℝ, 0 ≤ w → ∀ h : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) →
        (IsMaximizing (aBeta β) (cBeta β) w r h ∅ →
          w + ∑ j ∈ Finset.Icc 1 r, h j ≤ Cb * (w + aBeta β * (m : ℝ) ^ pOf (cBeta β))) ∧
        ∀ T : Finset ℕ, T.Nonempty → IsMaximizing (aBeta β) (cBeta β) w r h T →
          (cBeta β * ∑ t ∈ T, (aBeta β + gapSum w h T t + 8) ≤
              Cb * (w + aBeta β * (m : ℝ) ^ pOf (cBeta β)) ∧
            tailSum r h T ≤ Cb * aBeta β * (m : ℝ) ^ pOf (cBeta β)))
    (hamp : 4 * (Cb * aBeta β * (m : ℝ) ^ pOf (cBeta β)) ≤ S₀)
    (h19 : 2 * Cb * S₀ * (128 * (32 * (2 * Cb) + 1)) ≤ κ)
    (h42 : ∀ (r : ℕ) (h : ℕ → ℝ), (∀ t ∈ Finset.Icc 1 r, 0 ≤ h t) →
        S₀ ≤ ∑ t ∈ Finset.Icc 1 r, h t → ∑ t ∈ Finset.Icc 1 r, h t ≤ (2 * Cb) * S₀ →
      ∀ ts : List ℕ, IsRepairSelection S₀ r h ts →
      ∀ ℓ₁ D₁ : ℝ, 0 ≤ ℓ₁ → 0 < D₁ → ℓ₁ / D₁ ≤ 32 * (2 * Cb) →
        (∀ i ∈ Finset.Icc 1 ts.length,
          0 < etaGap κ (gapList h ts i) (repairChain κ h ts ℓ₁ D₁ (i - 1)).1
            (repairChain κ h ts ℓ₁ D₁ (i - 1)).2 ∧
          0 < (repairChain κ h ts ℓ₁ D₁ i).2) ∧
        c0 * ((r : ℝ) + 1) ^ (-4 : ℤ) ≤ (repairChain κ h ts ℓ₁ D₁ ts.length).2 / D₁ ∧
        (repairChain κ h ts ℓ₁ D₁ ts.length).1 / (repairChain κ h ts ℓ₁ D₁ ts.length).2 ≤
          32 * (2 * Cb) ∧
        ∑ t ∈ Finset.Icc (ckpt ts ts.length + 1) r, h t ≤ S₀ / 4)
    (hq0 : 0 < q) (hq8 : q ≤ 1 / 8) (hqc : q ≤ c0) (H Bk : List ℝ) (B : ℕ)
    (hBk : Bk.length ≤ m) (hnn : ∀ x ∈ H ++ Bk, 0 ≤ x)
    (hSt : St κ S₀ (32 * (2 * Cb)) q m H B) : St κ S₀ (32 * (2 * Cb)) q m (H ++ Bk) (B + 1) := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨Hc, old, new, ℓ, D, fl, u, v, rfl, hG, hℓ, hD, hR, ho, hw, hu, hv, hpow⟩ := hSt
  set M : ℝ := (m : ℝ) + 1 with hM
  have hM1 : 1 ≤ M := by rw [hM]; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hM0 : 0 < M := by linarith
  have hBnn : ∀ x ∈ Bk, 0 ≤ x := fun x hx => hnn x (List.mem_append_right _ hx)
  have hwnn : ∀ x ∈ old ++ new, 0 ≤ x := fun x hx =>
    hnn x (List.mem_append_left _ (List.mem_append_right _ hx))
  have honn : ∀ x ∈ old, 0 ≤ x := fun x hx => hwnn x (List.mem_append_left _ hx)
  have hw0 : 0 ≤ (old ++ new).sum := List.sum_nonneg hwnn
  have hqB : 0 < q ^ B := pow_pos hq0 B
  have hD8 : 0 < D * M ^ (8 * B) := by positivity
  have hstay : q ^ (B + 1) * M ^ (4 * u + 8 * (v + 1)) ≤ D * M ^ (8 * (B + 1)) := by
    have e1 : q ^ (B + 1) * M ^ (4 * u + 8 * (v + 1)) =
        q * (q ^ B * M ^ (4 * u + 8 * v)) * M ^ 8 := by ring
    have e2 : D * M ^ (8 * (B + 1)) = 1 * (D * M ^ (8 * B)) * M ^ 8 := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (by linarith) hpow (by positivity) zero_le_one
  rcases Nat.eq_zero_or_pos Bk.length with h0 | h0
  · have hB0 : Bk = [] := List.length_eq_zero_iff.1 h0
    subst hB0
    refine ⟨Hc, old, new, ℓ, D, fl, u, v + 1, by simp, hG, hℓ, hD, hR, ho, hw, hu, ?_, hstay⟩
    rw [add_mul, one_mul]
    exact hv.trans (Nat.le_add_right _ _)
  set w := (old ++ new).sum with hwdef
  set A := aBeta β * (m : ℝ) ^ pOf (cBeta β) with hA
  have hA0 : 0 ≤ A := by positivity
  have hamp' : 4 * (Cb * A) ≤ S₀ := by rw [hA]; linarith
  have hACb : A ≤ Cb * A := le_mul_of_one_le_left hA0 hCb
  have hwA : Cb * (w + A) ≤ 2 * Cb * S₀ := by
    have : w + A ≤ 2 * S₀ := by linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ Cb by linarith)
    linarith
  have hposnn : ∀ j ∈ Finset.Icc 1 Bk.length, 0 ≤ pos Bk j := fun j _ => pos_nonneg hBnn j
  obtain ⟨T, hT⟩ := sr_exists_max (aBeta β) (cBeta β) w Bk.length (pos Bk)
  obtain ⟨p1, p2⟩ := h41 Bk.length h0 hBk w hw0 (pos Bk) hposnn
  rcases T.eq_empty_or_nonempty with hTe | hTn
  · subst hTe
    have hs := p1 hT
    rw [pos_sum] at hs
    have hs2 : w + Bk.sum ≤ 2 * Cb * S₀ := hs.trans hwA
    have hsW : (old ++ (new ++ Bk)).sum = w + Bk.sum := by
      rw [← List.append_assoc, List.sum_append]
    by_cases hlt : w + Bk.sum < S₀
    · refine ⟨Hc, old, new ++ Bk, ℓ, D, fl, u, v + 1, by simp, hG, hℓ, hD, hR, ho,
        by rw [hsW]; exact hlt, hu, ?_, hstay⟩
      rw [List.length_append, add_mul, one_mul]; omega
    · push Not at hlt
      set W := old ++ (new ++ Bk) with hW
      have hWnn : ∀ x ∈ W, 0 ≤ x := by
        intro x hx
        rw [hW, ← List.append_assoc] at hx
        rcases List.mem_append.1 hx with h | h
        · exact hwnn x h
        · exact hBnn x h
      have hWl : W.length = old.length + (new.length + Bk.length) := by simp [hW]
      have hWκ : W.sum < κ := by
        rw [hsW]
        have : 0 < 2 * Cb * S₀ := by positivity
        have h2 := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 128 * (32 * (2 * Cb) + 1) by linarith) this.le
        linarith
      have hdrop : (W.drop old.length).sum = (new ++ Bk).sum := by simp [hW]
      have hsplit : W.sum = old.sum + (new ++ Bk).sum := by rw [hW, List.sum_append]
      have hnewsum : S₀ / 8 < (new ++ Bk).sum := by rw [hsW] at hsplit; linarith
      obtain ⟨ts, hts, hst⟩ := sel_rule S₀ (by linarith) W.length (pos W)
        (fun j _ => pos_nonneg hWnn j) old.length (by omega)
        (by rw [pos_drop_sum W (new.length + Bk.length) old.length (by omega), hdrop]
            exact hnewsum)
      obtain ⟨g1, g2, g3, g4⟩ := h42 W.length (pos W) (fun j _ => pos_nonneg hWnn j)
        (by rw [pos_sum, hsW]; exact hlt) (by rw [pos_sum, hsW]; exact hs2) ts hts ℓ D hℓ hD hR
      obtain ⟨⟨fl', r1⟩, r2, r3, r4, r5⟩ := good_rep hκ hG hℓ hD W hWnn hWκ (by linarith) ts hts
        (by omega) g1
      set D' := (repairChain κ (pos W) ts ℓ D ts.length).2
      set tq := ckpt ts ts.length
      have hds : (W.drop tq).sum ≤ S₀ / 4 := by
        rw [← pos_drop_sum W (W.length - tq) tq (by omega)]; exact g4
      refine ⟨Hc ++ W.take tq, W.drop tq, [], _, D', fl', v + 1, 0, ?_, r1, r2, r3, g3, hds, ?_, ?_,
        by simp, ?_⟩
      · rw [List.append_nil, List.append_assoc Hc (W.take tq), List.take_append_drop, hW]
        simp only [List.append_assoc]
      · rw [List.append_nil]; linarith
      · rw [List.length_drop]
        have : W.length - tq ≤ new.length + Bk.length := by omega
        rw [add_mul, one_mul]; omega
      · rw [le_div_iff₀ hD] at g2
        set X := (W.length : ℝ) + 1 with hX
        have hX0 : 0 < X := by positivity
        have hXM : X ≤ M ^ (u + v + 1) := by
          have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ (m:ℝ) by
            have : (0:ℝ) ≤ m := Nat.cast_nonneg m
            linarith) (u + v + 1)
          have h2 : W.length ≤ (u + v + 1) * m := by rw [hWl, add_mul, add_mul, one_mul]; omega
          have h3 : (W.length : ℝ) ≤ ((u + v + 1 : ℕ) : ℝ) * m := by exact_mod_cast h2
          rw [hX, hM, add_comm (m:ℝ) 1]
          linarith
        have hX4 : X ^ 4 ≤ M ^ (4 * (u + v + 1)) := by
          rw [mul_comm 4, pow_mul]; exact pow_le_pow_left₀ hX0.le hXM 4
        have hc0D : c0 * D ≤ D' * X ^ 4 := by
          have e : X ^ (-4 : ℤ) = (X ^ 4)⁻¹ := by
            rw [zpow_neg]; norm_cast
          rw [e] at g2
          have h1 := mul_le_mul_of_nonneg_right g2 (show 0 ≤ X ^ 4 by positivity)
          have e2 : c0 * (X ^ 4)⁻¹ * D * X ^ 4 = c0 * D := by field_simp
          linarith
        have h1 : c0 * D ≤ D' * M ^ (4 * (u + v + 1)) :=
          hc0D.trans (mul_le_mul_of_nonneg_left hX4 r3.le)
        have h2 : q * (q ^ B * M ^ (4 * u + 8 * v)) ≤ c0 * (D * M ^ (8 * B)) :=
          mul_le_mul hqc hpow (by positivity) (by linarith)
        have h3 : c0 * (D * M ^ (8 * B)) ≤ D' * M ^ (4 * (u + v + 1)) * M ^ (8 * B) := by
          have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ M ^ (8 * B) by positivity)
          linarith
        have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) (show 0 ≤ M ^ 8 by positivity)
        have h5 : 0 < M ^ (4 * (u + v + 1)) := by positivity
        refine le_of_mul_le_mul_right ?_ h5
        have e3 : q ^ (B + 1) * M ^ (4 * (v + 1) + 8 * 0) * M ^ (4 * (u + v + 1)) =
            q * (q ^ B * M ^ (4 * u + 8 * v)) * M ^ 8 := by ring
        have e4 : D' * M ^ (8 * (B + 1)) * M ^ (4 * (u + v + 1)) =
            D' * M ^ (4 * (u + v + 1)) * M ^ (8 * B) * M ^ 8 := by ring
        rw [e3, e4]; exact h4
  · obtain ⟨s1, s2⟩ := p2 T hTn hT
    have hk : 0 < T.card := Finset.card_pos.2 hTn
    have hs1 := s1.trans hwA
    set Sg := ∑ t ∈ T, (aBeta β + gapSum w (pos Bk) T t + 8) with hSg
    have hgn : ∀ t ∈ T, 0 ≤ gapSum w (pos Bk) T t := fun t ht =>
      ts_gap_nonneg w hw0 Bk.length (pos Bk) hposnn T t (Finset.mem_Icc.1 (hT.1.1 ht)).2
    have hSg0 : 0 ≤ Sg := Finset.sum_nonneg (fun t ht => by have := hgn t ht; linarith)
    have h19' : cBeta β / κ * Sg ≤ 1 / (128 * (32 * (2 * Cb) + 1)) := by
      have e : cBeta β / κ * Sg = cBeta β * Sg / κ := by ring
      rw [e, div_le_div_iff₀ hκ0 (by positivity)]
      have := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ 128 * (32 * (2 * Cb) + 1) by positivity)
      linarith
    obtain ⟨ℓs, Ds, Φ, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := lemma_5_1 κ β hκ hβ0 hβ (old ++ new)
      hwnn Bk.length (pos Bk) hposnn T hTn hT (32 * (2 * Cb)) ℓ D (by positivity) hℓ hD hR h19'
    have hgs : (tsg (old ++ new) (pos Bk) T 0) = (old ++ new) ++
        gapList (pos Bk) (T.sort (· ≤ ·)) 1 := by simp [tsg]
    have hgsum := tsg_sum (old ++ new) Bk.length (pos Bk) T hT.1.1 0 hk
    rw [hgs] at hgsum
    have ht0 := tsn_mem T 0 hk
    obtain ⟨g1, g2⟩ := good_51 hκ hG hℓ hD (old ++ new) Bk T hTn hT.1.1
      (by
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact hwnn x h
        · unfold gapList at h
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
          exact pos_nonneg hBnn j)
      (by
        rw [hgsum, div_le_iff₀ hκ0]
        have h1 : aBeta β + gapSum w (pos Bk) T (tsn T 0) + 8 ≤ Sg :=
          Finset.single_le_sum (f := fun t => aBeta β + gapSum w (pos Bk) T t + 8)
            (fun t ht => by
              have := hgn t ht
              change 0 ≤ aBeta β + gapSum w (pos Bk) T t + 8
              linarith) ht0
        have h2 : Sg ≤ cBeta β * Sg := le_mul_of_one_le_left hSg0 hc1
        have h3 : 0 < 2 * Cb * S₀ := by positivity
        have h4 : 2 * Cb * S₀ * 128 ≤ κ := by
          have := mul_le_mul_of_nonneg_left (show (128:ℝ) ≤ 128 * (32 * (2 * Cb) + 1) by linarith) h3.le
          linarith
        linarith)
      (by rw [← zero_add 1, ts_ckpt]; have := hT.1.2 _ ht0; linarith) ℓs Ds Φ a1 a2
      (by have := a3 1 (Finset.mem_Icc.2 ⟨le_rfl, hk⟩); rwa [if_pos rfl, a1, a2] at this)
      a4 a5 a6 a7
    set tk := tsn T (T.card - 1) with htk
    have htkm := tsn_mem T (T.card - 1) (by omega)
    have htkr := Finset.mem_Icc.1 (hT.1.1 htkm)
    have hlast : ∀ x ∈ T, x ≤ tk := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := tsn_ex T x hx
      rcases Nat.lt_or_ge n (T.card - 1) with h4 | h4
      · exact (tsn_lt T n _ h4 (by omega)).le
      · have : n = T.card - 1 := by omega
        rw [this]
    have hsc : 1 ≤ score (aBeta β) (cBeta β) w (pos Bk) T := by
      have h1 := hT.2 ∅ ⟨by simp, by simp⟩
      simpa [score] using h1
    rw [a2] at a8
    have hD' : D / 8 ≤ Ds (T.card + 1) := by
      have h1 : 1 / 8 ≤ Ds (T.card + 1) / D := le_trans (by linarith) a8
      rw [le_div_iff₀ hD] at h1; linarith
    have hds : (Bk.drop tk).sum ≤ S₀ / 4 := by
      rw [← pos_drop_sum Bk (Bk.length - tk) tk (by omega)]
      have e : ∑ j ∈ Finset.Icc (tk + 1) Bk.length, pos Bk j = tailSum Bk.length (pos Bk) T := by
        unfold tailSum
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by omega, h2⟩, fun t ht => by have := hlast t ht; omega⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have := h3 _ htkm
          exact ⟨by omega, h2⟩
      rw [e]
      linarith
    refine ⟨Hc ++ ((old ++ new) ++ Bk.take tk), Bk.drop tk, [], ℓs (T.card + 1), Ds (T.card + 1),
      True, 1, 0, ?_, g1, g2, by linarith, a9.trans (by linarith), hds, ?_, ?_, by simp, ?_⟩
    · rw [List.append_nil]
      simp only [List.append_assoc, List.take_append_drop]
    · rw [List.append_nil]; linarith
    · rw [List.length_drop]; omega
    · have h1 : q ^ B ≤ D * M ^ (8 * B) := by
        refine le_trans ?_ hpow
        exact le_mul_of_one_le_right hqB.le (one_le_pow₀ hM1)
      have h2 : q * q ^ B ≤ 1 / 8 * (D * M ^ (8 * B)) := mul_le_mul hq8 h1 hqB.le (by norm_num)
      have h3 : 1 / 8 * (D * M ^ (8 * B)) ≤ Ds (T.card + 1) * M ^ (8 * B) := by
        have := mul_le_mul_of_nonneg_right hD' (show 0 ≤ M ^ (8 * B) by positivity)
        linarith
      have h4 : M ^ 4 ≤ M ^ 8 := pow_le_pow_right₀ hM1 (by norm_num)
      have h5 : 0 ≤ Ds (T.card + 1) * M ^ (8 * B) := by
        have : 0 < Ds (T.card + 1) := by linarith
        positivity
      calc q ^ (B + 1) * M ^ (4 * 1 + 8 * 0) = (q * q ^ B) * M ^ 4 := by ring
        _ ≤ (Ds (T.card + 1) * M ^ (8 * B)) * M ^ 8 :=
            mul_le_mul (h2.trans h3) h4 (by positivity) h5
        _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem proposition_5_3 :
    ∃ cs C ξ : ℝ, 0 < cs ∧ 0 < C ∧ 0 < ξ ∧
      ∀ β κ : ℝ, 0 < β → β ≤ 1 / 4 → 4 ≤ κ →
        1 ≤ ξ * κ → 1 ≤ ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ →
        ∀ H : List ℝ, 1 ≤ H.length → (∀ x ∈ H, 0 ≤ x) →
          ENNReal.ofReal (Real.exp (-C * (1 + (H.length : ℝ) /
              ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊) *
              Real.log (⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ + 1))) ≤
            worstDist κ H := by
  obtain ⟨Cb', hCb'⟩ := lemma_4_1
  set Cb := max Cb' 1 with hCbd
  have hCb1 : 1 ≤ Cb := le_max_right _ _
  have hCb0 : 0 < Cb := by linarith
  obtain ⟨ξ₀, c0, hξ0, hξ1, hc0, h42⟩ := lemma_4_2 (2 * Cb) (by linarith)
  set ξ := min (ξ₀ / (2 * Cb)) (1 / (2 * Cb * (128 * (32 * (2 * Cb) + 1)))) with hξd
  have hξp : 0 < ξ := by rw [hξd]; positivity
  have hξa : ξ ≤ ξ₀ / (2 * Cb) := min_le_left _ _
  have hξb : ξ ≤ 1 / (2 * Cb * (128 * (32 * (2 * Cb) + 1))) := min_le_right _ _
  have hξle : ξ ≤ 1 / 2 := by
    refine hξa.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set cs := ξ / (4 * Cb) with hcs
  have hcsp : 0 < cs := by positivity
  have hcs1 : cs ≤ 1 := by
    rw [hcs, div_le_one (by positivity)]; linarith
  set q := min (1 / 8) c0 with hqd
  have hq0 : 0 < q := by rw [hqd]; positivity
  have hq8 : q ≤ 1 / 8 := min_le_left _ _
  have hqc : q ≤ c0 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlq : 0 < Real.log (1 / q) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hq0]; linarith
  refine ⟨cs, 2 * Real.log (1 / q) / Real.log 2 + 18, ξ, hcsp, by positivity, hξp, ?_⟩
  intro β κ hβ0 hβ hκ hS1 hm1 H hn hH
  have hκ0 : 0 < κ := by linarith
  set m := ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ with hmd
  have hc1 : 1 ≤ cBeta β := by
    unfold cBeta
    have h1 : 1 ≤ Real.sqrt (1 + 2 * β) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  have hc2 : cBeta β ≤ 2 := by
    unfold cBeta
    have : Real.sqrt (1 + 2 * β) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    linarith
  have ha8 : 8 ≤ aBeta β := by
    unfold aBeta
    have := Real.exp_pos ((Real.sqrt 2 * RBeta β - β) / β)
    linarith
  have ha0 : 0 < aBeta β := by linarith
  have hp1 : 1 ≤ pOf (cBeta β) := by
    unfold pOf
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    have : 1 ≤ Real.sqrt (1 + cBeta β) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  set p := pOf (cBeta β) with hp
  have hp0 : 0 < p := by linarith
  have hmle : (m : ℝ) ≤ cs * (κ / aBeta β) ^ (1 / p) := Nat.floor_le (by positivity)
  have hamp : aBeta β * (m : ℝ) ^ p ≤ cs * κ := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg m) hmle hp0.le
    rw [Real.mul_rpow hcsp.le (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
    have h2 : cs ^ p ≤ cs := by
      calc cs ^ p ≤ cs ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hcsp hcs1 hp1
        _ = cs := Real.rpow_one _
    have h3 : (m : ℝ) ^ p ≤ cs * (κ / aBeta β) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    calc aBeta β * (m : ℝ) ^ p ≤ aBeta β * (cs * (κ / aBeta β)) :=
          mul_le_mul_of_nonneg_left h3 ha0.le
      _ = cs * κ := by field_simp
  have hamp4 : 4 * (Cb * aBeta β * (m : ℝ) ^ p) ≤ ξ * κ := by
    have h1 := mul_le_mul_of_nonneg_left hamp (show 0 ≤ 4 * Cb by positivity)
    have h2 : 4 * Cb * (cs * κ) = ξ * κ := by rw [hcs]; field_simp
    linarith
  have hS0 : 0 < ξ * κ := by positivity
  have h19 : 2 * Cb * (ξ * κ) * (128 * (32 * (2 * Cb) + 1)) ≤ κ := by
    have h1 : ξ * (2 * Cb * (128 * (32 * (2 * Cb) + 1))) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hξb
    have := mul_le_mul_of_nonneg_right h1 hκ0.le
    linarith
  have hS42 : ξ * κ ≤ ξ₀ * κ / (2 * Cb) := by
    have := mul_le_mul_of_nonneg_right hξa hκ0.le
    calc _ ≤ _ := this
      _ = _ := by ring
  have hstep : ∀ (H Bk : List ℝ) (B : ℕ), Bk.length ≤ m → (∀ x ∈ H ++ Bk, 0 ≤ x) →
      St κ (ξ * κ) (32 * (2 * Cb)) q m H B →
      St κ (ξ * κ) (32 * (2 * Cb)) q m (H ++ Bk) (B + 1) := by
    intro H Bk B h1 h2 h3
    refine St_step hκ hβ0 hβ hm1 hS1 hCb1 ha8 hc1 ?_ hamp4 h19 (h42 κ (ξ * κ) hκ hS1 hS42) hq0 hq8
      hqc H Bk B h1 h2 h3
    intro r hr1 hr2 w hw h hh
    obtain ⟨k1, k2⟩ := hCb' (aBeta β) (cBeta β) ha8 hc1 hc2 m r hm1 hr1 hr2 w hw h hh
    have hle : Cb' ≤ Cb := le_max_left _ _
    have hA : 0 ≤ aBeta β * (m : ℝ) ^ p := by positivity
    have q1 : Cb' * (w + aBeta β * (m : ℝ) ^ p) ≤ Cb * (w + aBeta β * (m : ℝ) ^ p) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    have q2 : Cb' * aBeta β * (m : ℝ) ^ p ≤ Cb * aBeta β * (m : ℝ) ^ p := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hle hA
    refine ⟨fun h0 => (k1 h0).trans q1, fun T hT1 hT2 => ?_⟩
    obtain ⟨⟨k3, k4⟩, _⟩ := k2 T hT1 hT2
    exact ⟨k3.trans q1, k4.trans q2⟩
  have hall : ∀ N : ℕ, ∀ H : List ℝ, H.length ≤ N * m → (∀ x ∈ H, 0 ≤ x) →
      St κ (ξ * κ) (32 * (2 * Cb)) q m H N := by
    intro N
    induction N with
    | zero =>
      intro H hl _
      have : H = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      refine ⟨[], [], [], 0, 1, True, 0, 0, rfl, good_nil κ, le_rfl, one_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [zero_div]; positivity
      · simp only [List.sum_nil]; positivity
      · simpa using hS0
      · simp
      · simp
      · simp
    | succ N ih =>
      intro H hl hH
      have h1 := ih (H.take (N * m)) (by rw [List.length_take]; exact min_le_left _ _)
        (fun x hx => hH x (List.mem_of_mem_take hx))
      have h2 := hstep (H.take (N * m)) (H.drop (N * m)) N
        (by rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega)
        (by rw [List.take_append_drop]; exact hH) h1
      rwa [List.take_append_drop] at h2
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  set N := ⌈(H.length : ℝ) / m⌉₊ with hNd
  have hN1 : (H.length : ℝ) / m ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 1 + (H.length : ℝ) / m := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (H.length : ℝ) / m by positivity)
    linarith
  have hN3 : H.length ≤ N * m := by
    rw [div_le_iff₀ (by linarith)] at hN1; exact_mod_cast hN1
  have hNp : (1:ℝ) ≤ N := by
    have h1 : 0 < (H.length : ℝ) / m := by
      have : (1:ℝ) ≤ H.length := by exact_mod_cast hn
      positivity
    have : 0 < N := Nat.ceil_pos.2 h1
    exact_mod_cast this
  obtain ⟨Hc, old, new, ℓ, D, fl, u, v, hHe, hG, hℓ, hD, _, _, hw, _, _, hpow⟩ := hall N H hN3 hH
  have htlnn : ∀ x ∈ old ++ new, 0 ≤ x := fun x hx => hH x (by
    rw [hHe]; exact List.mem_append_right _ hx)
  have hfin := good_final (by linarith : (1:ℝ) ≤ κ) hG hℓ hD (old ++ new) htlnn (by
    rw [div_le_iff₀ hκ0]
    have := mul_le_mul_of_nonneg_right hξle hκ0.le
    linarith)
  rw [← hHe] at hfin
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hfin
  -- the numerical estimate
  set M : ℝ := (m : ℝ) + 1 with hM
  have hM2 : 2 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hlM : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM2
  have hDl : q ^ N ≤ D * M ^ (8 * N) := by
    refine le_trans ?_ hpow
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have hlogD : (N : ℝ) * Real.log q ≤ Real.log D + 8 * N * Real.log M := by
    have h1 := Real.log_le_log (by positivity) hDl
    rw [Real.log_pow, Real.log_mul hD.ne' (by positivity), Real.log_pow] at h1
    push_cast at h1; linarith
  have e4 : D ^ 2 / 4 = Real.exp (2 * Real.log D - 2 * Real.log 2) := by
    rw [Real.exp_sub, two_mul, two_mul, Real.exp_add, Real.exp_add, Real.exp_log hD,
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
    ring
  rw [e4, Real.exp_le_exp]
  have hlq' : Real.log (1 / q) = -Real.log q := by rw [one_div, Real.log_inv]
  set L := Real.log M with hL
  set a := Real.log (1 / q) with ha
  have hL0 : 0 < L := by linarith
  have h1 : a ≤ a / Real.log 2 * L := by
    have : a = a / Real.log 2 * Real.log 2 := by field_simp
    calc a = a / Real.log 2 * Real.log 2 := this
      _ ≤ _ := mul_le_mul_of_nonneg_left hlM (by positivity)
  have h2 : (N:ℝ) * a ≤ N * (a / Real.log 2 * L) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : L ≤ N * L := le_mul_of_one_le_left hL0.le hNp
  have h4 : (2 * a / Real.log 2 + 18) * N * L ≤
      (2 * a / Real.log 2 + 18) * (1 + (H.length : ℝ) / m) * L := by
    apply mul_le_mul_of_nonneg_right _ hL0.le
    exact mul_le_mul_of_nonneg_left hN2 (by positivity)
  have h5 : (2 * a / Real.log 2 + 18) * N * L = 2 * (N * (a / Real.log 2 * L)) + 18 * (N * L) := by
    ring
  have h6 : -(2 * a / Real.log 2 + 18) * (1 + (H.length : ℝ) / m) * L =
      -((2 * a / Real.log 2 + 18) * (1 + (H.length : ℝ) / m) * L) := by ring
  rw [h6]
  have h7 : (N:ℝ) * a = -(N * Real.log q) := by rw [hlq']; ring
  linarith

end P_proposition_5_3

open P_proposition_5_3 (proposition_5_3)
open scoped InnerProductSpace

open SilverRateSC

/-! ### Concatenation of schedules -/

lemma sm_run {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (A B : List ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : SilverRateLB.gdRun F (A ++ B) x =
      SilverRateLB.gdRun F B (SilverRateLB.gdRun F A x) := by
  unfold SilverRateLB.gdRun; rw [List.foldl_append]

lemma sm_gradz {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {xs : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ y, F xs ≤ F y) : gradient F xs = 0 := by
  have hm : IsLocalMin F xs := Filter.Eventually.of_forall hmin
  unfold gradient
  rw [hm.fderiv_eq_zero, map_zero]

lemma sm_fix {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {xs : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ y, F xs ≤ F y) (B : List ℝ) : SilverRateLB.gdRun F B xs = xs := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    unfold SilverRateLB.gdRun at ih ⊢
    rw [List.foldl_cons, sm_gradz hmin, smul_zero, sub_zero, ih]

lemma sm_lower {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hF : HighResODE.NAGSC.IsS1 F μ 1) {xs : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ y, F xs ≤ F y) (y : EuclideanSpace ℝ (Fin d)) :
    μ / 2 * ‖y - xs‖ ^ 2 ≤ F y - F xs := by
  have := hF.strongly_convex xs y
  rw [sm_gradz hmin, inner_zero_left] at this
  linarith

lemma sm_upper {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hF : HighResODE.NAGSC.IsS1 F μ 1) {xs : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ y, F xs ≤ F y) (y : EuclideanSpace ℝ (Fin d)) :
    F y - F xs ≤ ‖y - xs‖ ^ 2 := by
  have h1 := hF.isF1.convex y xs
  have h2 := hF.isF1.lipschitz_gradient y xs
  rw [sm_gradz hmin, sub_zero, one_mul] at h2
  have h3 : -(‖gradient F y‖ * ‖xs - y‖) ≤ ⟪gradient F y, xs - y⟫_ℝ :=
    (abs_le.1 (abs_real_inner_le_norm _ _)).1
  rw [norm_sub_rev xs y] at h3
  have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (y - xs))
  nlinarith

lemma sm_distM (κ : ℝ) (A B : List ℝ) :
    worstDist κ (A ++ B) ≤ worstDist κ A * worstDist κ B := by
  conv_lhs => unfold worstDist
  refine iSup_le fun d => iSup_le fun F => iSup_le fun hF => iSup_le fun xs => iSup_le fun hmin =>
    iSup_le fun x₀ => iSup_le fun hne => ?_
  have h0 : 0 < ‖x₀ - xs‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [sm_run]
  set z := SilverRateLB.gdRun F A x₀ with hz
  by_cases hzx : z = xs
  · rw [hzx, sm_fix hmin]; simp
  · have h1 : 0 < ‖z - xs‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
    have e : ‖SilverRateLB.gdRun F B z - xs‖ ^ 2 / ‖x₀ - xs‖ ^ 2 =
        ‖z - xs‖ ^ 2 / ‖x₀ - xs‖ ^ 2 * (‖SilverRateLB.gdRun F B z - xs‖ ^ 2 / ‖z - xs‖ ^ 2) := by
      field_simp
    rw [e, ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul'
    · unfold worstDist
      exact le_iSup_of_le d (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le xs
        (le_iSup_of_le hmin (le_iSup_of_le x₀ (le_iSup_of_le hne le_rfl))))))
    · unfold worstDist
      exact le_iSup_of_le d (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le xs
        (le_iSup_of_le hmin (le_iSup_of_le z (le_iSup_of_le hzx le_rfl))))))

lemma sm_gappos {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hF : HighResODE.NAGSC.IsS1 F μ 1) {xs : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ y, F xs ≤ F y) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ xs) : 0 < F y - F xs := by
  have h1 : 0 < ‖y - xs‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h2 := sm_lower hF hmin y
  have h3 : 0 < μ / 2 * ‖y - xs‖ ^ 2 := by have := hF.mu_pos; positivity
  linarith

lemma sm_gapM (κ : ℝ) (A B : List ℝ) :
    worstGap κ (A ++ B) ≤ worstGap κ A * worstGap κ B := by
  conv_lhs => unfold worstGap
  refine iSup_le fun d => iSup_le fun F => iSup_le fun hF => iSup_le fun xs => iSup_le fun hmin =>
    iSup_le fun x₀ => iSup_le fun hne => ?_
  have h0 := sm_gappos hF hmin hne
  rw [sm_run]
  set z := SilverRateLB.gdRun F A x₀ with hz
  by_cases hzx : z = xs
  · rw [hzx, sm_fix hmin]; simp
  · have h1 := sm_gappos hF hmin hzx
    have e : (F (SilverRateLB.gdRun F B z) - F xs) / (F x₀ - F xs) =
        (F z - F xs) / (F x₀ - F xs) * ((F (SilverRateLB.gdRun F B z) - F xs) / (F z - F xs)) := by
      field_simp
    rw [e, ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul'
    · unfold worstGap
      exact le_iSup_of_le d (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le xs
        (le_iSup_of_le hmin (le_iSup_of_le x₀ (le_iSup_of_le hne le_rfl))))))
    · unfold worstGap
      exact le_iSup_of_le d (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le xs
        (le_iSup_of_le hmin (le_iSup_of_le z (le_iSup_of_le hzx le_rfl))))))

lemma sm_dg (κ : ℝ) (hκ : 0 < κ) (H : List ℝ) :
    worstDist κ H ≤ ENNReal.ofReal (2 * κ) * worstGap κ H := by
  conv_lhs => unfold worstDist
  refine iSup_le fun d => iSup_le fun F => iSup_le fun hF => iSup_le fun xs => iSup_le fun hmin =>
    iSup_le fun x₀ => iSup_le fun hne => ?_
  have h0 : 0 < ‖x₀ - xs‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 := sm_gappos hF hmin hne
  have h2 := sm_lower hF hmin (SilverRateLB.gdRun F H x₀)
  have h3 := sm_upper hF hmin x₀
  set z := SilverRateLB.gdRun F H x₀
  have h4 : ‖z - xs‖ ^ 2 / ‖x₀ - xs‖ ^ 2 ≤ 2 * κ * ((F z - F xs) / (F x₀ - F xs)) := by
    have e : ‖z - xs‖ ^ 2 ≤ 2 * κ * (F z - F xs) := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * κ by positivity)
      have e2 : 2 * κ * (κ⁻¹ / 2 * ‖z - xs‖ ^ 2) = ‖z - xs‖ ^ 2 := by field_simp
      linarith
    rw [← mul_div_assoc]
    exact div_le_div₀ ((sq_nonneg _).trans e) e h1 h3
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  unfold worstGap
  exact le_iSup_of_le d (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le xs
    (le_iSup_of_le hmin (le_iSup_of_le x₀ (le_iSup_of_le hne le_rfl))))))

/-- the schedule repeated `N + 1` times -/
def rep (H : List ℝ) : ℕ → List ℝ
  | 0 => H
  | N + 1 => rep H N ++ H

lemma rep_len (H : List ℝ) (N : ℕ) : (rep H N).length = (N + 1) * H.length := by
  induction N with
  | zero => simp [rep]
  | succ N ih => rw [rep, List.length_append, ih]; ring

lemma rep_mem (H : List ℝ) (N : ℕ) : ∀ x ∈ rep H N, x ∈ H := by
  induction N with
  | zero => intro x hx; exact hx
  | succ N ih =>
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact ih x h
    · exact h

lemma rep_pow (Q : List ℝ → ENNReal) (hQ : ∀ A B, Q (A ++ B) ≤ Q A * Q B) (H : List ℝ) (N : ℕ) :
    Q (rep H N) ≤ Q H ^ (N + 1) := by
  induction N with
  | zero => simp [rep]
  | succ N ih =>
    rw [rep, pow_succ]
    exact (hQ _ _).trans (mul_le_mul' ih le_rfl)

/-- removing a constant factor by repetition -/
lemma sm_root (Q : ENNReal) (a b : ℝ)
    (h : ∀ N : ℕ, ENNReal.ofReal (Real.exp (-a - b * (N + 1))) ≤ Q ^ (N + 1)) :
    ENNReal.ofReal (Real.exp (-b)) ≤ Q := by
  by_cases hQ : Q = ⊤
  · rw [hQ]; exact le_top
  have h2 : ∀ N : ℕ, Real.exp (-a - b * (N + 1)) ≤ Q.toReal ^ (N + 1) := by
    intro N
    have := h N
    rw [← ENNReal.ofReal_toReal hQ, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this
  have hQ0 : 0 < Q.toReal := by
    have := h2 0
    rw [zero_add, pow_one] at this
    exact (Real.exp_pos _).trans_le this
  apply (ENNReal.ofReal_le_iff_le_toReal hQ).2
  rw [← Real.le_log_iff_exp_le hQ0]
  have h3 : ∀ N : ℕ, -a - b * (N + 1) ≤ (N + 1) * Real.log Q.toReal := by
    intro N
    have := (Real.le_log_iff_exp_le (by positivity)).2 (h2 N)
    rw [Real.log_pow] at this
    push_cast at this; exact this
  by_contra hcon
  push Not at hcon
  set g := -b - Real.log Q.toReal with hg
  have hg0 : 0 < g := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (a / g)
  rw [div_lt_iff₀ hg0] at hN
  have h4 := h3 N
  have h5 : (N + 1) * g ≤ a := by rw [hg]; linarith
  nlinarith

theorem solution :
    ∃ cs C ξ : ℝ, 0 < cs ∧ 0 < C ∧ 0 < ξ ∧
      ∀ β κ : ℝ, 0 < β → β ≤ 1 / 4 → 4 ≤ κ →
        1 ≤ ξ * κ → 1 ≤ ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ →
        ∀ H : List ℝ, 1 ≤ H.length → (∀ x ∈ H, 0 ≤ x) →
          ENNReal.ofReal (Real.exp (-C * (1 + (H.length : ℝ) /
              ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊) *
              Real.log (⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ + 1))) ≤
            worstDist κ H ∧
          ENNReal.ofReal (Real.exp (-(C * H.length /
              ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊) *
              Real.log (⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ + 1))) ≤
            min (worstDist κ H) (worstGap κ H) := by
  obtain ⟨cs, C, ξ, h1, h2, h3, h4⟩ := proposition_5_3
  refine ⟨cs, C, ξ, h1, h2, h3, fun β κ hβ0 hβ hκ hS hm H hn hH => ?_⟩
  have key := h4 β κ hβ0 hβ hκ hS hm
  refine ⟨key H hn hH, ?_⟩
  set m := ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊
  have hκ0 : 0 < κ := by linarith
  set L := Real.log ((m : ℝ) + 1)
  have hrep : ∀ N : ℕ, ENNReal.ofReal (Real.exp (-(C * L) - C * H.length / m * L * (N + 1))) ≤
      worstDist κ (rep H N) := by
    intro N
    have := key (rep H N) (by rw [rep_len]; nlinarith) (fun x hx => hH x (rep_mem H N x hx))
    rw [rep_len] at this
    refine le_trans (le_of_eq ?_) this
    congr 2
    push_cast
    ring
  have e : -(C * (H.length : ℝ) / m) * L = -(C * H.length / m * L) := by ring
  rw [e]
  apply le_min
  · apply sm_root _ (C * L)
    intro N
    exact (hrep N).trans (rep_pow _ (sm_distM κ) H N)
  · apply sm_root _ (C * L + Real.log (2 * κ))
    intro N
    have h5 := (hrep N).trans (sm_dg κ hκ0 (rep H N))
    have h6 : ENNReal.ofReal (Real.exp (-(C * L + Real.log (2 * κ)) -
        C * H.length / m * L * (N + 1))) ≤ worstGap κ (rep H N) := by
      have h2κ : 0 < 2 * κ := by positivity
      have e1 : Real.exp (-(C * L) - C * H.length / m * L * (N + 1)) =
          2 * κ * Real.exp (-(C * L + Real.log (2 * κ)) - C * H.length / m * L * (N + 1)) := by
        have e2 : -(C * L) - C * (H.length : ℝ) / m * L * (N + 1) = Real.log (2 * κ) +
            (-(C * L + Real.log (2 * κ)) - C * H.length / m * L * (N + 1)) := by ring
        rw [e2, Real.exp_add, Real.exp_log h2κ]
      rw [e1, ENNReal.ofReal_mul h2κ.le] at h5
      refine (ENNReal.mul_le_mul_iff_right ?_ ENNReal.ofReal_ne_top).1 h5
      exact (ENNReal.ofReal_pos.2 h2κ).ne'
    exact h6.trans (rep_pow _ (sm_gapM κ) H N)
