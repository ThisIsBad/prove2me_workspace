import Mathlib
import Definitions.Def_SilverRateSC_repairPhi
import Definitions.Def_SilverRateSC_IsTransfer
import Definitions.Def_SilverRateSC_IsLocalComponent
import Definitions.Def_SilverRateSC_envSupp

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

theorem solution (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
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
