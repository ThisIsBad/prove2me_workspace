import Mathlib
import Definitions.Def_SilverRateSC_envSupp
import Definitions.Def_KatyushaNs_IsConvexLSmooth
import Definitions.Def_OrabonaOL_OGD_IsEuclideanProj
import Definitions.Def_DualRCD_suppFn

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

lemma sr_supp_le {K : Set (EuclideanSpace ℝ (Fin 2))} {y g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ K) : ((⟪y, g⟫_ℝ : ℝ) : EReal) ≤ DualRCD.suppFn K y := by
  unfold DualRCD.suppFn VectorSpaceOpt_support_functional
  exact le_iSup_of_le (⟨g, hg⟩ : K) (by simp)

lemma sr_supp_ge {K : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hg : ∀ g ∈ K, ⟪y, g⟫_ℝ ≤ c) : DualRCD.suppFn K y ≤ (c : EReal) := by
  unfold DualRCD.suppFn VectorSpaceOpt_support_functional
  apply iSup_le
  rintro ⟨g, hgK⟩
  simpa using hg g hgK

theorem solution (K : Set (EuclideanSpace ℝ (Fin 2))) (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (zo : EuclideanSpace ℝ (Fin 2)) :
    (∀ z, IsLeast {v : EReal | ∃ y, v = DualRCD.suppFn K y + ((‖(z - zo) - y‖ ^ 2 / 2 : ℝ) : EReal)}
        ((envSupp K (z - zo) : ℝ) : EReal)) ∧
    (∀ z, IsGreatest ((fun g => ⟪g, z - zo⟫_ℝ - ‖g‖ ^ 2 / 2) '' K) (envSupp K (z - zo))) ∧
    (∀ z, 0 ≤ envSupp K (z - zo)) ∧
    KatyushaNs.IsConvexLSmooth 1 (fun z => envSupp K (z - zo)) ∧
    (∀ z, OrabonaOL.OGD.IsEuclideanProj K (z - zo) (gradient (fun z => envSupp K (z - zo)) z)) ∧
    ((∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0) →
      (∀ z, gradient (fun z => envSupp K (z - zo)) z 1 ≤ 0) ∧
      (∀ θ ℓ : ℝ, 0 < θ → 0 ≤ ℓ → (∀ g ∈ K, -g 1 ≤ g 0 / θ) → 0 ≤ zo 1 →
        ℓ + zo 1 / θ ≤ zo 0 →
        ∀ X Y : ℝ, X ≤ ℓ → 0 ≤ Y → envSupp K (!₂[X, Y] - zo) = 0) ∧
      ((∀ g ∈ K, !₂[g 0, 0] ∈ K) →
        ∀ X Y : ℝ, zo 1 ≤ Y → gradient (fun z => envSupp K (z - zo)) !₂[X, Y] 1 = 0)) := by
  obtain ⟨P, hP⟩ := sr_proj hKc hKcv ⟨0, hK0⟩
  refine ⟨?_, ?_, fun z => sr_env_nonneg hP hK0 _,
    sr_smooth (P := fun z => P (z - zo)) (sr_env_sub hP zo) (sr_env_ne hP zo), ?_, ?_⟩
  · intro z
    obtain ⟨hp, hv⟩ := hP (z - zo)
    rw [sr_env_eq hp hv]
    set x := z - zo
    set p := P x
    constructor
    · refine ⟨x - p, ?_⟩
      have h1 : DualRCD.suppFn K (x - p) = ((⟪x - p, p⟫_ℝ : ℝ) : EReal) := by
        apply le_antisymm
        · apply sr_supp_ge
          intro g hg
          have := hv g hg
          rw [inner_sub_right] at this
          linarith
        · exact sr_supp_le hp
      rw [h1, ← EReal.coe_add]
      congr 1
      rw [sub_sub_cancel, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm p x]
      ring
    · rintro _ ⟨y, rfl⟩
      refine le_trans ?_ (add_le_add_left (sr_supp_le (y := y) hp) _)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have h2 : 0 ≤ ⟪x - y - p, x - y - p⟫_ℝ := real_inner_self_nonneg
      have h3 : ⟪x - y - p, x - y - p⟫_ℝ =
          ‖x - y‖ ^ 2 - 2 * (⟪x, p⟫_ℝ - ⟪y, p⟫_ℝ) + ‖p‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, inner_sub_left]
      rw [real_inner_comm x p]
      linarith
  · intro z
    rw [sr_env_eq (hP _).1 (hP _).2]
    exact sr_greatest (hP _).1 (hP _).2
  · intro z
    rw [sr_env_grad hP]
    refine ⟨(hP _).1, fun y hy => ?_⟩
    set x := z - zo
    have h1 := (hP x).2 y hy
    have h2 : ‖x - y‖ ^ 2 = ‖x - P x‖ ^ 2 - 2 * ⟪x - P x, y - P x⟫_ℝ + ‖y - P x‖ ^ 2 := by
      rw [← norm_sub_sq_real]; congr 2; abel
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    nlinarith [sq_nonneg ‖y - P x‖]
  · intro hq
    refine ⟨fun z => ?_, ?_, ?_⟩
    · rw [sr_env_grad hP]; exact (hq _ (hP _).1).2
    · intro θ ℓ _ _ h1 h2 h3 X Y hX hY
      exact sr_env_zero hP hK0 zo hq θ ℓ h1 h2 h3 X Y hX hY
    · intro h1 X Y hY
      exact sr_env_flat hP zo hq h1 X Y hY
