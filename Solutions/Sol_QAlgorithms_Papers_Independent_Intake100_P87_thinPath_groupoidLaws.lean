import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P87

noncomputable section

open scoped ContDiff Manifold Topology

open QAlgorithms.Papers.Independent.Intake100.P87

universe u v

theorem p87_cc_le {p q c μ : ℝ} (hp : p ≤ c) (hq : q ≤ c) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    (1 - μ) * p + μ * q ≤ c := by nlinarith

theorem p87_cc_ge {p q c μ : ℝ} (hp : c ≤ p) (hq : c ≤ q) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    c ≤ (1 - μ) * p + μ * q := by nlinarith

/-- Every path expression evaluates to a smooth map with sitting instants. -/
theorem p87_eval_sitting {M : SmoothManifold.{u}} {x y : M.carrier} (A : PathExpression M x y) :
    ContMDiff 𝓘(ℝ, ℝ) (manifoldModel M) ∞ A.eval ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ (∀ t, t ≤ ε → A.eval t = x) ∧
      (∀ t, 1 - ε ≤ t → A.eval t = y) := by
  induction A with
  | path gamma =>
    exact ⟨gamma.smooth, gamma.epsilon, gamma.epsilon_pos, gamma.epsilon_lt,
      gamma.source_collar, gamma.target_collar⟩
  | constant x =>
    exact ⟨contMDiff_const, 1 / 4, by norm_num, by norm_num, fun _ _ => rfl, fun _ _ => rfl⟩
  | @compose x y z later earlier ihl ihe =>
    obtain ⟨hl, εl, hεl0, hεl1, hl0, hl1⟩ := ihl
    obtain ⟨he, εe, hεe0, hεe1, he0, he1⟩ := ihe
    have hev : ∀ t, (PathExpression.compose later earlier).eval t =
        if t ≤ 1 / 2 then earlier.eval (2 * t) else later.eval (2 * t - 1) := fun t => rfl
    obtain ⟨η, hη0, hηl, hηe⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η ≤ εl ∧ 2 * η ≤ εe :=
      ⟨min εl εe / 2, half_pos (lt_min hεl0 hεe0), by linarith [min_le_left εl εe],
        by linarith [min_le_right εl εe]⟩
    have c1 : ∀ t, t < 1 / 2 + η →
        (PathExpression.compose later earlier).eval t = earlier.eval (2 * t) := by
      intro t ht
      rw [hev]
      split_ifs with h
      · rfl
      · have h' := not_le.mp h
        rw [hl0 (2 * t - 1) (by linarith), he1 (2 * t) (by linarith)]
    have c2 : ∀ t, 1 / 2 - η < t →
        (PathExpression.compose later earlier).eval t = later.eval (2 * t - 1) := by
      intro t ht
      rw [hev]
      split_ifs with h
      · rw [he1 (2 * t) (by linarith), hl0 (2 * t - 1) (by linarith)]
      · rfl
    refine ⟨?_, η, hη0, by linarith, ?_, ?_⟩
    · intro t0
      have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * t) :=
        (contDiff_const.mul contDiff_id).contMDiff
      have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * t - 1) :=
        ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
      by_cases h : t0 < 1 / 2 + η
      · apply ((he.comp h2) t0).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds h] with t ht
        exact c1 t ht
      · apply ((hl.comp h3) t0).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds (show 1 / 2 - η < t0 by linarith [not_lt.mp h])] with t ht
        exact c2 t ht
    · intro t ht
      rw [c1 t (by linarith)]
      exact he0 (2 * t) (by linarith)
    · intro t ht
      rw [c2 t (by linarith)]
      exact hl1 (2 * t - 1) (by linarith)
  | reverse gamma ih =>
    obtain ⟨hg, ε, hε0, hε1, hg0, hg1⟩ := ih
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 1 - t) :=
      (contDiff_const.sub contDiff_id).contMDiff
    refine ⟨hg.comp h1, ε, hε0, hε1, ?_, ?_⟩
    · intro t ht
      exact hg1 (1 - t) (by linarith)
    · intro t ht
      exact hg0 (1 - t) (by linarith)

/-- Maps factoring through `ℝ` have rank at most one. -/
theorem p87_rank_le {M : SmoothManifold.{u}} {Γ : ℝ → M.carrier}
    (hΓ : ContMDiff 𝓘(ℝ, ℝ) (manifoldModel M) ∞ Γ)
    {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (p : ℝ × ℝ) :
    Module.finrank ℝ (LinearMap.range
      (mfderiv (𝓘(ℝ, ℝ × ℝ)) (manifoldModel M) (fun q => Γ (β q)) p).toLinearMap) ≤ 1 := by
  have hβm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) β p :=
    (hβ.contMDiff p).mdifferentiableAt (by simp)
  have hΓm : MDifferentiableAt 𝓘(ℝ, ℝ) (manifoldModel M) Γ (β p) :=
    (hΓ (β p)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (x := p) hΓm hβm
  have hfun : (fun q => Γ (β q)) = Γ ∘ β := rfl
  rw [hfun, hc]
  have : Module.Finite ℝ (TangentSpace 𝓘(ℝ, ℝ) (β p)) := inferInstanceAs (Module.Finite ℝ ℝ)
  have hle : LinearMap.range ((mfderiv 𝓘(ℝ, ℝ) (manifoldModel M) Γ (β p)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) β p)).toLinearMap ≤
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ) (manifoldModel M) Γ (β p)).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.range_comp_le_range _ _
  calc _ ≤ Module.finrank ℝ (LinearMap.range
          (mfderiv 𝓘(ℝ, ℝ) (manifoldModel M) Γ (β p)).toLinearMap) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) (β p)) := LinearMap.finrank_range_le _
    _ = 1 := Module.finrank_self ℝ

/-- Two reparametrizations `Γ ∘ a`, `Γ ∘ b` of one smooth map are thin homotopic, provided the
straight-line interpolation between `a` and `b` stays in the sitting regions near the ends. -/
theorem p87_thin_of_reparam {M : SmoothManifold.{u}} {x y : M.carrier}
    (A B : PathExpression M x y) (Γ : ℝ → M.carrier)
    (hΓ : ContMDiff 𝓘(ℝ, ℝ) (manifoldModel M) ∞ Γ)
    (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hA : ∀ t, A.eval t = Γ (a t)) (hB : ∀ t, B.eval t = Γ (b t))
    (δ : ℝ) (hδ : 0 < δ)
    (hx : ∀ t, t ≤ δ → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → Γ ((1 - μ) * a t + μ * b t) = x)
    (hy : ∀ t, 1 - δ ≤ t → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → Γ ((1 - μ) * a t + μ * b t) = y) :
    ThinHomotopy A B := by
  let lam : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1 / 2)
  let β : ℝ × ℝ → ℝ := fun p => (1 - lam p.1) * a p.2 + lam p.1 * b p.2
  have hlam : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hβ : ContDiff ℝ ∞ β := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => lam p.1) := hlam.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => a p.2) := ha.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => b p.2) := hb.comp contDiff_snd
    exact ((contDiff_const.sub h1).mul h2).add (h1.mul h3)
  have hlam0 : ∀ s, s ≤ 1 / 4 → lam s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hlam1 : ∀ s, 3 / 4 ≤ s → lam s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hlamnn : ∀ s, 0 ≤ lam s := fun s => Real.smoothTransition.nonneg _
  have hlamle : ∀ s, lam s ≤ 1 := fun s => Real.smoothTransition.le_one _
  refine ⟨fun p => Γ (β p), hΓ.comp hβ.contMDiff, min δ (1 / 4), lt_min hδ (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · intro s t ht
    exact hx t (le_trans ht (min_le_left _ _)) (lam s) (hlamnn s) (hlamle s)
  · intro s t ht
    exact hy t (le_trans (by linarith [min_le_left δ (1 / 4)]) ht) (lam s) (hlamnn s) (hlamle s)
  · intro s t hs
    have h0 : lam s = 0 := hlam0 s (le_trans hs (min_le_right _ _))
    show Γ ((1 - lam s) * a t + lam s * b t) = A.eval t
    rw [h0, hA]
    congr 1
    ring
  · intro s t hs
    have h1 : lam s = 1 := hlam1 s (by linarith [min_le_right δ (1 / 4)])
    show Γ ((1 - lam s) * a t + lam s * b t) = B.eval t
    rw [h1, hB]
    congr 1
    ring
  · intro s t _ _ _ _
    exact p87_rank_le hΓ hβ (s, t)

/-- Expressions with equal evaluations are thin homotopic. -/
theorem p87_thin_of_eval_eq {M : SmoothManifold.{u}} {x y : M.carrier}
    (A B : PathExpression M x y) (h : ∀ t, A.eval t = B.eval t) : ThinHomotopy A B := by
  obtain ⟨hA, ε, hε0, _, h0, h1⟩ := p87_eval_sitting A
  refine p87_thin_of_reparam A B A.eval hA (fun t => t) (fun t => t) contDiff_id contDiff_id
    (fun t => rfl) (fun t => (h t).symm) ε hε0 ?_ ?_
  · intro t ht μ _ _
    show A.eval ((1 - μ) * t + μ * t) = x
    rw [show (1 - μ) * t + μ * t = t by ring]
    exact h0 t ht
  · intro t ht μ _ _
    show A.eval ((1 - μ) * t + μ * t) = y
    rw [show (1 - μ) * t + μ * t = t by ring]
    exact h1 t ht

/-- A smooth cutoff rising from `0` to `1` on the window `[c - κ, c + κ]`. -/
theorem p87_window {κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ (∀ t, t ≤ c - κ → l t = 0) ∧ (∀ t, c + κ ≤ t → l t = 1) ∧
      (∀ t, 0 ≤ l t) ∧ (∀ t, l t ≤ 1) := by
  refine ⟨fun t => Real.smoothTransition ((t - (c - κ)) / (2 * κ)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · intro t ht
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · intro t ht
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by linarith)]
    linarith
  · intro t
    exact Real.smoothTransition.nonneg _
  · intro t
    exact Real.smoothTransition.le_one _

theorem p87_unit_right {M : SmoothManifold.{u}} {x y : M.carrier}
    (gamma : PathExpression M x y) :
    ThinHomotopy (.compose gamma (.constant x)) gamma := by
  obtain ⟨hg, ε, hε0, hε1, h0, h1⟩ := p87_eval_sitting gamma
  refine p87_thin_of_reparam _ _ gamma.eval hg (fun t => 2 * t - 1) (fun t => t)
    ((contDiff_const.mul contDiff_id).sub contDiff_const) contDiff_id ?_ (fun t => rfl) (ε / 2)
    (by linarith) ?_ ?_
  · intro t
    show (if t ≤ 1 / 2 then x else gamma.eval (2 * t - 1)) = gamma.eval (2 * t - 1)
    split_ifs with h
    · exact (h0 (2 * t - 1) (by linarith)).symm
    · rfl
  · intro t ht μ hμ0 hμ1
    show gamma.eval ((1 - μ) * (2 * t - 1) + μ * t) = x
    apply h0
    exact p87_cc_le (show 2 * t - 1 ≤ ε by linarith) (show t ≤ ε by linarith) hμ0 hμ1
  · intro t ht μ hμ0 hμ1
    show gamma.eval ((1 - μ) * (2 * t - 1) + μ * t) = y
    apply h1
    exact p87_cc_ge (show 1 - ε ≤ 2 * t - 1 by linarith) (show 1 - ε ≤ t by linarith) hμ0 hμ1

theorem p87_unit_left {M : SmoothManifold.{u}} {x y : M.carrier}
    (gamma : PathExpression M x y) :
    ThinHomotopy (.compose (.constant y) gamma) gamma := by
  obtain ⟨hg, ε, hε0, hε1, h0, h1⟩ := p87_eval_sitting gamma
  refine p87_thin_of_reparam _ _ gamma.eval hg (fun t => 2 * t) (fun t => t)
    (contDiff_const.mul contDiff_id) contDiff_id ?_ (fun t => rfl) (ε / 2) (by linarith) ?_ ?_
  · intro t
    show (if t ≤ 1 / 2 then gamma.eval (2 * t) else y) = gamma.eval (2 * t)
    split_ifs with h
    · rfl
    · have h' := not_le.mp h
      exact (h1 (2 * t) (by linarith)).symm
  · intro t ht μ hμ0 hμ1
    show gamma.eval ((1 - μ) * (2 * t) + μ * t) = x
    apply h0
    exact p87_cc_le (show 2 * t ≤ ε by linarith) (show t ≤ ε by linarith) hμ0 hμ1
  · intro t ht μ hμ0 hμ1
    show gamma.eval ((1 - μ) * (2 * t) + μ * t) = y
    apply h1
    exact p87_cc_ge (show 1 - ε ≤ 2 * t by linarith) (show 1 - ε ≤ t by linarith) hμ0 hμ1

theorem p87_inv {M : SmoothManifold.{u}} {x y : M.carrier} (gamma : PathExpression M x y) :
    ThinHomotopy (.compose gamma (.reverse gamma)) (.constant y) := by
  obtain ⟨hg, ε, hε0, hε1, h0, h1⟩ := p87_eval_sitting gamma
  obtain ⟨l, hl, hl0, hl1, hlnn, hlle⟩ := p87_window (κ := ε / 4) (by linarith) (1 / 2)
  refine p87_thin_of_reparam _ _ gamma.eval hg
    (fun t => (1 - l t) * (1 - 2 * t) + l t * (2 * t - 1)) (fun _ => 1)
    ?_ contDiff_const ?_ (fun t => (h1 1 (by linarith)).symm) (ε / 4) (by linarith) ?_ ?_
  · exact ((contDiff_const.sub hl).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
      (hl.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))
  · intro t
    show (if t ≤ 1 / 2 then gamma.eval (1 - 2 * t) else gamma.eval (2 * t - 1)) =
      gamma.eval ((1 - l t) * (1 - 2 * t) + l t * (2 * t - 1))
    by_cases ha : t ≤ 1 / 2 - ε / 4
    · rw [hl0 t ha, if_pos (show t ≤ 1 / 2 by linarith)]
      congr 1
      ring
    · by_cases hb : 1 / 2 + ε / 4 ≤ t
      · rw [hl1 t hb, if_neg (show ¬ t ≤ 1 / 2 by linarith)]
        congr 1
        ring
      · have ha' := not_le.mp ha
        have hb' := not_le.mp hb
        rw [h0 ((1 - l t) * (1 - 2 * t) + l t * (2 * t - 1))
          (p87_cc_le (show 1 - 2 * t ≤ ε by linarith) (show 2 * t - 1 ≤ ε by linarith)
            (hlnn t) (hlle t))]
        split_ifs with h
        · exact h0 _ (by linarith)
        · exact h0 _ (by linarith)
  · intro t ht μ hμ0 hμ1
    show gamma.eval ((1 - μ) * ((1 - l t) * (1 - 2 * t) + l t * (2 * t - 1)) + μ * 1) = y
    rw [hl0 t (by linarith)]
    apply h1
    exact p87_cc_ge (show 1 - ε ≤ (1 - 0) * (1 - 2 * t) + 0 * (2 * t - 1) by linarith)
      (by linarith) hμ0 hμ1
  · intro t ht μ hμ0 hμ1
    show gamma.eval ((1 - μ) * ((1 - l t) * (1 - 2 * t) + l t * (2 * t - 1)) + μ * 1) = y
    rw [hl1 t (by linarith)]
    apply h1
    exact p87_cc_ge (show 1 - ε ≤ (1 - 1) * (1 - 2 * t) + 1 * (2 * t - 1) by linarith)
      (by linarith) hμ0 hμ1

theorem p87_inv' {M : SmoothManifold.{u}} {x y : M.carrier} (gamma : PathExpression M x y) :
    pathClass (.compose (.reverse gamma) gamma) = pathClass (.constant x) := by
  have h1 : ThinHomotopy (.compose (.reverse gamma) gamma)
      (.compose (.reverse gamma) (.reverse (.reverse gamma))) := by
    apply p87_thin_of_eval_eq
    intro t
    show (if t ≤ 1 / 2 then gamma.eval (2 * t) else gamma.eval (1 - (2 * t - 1))) =
      (if t ≤ 1 / 2 then gamma.eval (1 - (1 - 2 * t)) else gamma.eval (1 - (2 * t - 1)))
    rw [show (1 : ℝ) - (1 - 2 * t) = 2 * t by ring]
  exact Eq.trans (Quot.sound h1) (Quot.sound (p87_inv (.reverse gamma)))

theorem p87_assoc {M : SmoothManifold.{u}} {x y z w : M.carrier} (gamma : PathExpression M x y)
    (delta : PathExpression M y z) (eta : PathExpression M z w) :
    ThinHomotopy (.compose (.compose eta delta) gamma) (.compose eta (.compose delta gamma)) := by
  obtain ⟨-, εg, hεg0, hεg1, hg0, hg1⟩ := p87_eval_sitting gamma
  obtain ⟨-, εd, hεd0, hεd1, hd0, hd1⟩ := p87_eval_sitting delta
  obtain ⟨-, εe, hεe0, hεe1, he0, he1⟩ := p87_eval_sitting eta
  obtain ⟨hL, εL, hεL0, hεL1, hL0, hL1⟩ :=
    p87_eval_sitting (PathExpression.compose (.compose eta delta) gamma)
  have hm0 : 0 < min εg (min εd εe) := lt_min hεg0 (lt_min hεd0 hεe0)
  have hmg : min εg (min εd εe) ≤ εg := min_le_left _ _
  have hmd : min εg (min εd εe) ≤ εd := (min_le_right _ _).trans (min_le_left _ _)
  have hme : min εg (min εd εe) ≤ εe := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κ, hκ0, hκ1, hκg, hκd, hκe⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 16 ∧ 8 * κ ≤ εg ∧
      8 * κ ≤ εd ∧ 8 * κ ≤ εe :=
    ⟨min εg (min εd εe) / 8, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨l1, hl1c, hl10, hl11, hl1nn, hl1le⟩ := p87_window hκ0 (1 / 4)
  obtain ⟨l2, hl2c, hl20, hl21, hl2nn, hl2le⟩ := p87_window hκ0 (1 / 2)
  let r : ℝ → ℝ := fun t => 2 * t + l1 t * (1 / 4 - t) + l2 t * (1 / 4 - t / 2)
  have hrc : ContDiff ℝ ∞ r :=
    ((contDiff_const.mul contDiff_id).add (hl1c.mul (contDiff_const.sub contDiff_id))).add
      (hl2c.mul (contDiff_const.sub (contDiff_id.div_const 2)))
  have hLe : ∀ u, (PathExpression.compose (.compose eta delta) gamma).eval u =
      if u ≤ 1 / 2 then gamma.eval (2 * u) else
        (if 2 * u - 1 ≤ 1 / 2 then delta.eval (2 * (2 * u - 1))
          else eta.eval (2 * (2 * u - 1) - 1)) := fun u => rfl
  have hRe : ∀ t, (PathExpression.compose eta (.compose delta gamma)).eval t =
      if t ≤ 1 / 2 then
        (if 2 * t ≤ 1 / 2 then gamma.eval (2 * (2 * t)) else delta.eval (2 * (2 * t) - 1))
        else eta.eval (2 * t - 1) := fun t => rfl
  have hr1 : ∀ t, t ≤ 1 / 4 - κ → r t = 2 * t := by
    intro t ht
    show 2 * t + l1 t * (1 / 4 - t) + l2 t * (1 / 4 - t / 2) = 2 * t
    rw [hl10 t ht, hl20 t (by linarith)]
    ring
  have hr5 : ∀ t, 1 / 2 + κ ≤ t → r t = t / 2 + 1 / 2 := by
    intro t ht
    show 2 * t + l1 t * (1 / 4 - t) + l2 t * (1 / 4 - t / 2) = t / 2 + 1 / 2
    rw [hl11 t (by linarith), hl21 t ht]
    ring
  have hB : ∀ t, (PathExpression.compose eta (.compose delta gamma)).eval t =
      (PathExpression.compose (.compose eta delta) gamma).eval (r t) := by
    intro t
    rw [hRe, hLe]
    by_cases c1 : t ≤ 1 / 4 - κ
    · rw [hr1 t c1, if_pos (show t ≤ 1 / 2 by linarith), if_pos (show 2 * t ≤ 1 / 2 by linarith),
        if_pos (show 2 * t ≤ 1 / 2 by linarith)]
    · have c1' := not_le.mp c1
      by_cases c2 : t < 1 / 4 + κ
      · have hl2t : l2 t = 0 := hl20 t (by linarith)
        have hrt : r t = (1 - l1 t) * (2 * t) + l1 t * (t + 1 / 4) := by
          show 2 * t + l1 t * (1 / 4 - t) + l2 t * (1 / 4 - t / 2) = _
          rw [hl2t]
          ring
        have hrlo : 1 / 2 - 2 * κ ≤ r t := by
          rw [hrt]
          exact p87_cc_ge (by linarith) (by linarith) (hl1nn t) (hl1le t)
        have hrhi : r t ≤ 1 / 2 + 2 * κ := by
          rw [hrt]
          exact p87_cc_le (by linarith) (by linarith) (hl1nn t) (hl1le t)
        have lhs : (if t ≤ 1 / 2 then
            (if 2 * t ≤ 1 / 2 then gamma.eval (2 * (2 * t)) else delta.eval (2 * (2 * t) - 1))
            else eta.eval (2 * t - 1)) = y := by
          rw [if_pos (show t ≤ 1 / 2 by linarith)]
          split_ifs with h
          · exact hg1 _ (by linarith)
          · exact hd0 _ (by linarith)
        have rhs : (if r t ≤ 1 / 2 then gamma.eval (2 * r t) else
            (if 2 * r t - 1 ≤ 1 / 2 then delta.eval (2 * (2 * r t - 1))
              else eta.eval (2 * (2 * r t - 1) - 1))) = y := by
          split_ifs with h h'
          · exact hg1 _ (by linarith)
          · exact hd0 _ (by linarith)
          · exfalso
            exact h' (by linarith)
        rw [lhs, rhs]
      · have c2' := not_lt.mp c2
        by_cases c3 : t ≤ 1 / 2 - κ
        · have hrt : r t = t + 1 / 4 := by
            show 2 * t + l1 t * (1 / 4 - t) + l2 t * (1 / 4 - t / 2) = t + 1 / 4
            rw [hl11 t c2', hl20 t c3]
            ring
          rw [hrt, if_pos (show t ≤ 1 / 2 by linarith),
            if_neg (show ¬ 2 * t ≤ 1 / 2 by linarith),
            if_neg (show ¬ t + 1 / 4 ≤ 1 / 2 by linarith),
            if_pos (show 2 * (t + 1 / 4) - 1 ≤ 1 / 2 by linarith)]
          congr 1
          ring
        · have c3' := not_le.mp c3
          by_cases c4 : t < 1 / 2 + κ
          · have hl1t : l1 t = 1 := hl11 t (by linarith)
            have hrt : r t = (1 - l2 t) * (t + 1 / 4) + l2 t * (t / 2 + 1 / 2) := by
              show 2 * t + l1 t * (1 / 4 - t) + l2 t * (1 / 4 - t / 2) = _
              rw [hl1t]
              ring
            have hrlo : 3 / 4 - κ ≤ r t := by
              rw [hrt]
              exact p87_cc_ge (by linarith) (by linarith) (hl2nn t) (hl2le t)
            have hrhi : r t ≤ 3 / 4 + κ := by
              rw [hrt]
              exact p87_cc_le (by linarith) (by linarith) (hl2nn t) (hl2le t)
            have lhs : (if t ≤ 1 / 2 then
                (if 2 * t ≤ 1 / 2 then gamma.eval (2 * (2 * t)) else delta.eval (2 * (2 * t) - 1))
                else eta.eval (2 * t - 1)) = z := by
              split_ifs with h h'
              · exfalso
                linarith
              · exact hd1 _ (by linarith)
              · exact he0 _ (by linarith [not_le.mp h])
            have rhs : (if r t ≤ 1 / 2 then gamma.eval (2 * r t) else
                (if 2 * r t - 1 ≤ 1 / 2 then delta.eval (2 * (2 * r t - 1))
                  else eta.eval (2 * (2 * r t - 1) - 1))) = z := by
              rw [if_neg (show ¬ r t ≤ 1 / 2 by linarith)]
              split_ifs with h
              · exact hd1 _ (by linarith)
              · exact he0 _ (by linarith)
            rw [lhs, rhs]
          · have c4' := not_lt.mp c4
            rw [hr5 t c4', if_neg (show ¬ t ≤ 1 / 2 by linarith),
              if_neg (show ¬ t / 2 + 1 / 2 ≤ 1 / 2 by linarith),
              if_neg (show ¬ 2 * (t / 2 + 1 / 2) - 1 ≤ 1 / 2 by linarith)]
            congr 1
            ring
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ 2 * δ ≤ εL :=
    ⟨min (1 / 8) (εL / 2), lt_min (by norm_num) (by linarith), min_le_left _ _,
      by linarith [min_le_right (1 / 8) (εL / 2)]⟩
  refine p87_thin_of_reparam _ _ _ hL (fun t => t) r contDiff_id hrc (fun t => rfl) hB δ hδ0 ?_ ?_
  · intro t ht μ hμ0 hμ1
    show (PathExpression.compose (.compose eta delta) gamma).eval ((1 - μ) * t + μ * r t) = x
    rw [hr1 t (by linarith)]
    exact hL0 _ (p87_cc_le (by linarith) (by linarith) hμ0 hμ1)
  · intro t ht μ hμ0 hμ1
    show (PathExpression.compose (.compose eta delta) gamma).eval ((1 - μ) * t + μ * r t) = w
    rw [hr5 t (by linarith)]
    exact hL1 _ (p87_cc_ge (by linarith) (by linarith) hμ0 hμ1)

theorem solution (M : SmoothManifold.{u}) {x y : M.carrier}
    (gamma : PathExpression M x y) :
    pathClass (.compose gamma (.constant x)) = pathClass gamma ∧
    pathClass (.compose (.constant y) gamma) = pathClass gamma ∧
    (∀ {z w : M.carrier} (delta : PathExpression M y z) (eta : PathExpression M z w),
      pathClass (.compose (.compose eta delta) gamma) =
        pathClass (.compose eta (.compose delta gamma))) ∧
    pathClass (.compose gamma (.reverse gamma)) = pathClass (.constant y) ∧
    pathClass (.compose (.reverse gamma) gamma) = pathClass (.constant x) :=
  ⟨Quot.sound (p87_unit_right gamma), Quot.sound (p87_unit_left gamma),
    fun delta eta => Quot.sound (p87_assoc gamma delta eta), Quot.sound (p87_inv gamma),
    p87_inv' gamma⟩

end
