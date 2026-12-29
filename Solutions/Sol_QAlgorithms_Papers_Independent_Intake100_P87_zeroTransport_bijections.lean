import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P87

noncomputable section

open scoped ContDiff Manifold Topology

open QAlgorithms.Papers.Independent.Intake100.P87

universe u v

/-- A smooth map between finite-dimensional real vector spaces whose derivative at `e0` is
surjective has a smooth local right inverse near `φ e0` passing through `e0`. -/
theorem p87_local_right_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {φ : E → F} {e0 : E} (hφ : ContDiffAt ℝ ∞ φ e0)
    (hL : Function.Surjective (fderiv ℝ φ e0)) :
    ∃ s : F → E, ContDiffAt ℝ ∞ s (φ e0) ∧ s (φ e0) = e0 ∧
      ∀ᶠ w in 𝓝 (φ e0), φ (s w) = w := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective
    (fderiv ℝ φ e0 : E →ₗ[ℝ] F) (LinearMap.range_eq_top.2 hL)
  let R : F →L[ℝ] E := LinearMap.toContinuousLinearMap g
  have hLR : (fderiv ℝ φ e0).comp R = ContinuousLinearMap.id ℝ F := by
    ext v
    have := congrArg (fun T : F →ₗ[ℝ] F => T v) hg
    simpa [R] using this
  let ψ : F → F := fun v => φ (e0 + R v)
  have hψ0 : ψ 0 = φ e0 := by simp [ψ]
  have hφ' : ContDiffAt ℝ ∞ φ (e0 + R 0) := by simpa using hφ
  have hψ : ContDiffAt ℝ ∞ ψ 0 :=
    hφ'.comp 0 ((contDiff_const.add R.contDiff).contDiffAt)
  have hdiff : HasFDerivAt φ (fderiv ℝ φ e0) (e0 + R 0) := by
    simpa using (hφ.differentiableAt (by simp)).hasFDerivAt
  have hψd : HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ F : F ≃L[ℝ] F) : F →L[ℝ] F) 0 := by
    rw [ContinuousLinearEquiv.coe_refl, ← hLR]
    exact hdiff.comp 0 ((R.hasFDerivAt).const_add e0)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hTc : ContDiffAt ℝ ∞ (hψ.localInverse hψd hn) (ψ 0) := hψ.to_localInverse hψd hn
  have hT0 : hψ.localInverse hψd hn (ψ 0) = 0 := hψ.localInverse_apply_image hψd hn
  have hTev : ∀ᶠ w in 𝓝 (ψ 0), ψ (hψ.localInverse hψd hn w) = w :=
    (hψ.hasStrictFDerivAt' hψd hn).eventually_right_inverse
  refine ⟨fun w => e0 + R (hψ.localInverse hψd hn w), ?_, ?_, ?_⟩
  · rw [← hψ0]
    exact contDiffAt_const.add (R.contDiff.contDiffAt.comp _ hTc)
  · rw [← hψ0]
    simp only [hT0, map_zero, add_zero]
  · rw [← hψ0]
    exact hTev

/-- If `g ∘ π` is smooth for a smooth surjective submersion `π`, then `g` is smooth. -/
theorem p87_smooth_descend {Y M G : SmoothManifold.{u}} (pi : SmoothSurjectiveSubmersion Y M)
    {g : M.carrier → G.carrier}
    (hg : ContMDiff (manifoldModel Y) (manifoldModel G) ∞ (g ∘ pi.toFun)) :
    ContMDiff (manifoldModel M) (manifoldModel G) ∞ g := by
  intro x0
  obtain ⟨y0, rfl⟩ := pi.surjective x0
  let eY := extChartAt (manifoldModel Y) y0
  let eM := extChartAt (manifoldModel M) (pi.toFun y0)
  let φ : EuclideanSpace ℝ (Fin Y.dimension) → EuclideanSpace ℝ (Fin M.dimension) :=
    eM ∘ pi.toFun ∘ eY.symm
  have hpi := pi.smooth y0
  have hφ : ContDiffAt ℝ ∞ φ (eY y0) := by
    have := (contMDiffAt_iff.1 hpi).2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at this
    exact this
  have hL : Function.Surjective (fderiv ℝ φ (eY y0)) := by
    have h1 := (hpi.mdifferentiableAt (by simp)).mfderiv
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h1
    have h2 := pi.derivative_surjective y0
    rw [h1] at h2
    exact h2
  obtain ⟨s, hs, hs0, hsev⟩ := p87_local_right_inverse hφ hL
  have hφe : φ (eY y0) = eM (pi.toFun y0) := by
    show eM (pi.toFun (eY.symm (eY y0))) = eM (pi.toFun y0)
    rw [extChartAt_to_inv]
  rw [hφe] at hs hs0 hsev
  let σ : M.carrier → Y.carrier := eY.symm ∘ s ∘ eM
  have hσ0 : σ (pi.toFun y0) = y0 := by
    show eY.symm (s (eM (pi.toFun y0))) = y0
    rw [hs0]
    exact extChartAt_to_inv y0
  have hσ : ContMDiffAt (manifoldModel M) (manifoldModel Y) ∞ σ (pi.toFun y0) := by
    have h1 : ContMDiffAt (manifoldModel M) 𝓘(ℝ, EuclideanSpace ℝ (Fin M.dimension)) ∞ eM
        (pi.toFun y0) := contMDiffAt_extChartAt
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin M.dimension))
        𝓘(ℝ, EuclideanSpace ℝ (Fin Y.dimension)) ∞ s (eM (pi.toFun y0)) := hs.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin Y.dimension)) (manifoldModel Y) ∞ eY.symm
        (s (eM (pi.toFun y0))) := by
      rw [hs0]
      exact (contMDiffOn_extChartAt_symm y0).contMDiffAt
        ((isOpen_extChartAt_target y0).mem_nhds (mem_extChartAt_target y0))
    have h21 : ContMDiffAt (manifoldModel M) 𝓘(ℝ, EuclideanSpace ℝ (Fin Y.dimension)) ∞
        (s ∘ eM) (pi.toFun y0) := h2.comp _ h1
    exact ContMDiffAt.comp (f := s ∘ eM) (pi.toFun y0) h3 h21
  have hev : pi.toFun ∘ σ =ᶠ[𝓝 (pi.toFun y0)] id := by
    have e1 : ∀ᶠ x in 𝓝 (pi.toFun y0), x ∈ eM.source :=
      (isOpen_extChartAt_source (pi.toFun y0)).mem_nhds (mem_extChartAt_source _)
    have hc : ContinuousAt (pi.toFun ∘ σ) (pi.toFun y0) :=
      pi.smooth.continuous.continuousAt.comp hσ.continuousAt
    have hpt : (pi.toFun ∘ σ) (pi.toFun y0) = pi.toFun y0 := by
      rw [Function.comp_apply, hσ0]
    have e2 : ∀ᶠ x in 𝓝 (pi.toFun y0), (pi.toFun ∘ σ) x ∈ eM.source := by
      apply hc.eventually_mem
      rw [hpt]
      exact (isOpen_extChartAt_source (pi.toFun y0)).mem_nhds (mem_extChartAt_source _)
    have e3 : ∀ᶠ x in 𝓝 (pi.toFun y0), φ (s (eM x)) = eM x :=
      Filter.Tendsto.eventually (continuousAt_extChartAt (pi.toFun y0)) hsev
    filter_upwards [e1, e2, e3] with x hx1 hx2 hx3
    exact eM.injOn hx2 hx1 hx3
  have hcomp : ContMDiffAt (manifoldModel M) (manifoldModel G) ∞ ((g ∘ pi.toFun) ∘ σ)
      (pi.toFun y0) := (hg (σ (pi.toFun y0))).comp _ hσ
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hev] with x hx
  have hx' : pi.toFun (σ x) = x := hx
  show g x = g (pi.toFun (σ x))
  rw [hx']

theorem solution {Y M G : SmoothManifold.{u}} {T : Type v}
    (pi : SmoothSurjectiveSubmersion Y M) (i : G.carrier → T)
    (hi : Function.Injective i) :
    Function.Bijective (zeroSmoothPullback pi i) ∧
    Function.Bijective (zeroTransportOfSmooth (M := M) i) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro f g h
    have h1 : f.val ∘ pi.toFun = g.val ∘ pi.toFun := congrArg (fun d => d.val.val) h
    apply Subtype.ext
    funext x
    obtain ⟨y, rfl⟩ := pi.surjective x
    exact congrFun h1 y
  · intro d
    let g : M.carrier → G.carrier := fun x => d.val.val (Function.surjInv pi.surjective x)
    have hgpi : g ∘ pi.toFun = d.val.val := by
      funext y
      apply hi
      exact d.val.property _ _ (Function.surjInv_eq pi.surjective (pi.toFun y))
    have hgs : ContMDiff (manifoldModel M) (manifoldModel G) ∞ g := by
      apply p87_smooth_descend pi
      rw [hgpi]
      exact d.property
    refine ⟨⟨g, hgs⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hgpi
  · intro f g h
    have h1 : i ∘ f.val = i ∘ g.val := congrArg (fun d => d.val) h
    apply Subtype.ext
    funext x
    exact hi (congrFun h1 x)
  · intro F
    obtain ⟨f, Y', pi', triv, hf⟩ := F
    let g : M.carrier → G.carrier := fun x => triv.val (Function.surjInv pi'.surjective x)
    have hgpi : g ∘ pi'.toFun = triv.val := by
      funext y
      apply hi
      show i (triv.val (Function.surjInv pi'.surjective (pi'.toFun y))) = i (triv.val y)
      rw [← hf, ← hf, Function.surjInv_eq pi'.surjective (pi'.toFun y)]
    have hgs : ContMDiff (manifoldModel M) (manifoldModel G) ∞ g := by
      apply p87_smooth_descend pi'
      rw [hgpi]
      exact triv.property
    refine ⟨⟨g, hgs⟩, ?_⟩
    apply Subtype.ext
    funext x
    show i (triv.val (Function.surjInv pi'.surjective x)) = f x
    rw [← hf, Function.surjInv_eq pi'.surjective x]

end
