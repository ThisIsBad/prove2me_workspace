import Definitions.Def_PerezBailout2018_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators Classical
noncomputable section
set_option autoImplicit false


namespace PerezBailout2018
open PerezRefracted2018 (ScaleFamily IsScalePair phiY Z Zbar Wbar)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ}

theorem main_results :
  (∀ (X : SpectrallyNegativeLevy P F)
    (δ q x : ℝ) (hX : Standing X δ) (hq : 0 < q)
    (D : Policy Ω) (hD : IsAdmissible X δ q x D),
    dividendPayment P q D ≤ ENNReal.ofReal (δ/q)) ∧
  (∀ (X : SpectrallyNegativeLevy P F)
    (δ b x : ℝ) (hX : Standing X δ) (hb : 0 ≤ b),
    ∃ D : Policy Ω, IsBarrier X δ b x D ∧
      ∀ E : Policy Ω, IsBarrier X δ b x E →
        ∀ᵐ ω ∂P, ∀ t, D.V t ω = E.V t ω ∧ D.R t ω = E.R t ω ∧ D.L t ω = E.L t ω) ∧
  (∀ (X : SpectrallyNegativeLevy P F)
    (δ b x q : ℝ) (hX : Standing X δ) (hq : 0 < q)
    (D : Policy Ω) (hD : IsBarrier X δ b x D),
    IsAdmissible X δ q x D ∧ injectionPayment P q D < ⊤) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ : ℝ)
    (hX : Standing X δ),
    ∃ W WY : ScaleFamily, IsScalePair X δ W WY) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ q b : ℝ)
    (hX : Standing X δ) (hq : 0<q) (hb : 0≤b)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let φ := phiY X δ q
    0<φ ∧ RefractedLevy2010.IsRoot (fun θ=>X.ψ θ-δ*θ) q φ ∧
    X.ψ φ=q+δ*φ ∧
    IntegrableOn (fun y:ℝ=>Real.exp (-φ*y)*W q (y+b)) (Ioi 0) ∧
    0<scaleTail W q φ b ∧
    IntegrableOn (fun y:ℝ=>Real.exp (-φ*y)*deriv (W q) (y+b)) (Ioi 0) ∧
    0<derivativeTail W q φ b ∧
    derivativeTail W q φ b=φ*scaleTail W q φ b-W q b ∧ 0<hScale W q φ b) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ q : ℝ)
    (hX : Standing X δ) (hq : 0≤q)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY) (x : ℝ),
    (x≤0 → Wbar (W q) x=0 ∧ Z W q x=1 ∧ Zbar W q x=x) ∧
    δ*(∫ y in (0:ℝ)..x,WY q (x-y)*W q y)=Wbar (WY q) x-Wbar (W q) x ∧
    δ*(∫ y in (0:ℝ)..x,WY q (x-y)*Z W q y)=Zbar WY q x-Zbar W q x+δ*Wbar (WY q) x) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ q : ℝ)
    (hX : Standing X δ) (hq : 0≤q)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    (∀ᵐ x ∂volume, DifferentiableAt ℝ (W q) x ∧ DifferentiableAt ℝ (WY q) x) ∧
    ((¬ X.BoundedVariation ∨ ∀ u : ℝ, X.ν {u}=0) →
      ContDiffOn ℝ 1 (W q) ({0}ᶜ : Set ℝ) ∧ ContDiffOn ℝ 1 (WY q) ({0}ᶜ : Set ℝ)) ∧
    (¬ X.BoundedVariation → W q 0=0 ∧ WY q 0=0) ∧
    (X.BoundedVariation → W q 0=1/X.drift ∧ WY q 0=1/(X.drift-δ))) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β b q x : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY)
    (D : Policy Ω) (hD : IsBarrier X δ b x D),
    let φ := phiY X δ q
    let μ := PerezYamazaki2018.mean X
    dividendPayment P q D < ⊤ ∧ injectionPayment P q D < ⊤ ∧
    fixedPolicyValue P q β D = (candidateValue W WY δ β b q φ μ x : EReal)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β q : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let φ := phiY X δ q
    let μ := PerezYamazaki2018.mean X
    fScale W β q φ 0=δ*(β-1+β*q/(δ*φ)) ∧
    ∀ x : ℝ, candidateValue W WY δ β 0 q φ μ x=
      δ/q+β*(μ/q+Zbar WY q x-δ/q-Z WY q x/φ)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β b q : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q) (hb : 0≤b)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let φ := phiY X δ q
    let μ := PerezYamazaki2018.mean X
    (∀ x : ℝ, x≠0 → x≠b →
      HasDerivAt (candidateValue W WY δ β b q φ μ)
        (candidateSlope W WY δ β b q φ x) x) ∧
    (∀ x < b, candidateSlope W WY δ β b q φ x=β*Z W q x-W q x*fScale W β q φ b) ∧
    ContinuousOn (candidateSlope W WY δ β b q φ) (({0,b} : Set ℝ)ᶜ)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β b q : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q) (hb : 0<b)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY)
    (hg : gScale W β q (phiY X δ q) b=0),
    let v := candidateValue W WY δ β b q (phiY X δ q) (PerezYamazaki2018.mean X)
    ContDiffOn ℝ 1 v (Ioi 0) ∧
    (¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0))) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β b q : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q) (hb : 0≤b)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let φ := phiY X δ q
    let v := candidateValue W WY δ β b q φ (PerezYamazaki2018.mean X)
    (0<b → HasDerivWithinAt v (1+gScale W β q φ b) (Iic b) b) ∧
    HasDerivWithinAt v (1+(1+δ*WY q 0)*gScale W β q φ b) (Ici b) b) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β b q : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q) (hb : 0≤b)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let v := candidateValue W WY δ β b q (phiY X δ q) (PerezYamazaki2018.mean X)
    ContinuousAt v 0 ∧ (∀ x≤0, v x=v 0+β*x) ∧
    (0<b → ¬ X.BoundedVariation → HasDerivAt v β 0 ∧ ContDiffAt ℝ 1 v 0)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β q : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let φ := phiY X δ q
    ContinuousOn (scaleTail W q φ) (Ici 0) ∧
    ContinuousOn (fScale W β q φ) (Ici 0) ∧
    ContinuousOn (gScale W β q φ) (Ici 0) ∧
    ContinuousOn (hScale W q φ) (Ici 0)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β q : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let φ := phiY X δ q
    threshold W β q φ=0 ↔ X.BoundedVariation ∧
      β-1+(1-β-β*q/(δ*φ))*δ/X.drift≤0) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β q : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let φ := phiY X δ q
    (∀ b ≥ 0, 0<hScale W q φ b ∧
      gScale W β q φ b=(β*Z W q b-1)*hScale W q φ b-β*q*W q b/φ ∧
      (hScale W q φ b)⁻¹=φ*scaleTail W q φ b/derivativeTail W q φ b ∧
      gScale W β q φ b/hScale W q φ b=
        β*Z W q b-1-β*q*W q b*scaleTail W q φ b/derivativeTail W q φ b ∧
      (∃ U : ℝ≥0→Ω→ℝ, RefractedLevy2010.IsSolution X δ b b U) ∧
      ∀ U : ℝ≥0→Ω→ℝ, RefractedLevy2010.IsSolution X δ b b U →
        gScale W β q φ b/hScale W q φ b=
        β*RefractedLevy2010.exitValue P q (RefractedLevy2010.lower U 0) univ-1) ∧
    threshold W β q φ<⊤) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ β q : ℝ)
    (hX : Standing X δ) (hβ : 1<β) (hq : 0<q)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let φ := phiY X δ q
    let b := (threshold W β q φ).toReal
    threshold W β q φ<⊤ ∧ gScale W β q φ b≤0 ∧
    (0<b → gScale W β q φ b=0 ∧
      0<W q b ∧ fScale W β q φ b=(β*Z W q b-1)/W q b ∧
      fScale W β q φ b=β*q*scaleTail W q φ b/derivativeTail W q φ b) ∧
    (∀ y∈Ico 0 b, 0<gScale W β q φ y)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ q β : ℝ)
    (hX : Standing X δ) (hq : 0 < q) (hβ : 1 < β)
    (D : ℝ → Policy Ω) (v : ℝ → ℝ)
    (hD : ∀ x : ℝ, IsAdmissible X δ q x (D x) ∧
      policyValue P q β (D x) = (v x : EReal))
    (hreg : VerificationRegular X β v)
    (hvi : VerificationInequalities X δ q β v),
    ∀ x ≥ 0, optimum X δ q β x = (v x : EReal)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ q β b : ℝ)
    (hX : Standing X δ) (hq : 0 < q) (hβ : 1 < β) (hb : 0 ≤ b)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let v := candidateValue W WY δ β b q (phiY X δ q) (PerezYamazaki2018.mean X)
    (∀ x ∈ Ioo 0 b, X.GeneratorIntegrable v x ∧ generator X v x-q*v x = 0) ∧
    (∀ x > b, X.GeneratorIntegrable v x ∧
      shiftedGenerator X δ v x-q*v x+δ = 0 ∧
      generator X v x-q*v x+δ*(1-deriv v x) = 0)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ q β : ℝ)
    (hX : Standing X δ) (hq : 0 < q) (hβ : 1 < β)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let b := (threshold W β q (phiY X δ q)).toReal
    let v := candidateValue W WY δ β b q (phiY X δ q) (PerezYamazaki2018.mean X)
    (∀ x < b, x ≠ 0 → 1 ≤ deriv v x ∧ deriv v x ≤ β) ∧
    (0 < b → 1 ≤ derivWithin v (Ici 0) 0 ∧ derivWithin v (Ici 0) 0 ≤ β) ∧
    (∀ x > 0, b ≤ x → 0 ≤ deriv v x ∧ deriv v x ≤ 1) ∧
    (b = 0 → 0 ≤ derivWithin v (Ici 0) 0 ∧ derivWithin v (Ici 0) 0 ≤ 1) ∧
    (0 < b → HasDerivAt v 1 b)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ q β : ℝ)
    (hX : Standing X δ) (hq : 0 < q) (hβ : 1 < β)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let b := (threshold W β q (phiY X δ q)).toReal
    let v := candidateValue W WY δ β b q (phiY X δ q) (PerezYamazaki2018.mean X)
    MonotoneOn v (Ici 0) ∧
      (v 0 : EReal) ≤ sInf {y : EReal | ∃ x ≥ 0, y = (v x : EReal)} ∧
      (⊥ : EReal) < (v 0 : EReal)) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ q : ℝ)
    (hX : Standing X δ) (hq : 0 < q)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    PerezYamazaki2018.mean X = X.c + ∫ z in Iic (-1:ℝ), z ∂X.ν ∧
    (X.BoundedVariation → ∃ β > 1, threshold W β q (phiY X δ q) = 0) ∧
    (∀ β > 1, threshold W β q (phiY X δ q) = 0 → X.BoundedVariation) ∧
    (∀ β > 1, threshold W β q (phiY X δ q) = 0 →
      ∀ (x : ℝ) (D : Policy Ω), IsBarrier X δ 0 x D →
        ∀ᵐ ω ∂P, ∀ t, D.L t ω = δ*(t:ℝ))) ∧
  (∀ (X : SpectrallyNegativeLevy P F) (δ q β : ℝ)
    (hX : Standing X δ) (hq : 0 < q) (hβ : 1 < β)
    (W WY : ScaleFamily) (hW : IsScalePair X δ W WY),
    let B := threshold W β q (phiY X δ q)
    let b := B.toReal
    let v := candidateValue W WY δ β b q (phiY X δ q) (PerezYamazaki2018.mean X)
    B < ⊤ ∧ ∀ x : ℝ, ∃ D : Policy Ω,
      IsBarrier X δ b x D ∧ IsAdmissible X δ q x D ∧
      policyValue P q β D = (v x : EReal) ∧ optimum X δ q β x = (v x : EReal)) := by
  sorry
end PerezBailout2018

