import Mathlib
import Definitions.Def_DelegatedContracting_Resale

namespace DelegatedContracting

open MeasureTheory

/-- **Proposition 6** (Thereze and Vaidya, Delegated Contracting, arXiv:2508.19326v2,
Proposition 6, p. 25 (PDF 26)). The seller's expected revenue is maximized by a contracting space
`𝒞 = {C^p}_{p ∈ [p̲,1]}` with `p̲ = ψ_F⁻¹(0)`. Each menu `C^p` is a price agreement with buyback
policy `r`, such that for resale price `p`: 1. the discount `d(p) ∈ [0, p]` is given by
`d(p) = pF(p) − rF(p̲) − ∫_{p̲}^{p} ψ_G⁻¹ ∘ ψ_F(x) f(x) dx`; 2. the buyback policy's refund is
`r = ψ_G⁻¹(0)`.

**Formalization Note.**
* Setting (Section 3.3, p. 23): intermediary type law `νG`, consumer `νF` on `[0,1]`, independent,
  with densities `g`, `f` positive on `[0,1]` (full support), increasing hazard rates
  `f/(1 − F)`, `g/(1 − G)` on `[0,1)`, and the gains-from-trade condition
  `F(v | v ≥ p) ≤ G(v | v ≥ p)` for `p ∈ [0,1)`, `v ∈ [p,1]`.
* The inverses are given by their defining equations: `pLow ∈ [0,1]` with `ψ_F(pLow) = 0`,
  `r ∈ [0,1]` with `ψ_G(r) = 0`, and `φ(x) ∈ [0,1]` with `ψ_G(φ(x)) = ψ_F(x)` for `x ∈ [pLow,1]`
  (`φ = ψ_G⁻¹ ∘ ψ_F`); strict monotonicity of `ψ_F`, `ψ_G` makes them unique.
* "Maximized by `𝒞`": some perfect Bayesian equilibrium of `𝒞` has well-defined expected revenue
  at least that of every perfect Bayesian equilibrium (with well-defined expected revenue) of
  every contracting space with feasible menus. The consumer is indifferent between three of his
  options when he does not buy, so the claim is about some equilibrium of `𝒞`, not all.
* Clause 1's `d(p) ∈ [0,p]` is part of the conclusion, for every `p ∈ [p̲, 1]`.
-/
theorem proposition_6 (νG νF : MeasureTheory.Measure unitInterval)
    [IsProbabilityMeasure νG] [IsProbabilityMeasure νF] (g f : ℝ → ℝ)
    (hg : HasDensity νG g) (hf : HasDensity νF f)
    (hgpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x) (hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x)
    (hIHRG : MonotoneOn (fun x => g x / (1 - cdf νG x)) (Set.Ico 0 1))
    (hIHRF : MonotoneOn (fun x => f x / (1 - cdf νF x)) (Set.Ico 0 1))
    (hgains : ∀ p ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ Set.Icc p 1,
      (cdf νF v - cdf νF p) / (1 - cdf νF p) ≤ (cdf νG v - cdf νG p) / (1 - cdf νG p))
    (pLow r : ℝ) (hpLow : pLow ∈ Set.Icc (0 : ℝ) 1)
    (hpLow0 : virtualValue (cdf νF) f pLow = 0)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hr0 : virtualValue (cdf νG) g r = 0)
    (φ : ℝ → ℝ) (hφ : ∀ x ∈ Set.Icc pLow 1,
      φ x ∈ Set.Icc (0 : ℝ) 1 ∧ virtualValue (cdf νG) g (φ x) = virtualValue (cdf νF) f x) :
    (∀ p ∈ Set.Icc pLow 1,
      0 ≤ discount (cdf νF) f pLow r φ p ∧ discount (cdf νF) f pLow r φ p ≤ p) ∧
    ∃ P : @Profile unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤,
      @IsPBE unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤ (resaleEnv νF)
        (resaleContractSpace (cdf νF) f pLow r φ) P ∧
      @ExpectedPayoffWellDefined unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤
        (νG.prod νF) P sellerRevenue ∧
      ∀ (𝒞 : Set (Menu (ℝ × ℝ × ℝ × ℝ)))
        (P' : @Profile unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤),
        IsContractingRights 𝒞 → (∀ C ∈ 𝒞, Menu.toSet C ⊆ feasibleResale) →
        @IsPBE unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤ (resaleEnv νF) 𝒞 P' →
        @ExpectedPayoffWellDefined unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤
          (νG.prod νF) P' sellerRevenue →
        @expectedPayoff unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤ (νG.prod νF) P'
            sellerRevenue ≤
          @expectedPayoff unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤ (νG.prod νF) P
            sellerRevenue := by sorry

end DelegatedContracting

