import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_QuadExt_Main_Sources
import Definitions.Def_QuadExt_Main_Closeness
import Definitions.Def_QuadExt_Main_SeededExt

namespace QuadExt.Main

/-- **Lemma 6.1** (p. 19): for `X = f(Y, Z) = f₁(Y) + f₂(Y, Z) + f₃(Z)` with `f` quadratic,
`Y = U_s` independent of `(Z, W)`, `f₂` bilinear, `H_∞(∂_a f₁(Y)) ≥ k` for all `a ≠ 0`, a
`(k, ε)`-strong linear seeded extractor `LExt` and a seed `W ≈_δ U_d` (jointly distributed with
`Z` as `μ`): with probability at least `1 − 2^m (2^{−s} + 2ε + δ)^{1/2}` over `(z, w) ∼ μ`,
`d_TV(LExt(f(Y, z), w), U_m) ≤ 2^{m/2} (2^{−s} + 2ε + δ)^{1/4}`; and the same with
`H^δ_∞(W) ≥ d − Δ` in place of `W ≈_δ U_d` and `2^{Δ+1}ε + δ` in place of `2ε + δ`. -/
theorem lemma_6_1 (n s t d m : ℕ) (k ε δ : ℝ) (hε : 0 ≤ ε)
    (f : (Fin s ⊕ Fin t → ZMod 2) → (Fin n → ZMod 2)) (hf : IsQuadraticMap f)
    (f₁ : (Fin s → ZMod 2) → (Fin n → ZMod 2))
    (f₂ : (Fin s → ZMod 2) → (Fin t → ZMod 2) → (Fin n → ZMod 2))
    (f₃ : (Fin t → ZMod 2) → (Fin n → ZMod 2))
    (hdec : ∀ y w, f (join y w) = f₁ y + f₂ y w + f₃ w) (hf₂ : IsBilinear f₂)
    (hderiv : ∀ a : Fin s → ZMod 2, a ≠ 0 → k ≤ SSNonExt.minEntropy (source (dirDeriv a f₁)))
    (LExt : (Fin n → ZMod 2) → (Fin d → ZMod 2) → (Fin m → ZMod 2)) (hLExt : IsSLSE k ε ε LExt)
    (μ : PMF ((Fin t → ZMod 2) × (Fin d → ZMod 2))) :
    (SSNonExt.TV (μ.map Prod.snd) (PMF.uniformOfFintype (Fin d → ZMod 2)) ≤ δ →
      1 - (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (-(s : ℝ)) + 2 * ε + δ) ^ (1 / 2 : ℝ) ≤
        prob μ fun zw =>
          SSNonExt.TV ((unif (Fin s)).map fun y => LExt (f (join y zw.1)) zw.2)
              (PMF.uniformOfFintype (Fin m → ZMod 2)) ≤
            (2 : ℝ) ^ ((m : ℝ) / 2) * ((2 : ℝ) ^ (-(s : ℝ)) + 2 * ε + δ) ^ (1 / 4 : ℝ)) ∧
    ∀ Δ : ℝ, SmoothMinEntropyGE δ (μ.map Prod.snd) ((d : ℝ) - Δ) →
      1 - (2 : ℝ) ^ (m : ℝ) *
          ((2 : ℝ) ^ (-(s : ℝ)) + (2 : ℝ) ^ (Δ + 1) * ε + δ) ^ (1 / 2 : ℝ) ≤
        prob μ fun zw =>
          SSNonExt.TV ((unif (Fin s)).map fun y => LExt (f (join y zw.1)) zw.2)
              (PMF.uniformOfFintype (Fin m → ZMod 2)) ≤
            (2 : ℝ) ^ ((m : ℝ) / 2) *
              ((2 : ℝ) ^ (-(s : ℝ)) + (2 : ℝ) ^ (Δ + 1) * ε + δ) ^ (1 / 4 : ℝ) := by sorry

end QuadExt.Main

