import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_QuadExt_Main_Sources
import Definitions.Def_QuadExt_Main_Closeness
import Definitions.Def_QuadExt_Main_Pure

namespace QuadExt.Main

/-- **Corollary 5.2** (p. 19): if moreover `rt ≤ s/2` and `X` is `(t − ℓ − 1)`-pure, then `X` is
`ε`-close to a convex combination of subsources `X′ = g₁(Y′) + g₂(Y′, Z) + g₃(Z)` obtained by
restricting `f` to an affine subspace of the generating bits that leaves `Z` untouched, with
`H_∞(∂_a g₁(Y′)) ≥ r` for all `a ≠ 0`, `H^{ε²}_∞(X′) ≥ s′ + |Z| − ℓ`, `Y′ = U_{s′}`, `s′ ≥ s/2`,
and `g₂` bilinear. -/
theorem corollary_5_2 (n k ℓ s z : ℕ) (hsz : s + z = k + ℓ) (ε : ℝ)
    (f : (Fin s ⊕ Fin z → ZMod 2) → (Fin n → ZMod 2)) (hf : IsQuadraticMap f)
    (hX : SmoothMinEntropyGE (ε ^ 3) (source f) k)
    (r t : ℕ) (hrt : 2 * (r * t) ≤ s) (hpure : IsPure ((t : ℝ) - ℓ - 1) f) :
    CloseToMixture ε (source f) fun Q =>
      ∃ (s' : ℕ) (L : (Fin s' → ZMod 2) → (Fin s → ZMod 2)),
          IsInjAffine L ∧ s ≤ 2 * s' ∧
          (∃ (g₁ : (Fin s' → ZMod 2) → (Fin n → ZMod 2))
              (g₂ : (Fin s' → ZMod 2) → (Fin z → ZMod 2) → (Fin n → ZMod 2))
              (g₃ : (Fin z → ZMod 2) → (Fin n → ZMod 2)),
            IsBilinear g₂ ∧ (∀ y w, f (join (L y) w) = g₁ y + g₂ y w + g₃ w) ∧
            ∀ a : Fin s' → ZMod 2, a ≠ 0 → (r : ℝ) ≤ SSNonExt.minEntropy (source (dirDeriv a g₁))) ∧
          Q = source (fun x : Fin s' ⊕ Fin z → ZMod 2 =>
            f (join (L fun i => x (Sum.inl i)) fun j => x (Sum.inr j))) ∧
          SmoothMinEntropyGE (ε ^ 2) Q ((s' : ℝ) + z - ℓ) := by sorry

end QuadExt.Main

