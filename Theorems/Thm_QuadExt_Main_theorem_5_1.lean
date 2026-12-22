import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_QuadExt_Main_Sources
import Definitions.Def_QuadExt_Main_Closeness

namespace QuadExt.Main

/-- **Theorem 5.1** (structure theorem, p. 18): a quadratic source `X = f(Y, Z)` on `k + ℓ`
generating bits (`Y = U_s`, `Z = U_{k+ℓ−s}`) with `H^{ε³}_∞(X) ≥ k` is `ε`-close to a convex
combination of subsources `f(U_V)`, `V` an affine subspace of the generating bits, each either
(1) an affine source of min-entropy at least `t − ℓ − 1` (`f|_V` affine), or (2) of the form
`g₁(Y′) + g₂(Y′, Z) + g₃(Z)` with `Y′ = U_{s′}`, `s′ ≥ s − rt`, `g₂` bilinear,
`H_∞(∂_a g₁(Y′)) ≥ r` for all `a ≠ 0`, `H^{ε²}_∞ ≥ s′ + |Z| − ℓ`, and `Z` the same seed as in `X`. -/
theorem theorem_5_1 (n k ℓ s z : ℕ) (hsz : s + z = k + ℓ) (ε : ℝ)
    (f : (Fin s ⊕ Fin z → ZMod 2) → (Fin n → ZMod 2)) (hf : IsQuadraticMap f)
    (hX : SmoothMinEntropyGE (ε ^ 3) (source f) k)
    (r t : ℕ) (hr : 0 < r) (ht : 0 < t) (hrt : r * t ≤ s) :
    CloseToMixture ε (source f) fun Q =>
      (∃ (s' : ℕ) (L : (Fin s' → ZMod 2) → (Fin s ⊕ Fin z → ZMod 2)),
          IsInjAffine L ∧ IsAffineMap (f ∘ L) ∧ Q = source (f ∘ L) ∧
          (t : ℝ) - ℓ - 1 ≤ SSNonExt.minEntropy Q) ∨
      (∃ (s' : ℕ) (L : (Fin s' → ZMod 2) → (Fin s → ZMod 2)),
          IsInjAffine L ∧ (s : ℤ) - r * t ≤ s' ∧
          (∃ (g₁ : (Fin s' → ZMod 2) → (Fin n → ZMod 2))
              (g₂ : (Fin s' → ZMod 2) → (Fin z → ZMod 2) → (Fin n → ZMod 2))
              (g₃ : (Fin z → ZMod 2) → (Fin n → ZMod 2)),
            IsBilinear g₂ ∧ (∀ y w, f (join (L y) w) = g₁ y + g₂ y w + g₃ w) ∧
            ∀ a : Fin s' → ZMod 2, a ≠ 0 → (r : ℝ) ≤ SSNonExt.minEntropy (source (dirDeriv a g₁))) ∧
          Q = source (fun x : Fin s' ⊕ Fin z → ZMod 2 =>
            f (join (L fun i => x (Sum.inl i)) fun j => x (Sum.inr j))) ∧
          SmoothMinEntropyGE (ε ^ 2) Q ((s' : ℝ) + z - ℓ)) := by sorry

end QuadExt.Main

