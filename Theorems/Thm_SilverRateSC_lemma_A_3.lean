import Mathlib
import Definitions.Def_SilverRateSC_envSupp
import Definitions.Def_KatyushaNs_IsConvexLSmooth
import Definitions.Def_OrabonaOL_OGD_IsEuclideanProj
import Definitions.Def_DualRCD_suppFn

open scoped InnerProductSpace

namespace SilverRateSC

/-- **Lemma A.3 (Projection properties).** Let `K ⊂ ℝ²` be compact and convex, with `0 ∈ K`, and
let `z° = (z_1, z_2) ∈ ℝ²`. The function
`Φ(X, Y) = (env₁ σ_K)((X, Y) − z°) = max_{g ∈ K} {⟨g, (X, Y) − z°⟩ − ½‖g‖²}` is nonnegative,
convex and `1`-smooth, with `∇Φ(X, Y) = Π_K((X, Y) − z°)`. Suppose `K ⊂ {(p, −q) : p, q ≥ 0}`.
Then (i) `∂_YΦ ≤ 0` everywhere; (ii) if, for some `θ > 0` and `ℓ_i ≥ 0`, every `(p, −q) ∈ K`
satisfies `q ≤ p/θ`, and `z_2 ≥ 0`, `z_1 ≥ ℓ_i + z_2/θ`, then `Φ(X, Y) = 0` whenever `X ≤ ℓ_i`,
`Y ≥ 0`; (iii) if `(p, 0) ∈ K` whenever `(p, −q) ∈ K`, then `∂_YΦ(X, Y) = 0` whenever `Y ≥ z_2`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Lemma A.3, p. 37 (with Fact A.1, p. 29, for the envelope identity).

**Formalization Note** `Φ z = envSupp K (z − z°)`. The first clause is the identity
`(env₁ σ_K)(x) = min_y {σ_K(y) + ½‖x − y‖²}` evaluated at `x = z − z°`, stated with the published
`DualRCD.suppFn` (an `EReal`-valued support function); the second says the max form is attained.
"Convex and `1`-smooth" is `KatyushaNs.IsConvexLSmooth 1 Φ`, `Π_K` is the published
`OrabonaOL.OGD.IsEuclideanProj`, `∂_Y` is coordinate `1` of `gradient`. `z_1 = z° 0`,
`z_2 = z° 1`, and `(p, −q) ∈ K` with `p, q ≥ 0` reads `0 ≤ g 0 ∧ g 1 ≤ 0`. -/
theorem lemma_A_3 (K : Set (EuclideanSpace ℝ (Fin 2))) (hKc : IsCompact K) (hKcv : Convex ℝ K)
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
        ∀ X Y : ℝ, zo 1 ≤ Y → gradient (fun z => envSupp K (z - zo)) !₂[X, Y] 1 = 0)) := by sorry

end SilverRateSC

