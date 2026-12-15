import Mathlib

namespace CertDRO.SGD

open MeasureTheory

/-- The parameter space `Θ = ℝ^d` with the Euclidean (ℓ²) norm. -/
abbrev Param (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The ambient data space `ℝ^m` with the Euclidean (ℓ²) norm; the data set `Z` is a subset of it. -/
abbrev Data (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Assumption A (p. 5), with the standing conditions on the transportation cost of p. 4, for the
ℓ²-norm: on `Z × Z` the cost `c` is nonnegative, continuous and vanishes on the diagonal, and for
each `z₀ ∈ Z` the map `z ↦ c(z, z₀)` is `1`-strongly convex on `Z`. Values of `c` outside `Z × Z`
are irrelevant. -/
structure AssumptionA {m : ℕ} (Z : Set (Data m)) (c : Data m → Data m → ℝ) : Prop where
  nonneg : ∀ z ∈ Z, ∀ z₀ ∈ Z, 0 ≤ c z z₀
  diag : ∀ z ∈ Z, c z z = 0
  continuousOn : ContinuousOn (Function.uncurry c) (Z ×ˢ Z)
  strongConvexOn : ∀ z₀ ∈ Z, StrongConvexOn Z 1 (fun z => c z z₀)

/-- Assumption B (p. 5) for a function `f : Θ × ℝ^m → ℝ` on `Θ × Z`, for the ℓ²-norm (whose dual norm
is again the ℓ²-norm): `gθ θ z` is the gradient of `f(·, z)` at `θ`, `gz θ z` is the gradient of
`f(θ, ·)` at `z` (for `z ∈ Z`), and the four Lipschitz conditions hold with nonnegative constants
`Lθθ, Lzz, Lθz, Lzθ`. -/
structure AssumptionB {d m : ℕ} (Z : Set (Data m)) (f : Param d → Data m → ℝ)
    (gθ : Param d → Data m → Param d) (gz : Param d → Data m → Data m)
    (Lθθ Lzz Lθz Lzθ : ℝ) : Prop where
  hasGradientAt_θ : ∀ θ, ∀ z ∈ Z, HasGradientAt (fun θ' => f θ' z) (gθ θ z) θ
  hasGradientAt_z : ∀ θ, ∀ z ∈ Z, HasGradientAt (fun z' => f θ z') (gz θ z) z
  Lθθ_nonneg : 0 ≤ Lθθ
  Lzz_nonneg : 0 ≤ Lzz
  Lθz_nonneg : 0 ≤ Lθz
  Lzθ_nonneg : 0 ≤ Lzθ
  lip_θθ : ∀ θ θ', ∀ z ∈ Z, ‖gθ θ z - gθ θ' z‖ ≤ Lθθ * ‖θ - θ'‖
  lip_zz : ∀ θ, ∀ z ∈ Z, ∀ z' ∈ Z, ‖gz θ z - gz θ z'‖ ≤ Lzz * ‖z - z'‖
  lip_θz : ∀ θ, ∀ z ∈ Z, ∀ z' ∈ Z, ‖gθ θ z - gθ θ z'‖ ≤ Lθz * ‖z - z'‖
  lip_zθ : ∀ θ θ', ∀ z ∈ Z, ‖gz θ z - gz θ' z‖ ≤ Lzθ * ‖θ - θ'‖

/-- The supremum `f̄(θ) = sup_{z ∈ Z} f(θ, z)` of Lemma 1 (p. 5). -/
noncomputable def supOver {d m : ℕ} (Z : Set (Data m)) (f : Param d → Data m → ℝ) (θ : Param d) : ℝ :=
  sSup (f θ '' Z)

/-- The penalized loss `f(θ, z; z₀) = ℓ(θ; z) − γ c(z, z₀)` (§B.3, p. 40). -/
def penalized {d m : ℕ} (ℓ : Param d → Data m → ℝ) (c : Data m → Data m → ℝ) (γ : ℝ)
    (z₀ : Data m) (θ : Param d) (z : Data m) : ℝ :=
  ℓ θ z - γ * c z z₀

/-- The robust surrogate (2b), p. 5: `φ_γ(θ; z₀) = sup_{z ∈ Z} { ℓ(θ; z) − γ c(z, z₀) }`. -/
noncomputable def robustSurrogate {d m : ℕ} (Z : Set (Data m)) (ℓ : Param d → Data m → ℝ)
    (c : Data m → Data m → ℝ) (γ : ℝ) (θ : Param d) (z₀ : Data m) : ℝ :=
  supOver Z (penalized ℓ c γ z₀) θ

/-- The robust surrogate objective `F(θ) = E_{P₀}[φ_γ(θ; Z)]` (p. 6), a Bochner integral. -/
noncomputable def robustObjective {d m : ℕ} (Z : Set (Data m)) (ℓ : Param d → Data m → ℝ)
    (c : Data m → Data m → ℝ) (γ : ℝ) (P₀ : Measure (Data m)) (θ : Param d) : ℝ :=
  ∫ z, robustSurrogate Z ℓ c γ θ z ∂P₀

/-- The smoothness constant of Theorem 2 (p. 6): `L_φ = Lθθ + Lθz Lzθ / (γ − Lzz)`. -/
noncomputable def Lphi (Lθθ Lzz Lθz Lzθ γ : ℝ) : ℝ :=
  Lθθ + Lθz * Lzθ / (γ - Lzz)

/-- `zs` is a maximizer of `z ↦ ℓ(θ; z) − γ c(z, z₀)` over `Z`. -/
def IsMaximizer {d m : ℕ} (Z : Set (Data m)) (ℓ : Param d → Data m → ℝ)
    (c : Data m → Data m → ℝ) (γ : ℝ) (θ : Param d) (z₀ zs : Data m) : Prop :=
  zs ∈ Z ∧ ∀ z ∈ Z, penalized ℓ c γ z₀ θ z ≤ penalized ℓ c γ z₀ θ zs

/-- `zh` is an `ε`-approximate maximizer of `z ↦ ℓ(θ; z) − γ c(z, z₀)` over `Z` (Algorithm 1, p. 6):
`zh ∈ Z` and `ℓ(θ; zh) − γ c(zh, z₀) ≥ φ_γ(θ; z₀) − ε`. -/
def IsApproxMaximizer {d m : ℕ} (Z : Set (Data m)) (ℓ : Param d → Data m → ℝ)
    (c : Data m → Data m → ℝ) (γ ε : ℝ) (θ : Param d) (z₀ zh : Data m) : Prop :=
  zh ∈ Z ∧ robustSurrogate Z ℓ c γ θ z₀ - ε ≤ penalized ℓ c γ z₀ θ zh

/-- The standing hypotheses of Theorem 2 and of the §2.1 paragraph after Algorithm 1 (pp. 5–6):
`Z ⊆ ℝ^m` is nonempty, convex and closed; the cost satisfies Assumption A; the loss `ℓ`, with partial
gradients `gθ`, `gz`, satisfies Assumption B; and the penalty exceeds the smoothness in `z`,
`γ > Lzz`. -/
structure Standing {d m : ℕ} (Z : Set (Data m)) (c : Data m → Data m → ℝ)
    (ℓ : Param d → Data m → ℝ) (gθ : Param d → Data m → Param d) (gz : Param d → Data m → Data m)
    (Lθθ Lzz Lθz Lzθ γ : ℝ) : Prop where
  nonempty : Z.Nonempty
  convex : Convex ℝ Z
  closed : IsClosed Z
  assumptionA : AssumptionA Z c
  assumptionB : AssumptionB Z ℓ gθ gz Lθθ Lzz Lθz Lzθ
  gamma_gt : Lzz < γ

/-- An `ε`-approximate maximization oracle for Algorithm 1: for every `θ` and every `z₀ ∈ Z`,
`zhat θ z₀` is an `ε`-approximate maximizer of `z ↦ ℓ(θ; z) − γ c(z, z₀)` over `Z`. -/
def IsOracle {d m : ℕ} (Z : Set (Data m)) (ℓ : Param d → Data m → ℝ)
    (c : Data m → Data m → ℝ) (γ ε : ℝ) (zhat : Param d → Data m → Data m) : Prop :=
  ∀ θ, ∀ z₀ ∈ Z, IsApproxMaximizer Z ℓ c γ ε θ z₀ (zhat θ z₀)

/-- The iterates of Algorithm 1 (p. 6) with `Θ = ℝ^d` (so `Proj_Θ` is the identity) and constant
stepsize `α`, driven by the samples `ω = (z⁰, …, z^{T−1})`:
`θ⁰ = θ₀`, `θ^{t+1} = θ^t − α ∇_θ ℓ(θ^t; ẑ^t)` with `ẑ^t = zhat θ^t z^t`, for `t < T`.
(After step `T` the sequence is frozen; only `t ≤ T` is used.) -/
noncomputable def run {d m T : ℕ} (gθ : Param d → Data m → Param d)
    (zhat : Param d → Data m → Data m) (α : ℝ) (θ₀ : Param d) (ω : Fin T → Data m) :
    ℕ → Param d
  | 0 => θ₀
  | t + 1 =>
    if h : t < T then
      run gθ zhat α θ₀ ω t - α • gθ (run gθ zhat α θ₀ ω t) (zhat (run gθ zhat α θ₀ ω t) (ω ⟨t, h⟩))
    else run gθ zhat α θ₀ ω t

end CertDRO.SGD
