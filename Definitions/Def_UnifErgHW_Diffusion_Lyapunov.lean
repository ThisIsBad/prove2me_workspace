import Mathlib
import Definitions.Def_EthierKurtz_SDEState
import Definitions.Def_ManyServerQED_Scheduling_Diffusion
import Definitions.Def_GPhNGIDiffusion_EMError_Lyapunov
import Definitions.Def_GPhNGIDiffusion_EMError_Diffusion

open Matrix
open MeasureTheory
open scoped NNReal

namespace UnifErgHW.Diffusion

/-!
Arapostathis, Hmedi, Pang, *On uniform exponential ergodicity of Markovian multiclass many-server
queues in the Halfin–Whitt regime*, arXiv:1812.03528v3, pp. 4–8, §2.1–§2.5: the objects of
Theorem 2.1 for the limiting controlled diffusion (2.1)

  `dX_t = b(X_t, U_t) dt + σ dW_t`,  `b(x, u) = ℓ − M(x − ⟨e,x⟩⁺u) − ⟨e,x⟩⁺Γu`  (2.2).

Formalization Note. Classes are `Fin m` (the paper's `i ∈ I = {1, …, m}` is index `i − 1`). The
state space is `EthierKurtz.SDEState m = EuclideanSpace ℝ (Fin m)`; a control value `u` is a vector
`Fin m → ℝ`, and the simplex `∆` is Mathlib's `stdSimplex ℝ (Fin m)`. The data `D` is the published
`ManyServerQED.Scheduling.DiffusionData m`: `D.mu i = µᵢ > 0`, `D.theta i = γᵢ ≥ 0` (the paper's
`Γ = diag(γᵢ)`), `D.r i > 0`, `D.ell = ℓ`; its `drift` is exactly (2.2). The covariance `σ` is the
constant diagonal matrix `diag(r)` (the proof of Theorem 2.1, p. 10, uses
`σ = diag(2λ̃₁, …, 2λ̃_m)^{1/2}`, so `λ̃ᵢ = rᵢ²/2` and `a = σσᵀ = diag(rᵢ²)`). The cut-off `ψ` of
p. 7 is the published `GPhNGIDiffusion.EMError.cutoff`.
-/

variable {m : ℕ}

/-- The centering of Remark 2.3 and (2.6), p. 7: `ℓ = −(ϱ/m) M e`, i.e. `ℓᵢ = −(ϱ/m) µᵢ` for every
class `i`. Then `ϱ = −⟨e, M⁻¹ℓ⟩` as in (2.3). -/
def IsCentered (D : ManyServerQED.Scheduling.DiffusionData m) (ϱ : ℝ) : Prop :=
  ∀ i, D.ell i = -(ϱ / m) * D.mu i

/-- The normalization `∑ᵢ λ̃ᵢ/µᵢ = 1` used in the proof of Theorem 2.1 ((2.31), p. 10, "see (3.1)"),
with `λ̃ᵢ = rᵢ²/2`: `∑ᵢ rᵢ²/(2µᵢ) = 1`. -/
def IsNormalized (D : ManyServerQED.Scheduling.DiffusionData m) : Prop :=
  ∑ i, D.r i ^ 2 / (2 * D.mu i) = 1

/-- The constant diffusion matrix `σ = diag(r₁, …, r_m)` (p. 10). -/
noncomputable def sigma (D : ManyServerQED.Scheduling.DiffusionData m) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal D.r

/-- The drift `x ↦ b(x, u)` of (2.2) under the constant control value `u`, as a vector field on
`ℝ^m`. -/
noncomputable def ctrlDrift (D : ManyServerQED.Scheduling.DiffusionData m) (u : Fin m → ℝ) :
    EthierKurtz.SDEState m → EthierKurtz.SDEState m :=
  fun x => WithLp.toLp 2 (ManyServerQED.Scheduling.drift D (WithLp.ofLp x) u)

/-- `v ∈ 𝔘sm` (p. 5): `v` is a Borel measurable map `ℝ^m → ∆`. -/
def IsMarkovControl (v : EthierKurtz.SDEState m → Fin m → ℝ) : Prop :=
  Measurable v ∧ ∀ x, v x ∈ stdSimplex ℝ (Fin m)

/-- A solution is strong relative to its driving Brownian motion: at each time its value is,
almost surely, a measurable function of the Brownian path stopped at that time. -/
def IsStrongSolution {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω)
    (b : EthierKurtz.SDEState m → EthierKurtz.SDEState m)
    (σ : Matrix (Fin m) (Fin m) ℝ)
    (B X : ℝ≥0 → Ω → EthierKurtz.SDEState m) (x : EthierKurtz.SDEState m) : Prop :=
  GPhNGIDiffusion.EMError.SolvesAdditiveSDE b σ B X x ∧
    (∀ t, Measurable (X t)) ∧
    ∀ t : ℝ≥0, ∃ F : (ℝ≥0 → EthierKurtz.SDEState m) → EthierKurtz.SDEState m,
      Measurable F ∧ ∀ᵐ ω ∂Pr, X t ω = F (fun s => B (min s t) ω)

/-- The strong Feller property: at positive times the transition operator sends bounded Borel
functions to continuous functions. -/
def IsStrongFeller (P : ℝ≥0 → EthierKurtz.SDEState m → Measure (EthierKurtz.SDEState m)) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ f : EthierKurtz.SDEState m → ℝ,
    Measurable f → Bornology.IsBounded (Set.range f) →
      Continuous (fun x => ∫ y, f y ∂(P t x))

/-- The drift `x ↦ b(x, v(x))` of (2.1) under the stationary Markov control `U_t = v(X_t)` (p. 5). -/
noncomputable def markovDrift (D : ManyServerQED.Scheduling.DiffusionData m)
    (v : EthierKurtz.SDEState m → Fin m → ℝ) :
    EthierKurtz.SDEState m → EthierKurtz.SDEState m :=
  fun x => WithLp.toLp 2 (ManyServerQED.Scheduling.drift D (WithLp.ofLp x) (v x))

/-- The transition probabilities of the strong SDE under a stationary Markov control: every
measurable strong solution has the same law at each time. -/
def IsMarkovTransition (D : ManyServerQED.Scheduling.DiffusionData m)
    (v : EthierKurtz.SDEState m → Fin m → ℝ)
    (P : ℝ≥0 → EthierKurtz.SDEState m → Measure (EthierKurtz.SDEState m)) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B X : ℝ≥0 → Ω → EthierKurtz.SDEState m) (x : EthierKurtz.SDEState m),
    EthierKurtz.IsStandardBrownian Pr B →
    IsStrongSolution Pr (markovDrift D v) (sigma D) B X x →
    ∀ t, Pr.map (X t) = P t x

/-- `‖x‖₁ = ∑ᵢ |xᵢ|` (§1.1, p. 4). -/
def l1 (x : EthierKurtz.SDEState m) : ℝ :=
  ∑ i, |x i|

/-- `‖x⁻‖₁ = ∑ᵢ xᵢ⁻ = ∑ᵢ max(−xᵢ, 0)` (§1.1, p. 4). -/
def negL1 (x : EthierKurtz.SDEState m) : ℝ :=
  ∑ i, max (-(x i)) 0

/-- `ψ_ε(t) = ψ(εt)` (p. 7). -/
noncomputable def psiEps (ε t : ℝ) : ℝ :=
  GPhNGIDiffusion.EMError.cutoff (ε * t)

/-- `Ψ_ε(x) = ∑ᵢ ψ_ε(xᵢ)/µᵢ` ((2.9), p. 7). -/
noncomputable def PsiEps (D : ManyServerQED.Scheduling.DiffusionData m) (ε : ℝ)
    (x : EthierKurtz.SDEState m) : ℝ :=
  ∑ i, psiEps ε (x i) / D.mu i

/-- `Ψ(x) = ∑ᵢ ψ(xᵢ)/µᵢ` ((2.9), p. 7). -/
noncomputable def Psi (D : ManyServerQED.Scheduling.DiffusionData m)
    (x : EthierKurtz.SDEState m) : ℝ :=
  ∑ i, GPhNGIDiffusion.EMError.cutoff (x i) / D.mu i

/-- `Ψ*_{ε,θ}(x) = εθΨ(−x) + Ψ_ε(x)` ((2.9), p. 7). -/
noncomputable def PsiStar (D : ManyServerQED.Scheduling.DiffusionData m) (ε θ : ℝ)
    (x : EthierKurtz.SDEState m) : ℝ :=
  ε * θ * Psi D (-x) + PsiEps D ε x

/-- The Lyapunov function `V(x) = exp(Ψ*_{ε,θ}(x))` of (2.16), p. 8. -/
noncomputable def lyapV (D : ManyServerQED.Scheduling.DiffusionData m) (ε θ : ℝ)
    (x : EthierKurtz.SDEState m) : ℝ :=
  Real.exp (PsiStar D ε θ x)

/-- The truncated drift (2.14), p. 8, for `c ∈ [1, ∞]` (here `c : EReal`, `c = ⊤` being `∞`):
`b^i_c(x, u) = −ϱµᵢ/m − µᵢ(xᵢ − ⟨e,x⟩⁺uᵢ) − γᵢ⟨e,x⟩⁺uᵢ 1_{xᵢ ≤ c}`. -/
noncomputable def driftTrunc (D : ManyServerQED.Scheduling.DiffusionData m) (ϱ : ℝ) (c : EReal)
    (x u : Fin m → ℝ) : Fin m → ℝ :=
  fun i => -(ϱ * D.mu i / m) - D.mu i * (x i - max (∑ j, x j) 0 * u i)
    - D.theta i * max (∑ j, x j) 0 * u i * (if ((x i : ℝ) : EReal) ≤ c then 1 else 0)

end UnifErgHW.Diffusion
