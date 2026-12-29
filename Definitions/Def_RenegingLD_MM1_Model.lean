import Mathlib

namespace RenegingLD.MM1

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The one-dimensional Skorohod map (2.1):
`Γ(ψ)(t) = ψ(t) − inf_{0 ≤ s ≤ t} [ψ(s) ∧ 0]`.
The real infimum is the paper's infimum whenever `ψ` is bounded below on `[0, t]`
(in particular whenever `ψ` is continuous there). -/
noncomputable def skorokhod (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ψ t - ⨅ s : Set.Icc (0 : ℝ) t, min (ψ s) 0

/-- The local rate (2.5): `ℓ(x) = x log x − x + 1` (with `ℓ(0) = 1`). -/
noncomputable def ell (x : ℝ) : ℝ := x * Real.log x - x + 1

/-- `(ξ, ζ) ∈ C([0, T] : ℝ²₊)`: both coordinates are continuous and nonnegative on `[0, T]`. -/
def IsPath (T : ℝ) (ξ ζ : ℝ → ℝ) : Prop :=
  ContinuousOn ξ (Set.Icc 0 T) ∧ ContinuousOn ζ (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, 0 ≤ ξ t ∧ 0 ≤ ζ t

/-- The control set `U(ξ, ζ)` of (2.4): measurable controls `ϕ = (ϕ₁, ϕ₂, ϕ₃)`, nonnegative on
`[0, T]`, with `ϕ₁`, `ϕ₂` and `ϕ₃ ξ` integrable on `[0, T]`, such that for all `t ∈ [0, T]`
`ξ(t) = Γ(x₀ + λ∫₀^· ϕ₁ − µ∫₀^· ϕ₂ − θ∫₀^· ϕ₃ ξ)(t)` and `ζ(t) = θ∫₀^t ϕ₃ ξ`. -/
def U (lam mu θ x0 T : ℝ) (ξ ζ : ℝ → ℝ) : Set ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :=
  {ϕ | Measurable ϕ.1 ∧ Measurable ϕ.2.1 ∧ Measurable ϕ.2.2 ∧
    (∀ s ∈ Set.Icc 0 T, 0 ≤ ϕ.1 s ∧ 0 ≤ ϕ.2.1 s ∧ 0 ≤ ϕ.2.2 s) ∧
    IntervalIntegrable ϕ.1 volume 0 T ∧ IntervalIntegrable ϕ.2.1 volume 0 T ∧
    IntervalIntegrable (fun s => ϕ.2.2 s * ξ s) volume 0 T ∧
    ∀ t ∈ Set.Icc 0 T,
      ξ t = skorokhod (fun r => x0 + lam * (∫ s in (0)..r, ϕ.1 s)
              - mu * (∫ s in (0)..r, ϕ.2.1 s) - θ * (∫ s in (0)..r, ϕ.2.2 s * ξ s)) t ∧
      ζ t = θ * (∫ s in (0)..t, ϕ.2.2 s * ξ s)}

/-- The cost inside (2.6):
`λ∫₀ᵀ ℓ(ϕ₁) + µ∫₀ᵀ ℓ(ϕ₂) + θ∫₀ᵀ ξ ℓ(ϕ₃)`, as a lower Lebesgue integral in `[0, ∞]`. -/
noncomputable def cost (lam mu θ T : ℝ) (ξ : ℝ → ℝ) (ϕ : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal lam * ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.1 s))
    + ENNReal.ofReal mu * ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ell (ϕ.2.1 s))
    + ENNReal.ofReal θ * ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal (ξ s * ell (ϕ.2.2 s))

/-- The rate function `I_T(ξ, ζ)` of (2.6): the infimum of the cost over `U(ξ, ζ)` for a
continuous nonnegative path, and `∞` if `U(ξ, ζ)` is empty or `(ξ, ζ)` is not such a path. -/
noncomputable def IT (lam mu θ x0 T : ℝ) (ξ ζ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ (_ : IsPath T ξ ζ), ⨅ ϕ ∈ U lam mu θ x0 T ξ ζ, cost lam mu θ T ξ ϕ

/-- `I*_{γ,T} = inf{I_T(ξ, ζ) : ζ(T) = γT}` (2.8). -/
noncomputable def Istar (lam mu θ x0 γ T : ℝ) : ℝ≥0∞ :=
  ⨅ ξ : ℝ → ℝ, ⨅ ζ : ℝ → ℝ, ⨅ (_ : ζ T = γ * T), IT lam mu θ x0 T ξ ζ

/-- `I_{γ,T} = inf{I_T(ξ, ζ) : ζ(T) ≥ γT}` (2.8). -/
noncomputable def Iup (lam mu θ x0 γ T : ℝ) : ℝ≥0∞ :=
  ⨅ ξ : ℝ → ℝ, ⨅ ζ : ℝ → ℝ, ⨅ (_ : γ * T ≤ ζ T), IT lam mu θ x0 T ξ ζ

/-- `Ĩ_{γ,T} = inf{I_T(ξ, ζ) : ζ(T) ≤ γT}` (2.8). -/
noncomputable def Idown (lam mu θ x0 γ T : ℝ) : ℝ≥0∞ :=
  ⨅ ξ : ℝ → ℝ, ⨅ ζ : ℝ → ℝ, ⨅ (_ : ζ T ≤ γ * T), IT lam mu θ x0 T ξ ζ

/-- `z_γ = (√(γ² + 4λµ) − γ)/(2µ)` (2.10). -/
noncomputable def z (lam mu γ : ℝ) : ℝ := (Real.sqrt (γ ^ 2 + 4 * lam * mu) - γ) / (2 * mu)

/-- `C(γ) = λ(1 − z_γ⁻¹) + µ(1 − z_γ) − γ log z_γ` (2.9). -/
noncomputable def C (lam mu γ : ℝ) : ℝ :=
  lam * (1 - (z lam mu γ)⁻¹) + mu * (1 - z lam mu γ) - γ * Real.log (z lam mu γ)

end RenegingLD.MM1
