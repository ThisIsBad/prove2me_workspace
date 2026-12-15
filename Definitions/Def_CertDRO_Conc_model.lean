import Mathlib
import Definitions.Def_CertDRO_SGD_model

namespace CertDRO.Conc

open MeasureTheory

/-- Assumption B (p. 5) for the loss `ℓ : Θ × Z → ℝ`, on the parameter set `S` (Theorem 4 takes
`S = Θ`), for the ℓ²-norm (whose dual norm is again the ℓ²-norm): for every `θ ∈ S` and `z ∈ Z`,
`gθ θ z` is the gradient of `ℓ(·, z)` at `θ` and `gz θ z` is the gradient of `ℓ(θ, ·)` at `z`, and
the four Lipschitz conditions hold with nonnegative constants for all `θ, θ' ∈ S` and `z, z' ∈ Z`.
Values of `ℓ` at parameters outside `S` are irrelevant except through the gradients at points of `S`. -/
structure AssumptionB {d m : ℕ} (S : Set (CertDRO.SGD.Param d)) (Z : Set (CertDRO.SGD.Data m))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ)
    (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d) (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (Lθθ Lzz Lθz Lzθ : ℝ) : Prop where
  hasGradient_θ : ∀ θ ∈ S, ∀ z ∈ Z, HasGradientAt (fun θ' => ℓ θ' z) (gθ θ z) θ
  hasGradient_z : ∀ θ ∈ S, ∀ z ∈ Z, HasGradientAt (fun z' => ℓ θ z') (gz θ z) z
  nonneg : 0 ≤ Lθθ ∧ 0 ≤ Lzz ∧ 0 ≤ Lθz ∧ 0 ≤ Lzθ
  lip_θθ : ∀ θ ∈ S, ∀ θ' ∈ S, ∀ z ∈ Z, ‖gθ θ z - gθ θ' z‖ ≤ Lθθ * ‖θ - θ'‖
  lip_zz : ∀ θ ∈ S, ∀ z ∈ Z, ∀ z' ∈ Z, ‖gz θ z - gz θ z'‖ ≤ Lzz * ‖z - z'‖
  lip_θz : ∀ θ ∈ S, ∀ z ∈ Z, ∀ z' ∈ Z, ‖gθ θ z - gθ θ z'‖ ≤ Lθz * ‖z - z'‖
  lip_zθ : ∀ θ ∈ S, ∀ θ' ∈ S, ∀ z ∈ Z, ‖gz θ z - gz θ' z‖ ≤ Lzθ * ‖θ - θ'‖

/-- `T` is a transportation (Monge) map (9), p. 9, on the parameter set `S`: for every `θ ∈ S` and
every `z₀ ∈ Z`, the point `T θ z₀` lies in `Z` and maximizes `z ↦ ℓ(θ; z) − γ c(z, z₀)` over `Z`,
`T_γ(θ; z₀) ∈ argmax_{z ∈ Z} {ℓ(θ; z) − γ c(z, z₀)}`. Values at `θ ∉ S` or `z₀ ∉ Z` are irrelevant. -/
def IsTransportMap {d m : ℕ} (S : Set (CertDRO.SGD.Param d)) (Z : Set (CertDRO.SGD.Data m))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ)
    (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (γ : ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) : Prop :=
  ∀ θ ∈ S, ∀ z₀ ∈ Z, T θ z₀ ∈ Z ∧
    ∀ z ∈ Z, ℓ θ z - γ * c z z₀ ≤ ℓ θ (T θ z₀) - γ * c (T θ z₀) z₀

/-- Case (i) of Theorem 4 (p. 11): `c(·, ·)` is `Lc`-Lipschitz over `Z` in each argument with
respect to the ℓ²-norm, with a nonnegative constant `Lc`. -/
structure CaseI {m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (Lc : ℝ) : Prop where
  nonneg : 0 ≤ Lc
  lip_fst : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ∀ z ∈ Z, |c z₁ z - c z₂ z| ≤ Lc * ‖z₁ - z₂‖
  lip_snd : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ∀ z ∈ Z, |c z z₁ - c z z₂| ≤ Lc * ‖z₁ - z₂‖

/-- Case (ii) of Theorem 4 (p. 11), for the parameters in a set `S`: for every `θ ∈ S`,
`ℓ(θ, z) ∈ [0, Mℓ]` for `z ∈ Z` and `z ↦ ℓ(θ, z)` is `γ Lc`-Lipschitz on `Z`, with `Lc ≥ 0`.
(Theorem 4 takes `S = Θ`.) -/
structure CaseII {d m : ℕ} (S : Set (CertDRO.SGD.Param d)) (Z : Set (CertDRO.SGD.Data m)) (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ)
    (γ Lc Mℓ : ℝ) : Prop where
  nonneg : 0 ≤ Lc
  range : ∀ θ ∈ S, ∀ z ∈ Z, 0 ≤ ℓ θ z ∧ ℓ θ z ≤ Mℓ
  lip : ∀ θ ∈ S, ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, |ℓ θ z₁ - ℓ θ z₂| ≤ γ * Lc * ‖z₁ - z₂‖

/-- The empirical robustness level (10), p. 9, at the sample `ω = (Z₁, …, Zₙ)`:
`ρ̂ₙ(θ) = E_{P̂ₙ}[c(T(θ; Z), Z)] = (1/n) ∑ᵢ c(T(θ; Zᵢ), Zᵢ)`. -/
noncomputable def empLevel {d m n : ℕ} (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (ω : Fin n → CertDRO.SGD.Data m) (θ : CertDRO.SGD.Param d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, c (T θ (ω i)) (ω i)

/-- The population robustness level `E_{P₀}[c(T(θ; Z), Z)]` (a Bochner integral). -/
noncomputable def popLevel {d m : ℕ} (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (P₀ : Measure (CertDRO.SGD.Data m)) (θ : CertDRO.SGD.Param d) : ℝ :=
  ∫ z, c (T θ z) z ∂P₀

/-- The deviation `|E_{P̂ₙ}[c(T(θ; Z), Z)] − E_{P₀}[c(T(θ; Z), Z)]|` at the sample `ω`. -/
noncomputable def deviation {d m n : ℕ} (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (P₀ : Measure (CertDRO.SGD.Data m)) (ω : Fin n → CertDRO.SGD.Data m) (θ : CertDRO.SGD.Param d) : ℝ :=
  |empLevel T c ω θ - popLevel T c P₀ θ|

end CertDRO.Conc
