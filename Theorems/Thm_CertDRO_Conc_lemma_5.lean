import Definitions.Def_CertDRO_Conc_model

namespace CertDRO.Conc

/-- Lemma 5, p. 43: under the conditions of Theorem 4 (Assumptions A and B, `γ > Lzz`, and case (i)
or case (ii) on `Θ`), for every `z ∈ Z` and all `θ₁, θ₂ ∈ Θ`,
`|c(T(θ₁; z), z) − c(T(θ₂; z), z)| ≤ Lc Lzθ / (γ − Lzz) · ‖θ₁ − θ₂‖`. -/
theorem lemma_5 {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (Lθθ Lzz Lθz Lzθ γ Lc Mℓ : ℝ)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : CaseI Z c Lc ∨ CaseII Θ Z ℓ γ Lc Mℓ) :
    ∀ z ∈ Z, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |c (T θ₁ z) z - c (T θ₂ z) z| ≤ Lc * Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ := by sorry

end CertDRO.Conc

