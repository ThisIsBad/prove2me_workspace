import Definitions.Def_CertDRO_Conc_model

namespace CertDRO.Conc

open MeasureTheory

/-- §B.7, last display of the proof of Theorem 4, p. 44 (cases (i) and (ii)): let
`Z ⊆ {z ∈ ℝ^m : ‖z‖ ≤ Mz}` be convex, let Assumptions A and B hold on `Θ × Z` with `γ > Lzz`, let
`T` be the transportation map (9) on `Θ`, and let `Z₁, …, Zₙ` be i.i.d. with law `P₀` carried by `Z`.
Under case (i) put `K = 2 Lc Mz`; under case (ii) (for `θ ∈ Θ`, as in Theorem 4) put `K = Mℓ / γ`.
Then for every `t > 0`
`P(sup_{θ ∈ Θ} |E_{P̂ₙ}[c(T(θ; Z), Z)] − E_{P₀}[c(T(θ; Z), Z)]| ≥ t)
   ≤ 2 N(Θ, (γ − Lzz) t / (4 Lc Lzθ), ‖·‖) exp(−n t² / (8 K²))`,
where `N` is the covering number of `Θ` in the ℓ²-norm by centres `θ₁, …, θ_N ∈ Θ` (the proof applies
Hoeffding's inequality "for any fixed θ ∈ Θ" at the centres). In case (i), `8 K² = 32 Lc² Mz²`. -/
theorem tail_bound {d m n : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀]
    (Lθθ Lzz Lθz Lzθ γ Lc Mℓ Mz K t : ℝ)
    (hZbdd : ∀ z ∈ Z, ‖z‖ ≤ Mz)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hLc : 0 < Lc) (hLzθ : 0 < Lzθ) (ht : 0 < t)
    (hT : IsTransportMap Θ Z ℓ c γ T)
    (hP₀ : P₀ Zᶜ = 0) (hmeas : ∀ θ ∈ Θ, AEMeasurable (fun z => c (T θ z) z) P₀)
    (hcase : (CaseI Z c Lc ∧ K = 2 * Lc * Mz) ∨ (CaseII Θ Z ℓ γ Lc Mℓ ∧ K = Mℓ / γ)) :
    (Measure.pi fun _ : Fin n => P₀) {ω | t ≤ ⨆ θ : Θ, deviation T c P₀ ω θ} ≤
      2 * (Metric.coveringNumber (Real.toNNReal ((γ - Lzz) * t / (4 * Lc * Lzθ))) Θ : ENNReal) *
        ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2))) := by sorry

end CertDRO.Conc

