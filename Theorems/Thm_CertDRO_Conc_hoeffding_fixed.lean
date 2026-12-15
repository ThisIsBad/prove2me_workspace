import Definitions.Def_CertDRO_Conc_model

namespace CertDRO.Conc

open MeasureTheory

/-- §B.7, p. 44, Hoeffding's inequality at a fixed parameter: if `Z₁, …, Zₙ` are i.i.d. with law
`P₀` (carried by `Z`), `z ↦ c(T(θ; z), z)` is measurable and `|c(T(θ; z), z)| ≤ K` on `Z`, then for
every `t > 0`
`P(|E_{P̂ₙ}[c(T(θ; Z), Z)] − E_{P₀}[c(T(θ; Z), Z)]| ≥ t/2) ≤ 2 exp(−n t² / (8 K²))`.
With `K = 2 Lc Mz` the exponent is the printed `−n t² / (32 Lc² Mz²)`. -/
theorem hoeffding_fixed {d m n : ℕ} (Z : Set (CertDRO.SGD.Data m)) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀]
    (θ : CertDRO.SGD.Param d) (K t : ℝ) (ht : 0 < t)
    (hP₀ : P₀ Zᶜ = 0) (hmeas : AEMeasurable (fun z => c (T θ z) z) P₀)
    (hK : ∀ z ∈ Z, |c (T θ z) z| ≤ K) :
    (Measure.pi fun _ : Fin n => P₀) {ω | t / 2 ≤ deviation T c P₀ ω θ} ≤
      2 * ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (8 * K ^ 2))) := by sorry

end CertDRO.Conc

