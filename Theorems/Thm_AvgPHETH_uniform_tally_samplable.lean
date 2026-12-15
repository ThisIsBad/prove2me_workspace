import Mathlib
import Definitions.Def_AvgPHETH_IsSampler
import Definitions.Def_AvgPHETH_uniformDist
import Definitions.Def_AvgPHETH_tallyDist
open KarpLiptonOM

namespace AvgPHETH

/-- The uniform and tally families are samplable without `O` (Hirahara–Juvekar–Nanashima, *Average-Case Hardness of PH from ETH-Type Hypotheses*, manuscript of November 3, 2026 (STOC 2027 submission; held version sha256 ea5fd472…), footnote 2, p.10 (PDF 12)): one machine
samples `U` with every oracle, and one machine samples `T` with every oracle. In particular
`DistΣ_d^{p,O} ⊆ AvgP^O` implies `Σ_d^{p,O} × {U, T} ⊆ AvgP^O`. -/
theorem uniform_tally_samplable :
    (∃ (M : OracleTM) (r : Polynomial ℕ) (e : ℕ), ∀ O, IsSampler M r e O uniformDist) ∧
    (∃ (M : OracleTM) (r : Polynomial ℕ) (e : ℕ), ∀ O, IsSampler M r e O tallyDist) := by sorry

end AvgPHETH

