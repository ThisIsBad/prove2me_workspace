import Mathlib
import Definitions.Def_AvgPHETH_unary

namespace AvgPHETH

/-- The tally family `T = {T_n}`: `T_n` is supported on `{1^n}` (Hirahara–Juvekar–Nanashima, *Average-Case Hardness of PH from ETH-Type Hypotheses*, manuscript of November 3, 2026 (STOC 2027 submission; held version sha256 ea5fd472…), §4.5, p.18 (PDF 20)). -/
noncomputable def tallyDist (n : ℕ) : PMF (List Bool) := PMF.pure (unary n)

end AvgPHETH
