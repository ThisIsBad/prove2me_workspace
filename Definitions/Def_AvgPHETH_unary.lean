import Mathlib

namespace AvgPHETH

/-- The tally string `1^n` (Hirahara–Juvekar–Nanashima, *Average-Case Hardness of PH from ETH-Type Hypotheses*, manuscript of November 3, 2026 (STOC 2027 submission; held version sha256 ea5fd472…), §4.1, p.14 (PDF 16)). -/
def unary (n : ℕ) : List Bool := List.replicate n true

end AvgPHETH
