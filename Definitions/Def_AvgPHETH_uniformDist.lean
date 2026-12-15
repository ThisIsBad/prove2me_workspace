import Mathlib

namespace AvgPHETH

/-- The uniform family `U = {U_n}`: `U_n` is uniform on `{0,1}^n` (Hirahara–Juvekar–Nanashima, *Average-Case Hardness of PH from ETH-Type Hypotheses*, manuscript of November 3, 2026 (STOC 2027 submission; held version sha256 ea5fd472…), §4.5, p.18 (PDF 20)). -/
noncomputable def uniformDist (n : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn

end AvgPHETH
