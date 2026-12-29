import Mathlib
import Definitions.Def_StrategicObfuscation_Supplement_eta

namespace StrategicObfuscation.Supplement

/-- **The share `min{η(e), 1}` of uncertified proposals considered for funding.**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), §5, p.19 (PDF p.19): "With an insufficient budget to fund all uncertified proposals (i.e.,
η < 1), the sponsor considers a randomly selected fraction η for funding. If η ≥ 1, she considers
all uncertified proposals for funding. … the effective probability that an uncertified proposal is
funded is αC · min {η, 1}."

**Formalization Note** When no proposal is uncertified (the denominator of (13) is `0`) the ratio
(13) is `+∞` for a positive remaining budget, so the share is `1`; this replaces Lean's `x / 0 = 0`.
Otherwise the share is `min (η e) 1`. -/
noncomputable def competitiveShare (π : ℝ → ℝ → ℝ) (p σ lam e : ℝ) : ℝ :=
  if 1 - p * π σ 0 - (1 - p) * π σ e = 0 then 1 else min (eta π p σ lam e) 1

end StrategicObfuscation.Supplement
