import Mathlib
import Definitions.Def_LawLocalComp_Resource

namespace LawLocalComp

/-- **The truncation level `r` of Proposition 7.3.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), Proposition 7.3, p.13 ("set δ = ε/4, ρ = 1 + δ, and rN = ⌈log2(N/δ)⌉. Use r = rN without a rank
promise, and otherwise r = min{rN, 2⌈log2(12q/δ)⌉}").

With `δ = ε/4`: `r = ⌈log₂(N/δ)⌉` under a horizon, `2⌈log₂(12q/δ)⌉` under a rank promise alone, and the
minimum of the two under both.

**Formalization Note.** "Otherwise" covers a rank-only and a two-resource call; with rank only there is
no `r_N`, so only the rank term applies (a reading). -/
noncomputable def structR (ε : ℚ) : Resource → ℕ
  | .horizon N => ⌈Real.logb 2 (N / ((ε : ℝ) / 4))⌉₊
  | .rank q => 2 * ⌈Real.logb 2 (12 * q / ((ε : ℝ) / 4))⌉₊
  | .both N q => min ⌈Real.logb 2 (N / ((ε : ℝ) / 4))⌉₊ (2 * ⌈Real.logb 2 (12 * q / ((ε : ℝ) / 4))⌉₊)

end LawLocalComp
