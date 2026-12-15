import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_SSNonExt_IsPrivate
import Definitions.Def_SSNonExt_bitScheme

namespace SSNonExt

/-- **Theorem 1.1 (Main result).** "For every integer b ≥ 2 there are a source class 𝒮_b on {0, 1}^{b+2}
and a perfectly correct two-out-of-two secret sharing scheme for b-bit messages that is perfectly private
for 𝒮_b, such that: 1. each share has b + 1 bits; 2. every distribution in 𝒮_b is uniform on a set of size
between 2^b and 2^{b+1}, and hence has min-entropy at least b; 3. for every ℓ ≥ 1 and every function
Ext : {0, 1}^{b+2} → {0, 1}^ℓ, max_{P∈𝒮_b} TV(Ext(K), U_ℓ) ≥ 1/6, K ∼ P. Sharing and reconstruction use a
constant number of operations in 𝔽_{2^b}."
D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*, arXiv:2610.20173 (version of
2026-11-03, sha256 438a7f71…), Theorem 1.1, p.2 (PDF p.2); construction §3, pp.6–7.

**Formalization Note.**
* The witnesses are the paper's explicit scheme `Π_b` (table (1) plus the fourth branch of §3.2) and
  class `𝒮_b = {P_T : T ⊆ V}` (display (2)), for **every** `α ∈ 𝔽_{2^b} \ {0,1}` and **every** bit encoding
  `ι : 𝔽_{2^b} ≃ {0,1}^b`; such `α` and `ι` exist for `b ≥ 2`. The explicit formulas of `F`, `G`, `rec`
  carry "a constant number of operations in 𝔽_{2^b}".
* Keys are `Fin (b+2) → Bool`, shares `Fin (b+1) → Bool` (item 1 holds by this type), messages
  `Fin b → Bool`.
* Correctness is stated for the explicit reconstruction map on all `2^{b+2}` keys and as Definition 2.1
  with `t = 2`; perfect privacy is Definition 2.1 with `t = 2`, `δ = 0` (equal laws of each single share).
* "max over 𝒮_b ≥ 1/6" is "some `P ∈ 𝒮_b` has error ≥ 1/6" (`𝒮_b` is finite and nonempty). -/
theorem theorem_1_1 (b : ℕ) (hb : 2 ≤ b) (α : V b) (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (ι : V b ≃ (Fin b → Bool)) :
    (∀ (m : BitMsg b) (k : BitKey b), bitRec α ι (bitF ι m k) (bitG α ι m k) = m) ∧
      PerfectlyCorrect 2 (bitScheme α ι) ∧
      IsPrivate 2 0 (bitS ι) (bitScheme α ι) ∧
      (∀ P ∈ bitS ι,
        (∃ (Z : Finset (BitKey b)) (hZ : Z.Nonempty),
          P = PMF.uniformOfFinset Z hZ ∧ 2 ^ b ≤ Z.card ∧ Z.card ≤ 2 ^ (b + 1)) ∧
        (b : ℝ) ≤ minEntropy P) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ Ext : BitKey b → (Fin ℓ → Bool),
        ∃ P ∈ bitS ι, (1 / 6 : ℝ) ≤ TV (P.map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool))) := by sorry

end SSNonExt

