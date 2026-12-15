import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_SSNonExt_IsPrivate
import Definitions.Def_SSNonExt_Supplement_shrR

namespace SSNonExt.Supplement

open SSNonExt

/-- **Theorem 5.1 (r-out-of-r).** "Let r ≥ 2 and b ≥ r. The scheme Π_b^{(r)} is a perfectly correct
r-out-of-r scheme for b-bit messages that is perfectly private for 𝒮_b^{(r)}, and: 1. each share has
b + 1 bits, and the key set 𝒦^{(r)} has (2^r − 1)2^{(r−1)b} elements; 2. every distribution in 𝒮_b^{(r)}
is uniform on a set of between (2^{r−1} − 1)N and 2^{r−1}N keys, and hence has min-entropy at least
(r − 1)b + log(2^{r−1} − 1); 3. for every ℓ ≥ 1 and every function Ext : 𝒦^{(r)} → {0, 1}^ℓ,
max_{P∈𝒮_b^{(r)}} TV(Ext(K), U_ℓ) ≥ 1/(2(2^r − 1)), K ∼ P; 4. for ℓ = 1, some function of the index u
alone attains equality in item 3."
D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*, arXiv:2610.20173 (version of
2026-11-03, sha256 438a7f71…), Theorem 5.1, p.11 (PDF p.11); construction §5, displays (7), (8), p.10.

**Formalization Note.**
* Stated for **every** `γ_1, …, γ_r ∈ 𝔽_{2^b}` linearly independent over `𝔽₂ = ZMod 2`, the paper's
  "fix γ_1, …, γ_r ∈ V linearly independent over 𝔽₂".
* Correctness and privacy are Definition 2.1 with `t = r` (the full set reconstructs; the law of the
  shares of every set of fewer than `r` parties, the empty set included, does not depend on the
  message, `δ = 0`).
* `N = B^{r−1} = (2^b)^{r−1}`. Item 1: "b + 1 bits" is the size `2^{b+1}` of the share alphabet.
* Item 3: "max over 𝒮_b^{(r)} ≥ c" is "some `P` in the class has error ≥ c"; `{0,1}^ℓ` is `Fin ℓ → Bool`.
* Item 4: the error of `g ∘ index` (`index (u, S) = u`) is at most `1/(2(2^r − 1))` on every source of
  the class and equal to it on some source, with ℓ = 1.
* Logarithms are base 2. -/
theorem theorem_5_1 (b r : ℕ) (hr : 2 ≤ r) (hbr : r ≤ b) (γ : Fin r → V b)
    (hγ : LinearIndependent (ZMod 2) γ) :
    PerfectlyCorrect r (shrR (b := b) γ) ∧
      IsPrivate r 0 (srcClassR (b := b) hr) (shrR γ) ∧
      (Fintype.card (Share b) = 2 ^ (b + 1) ∧
        Fintype.card (KeyR b r) = (2 ^ r - 1) * 2 ^ ((r - 1) * b)) ∧
      (∀ P ∈ srcClassR (b := b) hr,
        (∃ (Z : Finset (KeyR b r)) (hZ : Z.Nonempty),
          P = PMF.uniformOfFinset Z hZ ∧ (2 ^ (r - 1) - 1) * (2 ^ b) ^ (r - 1) ≤ Z.card ∧
            Z.card ≤ 2 ^ (r - 1) * (2 ^ b) ^ (r - 1)) ∧
        (haveI := keyR_nonempty (b := b) hr;
          ((r : ℝ) - 1) * b + Real.logb 2 ((2 : ℝ) ^ (r - 1) - 1) ≤ minEntropy P)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ Ext : KeyR b r → (Fin ℓ → Bool),
        ∃ P ∈ srcClassR (b := b) hr,
          1 / (2 * ((2 : ℝ) ^ r - 1)) ≤ TV (P.map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool))) ∧
      (∃ g : (Fin (r - 1) → V b) → (Fin 1 → Bool),
        (∀ P ∈ srcClassR (b := b) hr,
          TV (P.map (g ∘ keyIndexR)) (PMF.uniformOfFintype (Fin 1 → Bool)) ≤
            1 / (2 * ((2 : ℝ) ^ r - 1))) ∧
        (∃ P ∈ srcClassR (b := b) hr,
          TV (P.map (g ∘ keyIndexR)) (PMF.uniformOfFintype (Fin 1 → Bool)) =
            1 / (2 * ((2 : ℝ) ^ r - 1)))) := by sorry

end SSNonExt.Supplement

