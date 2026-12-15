import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_SSNonExt_IsPrivate
import Definitions.Def_SSNonExt_Supplement_shrN

namespace SSNonExt.Supplement

open SSNonExt

/-- **Theorem 4.1.** "Let n ≥ 2 and let b satisfy 2^b > n. The scheme Π_{b,n} is a perfectly correct
two-out-of-n scheme for b-bit messages that is perfectly private for 𝒮_{b,n}, and: 1. each share has
b + 1 bits, and the key set 𝒦_n has (2n − 1)2^b elements; 2. every distribution in 𝒮_{b,n} is uniform on
a set of between (n − 1)2^b and n2^b keys, and hence has min-entropy at least b + log(n − 1); 3. for
every ℓ ≥ 1 and every function Ext : 𝒦_n → {0, 1}^ℓ, max_{P∈𝒮_{b,n}} TV(Ext(K), U_ℓ) ≥ 1/(4n − 2),
K ∼ P; 4. for ℓ = 1, some function of the index i alone attains equality in item 3."
D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*, arXiv:2610.20173 (version of
2026-11-03, sha256 438a7f71…), Theorem 4.1, pp.8–9 (PDF pp.8–9); construction §4.1, displays (5), (6),
p.8.

**Formalization Note.**
* Stated for **every** choice of distinct nonzero `α_1, …, α_n ∈ 𝔽_{2^b}` (`α` injective and nonzero),
  the paper's "fix distinct nonzero elements".
* Correctness and privacy are Definition 2.1 with `t = 2` (every set of ≥ 2 parties reconstructs; the
  law of each set of < 2 parties' shares does not depend on the message, `δ = 0`).
* Item 1: "b + 1 bits" is the size `2^{b+1}` of the share alphabet `{0,1} × 𝔽_{2^b}`.
* Item 3: "max over 𝒮_{b,n} ≥ c" is "some `P ∈ 𝒮_{b,n}` has error ≥ c"; `{0,1}^ℓ` is `Fin ℓ → Bool`.
* Item 4: "attains equality in item 3" is: the error of `g ∘ index` is at most `1/(4n − 2)` on every
  source of the class and equal to it on some source, with ℓ = 1.
* Logarithms are base 2. `b ≥ 2` follows from `2^b > n ≥ 2`. -/
theorem theorem_4_1 (b n : ℕ) (hn : 2 ≤ n) (hbn : n < 2 ^ b) (α : Fin n → V b)
    (hα_inj : Function.Injective α) (hα0 : ∀ j, α j ≠ 0) :
    PerfectlyCorrect 2 (shrN (b := b) α) ∧
      IsPrivate 2 0 (srcClassN (b := b) hn) (shrN α) ∧
      (Fintype.card (Share b) = 2 ^ (b + 1) ∧ Fintype.card (KeyN b n) = (2 * n - 1) * 2 ^ b) ∧
      (∀ P ∈ srcClassN (b := b) hn,
        (∃ (Z : Finset (KeyN b n)) (hZ : Z.Nonempty),
          P = PMF.uniformOfFinset Z hZ ∧ (n - 1) * 2 ^ b ≤ Z.card ∧ Z.card ≤ n * 2 ^ b) ∧
        (haveI := keyN_nonempty (b := b) hn;
          (b : ℝ) + Real.logb 2 ((n : ℝ) - 1) ≤ minEntropy P)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ Ext : KeyN b n → (Fin ℓ → Bool),
        ∃ P ∈ srcClassN (b := b) hn,
          1 / (4 * (n : ℝ) - 2) ≤ TV (P.map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool))) ∧
      (∃ g : V b → (Fin 1 → Bool),
        (∀ P ∈ srcClassN (b := b) hn,
          TV (P.map (g ∘ keyIndexN)) (PMF.uniformOfFintype (Fin 1 → Bool)) ≤ 1 / (4 * (n : ℝ) - 2)) ∧
        (∃ P ∈ srcClassN (b := b) hn,
          TV (P.map (g ∘ keyIndexN)) (PMF.uniformOfFintype (Fin 1 → Bool)) = 1 / (4 * (n : ℝ) - 2))) := by sorry

end SSNonExt.Supplement

