import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_IsReconstructivePRG
import Definitions.Def_NKtLB_rK
import Definitions.Def_NKtLB_toEReal

namespace NKtLB

/-- **Lemma 103 (reconstruction from oracle access to a dense language)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Lemma 103, p.70),
**corrected: for all sufficiently large `n`**: "There exists some constant `C ∈ ℕ` such that the
following holds. For any `b ∈ ℕ` and any language `L` satisfying `|L ∩ {0,1}^n| ≥ 2^n/n^b` and any
strings `x, y ∈ {0,1}^*`, let `n₁ = |x|` and `n₂ = |y|`, and `n = n₁ + n₂`. Then for any
`m₁, m₂ ∈ ℕ` satisfying `m₁ ≤ rK^{(n^{C·b};C·n),L^{≤3n}}(x | y) − C · log³(n^b)`,
`m₂ ≤ rK^{(n^{C·b};C·n),L^{≤3n}}(y) − C · log³(n^b)`, we define `G₁, G₂` to be the PRG of Lemma 31,
with parameter `ε = 1/2n^b`: `G₁ : {0,1}^{n₁} × {0,1}^{d₁} → {0,1}^{m₁}`,
`G₂ : {0,1}^{n₂} × {0,1}^{d₂} → {0,1}^{m₂}`. Then there exists `z₁ ∈ {0,1}^{d₁}`,
`z₂ ∈ {0,1}^{d₂}` such that `G₁(x, z₁) ◦ G₂(y, z₂) ∈ L`."

**Formalization Note.** The density hypothesis holds at every length. `G_i = F.G n_i m_i (2n^b)`
for a family with `IsReconstructivePRG c F`. `rK` is `⊤` when no program qualifies, and then the
hypothesis on `m_i` holds for every `m_i`. The added threshold `N₀ ≤ n` is a correction: at `n = 1`
the time bound `n^{C·b}` is `1`, so for a valid universal machine whose first step never halts both
`rK` values are `∞` and `m₁` is unconstrained, while `G₁(x, ·)` has at most `2^{d₁}` values with
`d₁ ≤ c·log³ 2 + c` independent of `m₁`; the language of all strings except these values is dense
with `b = 1` once `m₁ ≥ 2c + 2`, and the conclusion fails. The added hypothesis `0 < m₁ + m₂` is
a second correction: the density bound `2^0/0^b` at length `0` is undefined in the paper for
`b ≥ 1` (and `0` in Lean), so nothing forces `ε ∈ L`, while at `m₁ = m₂ = 0` the conclusion says
exactly `ε ∈ L`. For `b = 1`, `L = {0,1}^* ∖ {ε}`, any large `n` and `x, y` with
`rK(x | y) ≥ |x|`, `rK(y) ≥ |y|` (counting), `m₁ = m₂ = 0` meets every hypothesis and the conclusion
fails. -/
theorem lemma_103 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code)
    (c : ℕ) (F : PRGFamily) (hF : IsReconstructivePRG c F) :
    ∃ C N₀ : ℕ, ∀ (b : ℕ) (L : Set (List Bool)),
      (∀ n : ℕ, (2 : ℝ) ^ n / (n : ℝ) ^ b ≤ (Set.ncard (L ∩ {x : List Bool | x.length = n}) : ℝ)) →
      ∀ (x y : List Bool) (n₁ n₂ n : ℕ), x.length = n₁ → y.length = n₂ → n = n₁ + n₂ → N₀ ≤ n →
      ∀ m₁ m₂ : ℕ, 0 < m₁ + m₂ →
        ((m₁ : ℝ) : EReal) ≤ toEReal (rK U L (3 * n) (n ^ (C * b)) (C * n) (2 / 3) x y) -
          ((C * (Real.logb 2 ((n : ℝ) ^ b)) ^ 3 : ℝ) : EReal) →
        ((m₂ : ℝ) : EReal) ≤ toEReal (rK U L (3 * n) (n ^ (C * b)) (C * n) (2 / 3) y []) -
          ((C * (Real.logb 2 ((n : ℝ) ^ b)) ^ 3 : ℝ) : EReal) →
        ∃ z₁ z₂ : List Bool, z₁.length = F.d n₁ m₁ (2 * n ^ b) ∧ z₂.length = F.d n₂ m₂ (2 * n ^ b) ∧
          F.G n₁ m₁ (2 * n ^ b) x z₁ ++ F.G n₂ m₂ (2 * n ^ b) y z₂ ∈ L := by sorry

end NKtLB

