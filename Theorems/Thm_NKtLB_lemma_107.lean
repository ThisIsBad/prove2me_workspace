import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_IsReconstructivePRG
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_NTIME
import Definitions.Def_NKtLB_coNTIME
import Definitions.Def_NKtLB_expBound
import Definitions.Def_NKtLB_RnKt
import Definitions.Def_NKtLB_toEReal

namespace NKtLB

/-- **Lemma 107** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Lemma 107, pp.73–74): "There exists some constant `C ∈ ℕ` such that the
following holds. Suppose there exists `ε, γ ∈ (0, 1)` and `b ∈ ℕ` such that a language `L` satisfies
the following three properties: 1. `L ∈ NTIME[2^{εn}] ∩ coNTIME[2^{εn}]`, 2. `∀x ∈ L, nKt(x) ≥ γ·|x|`,
3. `∀n ∈ ℕ, |L ∩ {0,1}^n| ≥ 2^n/n^b`. For any strings `x, y ∈ {0,1}^*`, let `n₁ = |x|`, `n₂ = |y|`, and
`n = n₁ + n₂`. Consider any `m₁, m₂ ∈ ℕ` satisfying
`m₁ ≤ nKt(x | y) − C · (ε · (n + 1/γ)/γ + log³(n^b/γ))`,
`m₂ ≤ nKt(y) − C · (ε · (n + 1/γ)/γ + log³(n^b/γ))`. We define `G₁, G₂` to be the PRG of Lemma 31,
with distinguishing parameter `1/2n^b`: `G₁ : {0,1}^{n₁} × {0,1}^{d₁} → {0,1}^{m₁}`,
`G₂ : {0,1}^{n₂} × {0,1}^{d₂} → {0,1}^{m₂}`. Then there exists `z₁ ∈ {0,1}^{d₁}`,
`z₂ ∈ {0,1}^{d₂}` such that `G₁(x, z₁) ◦ G₂(y, z₂) ∈ L`."

**Formalization Note.** `G_i = F.G n_i m_i (2n^b)` for a family with `IsReconstructivePRG c F`;
`C` comes after `U, F` and before `ε, γ, b, L`. `0 < n^b` excludes only `n = 0 < b`, where the
parameter `1/2n^b` and `log(n^b/γ)` are undefined. `0 < m₁ + m₂` excludes the case whose conclusion
is `ε ∈ L`: property 3 at length `0` reads `|L ∩ {ε}| ≥ 2^0/0^b`, undefined for `b ≥ 1` (and `0` in
Lean), so it does not give `ε ∈ L`. Without it the statement would turn every `L` with properties
1–3 and small `ε/γ` into a counterexample (`L ∖ {ε}` keeps the properties; take incompressible
`x, y` and `m₁ = m₂ = 0`), i.e. it would assert that no such `L` exists, which for `γ ≤ 1/2` is open
(§12.5, p.77). -/
theorem lemma_107 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code)
    (c : ℕ) (F : PRGFamily) (hF : IsReconstructivePRG c F) :
    ∃ C : ℕ, ∀ ε γ : ℝ, 0 < ε → ε < 1 → 0 < γ → γ < 1 → ∀ (b : ℕ) (L : Set (List Bool)),
      L ∈ NTIME (expBound ε) → L ∈ coNTIME (expBound ε) →
        L ⊆ RnKt U (fun k => γ * k) →
        (∀ n : ℕ, (2 : ℝ) ^ n / (n : ℝ) ^ b ≤ (Set.ncard (L ∩ {x : List Bool | x.length = n}) : ℝ)) →
      ∀ (x y : List Bool) (n₁ n₂ n : ℕ), x.length = n₁ → y.length = n₂ → n = n₁ + n₂ →
        0 < n ^ b → ∀ m₁ m₂ : ℕ, 0 < m₁ + m₂ →
        ((m₁ : ℝ) : EReal) ≤ toEReal (nKt U ∅ ⊤ x y []) -
          ((C * (ε * (n + 1 / γ) / γ + (Real.logb 2 ((n : ℝ) ^ b / γ)) ^ 3) : ℝ) : EReal) →
        ((m₂ : ℝ) : EReal) ≤ toEReal (nKt U ∅ ⊤ y [] []) -
          ((C * (ε * (n + 1 / γ) / γ + (Real.logb 2 ((n : ℝ) ^ b / γ)) ^ 3) : ℝ) : EReal) →
        ∃ z₁ z₂ : List Bool, z₁.length = F.d n₁ m₁ (2 * n ^ b) ∧ z₂.length = F.d n₂ m₂ (2 * n ^ b) ∧
          F.G n₁ m₁ (2 * n ^ b) x z₁ ++ F.G n₂ m₂ (2 * n ^ b) y z₂ ∈ L := by sorry

end NKtLB

