import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_IsReconstructivePRG
import Definitions.Def_NKtLB_alg1
import Definitions.Def_NKtLB_alg1Theta
import Definitions.Def_NKtLB_NTIME
import Definitions.Def_NKtLB_coNTIME
import Definitions.Def_NKtLB_expBound
import Definitions.Def_NKtLB_RnKt

namespace NKtLB

/-- **Claim 108 (Algorithm 1 stays in `L` and terminates)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Claim 108, p.75): "For a fixed
`γ`, if `ε` is small enough, then for all large enough `n`, there exists some integer
`i₀ ≤ log_{γ′}(1 − 1/(2γ′)) + 2` such that 1. For any `i ≤ i₀`, `s_i ∈ L`, and 2. `θ_{i₀} > n/(2 − 2γ′)`."

The setting is the proof of Theorem 8 (p.74): `γ ∈ (1/2, 1)`, `b ∈ ℕ`, `γ′ = (γ + 1/2)/2`, and `L`
with 1. `L ∈ NTIME[2^{εn}] ∩ coNTIME[2^{εn}]`, 2. `∀x ∈ L, nKt(x) ≥ γ·|x|`, 3. for all sufficiently
large `n ∈ ℕ`, `|L ∩ {0,1}^n| ≥ 2^n/n^b`; `s_i` and `θ_i` are those of Algorithm 1 (p.75) run with
oracle `L`.

**Formalization Note.** Algorithm 1 is `alg1`, `θ_i` is `alg1Theta`, with the generators of a
family `F` satisfying `IsReconstructivePRG c F`. "`ε` small enough" is `ε < ε₀(γ)` with `ε₀` before
`b` and `L`; "large enough `n`" is eventually in `n`, after `L`. `i` ranges over `1 ≤ i ≤ i₀`
(`s₀ = ⊥`). -/
theorem claim_108 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code)
    (c : ℕ) (F : PRGFamily) (hF : IsReconstructivePRG c F) :
    ∀ γ : ℝ, 1 / 2 < γ → γ < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (b : ℕ) (L : Set (List Bool)), L ∈ NTIME (expBound ε) → L ∈ coNTIME (expBound ε) →
        L ⊆ RnKt U (fun k => γ * k) →
        (∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ n / (n : ℝ) ^ b ≤ (Set.ncard (L ∩ {x : List Bool | x.length = n}) : ℝ)) →
      ∀ᶠ n : ℕ in Filter.atTop, ∃ i₀ : ℕ,
        (i₀ : ℝ) ≤ Real.logb ((γ + 1 / 2) / 2) (1 - 1 / (2 * ((γ + 1 / 2) / 2))) + 2 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ i₀ → ∃ s : List Bool, alg1 F L γ b n i = some s ∧ s ∈ L) ∧
        (n : ℝ) / (2 - 2 * ((γ + 1 / 2) / 2)) < alg1Theta γ n i₀ := by sorry

end NKtLB

