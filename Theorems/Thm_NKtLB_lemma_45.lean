import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_nKtime
import Definitions.Def_NKtLB_NTIME
import Definitions.Def_NKtLB_coNTIME
import Definitions.Def_NKtLB_IsTimeConstructible
import Definitions.Def_NKtLB_toEReal

namespace NKtLB

/-- **Lemma 45 (eliminating an `NTIME[T] ∩ coNTIME[T]` oracle from `nK`)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Lemma 45, p.30),
**corrected: `T(ℓ) > 0` in the second bound**: "There is a constant `c > 0` such that the following
holds. For any time-constructible, non-decreasing `T : ℕ → ℕ`, `T(n) ≥ n` and every
`L ∈ NTIME[T(n)] ∩ coNTIME[T(n)]`, `x, y ∈ {0,1}^*`, and sufficiently large `t ∈ ℕ`,
`nK^{t·T(t)·log^c(T(t))}(x | y) ≤ nK^{t,L}(x | y) + c · log log t`. Specifically, restricting
query length to at most `ℓ ∈ ℕ`, for every `x, y ∈ {0,1}^*` and sufficiently large `t ∈ ℕ`,
`nK^{t·T(ℓ)·log^c(T(ℓ)·t)}(x | y) ≤ nK^{t,L^{≤ℓ}}(x | y) + c · log log t`."

**Formalization Note.** `c` depends only on `U` (footnote 17: "the exponent `c` comes only from the
universal machine's simulation overhead and is independent of `L`"); the threshold `t₀` depends on
`T` and `L` and is uniform in `x, y` and `ℓ`. Time bounds are rounded up: `log^c(·)` is
`⌈(log₂ ·)^c⌉`. `L^{≤ℓ}` means oracle `L` with queries of length at most `ℓ`. The hypothesis
`0 < T ℓ` is a correction: `T(n) ≥ n` allows `T(0) = 0`, and then for `ℓ = 0` the left side is
`nK^0 = ∞` (a valid universal machine does not halt at step `0`), while the right side is finite
for large `t` (e.g. `T(n) = n`, `L = ∅`, `x = y = ε`). -/
theorem lemma_45 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ → ℕ, IsTimeConstructible T → Monotone T → (∀ n, n ≤ T n) →
      ∀ L : Set (List Bool), L ∈ NTIME T → L ∈ coNTIME T →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        (∀ x y : List Bool,
          toEReal (nKtime U ∅ ⊤ (t * T t * ⌈(Real.logb 2 (T t)) ^ c⌉₊) x y []) ≤
            toEReal (nKtime U L ⊤ t x y []) + ((c * Real.logb 2 (Real.logb 2 t) : ℝ) : EReal)) ∧
        (∀ ℓ : ℕ, 0 < T ℓ → ∀ x y : List Bool,
          toEReal (nKtime U ∅ ⊤ (t * T ℓ * ⌈(Real.logb 2 ((T ℓ : ℝ) * t)) ^ c⌉₊) x y []) ≤
            toEReal (nKtime U L ℓ t x y []) + ((c * Real.logb 2 (Real.logb 2 t) : ℝ) : EReal)) := by sorry

end NKtLB

