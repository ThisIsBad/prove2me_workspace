import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_Laws
import Definitions.Def_PrefixMixLearn_Proper_Ledger
import Definitions.Def_PrefixMixLearn_Proper_Machine

namespace PrefixMixLearn.Proper

/-- Theorem H.1 (supplied-scale proper candidate generation): one fair-coin program with
prefix-conditional access which, given `T`, the known rational `α ∈ (0, 1/2)`, rational
`0 < ζ ≤ 1` and `0 < δ < 1`, for every full-support `P` returns on every run a nonempty list of
proper balanced dyadic two-product mixtures, with log-cost (hence bit time, calls, returned symbols,
coins and output length) polynomial in `T, ζ⁻¹, log(1/δ)` and the input length for each fixed `α`;
and if `η = min_{M ∈ M_{2,α,T}} d_TV(P, M) ≤ ζ`, then with probability at least `1 − δ` some entry
has `d_TV(P, M̂_r) ≤ C_gen ζ` (H.2), `C_gen = κ^{-20}`. -/
theorem theorem_h_1 :
    ∃ prog : Program, ∀ α : ℚ, 0 < α → α < 1 / 2 → ∃ c : ℕ,
      ∀ (T : ℕ), 1 ≤ T → ∀ (ζ δ : ℚ), 0 < ζ → ζ ≤ 1 → 0 < δ → δ < 1 →
      ∀ (P : Cube T → ℝ), IsLaw P → FullSupport P →
        HaltsWithin prog (condOracle P) (generatorInput T α ζ δ)
          (((T + ⌈1 / ζ⌉₊ + ⌈Real.log (1 / (δ : ℝ))⌉₊ +
            encLen (generatorInput T α ζ δ) + 2 : ℕ) : ℝ) ^ c) ∧
        OutputsSatisfy prog (condOracle P) (generatorInput T α ζ δ)
          (fun o => ∃ L : List (MixCode T), L ≠ [] ∧ o = encMixList L ∧
            ∀ c ∈ L, IsProperMixCode α c) ∧
        (OPT2 α P ≤ ζ →
          1 - (δ : ℝ) ≤ outProb prog (condOracle P) (generatorInput T α ζ δ)
            (fun o => ∃ L : List (MixCode T), o = encMixList L ∧
              ∃ c ∈ L, tv P (mixOfCode c) ≤ Cgen α * ζ)) := by sorry

end PrefixMixLearn.Proper

