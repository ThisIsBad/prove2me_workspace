import Definitions.Def_QAlgorithms_Defs_LearningSeparation
set_option autoImplicit false


namespace QAlgorithms.Papers.ServedioGortler01

open QAlgorithms.Learning

/-- SG, Lemmas 4, 8 and 11 (pp.6, 8, 9; proofs in Appendix A, p.14). §3.2 writes `C` for a single
class `C_n` of concepts over `{0,1}^n` (p.4), so the constants are absolute: each is chosen before
`n` and `C`.

Let `T(C)` be the classical sample complexity of exact learning `C` from membership queries
(`classicalExactComplexity C`: the least `T` such that some randomized algorithm, i.e. a
probability distribution over adaptive query trees, making at most `T` queries outputs the target
`c` with probability `≥ 2/3` for every `c ∈ C`), and let `γ̂^C` be the parameter of p.6
(`gammaParam C`), defined for `|C| ≥ 2`.
1. (Lemma 4) `T(C) = Ω(1/γ̂^C)`: `T(C) ≥ K / γ̂^C` whenever `|C| ≥ 2`.
2. (Lemma 8) `T(C) = Ω(log |C|)`: `T(C) ≥ K log₂ |C|`.
3. (Lemma 11) `T(C) = O(log |C| / γ̂^C)`: `T(C) ≤ K log₂ |C| / γ̂^C` whenever `|C| ≥ 2`.

The hypothesis `|C| ≥ 2` is where `γ̂^C` is defined (otherwise `gammaParam` is the junk value `0`).
In (2) no size hypothesis is needed: `log₂ 0 = log₂ 1 = 0` in Lean. `classicalExactComplexity`
bounds the number of queries on every input string, the source only on targets `c ∈ C`; the two
complexities coincide (prune each tree at depth `T`). The output is the hypothesis function itself,
which is the source's "representation of a circuit `h` with `h ≡ c`" up to an encoding. -/
theorem classicalExact_gamma_logSize_bounds :
    (∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Finset (Qubits n → Bool)), 2 ≤ C.card →
        K / gammaParam C ≤ (classicalExactComplexity C : ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Finset (Qubits n → Bool)),
        K * Real.logb 2 (C.card : ℝ) ≤ (classicalExactComplexity C : ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Finset (Qubits n → Bool)), 2 ≤ C.card →
        (classicalExactComplexity C : ℝ) ≤ K * Real.logb 2 (C.card : ℝ) / gammaParam C) := by
  sorry



end QAlgorithms.Papers.ServedioGortler01

