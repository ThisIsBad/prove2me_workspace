import Mathlib
import Definitions.Def_KeySchedules_Iterative_Oracles
import Definitions.Def_KeySchedules_Iterative_KeyedGames
import Definitions.Def_KeySchedules_Iterative_Schedule

namespace KeySchedules.Iterative

/-- Theorem 3.2 (iterative key schedules, p. 13). Let `ℰ` be a keyed construction with key
space `G^r` whose game satisfies the hypotheses of Theorem 3.1: the hypotheses of Lemma 2.1 on
`𝒯_q × G^r` with the key as auxiliary information, with data `(𝒯_bad, g)`. For every `λ > 0`,
for a uniform permutation `φ` of `S`, with probability at least `1 − e^{−λ}`, every adversary
making at most `q` queries to each oracle satisfies
`Adv_{ℰ∘KS_φ}(A) ≤ (e − 1) Δ_ℰ(A) + (2r²/|S|)(log |𝒯_q| + λ + 1)`.
Stated as: the permutations `φ` for which some such adversary violates the bound number at
most `e^{−λ} |S|!`. -/
theorem theorem_3_2 {I : Interface} {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S]
    [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (E : KeyedGame I (Fin r → G)) (q : ℕ) (bad : Set (Transcript I × (Fin r → G)))
    (g : Transcript I × (Fin r → G) → ℝ) (hcert : E.IsExpCert q bad g)
    (lam : ℝ) (hlam : 0 < lam) :
    ({φ : Equiv.Perm S | ∃ A : Adversary I, A.WithinBudget q ∧
        (E.comp (KS Out r φ)).adv A >
          (Real.exp 1 - 1) * E.delta bad g A
            + 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ)
              * (Real.log ((Tq E.ideal q).ncard : ℝ) + lam + 1)}.ncard : ℝ)
      ≤ Real.exp (-lam) * (Fintype.card (Equiv.Perm S) : ℝ) := by sorry

end KeySchedules.Iterative

