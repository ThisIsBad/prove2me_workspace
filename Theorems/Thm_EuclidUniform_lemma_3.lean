import Mathlib
import Definitions.Def_EuclidUniform_EuclideanPrefix

namespace EuclidUniform

/-- **Lemma 3** (Euclidean-prefix lemma; Davies, *The Euclidean algorithm is not optimal among uniform processes*,
hexagon:2610.00604v1, Lemma 3, p. 3). Let
`r₀ = a > r₁ = b > ⋯ > r_h > 0` be a Euclidean prefix of a coprime pair. For every integer
`m > 2a / r_h`, each residue class modulo `m` contains `r_i` for at most three indices
`0 ≤ i ≤ h`. The prefix therefore occupies `t` residue classes with `3t ≥ h + 1`.

**Formalization Note.** `2a / r_h` is a real quotient; it is positive, so `m` ranges over `ℕ`.
The first clause counts indices, for the class of an arbitrary `c`. In the second, `t` is the
number of distinct residues of `r₀, …, r_h` modulo `m`. -/
theorem lemma_3 {a b h : ℕ} {r : ℕ → ℕ} (hab : Nat.Coprime a b)
    (hr : IsEuclideanPrefix a b h r) (m : ℕ) (hm : 2 * (a : ℝ) / (r h : ℝ) < (m : ℝ)) :
    (∀ c : ℕ, ((Finset.range (h + 1)).filter (fun i => r i ≡ c [MOD m])).card ≤ 3) ∧
    h + 1 ≤ 3 * ((Finset.range (h + 1)).image (fun i => r i % m)).card := by sorry

end EuclidUniform

