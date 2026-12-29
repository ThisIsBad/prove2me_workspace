import Mathlib
import Definitions.Def_MaxDiagProduct_DirectSums

namespace MaxDiagProduct

/-!
# The balanced partition, `J_{n,k}` and `D_{n,k}`

Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, (1.2) and the displays after it, p. 1 (PDF p. 1). Write `n = q k + s` with `0 ≤ s < k`.

**Formalization Note.** For `k ≥ 1`, `q = n / k` and `s = n % k` (natural-number quotient and
remainder), so `k - s` is not truncated. The `k - s` parts equal to `q` come first, then the `s`
parts equal to `q + 1`; the order is immaterial in every statement, because `J_{n,k}` is only used
up to a simultaneous permutation of rows and columns. `D_{n,k}` is written with inverses of
natural powers.
-/

/-- The balanced `k`-part partition `ρ_{n,k}`: `k - s` parts `q` followed by `s` parts `q + 1`,
where `q = n / k` and `s = n % k` (p. 1). -/
def balancedParts (n k : ℕ) : Fin k → ℕ :=
  fun i => if (i : ℕ) < k - n % k then n / k else n / k + 1

/-- The parts of `ρ_{n,k}` sum to `n` when `k ≥ 1`. -/
theorem sum_balancedParts (n k : ℕ) (hk : 1 ≤ k) : ∑ i, balancedParts n k i = n := by
  have hs : n % k < k := Nat.mod_lt _ hk
  have h1 : ∀ i : Fin k, balancedParts n k i
      = n / k + if (i : ℕ) < k - n % k then 0 else 1 := by
    intro i; unfold balancedParts; split_ifs <;> rfl
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k - n % k then 0 else 1) k]
  have h2 : k = (k - n % k) + n % k := by omega
  have h3 : ∑ i ∈ Finset.range k, (if i < k - n % k then 0 else 1) = n % k := by
    conv_lhs => rw [h2]
    rw [Finset.sum_range_add]
    have a1 : ∑ x ∈ Finset.range (k - n % k),
        (if x < k - n % k + n % k - n % k then 0 else 1) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have := Finset.mem_range.1 hx
      rw [if_pos (by omega)]
    have a2 : ∀ x ∈ Finset.range (n % k),
        (if k - n % k + x < k - n % k + n % k - n % k then 0 else 1) = 1 := by
      intro x _
      rw [if_neg (by omega)]
    have h4 : k - n % k + n % k = k := by omega
    simp only [h4] at a1 a2 ⊢
    rw [a1, Finset.sum_congr rfl a2]
    simp
  rw [h3]
  exact Nat.div_add_mod n k

/-- `J_{n,k} = J_{ρ_{n,k}}`: the `n × n` direct sum of `k - s` blocks `J_q` and `s` blocks `J_{q+1}`
(p. 1). -/
noncomputable def balancedJ (n k : ℕ) (hk : 1 ≤ k) : Matrix (Fin n) (Fin n) ℝ :=
  castSize (sum_balancedParts n k hk) (avgDirectSum (balancedParts n k))

/-- `D_{n,k} = ∏_{t ∈ ρ_{n,k}} t^{-t} = q^{-q(k-s)} (q+1)^{-(q+1)s}` with `q = n / k`, `s = n % k`
(p. 1). -/
noncomputable def balancedD (n k : ℕ) : ℝ :=
  (((n / k : ℕ) : ℝ) ^ ((n / k) * (k - n % k)))⁻¹ *
    ((((n / k + 1 : ℕ) : ℝ)) ^ ((n / k + 1) * (n % k)))⁻¹

end MaxDiagProduct
