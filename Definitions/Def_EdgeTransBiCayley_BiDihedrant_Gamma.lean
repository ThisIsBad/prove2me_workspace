import Mathlib
import Definitions.Def_EdgeTransBiCayley_BiDihedrant_Setting
open Pointwise

namespace EdgeTransBiCayley.BiDihedrant

/-- Example 6.2, p. 12: `cᵢ = 1 + λ² + λ⁴ + ⋯ + λ²ⁱ` (as a natural number, read mod `n`). -/
def cParam (lam i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (i + 1), lam ^ (2 * j)

/-- Example 6.2, p. 12: `dᵢ = λ cᵢ = λ + λ³ + ⋯ + λ²ⁱ⁺¹`. -/
def dParam (lam i : ℕ) : ℕ := lam * cParam lam i

/-- Example 6.2, p. 13: `S(n, λ, 2k) = {a^{cᵢ} : i ∈ ℤ_k} ∪ {ba^{dᵢ} : i ∈ ℤ_k}` in
`Dₙ = DihedralGroup n`, where `a = r 1`, `b = sr 0`, `a^c = r c` and `ba^d = sr d`. -/
def gammaS (n lam k : ℕ) : Finset (DihedralGroup n) :=
  (Finset.range k).image (fun i => DihedralGroup.r (cParam lam i : ZMod n)) ∪
  (Finset.range k).image (fun i => DihedralGroup.sr (dParam lam i : ZMod n))

/-- Example 6.2, p. 13: the data of `Γ(n, λ, 2k) = BiCay(Dₙ, ∅, ∅, S(n, λ, 2k))`. -/
def gammaData (n lam k : ℕ) : BiCayData (DihedralGroup n) where
  R := ∅
  L := ∅
  S := gammaS n lam k
  inv_R := by simp
  inv_L := by simp
  one_notMem_R := by simp
  one_notMem_L := by simp
  card_R_eq_card_L := rfl

/-- The hypotheses of Example 6.2, p. 12: `n ≥ 5`, `k ≥ 2`, `λ` has order `2k` in `ℤₙ^*`
(`orderOf` in the monoid `ZMod n` is `0` for a non-unit, so `orderOf = 2k > 0` forces `λ` to be a
unit), and `1 + λ² + ⋯ + λ^{2(k-1)} ≡ 0 mod n`. -/
def Ex62Hyp (n lam k : ℕ) : Prop :=
  5 ≤ n ∧ 2 ≤ k ∧ orderOf (lam : ZMod n) = 2 * k ∧
  ∑ j ∈ Finset.range k, (lam : ZMod n) ^ (2 * j) = 0

end EdgeTransBiCayley.BiDihedrant
