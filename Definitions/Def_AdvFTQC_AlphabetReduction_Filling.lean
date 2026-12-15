import Mathlib

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# Classical distance, product-code parity checks and the filling constant

Mission VI copy: this module repeats `AdvFTQC.LargeAlphabet` (`Definitions.Def_AdvFTQC_LargeAlphabet_Filling`,
mission V) declaration for declaration, under the same short names: mission V is a draft and
drafts cannot import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 3.1 (distance, p. 19), Definition 3.2 (p. 19),
Proposition 3.3 (filling constant, p. 20) and the notation `|a − B| = min_{b ∈ B} |a − b|`
(p. 41, footnote 17 p. 62).

`codeDistance`, `ProductCheckRow` and `productParityCheck` repeat `AdvFTQC.Codes.codeDistance`,
`AdvFTQC.Codes.ProductCheckRow` and `AdvFTQC.Codes.productParityCheck` (mission II, a draft)
declaration for declaration: drafts cannot import drafts. The whole module repeats
`AdvFTQC.ErrorCorrection` (`Definitions.Def_AdvFTQC_ErrorCorrection_Filling`, mission III) under
the same short names.

**Formalization Note.**
* `|c|` is `hammingNorm c`, the number of nonzero coordinates.
* The distance of a linear code is valued in `ℕ∞`; the zero code has distance `⊤ = ∞` (the paper's
  `min` over the empty set is undefined).
* The row block `S_i = [n_1] × ⋯ × [m_i] × ⋯ × [n_u]` of Definition 3.2 is `R_i × ∏_{j ≠ i} N_j`.
* The filling constant `µ(u, n, d) = (un · (n/d)^u)^η` is a real number, with the real power
  `x ^ η` (`Real.rpow`); the paper uses it for `d ≥ 1`.
* `HasFillingBound η` is the conclusion of Proposition 3.3 for the exponent `η`, over every finite
  field and every instance (the paper's "absolute constant `η`" does not depend on `q`, `u`, `n`,
  `d`). It is stated for `1 ≤ d ≤ n`; see Proposition 3.3 for why `d ≤ n`.
-/

section Classical

variable {F : Type*} [Field F] {N : Type*} [Fintype N]

/-- Definition 3.1: the distance `d = min_{c ∈ C ∖ {0}} |c|` of a code, with `|c|` the Hamming
weight (number of nonzero coordinates). Valued in `ℕ∞`; the minimum over the empty set (the
zero code) is `⊤ = ∞`. -/
noncomputable def codeDistance [DecidableEq F] (C : Submodule F (N → F)) : ℕ∞ :=
  ⨅ c ∈ C, ⨅ (_ : c ≠ 0), (hammingNorm c : ℕ∞)

/-- The paper's row block `Sᵢ`, encoded as `Rᵢ × ∏_{j ≠ i} Nⱼ`. -/
abbrev ProductCheckRow {ι : Type*} (R N : ι → Type*) (i : ι) : Type _ :=
  R i × (∀ j : {j // j ≠ i}, N j)

/-- Definition 3.2: the product-code parity-check matrix `H ∈ F^{S × N}` associated to
`H₁, …, H_u`, given by `H x = ((I^{⊗ i−1} ⊗ Hᵢ ⊗ I^{⊗ u−i}) x)_{i}`. The entry of
`I^{⊗ i−1} ⊗ Hᵢ ⊗ I^{⊗ u−i}` in row `(r, y) ∈ Sᵢ` and column `x ∈ N` is `Hᵢ[r, xᵢ]` if `x`
agrees with `y` off coordinate `i`, and `0` otherwise. -/
def productParityCheck {ι : Type*} [Fintype ι] [DecidableEq ι] {R N : ι → Type*}
    [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    (H : ∀ i, Matrix (R i) (N i) F) :
    Matrix (Σ i, ProductCheckRow R N i) (∀ i, N i) F :=
  fun s x => if (∀ j : {j // j ≠ s.1}, x j = s.2.2 j) then H s.1 s.2.1 (x s.1) else 0

end Classical

/-- The Hamming distance `|a − B| = min_{b ∈ B} |a − b|` from a word `a` to a linear code `B`
(p. 41; footnote 17, p. 62). The minimum is over a nonempty set (`0 ∈ B`). -/
noncomputable def distToCode {F : Type} [Field F] [DecidableEq F] {N : Type} [Fintype N]
    (a : N → F) (B : Submodule F (N → F)) : ℕ :=
  ⨅ b : B, hammingDist a (b : N → F)

/-- The **filling constant** `µ(u, n, d) = (un · (n/d)^u)^η` of Proposition 3.3 (p. 20), for the
exponent `η`. -/
noncomputable def fillingConst (η : ℝ) (u n d : ℕ) : ℝ :=
  ((u : ℝ) * n * ((n : ℝ) / d) ^ u) ^ η

/-- The conclusion of **Proposition 3.3** (local testability of tensor product codes, [Vid15],
p. 20) for the exponent `η`: for every finite field `F_q`, all `u, n, d ∈ ℕ` with `1 ≤ d ≤ n`, and
all full-rank parity-check matrices `H_i ∈ F_q^{(n−k_i)×n}` (`k_i ≤ n`) of `[n, k_i, d_i ≥ d]_q`
codes `C_i = ker(H_i)`, every `s ∈ im(H)` of the product-code parity-check matrix `H` has a preimage
`x ∈ F_q^N` with `|x| ≤ µ(u, n, d) · |s|`. -/
def HasFillingBound (η : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (u n d : ℕ) (k : Fin u → ℕ)
    (H : ∀ i, Matrix (Fin (n - k i)) (Fin n) F),
    1 ≤ d → d ≤ n → (∀ i, k i ≤ n) → (∀ i, (H i).rank = n - k i) →
    (∀ i, (d : ℕ∞) ≤ codeDistance (LinearMap.ker (H i).mulVecLin)) →
    ∀ s ∈ LinearMap.range (productParityCheck H).mulVecLin,
      ∃ x : (Fin u → Fin n) → F, (productParityCheck H) *ᵥ x = s ∧
        (hammingNorm x : ℝ) ≤ fillingConst η u n d * hammingNorm s

end AdvFTQC.AlphabetReduction
