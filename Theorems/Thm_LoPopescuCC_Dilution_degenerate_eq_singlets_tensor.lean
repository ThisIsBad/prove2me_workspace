import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_LoPopescuCC_Dilution_singletPow
import Definitions.Def_LoPopescuCC_Dilution_schmidtRank
import Definitions.Def_LoPopescuCC_Dilution_IsSchmidtDegenerate
import Definitions.Def_LoPopescuCC_Dilution_pairTensor
import Definitions.Def_LoPopescuCC_Dilution_bilocal

open scoped Matrix

namespace LoPopescuCC.Dilution

/-- **Degenerate Schmidt coefficients factor off singlets** (Lo, Popescu,
arXiv:quant-ph/9902045v2, Eq. (8), proof of the Lemma, p. 4). If the multiplicities of the Schmidt
coefficients of `v` are divisible by `2^r`, then up to local isometries `v = Φ^r ⊗ Γ`, where the
Schmidt rank of `Γ` is that of `v` divided by `2^r`. `L` is any size for the residual system with
`SchmidtRank v ≤ 2^r L ≤ min(|a|, |b|)`.

**Formalization Note** The paper's setting (each system `2^n`-dimensional, `Π` normalized, `r ≤ n`)
is the instance `a = b = Qubits n`, `L = 2^{n−r}`. There the isometries are square, hence unitary,
and `Γ` has at most `2^{n−r}` Schmidt terms. The proof of the Theorem (p. 5) applies Eq. (8) to the
unnormalized `u₁` in general dimensions, which is why `v` and the dimensions are arbitrary. -/
theorem degenerate_eq_singlets_tensor {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (r L : ℕ) (v : EuclideanSpace ℂ (a × b)) (hdeg : IsSchmidtDegenerate (2 ^ r) v) (hrank : schmidtRank v ≤ 2 ^ r * L) (hLa : 2 ^ r * L ≤ Fintype.card a) (hLb : 2 ^ r * L ≤ Fintype.card b) : ∃ (VA : Matrix a (QAlgorithms.Qubits r × Fin L) ℂ) (VB : Matrix b (QAlgorithms.Qubits r × Fin L) ℂ) (Γ : EuclideanSpace ℂ (Fin L × Fin L)), VAᴴ * VA = 1 ∧ VBᴴ * VB = 1 ∧ v = bilocal VA VB (pairTensor (singletPow r) Γ) ∧ 2 ^ r * schmidtRank Γ = schmidtRank v := by sorry

end LoPopescuCC.Dilution

