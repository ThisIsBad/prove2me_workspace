import Mathlib
import Definitions.Def_QiOPoQ_IsObfCorrect
import Definitions.Def_QiOPoQ_IsQiOClassical
import Definitions.Def_QiOPoQ_IsDecider
import Definitions.Def_QiOPoQ_IsPadding
import Definitions.Def_QiOPoQ_IsAdmissibleRounds
import Definitions.Def_QiOPoQ_IsTwoMsgPoQ
import Definitions.Def_QiOPoQ_IsPubliclyVerifiable
import Definitions.Def_QiOPoQ_fig6Challenge
import Definitions.Def_QiOPoQ_fig6Prove
import Definitions.Def_QiOPoQ_fig6Verify
set_option autoImplicit false
open QAlgorithms.Complexity

namespace QiOPoQ

/-- **Proof of Theorem 4.7: completeness.** Gheorghiu, Gupte, Havlíček, Liu, *Verifiable Quantum Advantage and Computation via Quantum Circuit Obfuscation*, arXiv:2609.40289 (sha256 fe2f9210…), proof of Theorem 4.7, p.20: "Completeness
holds by the correctness of the qiO scheme."

For an obfuscator `Obf` for C_BQP (Definition 3.1, correctness only), any padding `C_{b,λ}`
(for any circuits `V_λ`), any function `f`, any admissible number of repetitions `t` and any
adequate coin polynomial `ℓ`, the honest quantum prover of Figure 6 is accepted with probability
at least `1 − μ(λ)` for a negligible `μ` (completeness of Definition 3.3).

**Formalization Note.** Only correctness of the obfuscator and `t ≤ poly(λ)` are used; neither
qiO security, nor the hardness of `L`, nor one-wayness of `f` enters completeness. -/
theorem theorem_4_7_completeness (G : GateSet) (Obf : UPPT) (hcorr : IsObfCorrect G Obf)
    (V : ℕ → Circ G) (Cb : Bool → ℕ → Circ G) (hCb : IsPadding V Cb) (f : Str → Str)
    (t : ℕ → ℕ) (ht : IsAdmissibleRounds t) (ℓ : Polynomial ℕ) (hℓ : AdequateCoins Obf Cb t ℓ) :
    PoQComplete G ℓ (fig6Challenge Obf Cb f t) (fig6Prove t) (fig6Verify f t) := by sorry

end QiOPoQ

