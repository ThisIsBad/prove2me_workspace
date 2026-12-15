import Mathlib
import Definitions.Def_SelfTestG5_Game
import Definitions.Def_SelfTestG5_Extraction
import Definitions.Def_SelfTestG5_Circuit

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Lemma B.2 (Conjugation of the label projections)** (arXiv:2609.24349v1, p. 19). In the
setting of Lemma B.1 (projective strategy, normalized `Ω`, `δ ≥ 0` with (B.1)), for every
`i ∈ {0, 1, 2, 3}`:
`‖(F Q_i F − Q_{i⊕1})Ω‖ ≤ 400δ`, `‖(G Q_i G − Q_{i⊕2})Ω‖ ≤ 400δ` (B.20) and
`‖(FG Q_i GF − Q_{i⊕3})Ω‖ ≤ 800δ` (B.21), where `F`, `G` are Bob's reflections (B.6), `i ⊕ 1`
and `i ⊕ 2` change the last and the first binary digit of `i`, and `i ⊕ 3 = (i ⊕ 1) ⊕ 2`. -/
theorem lemma_B_2 {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE]
    (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hloss : lossSum A B Ω ≤ δ ^ 2) :
    ∀ i : Fin 4,
      vnorm (bobOp (reflF B * labelQ B i.castSucc * reflF B - labelQ B (xor1 i).castSucc) *ᵥ Ω)
          ≤ 400 * δ ∧
      vnorm (bobOp (reflG B * labelQ B i.castSucc * reflG B - labelQ B (xor2 i).castSucc) *ᵥ Ω)
          ≤ 400 * δ ∧
      vnorm (bobOp (reflF B * reflG B * labelQ B i.castSucc * reflG B * reflF B -
          labelQ B (xor3 i).castSucc) *ᵥ Ω) ≤ 800 * δ := by sorry

end SelfTestG5

