import Mathlib
import Definitions.Def_SmallSecretLWE_Classical_Kikuchi

namespace SmallSecretLWE.Classical

/-- Lemma 4.6. Let `A ∈ Z_q^{m×n}` have exactly `k` nonzero entries per row and
`⌈k/2⌉ ≤ l ≤ n`. For every integer `T ≥ 1`, `0 ≤ R < q/2` and `δ ∈ (0, 1/2)`, Algorithm 1
returns, except with probability at most `δ`, a walk `W = W_i^rev ∘ W_j = (u_0, …, u_{2T})` such
that `W_i`, `W_j` are good length-`T` walks from a common starting vertex and
`‖u_{2T} − u_0‖_1 ≤ R`. -/
theorem lemma_4_6 {m n q : ℕ} [NeZero q] (k l : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod q))
    (hA : HasKSparseRows k A) (hl₁ : (k + 1) / 2 ≤ l) (hl₂ : l ≤ n) (T : ℕ) (hT : 1 ≤ T)
    (R : ℝ) (hR₀ : 0 ≤ R) (hRq : R < (q : ℝ) / 2) (δ : ℝ) (hδ₀ : 0 < δ) (hδ : δ < 1 / 2) :
    1 - δ ≤ alg1ReturnProb A l T R δ (fun x =>
      let G := kikuchi A l
      let u₀ := G.walkVtx x.1 x.2.1 (Fin.last T)
      G.IsWalk x.1 x.2.1 ∧ G.IsWalk x.1 x.2.2 ∧ G.IsGood x.1 x.2.1 ∧ G.IsGood x.1 x.2.2 ∧
        G.IsWalk u₀ (joinWalk x.2.1 x.2.2) ∧
        l1 ((G.walkVtx u₀ (joinWalk x.2.1 x.2.2) (Fin.last (T + T))).val - u₀.val) ≤ R) := by sorry

end SmallSecretLWE.Classical

