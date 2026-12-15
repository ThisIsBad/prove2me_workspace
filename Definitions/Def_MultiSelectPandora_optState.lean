import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_Inst_mean
import Definitions.Def_MultiSelectPandora_insertTop

namespace MultiSelectPandora

/-- **`OPT(U, α, k̂)`, the Bellman value of the problem `P(U, α, k̂)`.** Beyhaghi–Han–Luqman manuscript, §2.2, p.6 (PDF p.7):
opening `i ∈ U` leads to `(U \ {i}, top_k(α ∪ {v_i}), k̂)`, claiming `i` closed leads to
`(U \ {i}, top_k(α ∪ {E[v_i]}), k̂ − 1)`, and stopping yields `Σ_j α_j`.

**Formalization Note.** The value counts the entries of `α`. `go` recurses on a fuel equal to `|U|`. The `max` over a finite
set is `Finset.fold max` with the stopping value as its base, so `U = ∅` gives `Σ_j α_j`. Opening charges `c_i`. -/
noncomputable def optState (I : Inst) {k : ℕ} (U : Finset (Fin I.n)) (α : Fin k → ℝ) (hatk : ℕ) : ℝ :=
  go U.card U α hatk
where
  /-- the recursion, with fuel `|U|` -/
  go : ℕ → Finset (Fin I.n) → (Fin k → ℝ) → ℕ → ℝ
    | 0, _, α, _ => ∑ j, α j
    | m + 1, U, α, hatk =>
      U.fold max (∑ j, α j) fun i =>
        let o := -I.c i + ∑ j, I.prob i j * go m (U.erase i) (insertTop α (I.val i j)) hatk
        if 1 ≤ hatk then max o (go m (U.erase i) (insertTop α (I.mean i)) (hatk - 1)) else o

end MultiSelectPandora
