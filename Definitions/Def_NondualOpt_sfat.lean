import Mathlib
import Definitions.Def_NondualOpt_Tree
import Definitions.Def_NondualOpt_histPrefix

namespace NondualOpt

/-- The sequential fat-shattering dimension `sfat_α(G)` of a class `G ⊆ ℝ^Z`: the largest depth `n`
of a predictable tree `z` over `Z` that is sequentially `α`-shattered by `G`, i.e. there is a real
predictable tree `s` such that for every sign path `ε ∈ {±1}^n` some `h_ε ∈ G` satisfies
`ε_t (h_ε(z_t(ε_{<t})) − s_t(ε_{<t})) ≥ α/2` for all `t`.
Bullins–Guzmán–Martínez-Rubio–Molina, arXiv:2609.20687, Definition 1, p.8.

**Formalization Note.** Valued in `ℕ∞`: `⊤` when arbitrarily deep trees are shattered, `0` when
`G` is empty (no depth qualifies). Signs are `Bool` with `true ↦ +1`. The margin is `α/2`, as on
the page; the paper takes `α > 0`, and every statement using `sfat` assumes it. -/
noncomputable def sfat {Z : Type*} (G : Set (Z → ℝ)) (α : ℝ) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ z : Tree Z n, ∃ s : Tree ℝ n, ∀ ε : Fin n → Bool, ∃ h ∈ G, ∀ t : Fin n,
      α / 2 ≤ (if ε t then (1 : ℝ) else -1) *
        (h (z t (histPrefix ε t)) - s t (histPrefix ε t))), (n : ℕ∞)

end NondualOpt
