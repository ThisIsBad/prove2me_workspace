import Mathlib
import Definitions.Def_CriticalEdges_BlockConstruction

namespace CriticalEdges

/-!
# The ℓ-part construction of Section 2

Pongrácz, *Critical edges in labelled complete graphs*, hexagon:2611.00254v1, equations (3) and (4) and the finite sizes in the proof of Theorem 2.1, p. 6.

**Formalization Note.** Here `m = ℓ - 1` satellites and one reservoir are indexed by `Option (Fin m)`:
`some i` is the satellite `A_{i+1}` (Lean indices start at `0`) and `none` is the reservoir `R`.
-/

/-- The labels (4): `λ(A_i, A_j) = max {1, min(i, j) - 1}` (including `i = j`), `λ(A_i, R) = i` and
`λ(R, R) = m + 1`, with values in `{1, …, m + 1}`. The paper's index of `some i` is `i + 1`. -/
def layeredLabels (m : ℕ) : LabelMatrix (Option (Fin m)) (m + 1) where
  entry
    | some i, some j => ⟨max 1 (min (i.val + 1) (j.val + 1) - 1), by
        have := i.isLt; have := j.isLt; omega⟩
    | some i, none => ⟨i.val + 1, by have := i.isLt; omega⟩
    | none, some j => ⟨j.val + 1, by have := j.isLt; omega⟩
    | none, none => ⟨m + 1, by omega⟩
  symm := by
    rintro (_ | i) (_ | j)
    · rfl
    · rfl
    · rfl
    · exact Subtype.ext (by simp only [min_comm])

/-- The proportions (3): `a_1 = 1/(4m)`, `a_i = 1/(2m)` for `2 ≤ i ≤ m`, `r = (2m+1)/(4m)`. -/
noncomputable def layeredProportions (m : ℕ) : Option (Fin m) → ℝ
  | some i => if i.val = 0 then 1 / (4 * (m : ℝ)) else 1 / (2 * (m : ℝ))
  | none => (2 * (m : ℝ) + 1) / (4 * (m : ℝ))

/-- The part sizes of the finite version (p. 6): `|A_1| = q`, `|A_i| = 2q` for `2 ≤ i ≤ m`,
`|R| = (2m+1)q`; there are `4mq` vertices when `m ≥ 1`. -/
def layeredSizes (m q : ℕ) : Option (Fin m) → ℕ
  | some i => if i.val = 0 then q else 2 * q
  | none => (2 * m + 1) * q

end CriticalEdges
