import Mathlib
import Definitions.Def_UnboundedMinimaCG_ConvexGeometry
import Definitions.Def_UnboundedMinimaCG_ConvexDimension

set_option autoImplicit false

namespace UnboundedMinimaCG

/-!
# The ground set `E_r`, the orders (1)-(3), and `L_r`, `M_r`, `C_r`

Miah, *Maximal Sublattices of Convex Geometries with Unbounded Complement Minima*,
hexagon:2610.00541v1, Section 2, p. 2.

**Formalization Note.** Everything is indexed by `m = r - 2`, the number of points `y_1, …, y_m`. The paper
has `r ≥ 3`, that is `m ≥ 1`; the theorems carry this hypothesis.
-/

/-- The ground set `E_r = {a, u, v, d, f, y_1, …, y_m}`, with `m + 5 = r + 3` points.

**Formalization Note.** `y i` for `i : Fin m` is the paper's `y_{i+1}`. -/
inductive Ground (m : ℕ) : Type
  | a | u | v | d | f
  | y (i : Fin m)
  deriving DecidableEq, Fintype

namespace Ground

/-- `Y = {y_1, …, y_m}`. -/
def Y (m : ℕ) : Set (Ground m) := Set.range y

/-- Position in the order (1): `a < u < v < d < y_1 < ⋯ < y_m < f`. -/
def rank₁ {m : ℕ} : Ground m → ℕ
  | a => 0 | u => 1 | v => 2 | d => 3 | y i => 4 + i.val | f => 4 + m

/-- Position in the order (2): `f < v < y_1 < ⋯ < y_m < u < d < a`. -/
def rank₂ {m : ℕ} : Ground m → ℕ
  | f => 0 | v => 1 | y i => 2 + i.val | u => 2 + m | d => 3 + m | a => 4 + m

/-- Position in the order (3): `d < y_m < ⋯ < y_1 < u < v < a < f`. The `y`-points are reversed:
`y_m` has position `1` and `y_1` has position `m`. -/
def rank₃ {m : ℕ} : Ground m → ℕ
  | d => 0 | y i => m - i.val | u => 1 + m | v => 2 + m | a => 3 + m | f => 4 + m

theorem rank₁_injective {m : ℕ} : Function.Injective (rank₁ (m := m)) := by
  intro p q h
  cases p <;> cases q <;> simp only [rank₁, reduceCtorEq, y.injEq, Fin.ext_iff] at h ⊢ <;> omega

theorem rank₂_injective {m : ℕ} : Function.Injective (rank₂ (m := m)) := by
  intro p q h
  cases p <;> cases q <;> simp only [rank₂, reduceCtorEq, y.injEq, Fin.ext_iff] at h ⊢ <;> omega

theorem rank₃_injective {m : ℕ} : Function.Injective (rank₃ (m := m)) := by
  intro p q h
  cases p <;> cases q <;> simp only [rank₃, reduceCtorEq, y.injEq, Fin.ext_iff] at h ⊢ <;> omega

end Ground

/-- The three linear orders (1), (2), (3) on `E_r`, as `order m 0`, `order m 1`, `order m 2`:

* (1) `a < u < v < d < y_1 < ⋯ < y_m < f`,
* (2) `f < v < y_1 < ⋯ < y_m < u < d < a`,
* (3) `d < y_m < ⋯ < y_1 < u < v < a < f`.

**Formalization Note.** Each order compares positions in the displayed chain. -/
@[instance_reducible]
noncomputable def order (m : ℕ) : Fin 3 → LinearOrder (Ground m) :=
  ![LinearOrder.lift' Ground.rank₁ Ground.rank₁_injective,
    LinearOrder.lift' Ground.rank₂ Ground.rank₂_injective,
    LinearOrder.lift' Ground.rank₃ Ground.rank₃_injective]

/-- `L_r`: all intersections of initial segments of the orders (1)-(3), including empty and full initial
segments. -/
def L (m : ℕ) : Set (Set (Ground m)) := segmentIntersections (order m)

/-- The closure operator associated with `L_r` (Section 3.1, p. 2): its closed sets are the members of `L_r`,
and the closure of `S` is the intersection of the members of `L_r` that contain `S`.

**Formalization Note.** Only the closure of `L_r` under intersections is proved here. That this operator is a
convex geometry is part of Theorem 1. -/
noncomputable def closure (m : ℕ) : ClosureOperator (Set (Ground m)) :=
  ClosureOperator.ofCompletePred (fun X => X ∈ L m) (by
    intro F hF
    choose! I hI hX using hF
    refine ⟨fun i => ⋂ X ∈ F, I X i, fun i x hx z hz => ?_, ?_⟩
    · simp only [Set.mem_iInter] at hx ⊢
      exact fun X hXF => hI X hXF i x (hx X hXF) z hz
    · ext x
      simp only [Set.sInf_eq_sInter, Set.mem_sInter, Set.mem_iInter]
      constructor
      · intro h i X hXF
        have h' := h X hXF
        rw [hX X hXF] at h'
        exact Set.mem_iInter.1 h' i
      · intro h X hXF
        rw [hX X hXF]
        exact Set.mem_iInter.2 fun i => h i X hXF)

/-- `M_r = {∅, {a}, {f}} ∪ {X ∈ L_r : d ∈ X}`, display (4). -/
def M (m : ℕ) : Set (Set (Ground m)) :=
  {∅, {Ground.a}, {Ground.f}} ∪ {X | X ∈ L m ∧ Ground.d ∈ X}

/-- `C_r = L_r \ M_r`, display (4). -/
def C (m : ℕ) : Set (Set (Ground m)) := L m \ M m

end UnboundedMinimaCG
