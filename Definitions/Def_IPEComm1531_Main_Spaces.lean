import Mathlib
import Definitions.Def_IPEComm1531_Main_Basic
import Definitions.Def_PPSLattice_PolyTimeOn

set_option autoImplicit false

namespace IPEComm1531.Main

open QAlgorithms.Complexity

/-- Raw data: for each level `j` and index `b`, an ordered list of `size j b` functions
`[2 r_j] → F_q`. No property is built in; correctness and effectivity are separate predicates. -/
structure Spaces where
  size : ℕ → ℕ → ℕ
  row : (j b : ℕ) → Fin (size j b) → (Fin (2 * radius j) → F)

/-- `V_b`: the `F_q`-span of the listed functions. -/
noncomputable def Spaces.space (S : Spaces) (j b : ℕ) :
    Submodule F (Fin (2 * radius j) → F) :=
  Submodule.span F (Set.range (S.row j b))

/-- The index range `δ r ≤ b ≤ 2 r` of Theorem 3.2. -/
def InRange (j b : ℕ) : Prop := slack j ≤ b ∧ b ≤ 2 * radius j

open Classical in
/-- The conclusions of Theorem 3.2 (p.8) at every level `j`: the listed functions are a basis of
`V_b`, `b + 1 − δr/2 ≤ dim V_b ≤ b + 1`, nesting, product closure for `b + c ≤ 2r`, and at most
`b` roots for nonzero `f ∈ V_b`. -/
noncomputable def Spaces.Good (S : Spaces) : Prop :=
  (∀ j b, InRange j b → LinearIndependent F (S.row j b) ∧
    (b : ℝ) + 1 - (slack j : ℝ) / 2 ≤ S.size j b ∧ S.size j b ≤ b + 1) ∧
  (∀ j b c, InRange j b → InRange j c → b ≤ c → S.space j b ≤ S.space j c) ∧
  (∀ j b c, InRange j b → InRange j c → b + c ≤ 2 * radius j →
    ∀ f ∈ S.space j b, ∀ g ∈ S.space j c, f * g ∈ S.space j (b + c)) ∧
  (∀ j b, InRange j b → ∀ f ∈ S.space j b, f ≠ 0 →
    (Finset.univ.filter fun i => f i = 0).card ≤ b)

/-- Code of the basis of `V_b`: its size in unary, then the values `f_a(i)` row by row
(`a` the basis index, `i ∈ [2r]`), each as 24 coefficient bits. -/
noncomputable def Spaces.encodedBasis (S : Spaces) (j b : ℕ) : Str :=
  encNat (S.size j b) ++
    (List.finRange (S.size j b)).flatMap fun a =>
      (List.finRange (2 * radius j)).flatMap fun i => encodeField (S.row j b a i)

/-- Input code of a pair `(r_j, b)`: both numbers in unary, so polynomial time in the code
length is polynomial time in `r`. -/
def levelIndexCode (jb : {jb : ℕ × ℕ // InRange jb.1 jb.2}) : Str :=
  encNat (radius jb.1.1) ++ encNat jb.1.2

/-- "For each function space, we can compute a basis deterministically in poly(r) time"
(Theorem 3.2, p.8): one polynomial-time machine outputs the listed basis of every `V_b`. -/
def Spaces.Effective (S : Spaces) : Prop :=
  PPSLattice.PolyTimeOn levelIndexCode (fun jb => S.encodedBasis jb.1.1 jb.1.2)

/-- An assignment `x ↦ p_x` of a function `[2 r_j] → F_q` to every `x ∈ {0,1}^{r_j}`. -/
abbrev Prescribed := (j : ℕ) → Bits (radius j) → (Fin (2 * radius j) → F)

/-- The conclusions of Lemma 3.3 (p.8): `p_x ∈ V_{|x|+δr} \ {0}` and `p_x(i) = 0` for every
`i ∈ [r]` with `x(i) = 1`. -/
def PrescribedCorrect (S : Spaces) (p : Prescribed) : Prop :=
  ∀ j (x : Bits (radius j)), p j x ∈ S.space j (weight x + slack j) ∧ p j x ≠ 0 ∧
    ∀ i : Fin (radius j), x i = 1 → p j x (Fin.castLE (by omega) i) = 0

/-- Input code of `x ∈ {0,1}^{r_j}`: `r_j` in unary, then the bits of `x`. -/
def stringCode (a : Σ j : ℕ, Bits (radius j)) : Str := encNat (radius a.1) ++ bitList a.2

/-- Code of the value table `(p_x(1), …, p_x(2r))`, each value as 24 coefficient bits. -/
noncomputable def valueTable (p : Prescribed) (a : Σ j : ℕ, Bits (radius j)) : Str :=
  (List.finRange (2 * radius a.1)).flatMap fun i => encodeField (p a.1 a.2 i)

/-- "The construction and evaluation of `p_x` can be executed deterministically in poly(r) time"
(Lemma 3.3, p.8): one polynomial-time machine outputs all `2r` values of `p_x` from `x`. -/
def PrescribedEffective (p : Prescribed) : Prop :=
  PPSLattice.PolyTimeOn stringCode (valueTable p)

end IPEComm1531.Main
