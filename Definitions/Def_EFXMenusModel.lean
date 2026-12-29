import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace EFXMenus
abbrev Bundle (m : ℕ) := Finset (Fin m)
abbrev Allocation (m : ℕ) := Fin 4 → Bundle m
abbrev Row (m : ℕ) := Fin m → ℝ
abbrev Profile (m : ℕ) := Fin 3 → Row m
variable {m : ℕ}
def Partition (A : Allocation m) : Prop :=
  (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ∀ g : Fin m, ∃ i, g ∈ A i
def Add (w : Row m) (B : Bundle m) : ℝ := ∑ g ∈ B, w g
def Test (A : Allocation m) (i : Fin 4) (v : Bundle m → ℝ) : Prop :=
  ∀ j, ∀ g ∈ A j, v ((A j).erase g) ≤ v (A i)
def Works (A : Allocation m) (w : Profile m) (u : Bundle m → ℝ) : Prop :=
  Partition A ∧ (∀ i : Fin 3, Test A i.castSucc (Add (w i))) ∧ Test A 3 u
def Bi (w : Row m) : Prop := ∃ a b : ℝ, ∀ g, w g = a ∨ w g = b
def Closed (S : Finset (Allocation m)) : Prop :=
  S.Nonempty ∧ ∀ A ∈ S, ∀ i : Fin 3, ∀ g ∈ A i.castSucc,
    ∃ B ∈ S, (A i.castSucc).erase g ⊆ B 3
def Generated (R : Finset (Row m)) (w : Row m) : Prop :=
  ∃ c : Row m → ℝ, (∀ r ∈ R, 0 ≤ c r) ∧ ∀ g, w g = ∑ r ∈ R, c r * r g
def Root (p : Fin 1024 × Fin 1024) (w : Profile 10) : Prop :=
  (∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
    (∀ g, w 0 g = if p.1.val.testBit g.val then 1 else a) ∧
    (∀ g, w 1 g = if p.2.val.testBit g.val then 1 else b)) ∧
  Antitone (w 2) ∧ ∀ g, 0 ≤ w 2 g
def Uniform (p : Fin 1024 × Fin 1024) : Prop :=
  ∀ u : Bundle 10 → ℝ, Monotone u → ∃ A, ∀ w, Root p w → Works A w u
def Box (w : Profile 10) : Prop :=
  ∀ i g,
    let l : ℝ := if i.val = (if g.val < 5 then 0 else if g.val < 9 then 1 else 2) then 1000 else 10
    l ≤ w i g ∧ w i g ≤ l + 1
end EFXMenus
