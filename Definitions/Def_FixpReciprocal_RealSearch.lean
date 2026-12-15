import Mathlib
import Definitions.Def_OnlineCRS_Combine_Sym

namespace FixpReciprocal

open OnlineCRS.Combine

/-- **A search problem with real-valued solution sets.** Instances, a binary encoding of each
instance as a word (injective, so that a machine cannot ignore the instance), the dimension of the
solution vectors of each instance, and the solution set `Sol_Π(I)`.

Shimizu, *FIXP-Completeness via Reciprocal Gates: Applications to Second-Price Auctions*, STOC 2027 submission (sha256 ffcad4a7…), §3, p.10 ("search problems with real-valued solution sets"; "Sol_Π(I)").

**Formalization Note.** Instances are typed: well-formedness is part of `Inst`, so polynomial-time
machines are constrained only on real instances and strings that are not instances get any output.
Nothing requires the solution set to be nonempty; the paper's classes are about total problems, and
`InFIXP` forces totality because a basic FIXP instance always has a fixed point. -/
structure RealSearch where
  /-- the instances -/
  Inst : Type
  /-- the encoding of an instance -/
  enc : Inst → List Sym
  /-- distinct instances have distinct encodings -/
  enc_injective : Function.Injective enc
  /-- the number of real coordinates of a solution of the instance -/
  dim : Inst → ℕ
  /-- the solution set of the instance -/
  Sol : (I : Inst) → Set (Fin (dim I) → ℝ)

/-- Coordinate `j` of a real vector, read through a natural-number index (`0` when out of range;
every statement that uses it bounds its indices). -/
noncomputable def lookup {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then x ⟨j, h⟩ else 0

end FixpReciprocal
