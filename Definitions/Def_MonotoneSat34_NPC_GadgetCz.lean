import Definitions.Def_CookLevin_Satisfiability

set_option autoImplicit false

namespace MonotoneSat34.NPC

/-! The 21 variables of the gadget `C_z`, numbered in order of first appearance in its
clause list: u w z v g h i m n a b r f d e p q c j k ℓ ↦ 0, 1, …, 20. -/
namespace CzVar
def u : Nat := 0
def w : Nat := 1
def z : Nat := 2
def v : Nat := 3
def g : Nat := 4
def h : Nat := 5
def i : Nat := 6
def m : Nat := 7
def n : Nat := 8
def a : Nat := 9
def b : Nat := 10
def r : Nat := 11
def f : Nat := 12
def d : Nat := 13
def e : Nat := 14
def p : Nat := 15
def q : Nat := 16
def c : Nat := 17
def j : Nat := 18
def k : Nat := 19
def ℓ : Nat := 20
end CzVar

open CookLevin.Literal in
/-- The 25 clauses of `C_z`, in the printed order 1–25 (`Pos x` is `x`, `Neg x` is `x̄`). -/
def gadgetCz : CookLevin.Formula :=
  [ [Pos CzVar.u, Pos CzVar.w, Pos CzVar.z],   -- 1
    [Pos CzVar.u, Pos CzVar.v, Pos CzVar.z],   -- 2
    [Neg CzVar.w, Neg CzVar.v, Neg CzVar.g],   -- 3
    [Neg CzVar.w, Neg CzVar.v, Neg CzVar.h],   -- 4
    [Neg CzVar.w, Neg CzVar.v, Neg CzVar.i],   -- 5
    [Pos CzVar.g, Pos CzVar.h, Pos CzVar.i],   -- 6
    [Neg CzVar.m, Neg CzVar.n, Neg CzVar.g],   -- 7
    [Neg CzVar.m, Neg CzVar.n, Neg CzVar.h],   -- 8
    [Neg CzVar.m, Neg CzVar.n, Neg CzVar.i],   -- 9
    [Pos CzVar.m, Pos CzVar.a, Pos CzVar.b],   -- 10
    [Pos CzVar.n, Pos CzVar.a, Pos CzVar.b],   -- 11
    [Neg CzVar.u, Neg CzVar.a, Neg CzVar.r],   -- 12
    [Neg CzVar.u, Neg CzVar.b, Neg CzVar.r],   -- 13
    [Pos CzVar.r, Pos CzVar.z, Pos CzVar.f],   -- 14
    [Neg CzVar.d, Neg CzVar.e, Neg CzVar.a],   -- 15
    [Neg CzVar.d, Neg CzVar.e, Neg CzVar.b],   -- 16
    [Pos CzVar.p, Pos CzVar.q, Pos CzVar.d],   -- 17
    [Pos CzVar.p, Pos CzVar.q, Pos CzVar.e],   -- 18
    [Neg CzVar.f, Neg CzVar.p, Neg CzVar.c],   -- 19
    [Neg CzVar.f, Neg CzVar.q, Neg CzVar.c],   -- 20
    [Pos CzVar.r, Pos CzVar.c, Pos CzVar.j],   -- 21
    [Neg CzVar.j, Neg CzVar.p, Neg CzVar.k],   -- 22
    [Neg CzVar.j, Neg CzVar.q, Neg CzVar.k],   -- 23
    [Pos CzVar.k, Pos CzVar.c, Pos CzVar.ℓ],   -- 24
    [Neg CzVar.ℓ, Neg CzVar.j, Neg CzVar.f] ]  -- 25

/-- Negate every literal of a formula (`x ↦ x̄`, `x̄ ↦ x`). -/
def negateFormula (φ : CookLevin.Formula) : CookLevin.Formula :=
  φ.map fun c => c.map CookLevin.Literal.negate

end MonotoneSat34.NPC
