import Mathlib
import Definitions.Def_QAlgorithms_Defs_Channel

set_option autoImplicit false

namespace QiOPoQ

open QAlgorithms

/-- The one-qubit matrix `X^b` (`X^0 = I`, `X^1 = X`). -/
def xPow (b : Bool) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y y' => if y 0 = (y' 0 ^^ b) then 1 else 0

/-- The channel `X^b(·) : ρ ↦ X^b ρ X^b` on one qubit (p.13, the class C_BQP; p.18, "the channels
I(·) and X(·)"). -/
def bitFlip (b : Bool) : Superop (Fin 1 → Bool) (Fin 1 → Bool) :=
  fun ρ => xPow b * ρ * (xPow b).conjTranspose

end QiOPoQ
