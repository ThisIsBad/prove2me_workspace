import Mathlib

namespace BBPSSW.Distill

/-- **The three rotation axes `x`, `y`, `z`.**
Bennett, Brassard, Popescu, Schumacher, Smolin, Wootters, *Purification of Noisy Entanglement
and Faithful Teleportation via Noisy Channels*, arXiv:quant-ph/9511027v2, p. 2 (unnumbered bullets: "rotations by π radians about the x, y, or z axis",
"Bilateral π/2 rotations Bx, By, and Bz … about the x, y, or z axis respectively").

A label for the coordinate axis of a spin rotation; it indexes the Pauli matrices and the
bilateral π/2 rotations. -/
inductive Axis
  | x
  | y
  | z
  deriving DecidableEq

instance : Fintype Axis where
  elems := {.x, .y, .z}
  complete := fun a => by cases a <;> decide

end BBPSSW.Distill
