import Mathlib

namespace MultiSelectPandora

/-- **The actions of the dynamic program.** Beyhaghi–Han–Luqman manuscript, Table 1, p.7 (PDF p.8): `a⁰_i` (open), `a¹_i`
(claim closed), and `end`. -/
inductive DPAct (n : ℕ) where
  /-- `a⁰_i`, open box `i` -/
  | openBox (i : Fin n)
  /-- `a¹_i`, claim box `i` closed -/
  | claim (i : Fin n)
  /-- `end`, which leaves the state unchanged -/
  | stop
  deriving DecidableEq

end MultiSelectPandora
