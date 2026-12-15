import Mathlib

namespace MultiSelectPandora

/-- **An instance of k-PNOI** (the boxes and their laws).
Beyhaghi–Han–Luqman, manuscript (STOC 2027 submission), §2.1, p.5 (PDF p.6): `n` boxes, box `i` has inspection
cost `c i` and a prize with an explicitly given finite-support law.

**Formalization Note.** Box `i` has `s i` support positions; position `j` carries the value `val i j` and the
probability `prob i j`. Independence across boxes is built into the expectations (`utility`, `expect`). The data are
raw numbers with no proofs inside; the constraints of the page are `Inst.Valid`. -/
structure Inst where
  /-- number of boxes -/
  n : ℕ
  /-- inspection costs -/
  c : Fin n → ℝ
  /-- support sizes -/
  s : Fin n → ℕ
  /-- value at each support position -/
  val : (i : Fin n) → Fin (s i) → ℝ
  /-- probability of each support position -/
  prob : (i : Fin n) → Fin (s i) → ℝ

end MultiSelectPandora
