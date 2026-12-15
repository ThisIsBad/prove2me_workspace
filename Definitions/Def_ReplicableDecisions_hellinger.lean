import Mathlib
import Definitions.Def_FuchsVdGraaf_bhattacharyya

namespace ReplicableDecisions

/-- **Squared Hellinger distance, normalized.** Chen, *Replicable Decisions in Finite Experiments*,
STOC 2027 submission (sha256 52d181db…), §2 "Hellinger geometry", p.9 (PDF p.11):
`h²(P, Q) = 1 − BC(P, Q)`, where `BC(P, Q) = ∑_{z∈Z} √(P(z)Q(z))`.

**Formalization Note.** `BC` is the published `FuchsVdGraaf.bhattacharyya`. This is the
normalization with the factor `½`, with values in `[0, 1]` on probability vectors; the identity
`h² = ½‖√P − √Q‖₂²` is a proved sanity check. -/
noncomputable def hellingerSq {α : Type} [Fintype α] (P Q : α → ℝ) : ℝ :=
  1 - FuchsVdGraaf.bhattacharyya P Q

/-- **Hellinger distance** `h(P, Q)`, the square root of `hellingerSq`. Chen, STOC 2027 submission
(sha256 52d181db…), §2, p.9 (PDF p.11). -/
noncomputable def hellinger {α : Type} [Fintype α] (P Q : α → ℝ) : ℝ :=
  Real.sqrt (hellingerSq P Q)

/-- Symmetry of `h`, which the Hellinger graphs need. -/
theorem hellinger_comm {α : Type} [Fintype α] (P Q : α → ℝ) : hellinger P Q = hellinger Q P := by
  simp [hellinger, hellingerSq, FuchsVdGraaf.bhattacharyya, mul_comm]

/-- **Total variation distance**, `TV(P, Q) = ½ ∑_z |P(z) − Q(z)|`. Chen, STOC 2027 submission
(sha256 52d181db…), §2, p.9 (PDF p.11).

**Formalization Note.** The page uses TV with its usual normalization; its own identity
`1 − TV(P, Q) = ∑ min{P, Q}` (proof of Proposition 3.10, p.15) fixes the factor `½`. -/
noncomputable def tv {α : Type} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ a, |P a - Q a|

end ReplicableDecisions
