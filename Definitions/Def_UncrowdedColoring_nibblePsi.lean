import Mathlib
import Definitions.Def_UncrowdedColoring_trialLaw

open scoped Classical

namespace UncrowdedColoring

variable {V : Type*} {U : Finset V} {L : V → Finset ℕ}

/-- The kept colors `L′(v) := {c ∈ L(v) : c ∉ D(v), eq(v, c) = 1}` (Step (3), p.24). (Dhawan, Methuku,
Vo, manuscript sha256 2e7243ce…, Algorithm 4.1, p.24.) -/
noncomputable def keptColours (F : ℕ → Finset (Finset V)) (T : TrialSpace U L) (v : V) : Finset ℕ :=
  (L v).filter fun c =>
    ¬ IsDiscarded F (activeSet T.1.1) (colourRead T.1.2) v c ∧ eqRead T.2 v c

/-- The partial color assignment `ψ` of Step (4) (p.24): `ψ(v) := c_v` for every `v ∈ A` with
`c_v ∈ L′(v)`. -/
noncomputable def nibblePsi (F : ℕ → Finset (Finset V)) (T : TrialSpace U L) (v : V) : Option ℕ :=
  if v ∈ activeSet T.1.1 ∧ colourRead T.1.2 v ∈ keptColours F T v then
    some (colourRead T.1.2 v)
  else none

/-- `Ũ := U \ supp(ψ)` (Step (4), p.24). -/
noncomputable def uTilde (F : ℕ → Finset (Finset V)) (T : TrialSpace U L) : Finset V :=
  U.filter fun v => nibblePsi F T v = none

/-- The edges of `F′_c` (Step (5), p.24): for each `2 ≤ ℓ ≤ k`, the `ℓ`-subsets `e′` of `Ũ` with
`e′ ⊆ e ∈ E(F_c)`, `c ∈ ⋂_{v∈e′} L′(v)`, and `ψ(v) = c` for all `v ∈ e \ e′`. -/
noncomputable def fPrime (k : ℕ) (F : ℕ → Finset (Finset V)) (T : TrialSpace U L) (c : ℕ) :
    Finset (Finset V) :=
  (uTilde F T).powerset.filter fun e' =>
    (2 ≤ e'.card ∧ e'.card ≤ k) ∧
      ∃ e ∈ F c, e' ⊆ e ∧ (∀ v ∈ e', c ∈ keptColours F T v) ∧
        ∀ v ∈ e \ e', nibblePsi F T v = some c

/-- `L̃` is a **trimming** of `L′` on `Ũ` (Step (6), p.24), "removing max{|L′(v)| − q_{i+1}, 0} colors
from L′(v) arbitrarily": `L̃(v) ⊆ L′(v)` and `|L̃(v)| = min{|L′(v)|, ⌈q_{i+1}⌉}`.

**Formalization Note (correction).** The target size is `⌈q_{i+1}⌉`, matching the correction of (Q2)
in `SatisfiesP`. Statements quantify over every trimming, which is what "arbitrarily" asks. -/
def IsTrimming (Ũ : Finset V) (L' Lt : V → Finset ℕ) (q' : ℝ) : Prop :=
  ∀ v ∈ Ũ, Lt v ⊆ L' v ∧ (Lt v).card = min (L' v).card ⌈q'⌉₊

/-- The edges of `F̃_c` (Step (7), p.24): `e′ ∈ E(F′_c)` with `c ∈ ⋂_{v∈e′} L̃(v)`. -/
noncomputable def fTilde (k : ℕ) (F : ℕ → Finset (Finset V)) (T : TrialSpace U L)
    (Lt : V → Finset ℕ) (c : ℕ) : Finset (Finset V) :=
  (fPrime k F T c).filter fun e' => ∀ v ∈ e', c ∈ Lt v

end UncrowdedColoring
