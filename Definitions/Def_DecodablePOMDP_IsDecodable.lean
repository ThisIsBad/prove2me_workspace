import Mathlib
import Definitions.Def_CalibratedCE_Forecast_IsDist
import Definitions.Def_DecodablePOMDP_POMDP

namespace DecodablePOMDP

open CalibratedCE.Forecast

/-- **ρ-decodable channel** (Definition 3, p.4). For `ρ ∈ (0, 1]`, a channel `K` from `S` to `O`
(`Kc s y = K(y | s)`) is ρ-decodable if there is a decoder channel `D` from `O` to `S`
(`D y s = D(s | y)`, each `D(· | y)` a probability vector) with
`Σ_y K(y | s) D(s | y) ≥ ρ` for every `s ∈ S`.

Dobson, Jog, Shiu, *Quasipolynomial-Time Planning for Decodable POMDPs* (preprint, sha256
c1256cbe…3584b), Definition 3, p.4: "Let ρ ∈ (0, 1]. … We say that K is ρ-decodable if there exists
a decoder channel D from the observation space O to the state space S such that the cascaded
channel DK from S to S satisfies (DK)(s,s) ≥ ρ for every s ∈ S. Equivalently,
Σ_{y∈O} K(y|s)D(s|y) ≥ ρ for all s ∈ S."

**Formalization Note.** The standing range `ρ ∈ (0, 1]` is part of the predicate; the decoder is
any real stochastic matrix. -/
def ChannelDecodable {S O : Type} [Fintype S] [Fintype O] (Kc : S → O → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ ∃ D : O → S → ℝ, (∀ y, IsDist (D y)) ∧ ∀ s, ρ ≤ ∑ y, Kc s y * D y s

/-- **ρ-decodable POMDP** (Definition 3, p.4): "A POMDP is said to be ρ-decodable if all its
observation channels are ρ-decodable", i.e. `K_h` is ρ-decodable for every `h ∈ [2 : H]`.

Dobson, Jog, Shiu (preprint, sha256 c1256cbe…3584b), Definition 3, p.4.

**Formalization Note.** `ρ ∈ (0, 1]` is required even when `H = 1` (no channels). -/
def IsDecodable {S A O : Type} [Fintype S] [Fintype O] (P : POMDP S A O) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ ∀ h, 2 ≤ h → h ≤ P.H → ChannelDecodable (P.K h) ρ

end DecodablePOMDP
