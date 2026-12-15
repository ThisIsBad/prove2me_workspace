import Mathlib
import Definitions.Def_CalibratedCE_Forecast_IsDist
import Definitions.Def_DecodablePOMDP_POMDP

namespace DecodablePOMDP

open CalibratedCE.Forecast

/-- **Decoder family** (§3, p.6): `D h y s = D_h(s | y)`, with `D_h(· | y)` a probability vector
on `S` for every `h ∈ [2 : H]` and `y ∈ O`.

Dobson, Jog, Shiu (preprint, sha256 c1256cbe…3584b), §3, p.6: "for each observation channel
Kh ∈ R^{O×S}, there is an optimal decoder Dh ∈ R^{S×O}". -/
def IsDecoderFamily {S A O : Type} [Fintype S] (P : POMDP S A O) (D : ℕ → O → S → ℝ) : Prop :=
  ∀ h, 2 ≤ h → h ≤ P.H → ∀ y, IsDist (D h y)

/-- **Decoding success probability** `d_{h,s} := Σ_y K_h(y | s) D_h(s | y)` (A.2, p.14).

Dobson, Jog, Shiu (preprint, sha256 c1256cbe…3584b), App. A.2, p.14: "Recall that
dh,s := Σ_y Kh(y|s)Dh(s|y)". -/
def decodeProb {S A O : Type} [Fintype O] (P : POMDP S A O) (D : ℕ → O → S → ℝ) (h : ℕ) (s : S) :
    ℝ :=
  ∑ y, P.K h s y * D h y s

/-- **ρ-decoder family** (§3, p.6): a decoder family with `(D_h K_h)_{s,s} = d_{h,s} ≥ ρ` for every
state `s` and every `h ∈ [2 : H]`.

Dobson, Jog, Shiu (preprint, sha256 c1256cbe…3584b), §3, p.6: "(DhKh)s,s ≥ ρ uniformly for every
state s and time h".

**Formalization Note.** The decoders need not be optimal; every statement that uses this
predicate holds for any decoders with success probability at least `ρ`. -/
def IsRhoDecoderFamily {S A O : Type} [Fintype S] [Fintype O] (P : POMDP S A O)
    (D : ℕ → O → S → ℝ) (ρ : ℝ) : Prop :=
  IsDecoderFamily P D ∧ ∀ h, 2 ≤ h → h ≤ P.H → ∀ s, ρ ≤ decodeProb P D h s

/-- **Augmented POMDP** `P̂` (§3, p.7, (3)): same horizon, states, actions, initial law and
transitions as `P`; observation `Z_h = (Y_h, X̂_h) ∈ O × S` with channel
`J_h((y, ŝ) | s) := K_h(y | s) D_h(ŝ | y)`; reward `r_h(y)` for `z = (y, ŝ)`.

Dobson, Jog, Shiu (preprint, sha256 c1256cbe…3584b), §3, pp.6–7: "after we receive the observation
Yh = y, we pass it through the decoder and obtain X̂h ∼ Dh(·|y). We define the augmented observation
to be Zh := (Yh, X̂h) with observation alphabet Z := O × S. … Jh((y, ŝ)|s) := Kh(y|s)Dh(ŝ|y). (3)" and
p.8: "The reward for an observation Zh = (Yh, X̂h) is the same reward as in P̂, namely the original
reward associated with Yh". -/
def augmented {S A O : Type} (P : POMDP S A O) (D : ℕ → O → S → ℝ) : POMDP S A (O × S) where
  H := P.H
  μ₁ := P.μ₁
  T := P.T
  K h s z := P.K h s z.1 * D h z.1 z.2
  r h z := P.r h z.1

end DecodablePOMDP
