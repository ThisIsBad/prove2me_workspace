import Mathlib
import Definitions.Def_DecodablePOMDP_Killed

namespace DecodablePOMDP

open CalibratedCE.Forecast

/-- **Lemma 8 — values are `H`-Lipschitz in the belief.** Let `P` be a valid POMDP, `ρ ∈ (0, 1]`,
`D_h` decoders with `d_{h,s} ≥ ρ`, `L ≥ 1`, and `h ≥ 1` a stage. For every randomised policy `π`
of `P̃(L)` (acting from stage `h`) and all beliefs `β, β′` on the killed states,
`|V^π_h(β) − V^π_h(β′)| ≤ H ‖β − β′‖₁`, and the same holds for the optimal value `V*_h`.

Dobson, Jog, Shiu (preprint, sha256 c1256cbe…3584b), Lemma 8, p.18: "Let h be a stage and π be a
policy, and let β, β′ be two beliefs over the augmented hidden states. Then
|V^π_h(β) − V^π_h(β′)| ≤ H∥β − β′∥1. (15) The same Lipschitz condition holds for the optimal value
V∗_h."

**Formalization Note.** `V^π_h(β)` is the expected reward from time `h + 1` to `H` in `P̃(L)` from
hidden law `β` at stage `h`; beliefs are probability vectors on `(S × Q) ∪ {∂}`. -/
theorem lemma_8 {S A O : Type} [Fintype S] [Fintype A] [Fintype O] [DecidableEq S]
    (P : POMDP S A O) (D : ℕ → O → S → ℝ) (ρ : ℝ) (L : ℕ) (hP : P.IsValid)
    (hD : IsRhoDecoderFamily P D ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L)
    (h : ℕ) (hh1 : 1 ≤ h) (β β' : Option (S × Option (Fin L)) → ℝ) (hβ : IsDist β)
    (hβ' : IsDist β') :
    (∀ π : PolicyFn A (Option (O × S)), IsRandPolicy π →
      |valueFrom (killed P D ρ L) h β π - valueFrom (killed P D ρ L) h β' π| ≤
        (P.H : ℝ) * ∑ ξ, |β ξ - β' ξ|) ∧
    |optValueFrom (killed P D ρ L) h β - optValueFrom (killed P D ρ L) h β'| ≤
        (P.H : ℝ) * ∑ ξ, |β ξ - β' ξ| := by sorry

end DecodablePOMDP

