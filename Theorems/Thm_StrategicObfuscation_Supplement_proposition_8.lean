import Mathlib
import Definitions.Def_StrategicObfuscation_IsDetection
import Definitions.Def_StrategicObfuscation_IsEffort
import Definitions.Def_StrategicObfuscation_IsEquilibrium
import Definitions.Def_StrategicObfuscation_Supplement_IsCommitmentOptimal

open Set

namespace StrategicObfuscation.Supplement

/-- **Proposition 8: commitment lowers the funding probability (corrected: uniqueness in part (1)
for `pV < c`, `σ < 1`, or for `e(α, σ) > 0` on `(0, 1]`; part (2) for `σ < 1`).**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Online Appendix C, Proposition 8, pp.viii–ix (PDF pp.39–40).

Let `0 < c < V`, `g > 0`, `0 ≤ p ≤ 1`, `π` a detection probability, `E` an effort selection and
`σ ∈ [0, 1]`. Write `α∗_C` for any maximizer of (20) and `ᾱ` for the funding probability of any
equilibrium `(e, ᾱ, Q)` without commitment (Definition 1).
1. If `pV ≤ c`: `0` maximizes (20) and `(0, 0, p)` is an equilibrium without commitment. If moreover
   `pV < c` and `σ < 1`, or `e(α, σ) > 0` for every `α ∈ (0, 1]`: every maximizer is `α∗_C = 0` and
   every equilibrium has `ᾱ = 0`.
2. If `pV > c` and `σ < 1`: `ᾱ < 1` implies `α∗_C < ᾱ`.
3. If `pV > c` and `ᾱ = 1`: `α∗_C ≤ ᾱ`.

**Formalization Note** "The equilibrium probability without commitment" is not unique in general,
so every equilibrium probability is covered; footnote 15 identifies the appendix's
`ᾱ = max{α ∈ [0,1] : p(1 − π(σ,0))(V − c) ≥ (1 − p)(1 − π(σ, e(α,σ)))c}` with the `α∗` of (4), and
that maximum is one of them. The printed part (1) claims `α∗_C = 0` for `pV ≤ c`: at `pV = c` every `α`
with `e(α, σ) = 0` maximizes (20) (the bracket is `0` there and negative elsewhere) and gives an
equilibrium; at `σ = 1` the same holds for `pV < c` (`π(σ, e) = σe^{-e}`, `g = 2`: `e(α, 1) = 0` for
`α ≤ 1/2`). Both failures need some `α > 0` with `e(α, σ) = 0`; when `e(α, σ) > 0` on `(0, 1]` the
bracket is negative for `α > 0` and every equilibrium has `e = 0`, hence `ᾱ = 0`. What survives is
stated. Part (2) needs `σ < 1` (for `σ = 1` the bracket is `≤ 0` and `ᾱ` itself maximizes (20)); it
needs no continuity of `e(·, σ)`: `π(σ, e(α, σ))` is weakly decreasing in `α` for every selection, and
a best response at small `α > 0` cannot keep the bracket at `0`, so some `α < ᾱ` beats every
`α ≥ ᾱ`. -/
theorem proposition_8 {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (p * V ≤ c →
      IsCommitmentOptimal π V c p E σ 0 ∧ IsEquilibrium π V c p E σ 0 0 p) ∧
    ((p * V < c ∧ σ < 1) ∨ (p * V ≤ c ∧ ∀ a ∈ Ioc (0 : ℝ) 1, 0 < E a σ) →
      (∀ αC : ℝ, IsCommitmentOptimal π V c p E σ αC → αC = 0) ∧
      (∀ e αbar Q : ℝ, IsEquilibrium π V c p E σ e αbar Q → αbar = 0)) ∧
    (c < p * V → σ < 1 →
      ∀ e αbar Q : ℝ, IsEquilibrium π V c p E σ e αbar Q → αbar < 1 →
      ∀ αC : ℝ, IsCommitmentOptimal π V c p E σ αC → αC < αbar) ∧
    (c < p * V →
      ∀ e αbar Q : ℝ, IsEquilibrium π V c p E σ e αbar Q → αbar = 1 →
      ∀ αC : ℝ, IsCommitmentOptimal π V c p E σ αC → αC ≤ αbar) := by sorry

end StrategicObfuscation.Supplement

