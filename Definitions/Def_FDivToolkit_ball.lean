import Definitions.Def_FDivToolkit_fDiv
import Definitions.Def_FDivToolkit_Fh

namespace FDivToolkit

/-- The feasible set of the worst-case problem (4), Kruse, Schneider & Schweizer, SSRN 3680475
(Aug 25, 2020), §2.2, p.7: the densities `g` of all distributions η with `D_F(η|ν) ≤ κ`.

**Formalization Note.** Absolute continuity is forced by `fDiv`, which is `⊤` otherwise. No
integrability of `x g(x)` is imposed: that integrability is a conclusion of Proposition 1, so
heavy-tailed members would not be silently dropped. -/
def ball (H f : ℝ → ℝ) (κ : ℝ) : Set (ℝ → ℝ) :=
  {g | IsDensity g ∧ fDiv (Fbar H) f g ≤ ENNReal.ofReal κ}

/-- The set of expected values `E_η[X] = ∫_𝓢 x g(x) dx` over the ball, whose supremum is the worst
case `W(ν, F, κ)` of display (4), Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), §2.2,
p.7.

**Formalization Note.** The worst case is never written as a real `sSup`, which would be `0` for an
unbounded set. Statements use `BddAbove` and `IsGreatest` of this set, together with integrability
of every member. -/
noncomputable def meanSet (H f : ℝ → ℝ) (κ : ℝ) : Set ℝ :=
  (fun g : ℝ → ℝ => ∫ x, x * g x) '' ball H f κ

end FDivToolkit
