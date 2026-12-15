import Mathlib
import Definitions.Def_FatkhullinPolyak_Discrete_Matrix

namespace UncoupledDyn.Continuum

/-!
Hart and Mas-Colell (2003), *Uncoupled Dynamics Do Not Lead to Nash Equilibrium*, §I (pp. 1830–1831),
§II (pp. 1831–1832) and the Appendix (p. 1835).

Conventions:
* the plane `ℝ²` is modelled as `ℂ` (`z₁ = z.re`, `z₂ = z.im`, `‖z‖` the Euclidean norm; rotation by
  the angle `θ` counter-clockwise is multiplication by `exp (θ i)`);
* players are `Fin 2`, 0-based: the page's player `i` is index `i - 1`, and the page's "other player"
  `j = 3 - i` is `i + 1` in `Fin 2`;
* a state is `x : Fin 2 → ℂ` (`x 0` = the page's `x¹`, `x 1` = the page's `x²`); the domain of the
  dynamics is `X = D × D = Π Sⁱ`;
* a game is the pair of payoff functions `G i : (Fin 2 → ℂ) → ℝ`; only its values on `X` are part of
  the game;
* a dynamic is `F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ)`, read `ẋ = F(x; Γ)`; only its values at
  `x ∈ X` matter.
-/

/-- The unit disk `D = {z ∈ ℝ² : ‖z‖ ≤ 1}`, each player's strategy set. -/
def D : Set ℂ := Metric.closedBall 0 1

/-- The domain of the dynamics, `X = S¹ × S² = D × D`. -/
def X : Set (Fin 2 → ℂ) := Set.univ.pi (fun _ => D)

/-- A game `Γ = (u¹, u²)`: `G i x` is player `i`'s payoff at the strategy profile `x`. -/
abbrev Game : Type := Fin 2 → (Fin 2 → ℂ) → ℝ

/-- `x` is a (pure) Nash equilibrium of `G`: `x ∈ X` and no player gains by a unilateral deviation
within `D`. -/
def IsNash (G : Game) (x : Fin 2 → ℂ) : Prop :=
  x ∈ X ∧ ∀ i : Fin 2, ∀ z ∈ D, G i (Function.update x i z) ≤ G i x

/-- Footnote 7: `G` lies in the `ε`-neighborhood of `G0`, i.e. `|uⁱ(s) − u₀ⁱ(s)| < ε` for every
profile `s ∈ X` and every player `i`. -/
def IsNear (G G0 : Game) (ε : ℝ) : Prop :=
  ∀ i : Fin 2, ∀ x ∈ X, |G i x - G0 i x| < ε

/-- Uncoupled dynamic (2): for games in `U`, `Fⁱ` depends on the game only through `uⁱ`. If two games
of `U` give player `i` the same payoff function (on `X`), then at every `x ∈ X` the `i`-th component
of `F` is the same. -/
def Uncoupled (U : Set Game) (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ)) : Prop :=
  ∀ G ∈ U, ∀ G' ∈ U, ∀ i : Fin 2, (∀ s ∈ X, G i s = G' i s) → ∀ x ∈ X, F x G i = F x G' i

/-- `x : ℝ → (Fin 2 → ℂ)` is a solution of `ẋ = F(x; G)` for `t ≥ 0`: it stays in `X` and its
(right) derivative at every `t ≥ 0` is `F (x t) G`. -/
def IsSolution (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ)) (G : Game) (x : ℝ → (Fin 2 → ℂ)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → x t ∈ X ∧ HasDerivWithinAt x (F (x t) G) (Set.Ici 0) t

/-- The standard basis of `ℂ ≅ ℝ²`: `e₁ = 1`, `e₂ = i`. -/
def basisVec : Fin 2 → ℂ := ![1, Complex.I]

/-- The coordinates of `z ∈ ℂ ≅ ℝ²`: `z₁ = re z`, `z₂ = im z`. -/
def coord : Fin 2 → ℂ → ℝ := ![Complex.re, Complex.im]

/-- The `4 × 4` real Jacobian matrix of `f : X → ℝ⁴` at `x`, the derivative being taken within `X`:
the entry at row `(i, k)` and column `(j, l)` is `∂fⁱ_k(x)/∂xʲ_l`. Rows and columns are indexed by
(player, coordinate). -/
noncomputable def jacOf (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (x : Fin 2 → ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => coord p.2 ((fderivWithin ℝ f X x) (Pi.single q.1 (basisVec q.2)) p.1)

/-- The `2 × 2` own-strategy block `(∂fⁱ_k(x)/∂xⁱ_l)_{k,l}` of `jacOf f x`. -/
noncomputable def ownJacOf (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (i : Fin 2) (x : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun k l => jacOf f x (i, k) (i, l)

/-- The Jacobian matrix `J` of `F( · ; G)` at `x`. -/
noncomputable def jac (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ)) (G : Game) (x : Fin 2 → ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  jacOf (fun y => F y G) x

/-- Lemma 2's matrix `Jⁱ = (∂Fⁱ_k(x; uⁱ)/∂xⁱ_l)_{k,l=1,2}` for the game `G`. -/
noncomputable def ownJac (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ)) (G : Game) (i : Fin 2)
    (x : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ownJacOf (fun y => F y G) i x

/-- The `4 × 4` block matrix `[J¹, −2J¹; −2J², J²]` of p. 1832, with rows and columns indexed by
(player, coordinate) in the same order as `jacOf`: the entry at row `(i, k)` and column `(j, l)` is
`Jⁱ_{kl}` if `j = i` and `−2 Jⁱ_{kl}` if `j ≠ i`. -/
def blockJ (J1 J2 : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => if q.1 = p.1 then ![J1, J2] p.1 p.2 q.2 else -2 * ![J1, J2] p.1 p.2 q.2

/-- Nash-convergent dynamic for `U` (p. 1831), together with the regularity the page always imposes:
for every game `G ∈ U` and every Nash equilibrium `xbar` of `G`,
`F(xbar; G) = 0`, `F( · ; G)` is `C¹` on `X`, the Jacobian of `F( · ; G)` at `xbar` has only
eigenvalues with negative real part, and every solution converges to `xbar`. -/
def NashConvergent (U : Set Game) (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ)) : Prop :=
  ∀ G ∈ U, ∀ xbar : Fin 2 → ℂ, IsNash G xbar →
    F xbar G = 0 ∧ ContDiffOn ℝ 1 (fun y => F y G) X ∧
    FatkhullinPolyak.Discrete.IsHurwitz
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (jac F G xbar)) ∧
    ∀ x : ℝ → (Fin 2 → ℂ), IsSolution F G x → Filter.Tendsto x Filter.atTop (nhds xbar)

/-- The family `𝒰₀` of §II: games with `uⁱ(xⁱ, xʲ) = −‖xⁱ − ξⁱ(xʲ)‖²` on `X`, where each
`ξⁱ : D → D` is continuous and the equation `ξⁱ(ξʲ(xⁱ)) = xⁱ` has a unique solution in `D`. -/
def U0 : Set Game :=
  {G | ∃ ξ : Fin 2 → ℂ → ℂ, (∀ i, ContinuousOn (ξ i) D ∧ Set.MapsTo (ξ i) D D) ∧
    (∀ i, ∃! z, z ∈ D ∧ ξ i (ξ (i + 1) z) = z) ∧
    ∀ i, ∀ x ∈ X, G i x = -‖x i - ξ i (x (i + 1))‖ ^ 2}

/-- The explicit `φ` of p. 1831: `φ(z) = 2z` for `‖z‖ ≤ 1/3`; on `‖z‖ = 1` a rotation by `π/4`;
affine in the radius on each ray between `‖z‖ = 1/3` and `‖z‖ = 1`. Writing `r = ‖z‖`, for
`1/3 < r` this is `((1 − r)/r) z + ((3r − 1)/(2r)) e^{iπ/4} z`. -/
noncomputable def phi (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 / 3 then 2 * z
  else (((1 - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z +
    (((3 * ‖z‖ - 1) / (2 * ‖z‖) : ℝ) : ℂ) * (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z)

/-- The game `Γ₀` of §II: `u₀ⁱ(xⁱ, xʲ) = −‖xⁱ − φ(xʲ)‖²`. -/
noncomputable def Gamma0 : Game := fun i x => -‖x i - phi (x (i + 1))‖ ^ 2

/-- Rotation of `w ∈ ℂ ≅ ℝ²` by the angle `θ` (counter-clockwise). -/
noncomputable def rot (θ : ℝ) (w : ℂ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * w

/-- The Appendix's `ψ_a` (p. 1835), for `ε > 0` and `a ∈ D` with `‖a‖ < ε`, writing `r = ‖z‖`:
(i) `ψ_a(z) = a` for `r ≤ 2ε`; (ii) `ψ_a(z) = 0` for `r = 3ε`; (iii) `ψ_a(z)` is the rotation of
`φ(z)` by the angle `ε` for `r ≥ 4ε`; (iv) affine in `r` on each ray in `2ε < r < 3ε` and in
`3ε < r < 4ε`. -/
noncomputable def psi (ε : ℝ) (a z : ℂ) : ℂ :=
  if ‖z‖ ≤ 2 * ε then a
  else if ‖z‖ ≤ 3 * ε then (((3 * ε - ‖z‖) / ε : ℝ) : ℂ) * a
  else if ‖z‖ < 4 * ε then
    (((‖z‖ - 3 * ε) / ε : ℝ) : ℂ) * rot ε (phi ((((4 * ε) / ‖z‖ : ℝ) : ℂ) * z))
  else rot ε (phi z)

end UncoupledDyn.Continuum
