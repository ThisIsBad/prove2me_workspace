import Mathlib

namespace PDASNewton.Local

open Filter Topology Asymptotics Matrix

/-- Definition 1, p. 2, property (A): `G` is a slanting function for `F` in `U`, i.e. for every
`x ∈ U`, `‖F (x + h) - F x - G (x + h) h‖ / ‖h‖ → 0` as `h → 0`.
`F` and `G` are total; only their values near points of `U` matter. No boundedness of
`{G x : x ∈ U}` is required (the paper drops [CNQ]'s boundedness, p. 2). -/
def IsSlantingFunction {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X → Z) (G : X → X →L[ℝ] Z) (U : Set X) : Prop :=
  ∀ x ∈ U, (fun h => F (x + h) - F x - G (x + h) h) =o[𝓝 0] (fun h => h)

/-- Superlinear convergence of `x k` to `xstar` (proof of Theorem 1.1, p. 3): convergence, and
for every `η > 0`, eventually `‖x (k+1) - xstar‖ ≤ η ‖x k - xstar‖`. Finite termination
(`x k = xstar` from some `k` on) satisfies it. -/
def ConvergesSuperlinearly {X : Type*} [NormedAddCommGroup X] (x : ℕ → X) (xstar : X) : Prop :=
  Tendsto x atTop (𝓝 xstar) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ‖x (k + 1) - xstar‖ ≤ η * ‖x k - xstar‖

variable {n : ℕ}

/-- Problem (3.1), p. 6: `A y + λ = f` and `λ - max(0, λ + c (y - ψ)) = 0` componentwise. -/
def IsSolution (A : Matrix (Fin n) (Fin n) ℝ) (f ψ : Fin n → ℝ) (c : ℝ)
    (y lam : Fin n → ℝ) : Prop :=
  A *ᵥ y + lam = f ∧ ∀ i, lam i - max 0 (lam i + c * (y i - ψ i)) = 0

/-- The active set `𝓐 = {i : λᵢ + c (y - ψ)ᵢ > 0}` of step (ii), p. 4.
The inactive set `𝓘 = {i : λᵢ + c (y - ψ)ᵢ ≤ 0}` is its complement. -/
noncomputable def activeSet (c : ℝ) (ψ y lam : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0 < lam i + c * (y i - ψ i))

/-- One iteration (ii)–(iii) of the primal-dual active set algorithm, p. 4:
from `(y, λ)` to `(y', λ')` with `A y' + λ' = f`, `y' = ψ` on the active set
and `λ' = 0` on the inactive set of `(y, λ)`. -/
def IsStep (A : Matrix (Fin n) (Fin n) ℝ) (f ψ : Fin n → ℝ) (c : ℝ)
    (y lam y' lam' : Fin n → ℝ) : Prop :=
  A *ᵥ y' + lam' = f ∧
  (∀ i, 0 < lam i + c * (y i - ψ i) → y' i = ψ i) ∧
  (∀ i, lam i + c * (y i - ψ i) ≤ 0 → lam' i = 0)

/-- A run of the algorithm from arbitrary initial data `(y 0, lam 0)`: every consecutive pair of
iterates is related by one step. Step (iv)'s "Stop" is not modelled; a run is infinite. -/
def IsRun (A : Matrix (Fin n) (Fin n) ℝ) (f ψ : Fin n → ℝ) (c : ℝ)
    (y lam : ℕ → Fin n → ℝ) : Prop :=
  ∀ k, IsStep A f ψ c (y k) (lam k) (y (k + 1)) (lam (k + 1))

/-- The map `F : ℝⁿ × ℝⁿ → ℝⁿ × ℝⁿ` of p. 7,
`F(y, λ) = (A y + λ - f, λ - max(0, λ + c (y - ψ)))`; (3.1) is `F(y, λ) = 0`. -/
def Fmap (A : Matrix (Fin n) (Fin n) ℝ) (f ψ : Fin n → ℝ) (c : ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
  fun x => (A *ᵥ x.1 + x.2 - f, fun i => x.2 i - max 0 (x.2 i + c * (x.1 i - ψ i)))

/-- The diagonal of `G_m(y)` in (3.2), p. 6, for a fixed `δ ∈ ℝⁿ`:
`gᵢ(yᵢ) = 0` if `yᵢ < 0`, `1` if `yᵢ > 0`, `δᵢ` if `yᵢ = 0`. -/
noncomputable def gm (δ : Fin n → ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if y i < 0 then 0 else if 0 < y i then 1 else δ i

/-- `G_m(y) = diag(g₁(y₁), …, gₙ(yₙ))` of (3.2), p. 6, as a linear map:
`v ↦ (gᵢ(yᵢ) vᵢ)ᵢ`. -/
noncomputable def Gm (δ y : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => gm δ y i • ContinuousLinearMap.proj i)

/-- `G_F(x)`, the system matrix of (2.4), p. 5, at `x = (y, λ)`: the slanting function of `F`
built from `G_m` with `δ = 0` (p. 6). With `z = λ + c (y - ψ)` and `g = gm 0 z`,
`G_F(x) (dy, dl) = (A dy + dl, (dlᵢ - gᵢ (dlᵢ + c dyᵢ))ᵢ)`; on the inactive set (`zᵢ ≤ 0`) the
second row is `dlᵢ`, on the active set (`zᵢ > 0`) it is `-c dyᵢ`. -/
noncomputable def GF (A : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ) (c : ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ((LinearMap.toContinuousLinearMap (Matrix.toLin' A)).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) +
    ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).prod
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ) -
    (Gm 0 (x.2 + c • (x.1 - ψ))).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ) +
        c • ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)))

end PDASNewton.Local
