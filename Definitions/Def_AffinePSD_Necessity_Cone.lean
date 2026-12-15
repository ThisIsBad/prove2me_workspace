import Mathlib

namespace AffinePSD.Necessity

/-- The ambient space `M_d` of real `d × d` matrices (Cuchiero, Filipović, Mayerhofer, Teichmann,
arXiv:0910.0137v3, §1.2, p. 6).

**Formalization Note.** `M_d` is the Pi type `Fin d → Fin d → ℝ`, which carries Mathlib's normed-space,
measurable and Borel instances. `Matrix.of` is used only to invoke `PosSemidef`, `PosDef` and `det`. -/
abbrev Mat (d : ℕ) := Fin d → Fin d → ℝ

/-- The scalar product `⟨x, y⟩ = Tr(xy) = ∑_{i,j} x_{ij} y_{ji}` (§1.2, p. 6). -/
def tr {d : ℕ} (x y : Mat d) : ℝ := ∑ i, ∑ j, x i j * y j i

/-- The norm `‖x‖ = ⟨x, x⟩^{1/2}` of the trace scalar product (§1.2, p. 6). On symmetric matrices this
is the Frobenius norm. -/
noncomputable def fnorm {d : ℕ} (x : Mat d) : ℝ := Real.sqrt (tr x x)

/-- The matrix product `xy`. -/
def mmul {d : ℕ} (x y : Mat d) : Mat d := fun i k => ∑ j, x i j * y j k

/-- The transpose `x^⊤`. -/
def transpose {d : ℕ} (x : Mat d) : Mat d := fun i j => x j i

/-- The symmetric part `(x + x^⊤)/2`. -/
noncomputable def sym {d : ℕ} (x : Mat d) : Mat d := (1 / 2 : ℝ) • (x + transpose x)

/-- `x ∈ S_d`: `x` is symmetric. -/
def IsSym {d : ℕ} (x : Mat d) : Prop := ∀ i j, x i j = x j i

/-- `x ∈ S_d^+`: `x` is symmetric positive semidefinite (over `ℝ`, `PosSemidef` includes symmetry). -/
def PSD {d : ℕ} (x : Mat d) : Prop := (Matrix.of x).PosSemidef

/-- `x ∈ S_d^{++}`: `x` is symmetric positive definite. -/
def PD {d : ℕ} (x : Mat d) : Prop := (Matrix.of x).PosDef

/-- The state space `S_d^+` as a subtype of `M_d`, with the subtype topology and Borel σ-algebra. -/
abbrev Cone (d : ℕ) := {x : Mat d // PSD x}

/-- The unit matrix `E^{ij}` with a single `1` in position `(i, j)`. -/
def E {d : ℕ} (i j : Fin d) : Mat d := fun a b => if a = i ∧ b = j then 1 else 0

/-- The symmetric unit direction `(E^{ij} + E^{ji})/2`. -/
noncomputable def symE {d : ℕ} (i j : Fin d) : Mat d := (1 / 2 : ℝ) • (E i j + E j i)

end AffinePSD.Necessity
