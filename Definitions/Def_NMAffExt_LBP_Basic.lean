import Mathlib

/-!
# Signs, uniform averages and correlation over 𝔽₂

Xin Li, Yan Zhong, *Non-Malleable Affine Extractors with Small Error and Complexity Lower Bounds*,
arXiv:2610.02407 (version of 2026-11-02, sha256 e80dad4d…), p. 18 (PDF 20) §2 notation,
p. 55 (PDF 57) §4.1 (`Corr`), p. 6 (PDF 8) and p. 55 (PDF 57) (the output parity `f_u`).

Conventions.
* A bit is an element of `ZMod 2` (= 𝔽₂); an `n`-bit string is `Fin n → ZMod 2`.
* `sgn z = (-1)^z` for `z ∈ 𝔽₂`: `1` at `0` and `-1` at `1`.
* `avg g` is the expectation of `g` under the uniform distribution on a finite type: the sum of `g`
  over the type divided by its cardinality.
* `ip u y = ⟨u, y⟩ = ∑ᵢ uᵢ yᵢ` in 𝔽₂.
* `corr f P = |E_{x∼U_n} (-1)^{f(x)+P(x)}|` for two Boolean functions on `n` bits.
-/

namespace NMAffExt.LBP

/-- The sign `(-1)^z ∈ {1, -1}` of a bit `z ∈ 𝔽₂`. -/
def sgn (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- The expectation `E_{x∼U} g(x)` of a real function under the uniform distribution on a finite
type: `(∑ₓ g x) / |α|`. -/
noncomputable def avg {α : Type*} [Fintype α] (g : α → ℝ) : ℝ :=
  (∑ x, g x) / (Fintype.card α : ℝ)

/-- The inner product `⟨u, y⟩ = ∑ᵢ uᵢ yᵢ ∈ 𝔽₂` of two bit strings. -/
def ip {m : ℕ} (u y : Fin m → ZMod 2) : ZMod 2 := ∑ i, u i * y i

/-- The output parity `f_u(x) = ⟨u, F(x)⟩` of a map `F : 𝔽₂ⁿ → 𝔽₂ᵐ`. -/
def parity {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (u : Fin m → ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  ip u (F x)

/-- The correlation `Corr(f, g) = |E_{x∼U_n} (-1)^{f(x)+g(x)}|` of two Boolean functions. -/
noncomputable def corr {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  |avg (fun x => sgn (f x + g x))|

end NMAffExt.LBP
