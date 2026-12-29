import Mathlib

/-!
Berta, Borderi, Fawzi & Scholz, arXiv:1810.12197v3, §2.4 (pp. 5–6: conditional states
`ρ_{A|z}`, Lemma 2.1) and the proof of Theorem 2.3 (p. 8: the states conditioned on the outcomes
of measuring `B₁ ⋯ B_m`).

Classical-quantum states. A state `ρ_{A Z₁⋯Z_N} = ∑_z |z⟩⟨z| ⊗ ρ̃(z)` on `A` and `N` classical
systems with alphabet `Fin t` is given by its blocks `ρ : (Fin N → Fin t) → Matrix (Fin dA) (Fin dA) ℂ`
(`ρ z ⪰ 0`, `∑_z Tr ρ z = 1`). The first `j` classical systems take positions `0, …, j - 1`.
-/

namespace DeFinettiSDP.Hierarchy

open Matrix

/-- The unnormalized `A`-block of the marginal on `A Z₁ ⋯ Z_j` at outcome `w = z^j_1`:
`∑ ρ̃(z)` over the full outcome strings `z` whose first `j` entries are `w`. -/
def margZ {dA t N : ℕ} (ρ : (Fin N → Fin t) → Matrix (Fin dA) (Fin dA) ℂ) (j : ℕ)
    (w : Fin j → Fin t) : Matrix (Fin dA) (Fin dA) ℂ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin N → Fin t => ∀ (i : Fin N) (h : i.val < j),
      z i = w ⟨i.val, h⟩), ρ z

/-- The probability `p(z^j_1 = w) = Tr (margZ ρ j w)` of the first `j` outcomes. -/
noncomputable def pZ {dA t N : ℕ} (ρ : (Fin N → Fin t) → Matrix (Fin dA) (Fin dA) ℂ) (j : ℕ)
    (w : Fin j → Fin t) : ℝ :=
  (Matrix.trace (margZ ρ j w)).re

/-- The conditional classical-quantum state `ρ_{A Z_{m+1} | z^m_1 = w}` on `A ⊗ Z_{m+1}`
(block diagonal, `Z_{m+1}` classical): its `z'` block is `margZ ρ (m+1) (w, z') / p(w)`. -/
noncomputable def condAZ {dA t N : ℕ} (ρ : (Fin N → Fin t) → Matrix (Fin dA) (Fin dA) ℂ)
    (m : ℕ) (w : Fin m → Fin t) : Matrix (Fin dA × Fin t) (Fin dA × Fin t) ℂ :=
  Matrix.blockDiagonal fun z' =>
    ((pZ ρ m w)⁻¹ : ℂ) • margZ ρ (m + 1) (Fin.snoc (α := fun _ => Fin t) w z')

/-- The product `ρ_{A | z^m_1 = w} ⊗ ρ_{Z_{m+1} | z^m_1 = w}` of the two conditional marginals:
its `z'` block is `p(z' | w) · ρ_{A|w}` with `ρ_{A|w} = margZ ρ m w / p(w)` and
`p(z' | w) = p(w, z') / p(w)`. -/
noncomputable def prodAZ {dA t N : ℕ} (ρ : (Fin N → Fin t) → Matrix (Fin dA) (Fin dA) ℂ)
    (m : ℕ) (w : Fin m → Fin t) : Matrix (Fin dA × Fin t) (Fin dA × Fin t) ℂ :=
  Matrix.blockDiagonal fun z' =>
    ((pZ ρ (m + 1) (Fin.snoc (α := fun _ => Fin t) w z') / pZ ρ m w : ℝ) : ℂ) •
      (((pZ ρ m w)⁻¹ : ℂ) • margZ ρ m w)

/-- Position `r < m` of `B₁ ⋯ B_{n+1}`, for `m : Fin (n + 1)`. -/
def measPos {n : ℕ} (m : Fin (n + 1)) (r : Fin m) : Fin (n + 1) :=
  ⟨r.val, lt_trans r.isLt m.isLt⟩

/-- `Tr_{B₁⋯B_{n+1}}[(1_A ⊗ M_{w₁} ⊗ ⋯ ⊗ M_{w_m} ⊗ 1_{B_{m+1}⋯B_{n+1}}) ρ]`: measure the first `m`
copies of `B` (positions `0, …, m-1`) with the effects `M (w r)`, trace out all copies of `B`.
In entries, with `Tr[M X] = ∑ M_{cc'} X_{c'c}`. -/
def condAtilde {dA dB t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ)
    (M : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (m : Fin (n + 1)) (w : Fin m → Fin t) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun a a' => ∑ x : Fin (n + 1) → Fin dB, ∑ x' : Fin (n + 1) → Fin dB,
    if (∀ s : Fin (n + 1), m ≤ s → x s = x' s) then
      (∏ r : Fin m, M (w r) (x' (measPos m r)) (x (measPos m r))) * ρ (a, x) (a', x')
    else 0

/-- `Tr_{A B₁⋯B_m B_{m+2}⋯B_{n+1}}[(1_A ⊗ M_{w₁} ⊗ ⋯ ⊗ M_{w_m} ⊗ 1) ρ]`: measure the first `m`
copies of `B` with the effects `M (w r)`, keep the copy `B_{m+1}` (position `m`), trace out `A`
and every other copy. -/
def condBtilde {dA dB t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ)
    (M : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (m : Fin (n + 1)) (w : Fin m → Fin t) :
    Matrix (Fin dB) (Fin dB) ℂ :=
  Matrix.of fun b b' => ∑ a : Fin dA, ∑ x : Fin (n + 1) → Fin dB, ∑ x' : Fin (n + 1) → Fin dB,
    if (x m = b ∧ x' m = b' ∧ ∀ s : Fin (n + 1), m < s → x s = x' s) then
      (∏ r : Fin m, M (w r) (x' (measPos m r)) (x (measPos m r))) * ρ (a, x) (a, x')
    else 0

/-- The probability `p(w) = Tr[(1_A ⊗ M_{w₁} ⊗ ⋯ ⊗ M_{w_m} ⊗ 1) ρ]` of the outcomes `w` on
`B₁ ⋯ B_m`. -/
noncomputable def pMeas {dA dB t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ)
    (M : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (m : Fin (n + 1)) (w : Fin m → Fin t) : ℝ :=
  (Matrix.trace (condAtilde ρ M m w)).re

/-- The conditional state `ρ_{A | z^m_1 = w}` on `A`. -/
noncomputable def condA {dA dB t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ)
    (M : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (m : Fin (n + 1)) (w : Fin m → Fin t) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  ((pMeas ρ M m w)⁻¹ : ℂ) • condAtilde ρ M m w

/-- The conditional state `ρ_{B_{m+1} | z^m_1 = w}` on `B`. -/
noncomputable def condB {dA dB t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ)
    (M : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (m : Fin (n + 1)) (w : Fin m → Fin t) :
    Matrix (Fin dB) (Fin dB) ℂ :=
  ((pMeas ρ M m w)⁻¹ : ℂ) • condBtilde ρ M m w

end DeFinettiSDP.Hierarchy
