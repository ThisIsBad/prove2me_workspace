import Mathlib
import Definitions.Def_AdvFTQC_AlphabetReduction_GateSet

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# Logical operations, gate sets and multiplicative triples of Sections 5.3-5.7

Mission VI copy: this module repeats `AdvFTQC.LargeAlphabet` (`Definitions.Def_AdvFTQC_LargeAlphabet_LogicalOps`,
mission V) declaration for declaration, under the same short names: mission V is a draft and
drafts cannot import drafts.

This module repeats `AdvFTQC.CodeSwitching` (`Definitions.Def_AdvFTQC_CodeSwitching_LogicalOps`, mission IV)
declaration for declaration, under the same short names: mission IV is a draft and drafts cannot
import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Lemma 5.7 (the identification of `K^{[u]}` with `k_ī` copies of
`K^{[u]∖{ī}}`, p. 50), Lemmas 5.11, 5.13, 5.14, 5.16 (the logical unitaries `H^{⊗k}`, `α^a`,
`(CX^a)^{⊗k}`, `(CCX^a)^{⊗k}` and the gate sets `{H}`, `{α*}`, `{CXᵃ}`, `{CCXᵃ}`, `{CX*, Init*}`,
pp. 56-59), Equation (36) (p. 59) and the componentwise product `x ∗ y` (Section 3.1).

**Formalization Note.**
* `basisMapOp f` is the matrix `|x⟩ ↦ |f(x)⟩`; for a bijection `f` it is a permutation matrix,
  i.e. the unitary of a classical reversible gate (`CX^a`, `CCX^a` act this way, Definition 3.13).
* `relabelSup e` is the identity channel under a relabelling `e : X ≃ Y` of qudits:
  `ρ ↦ ρ'` with `ρ'_{y,y'} = ρ_{y∘e, y'∘e}`. Lemma 5.7's `Ō = I_{K^{[u]}}` from `K^{[u]}` to `k_ī`
  copies of `K^{[u]∖{ī}}` is `relabelSup (splitCopies k ī)`, where `splitCopies` sends
  `x ∈ K^{[u]} = ∏_i [k_i]` to the pair (copy `x_ī ∈ [k_ī]`, remaining coordinates
  `x_{-ī} ∈ K^{[u]∖{ī}}`), the identification "by definition" of p. 50.
* The disjoint union `[k] ⊔ [k]` (resp. `⊔ 3`) of logical registers is `Σ _ : Fin 2, K` (resp.
  `Fin 3`); `(CX^a)^{⊗k}` acts with qudit `(0, j)` as control and `(1, j)` as target for every
  `j ∈ K`, and `(CCX^a)^{⊗k}` with controls `(0, j)`, `(1, j)` and target `(2, j)`.
* `α ∈ {X, Z}` is a `Bool`, `true` meaning `X` (as in mission III); the logical Pauli `X^a` is
  `pauli a 0` and `Z^a` is `pauli 0 a` (Definition 3.16).
* `x ∗ y` on `F^V` is the pointwise product `x * y` of functions. Equation (36) compares cosets:
  `Enc_1(x_1, 0) ∗ Enc_2(x_2, 0) = {a ∗ b : a ∈ Enc_1(x_1, 0), b ∈ Enc_2(x_2, 0)} ⊆ Enc_3(x_1 ∗ x_2, 0)`
  is stated on every element `enc₁(x₁, 0) + s₁`, `enc₂(x₂, 0) + s₂` of the two cosets.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Ops

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The matrix `|x⟩ ↦ |f(x)⟩` of a map `f : F^X → F^Y` of computational basis labels. -/
def basisMapOp (f : (X → F) → (Y → F)) : Matrix (Y → F) (X → F) ℂ :=
  Matrix.of fun y x => if y = f x then 1 else 0

/-- The identity channel under the relabelling `e : X ≃ Y` of qudits: `ρ ↦ ρ'` with
`ρ'_{y,y'} = ρ_{y∘e, y'∘e}` (the basis state `|x⟩` becomes `|x ∘ e⁻¹⟩`). -/
def relabelSup (e : X ≃ Y) : AdvFTQC.Gadgets.SupOp F X Y where
  toFun ρ := ρ.submatrix (fun y => y ∘ e) (fun y => y ∘ e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Ops

/-- The identification (p. 50) of `K^{[u]} = ∏_{i ∈ [u]} [k_i]` with `k_ī` copies of
`K^{[u]∖{ī}} = ∏_{i ≠ ī} [k_i]`: `x ↦ (x_ī, x|_{[u]∖{ī}})`. -/
def splitCopies {u : ℕ} (k : Fin u → ℕ) (ib : Fin u) :
    (∀ i, Fin (k i)) ≃ (Σ _ : Fin (k ib), ∀ i : {i // i ≠ ib}, Fin (k i)) :=
  (Equiv.piSplitAt ib (fun i => Fin (k i))).trans (Equiv.sigmaEquivProd _ _).symm

section Transversal

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The logical Pauli `α^a` on the logical qudits `K` (Lemma 5.13): `X^a` (`α = true`) or `Z^a`
(`α = false`) for `a ∈ F^K`, as the unitary channel `ρ ↦ α^a ρ (α^a)†`. -/
noncomputable def logicalPauli (α : Bool) (a : K → F) : AdvFTQC.Gadgets.SupOp F K K :=
  if α then AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.pauli a 0) (AdvFTQC.Gadgets.pauli a 0)ᴴ else AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.pauli 0 a) (AdvFTQC.Gadgets.pauli 0 a)ᴴ

/-- The basis map of `(CX^a)^{⊗k}` on `[k] ⊔ [k]`: `x_{(1, j)} ↦ a x_{(0, j)} + x_{(1, j)}`. -/
def cxMap (a : F) (x : (Σ _ : Fin 2, K) → F) : (Σ _ : Fin 2, K) → F :=
  fun p => if p.1 = 1 then a * x ⟨0, p.2⟩ + x p else x p

/-- The basis map of `(CCX^a)^{⊗k}` on `[k] ⊔ [k] ⊔ [k]`:
`x_{(2, j)} ↦ a x_{(0, j)} x_{(1, j)} + x_{(2, j)}`. -/
def ccxMap (a : F) (x : (Σ _ : Fin 3, K) → F) : (Σ _ : Fin 3, K) → F :=
  fun p => if p.1 = 2 then a * x ⟨0, p.2⟩ * x ⟨1, p.2⟩ + x p else x p

/-- The channel `ρ ↦ U ρ U†` of the unitary `U = (CX^a)^{⊗k}` on `[k] ⊔ [k]` (Lemma 5.14). -/
noncomputable def transversalCX (a : F) : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin 2, K) (Σ _ : Fin 2, K) :=
  AdvFTQC.Gadgets.sandwich (basisMapOp (cxMap a)) (basisMapOp (cxMap a))ᴴ

/-- The channel `ρ ↦ U ρ U†` of the unitary `U = (CCX^a)^{⊗k}` on `[k] ⊔ [k] ⊔ [k]`
(Lemma 5.16). -/
noncomputable def transversalCCX (a : F) : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin 3, K) (Σ _ : Fin 3, K) :=
  AdvFTQC.Gadgets.sandwich (basisMapOp (ccxMap a)) (basisMapOp (ccxMap a))ᴴ

end Transversal

section GateSets

variable {N M : Type}

/-- The gate set `{CX*, Init*}` (Lemma 5.7, Item 1): `CX^a` for every `a ∈ F_q`, `Init_X`,
`Init_Z`. -/
def IsCXInit : Gate F N M → Prop
  | Gate.cx _ _ => True
  | Gate.init _ _ => True
  | _ => False

/-- The gate set `{H}` (Lemma 5.11): the Hadamard gate `H` only (not `H†`). -/
def IsHadamardGate : Gate F N M → Prop
  | Gate.had false _ => True
  | _ => False

/-- The gate set `{α*}` (Lemma 5.13): every Pauli gate `X^b` (`α = true`) or every `Z^b`
(`α = false`), `b ∈ F_q`. -/
def IsPauliGateOf (α : Bool) : Gate F N M → Prop
  | Gate.pauliX _ _ => α = true
  | Gate.pauliZ _ _ => α = false
  | _ => False

/-- The gate set `{CX^a}` for a fixed `a ∈ F_q` (Lemma 5.14). -/
def IsCXGateOf (a : F) (g : Gate F N M) : Prop := ∃ e, g = Gate.cx a e

/-- The gate set `{CCX^a}` for a fixed `a ∈ F_q` (Lemma 5.16). -/
def IsCCXGateOf (a : F) (g : Gate F N M) : Prop := ∃ e, g = Gate.ccx a e

end GateSets

section Multiplicative

variable {V K K'₁ K'₂ K'₃ : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'₁] [DecidableEq K'₁] [Fintype K'₂] [DecidableEq K'₂] [Fintype K'₃] [DecidableEq K'₃]

/-- **Equation (36)** (p. 59): for every `x₁, x₂ ∈ F^K`,
`Enc_1(x₁, 0) ∗ Enc_2(x₂, 0) ⊆ Enc_3(x₁ ∗ x₂, 0)`, where the cosets are multiplied elementwise
(`X ∗ Y = {x ∗ y : x ∈ X, y ∈ Y}`, `∗` the componentwise product). With empty gauge registers this
is Equation (37) (p. 60). -/
def IsMultiplicativeTriple (D₁ : EncodedCode F V K K'₁) (D₂ : EncodedCode F V K K'₂)
    (D₃ : EncodedCode F V K K'₃) : Prop :=
  ∀ (x₁ x₂ : K → F), ∀ s₁ ∈ D₁.stab, ∀ s₂ ∈ D₂.stab,
    (D₁.enc (Sum.elim x₁ 0) + s₁) * (D₂.enc (Sum.elim x₂ 0) + s₂) -
      D₃.enc (Sum.elim (x₁ * x₂) 0) ∈ D₃.stab

end Multiplicative

end AdvFTQC.AlphabetReduction
