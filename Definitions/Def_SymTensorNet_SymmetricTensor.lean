import Mathlib
import Definitions.Def_SymTensorNet_IrrepCatalogue

namespace SymTensorNet

open Matrix

/-- The direction of a tensor leg: **outgoing** or **incoming**.

arXiv:0907.2994v2, p.2, Eq. (7): "two outgoing indices i and j and one incoming index k". -/
inductive Dir
  | out
  | inc
  deriving DecidableEq

variable {G : Type*} [Group G]

/-- The matrix by which `g` acts on the irrep block of charge `a` of a leg of direction `d`:
`Uᵃ_g` on an outgoing leg and its entrywise complex conjugate `conj(Uᵃ_g)` on an incoming leg.

arXiv:0907.2994v2, p.2, Eq. (7): an incoming index `k` is contracted with `(W†_g)_{kk′}`, and
`Σ_k T_k (W†_g)_{kk′} = Σ_k conj((W_g)_{k′k}) T_k`, so an incoming leg is acted on from the left
by the entrywise conjugate. -/
def legRep (C : IrrepCatalogue G) (d : Dir) (a : C.Charge) (g : G) :
    Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ :=
  match d with
  | .out => (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)
  | .inc => (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ).map star

/-- The index set of leg `s`: pairs `(α, m)` with `α ∈ Deg s` a degeneracy label carrying the
charge `chg s α`, and `m ∈ Fin (dim (chg s α))` a basis index inside that irrep. The degeneracy
space `𝔻ᵃ` of charge `a` on leg `s` is `{α ∈ Deg s | chg s α = a}`.

arXiv:0907.2994v2, p.2: "we can write i = (a, α_a, m_a)" and Eq. (4)
`𝕍 ≅ ⊕_a (𝔻ᵃ ⊗ 𝕍ᵃ)`. -/
abbrev LegIdx (C : IrrepCatalogue G) {S : Type*} {Deg : S → Type*}
    (chg : (s : S) → Deg s → C.Charge) (s : S) : Type _ :=
  Σ α : Deg s, Fin (C.dim (chg s α))

/-- The unitary matrix by which `g` acts on leg `s`, block diagonal as in Eq. (5):
`R^s_g = ⊕_a (𝕀ᵃ ⊗ Uᵃ_g)` on an outgoing leg and its entrywise conjugate on an incoming one.

arXiv:0907.2994v2, p.2, Eq. (5), with Eq. (7) for incoming legs. -/
def legMatrix (C : IrrepCatalogue G) {S : Type*} (dir : S → Dir) {Deg : S → Type*}
    [∀ s, DecidableEq (Deg s)] (chg : (s : S) → Deg s → C.Charge) (s : S) (g : G) :
    Matrix (LegIdx C chg s) (LegIdx C chg s) ℂ :=
  Matrix.blockDiagonal' (fun α : Deg s => legRep C (dir s) (chg s α) g)

/-- A tensor `T` with legs `S` is **symmetric** when it is invariant under the simultaneous action
of `G` on all its legs:
`Σ_j (∏_s (R^s_g)_{i_s j_s}) T_j = T_i` for all `g` and all indices `i`.

arXiv:0907.2994v2, p.2, Eq. (7): "tensors that are invariant under the simultaneous action of G
on all their indices".

**Formalization Note** Each leg has its own degeneracy spaces (Eq. (7) uses different
representations `U, V, W` on different legs); all legs share one catalogue of irreps. Degeneracy
spaces may be empty, and only finitely many are nonempty on each leg (`Deg s` is finite). -/
def IsSymmetric (C : IrrepCatalogue G) {S : Type*} [Fintype S] [DecidableEq S] (dir : S → Dir)
    {Deg : S → Type*} [∀ s, Fintype (Deg s)] [∀ s, DecidableEq (Deg s)]
    (chg : (s : S) → Deg s → C.Charge) (T : ((s : S) → LegIdx C chg s) → ℂ) : Prop :=
  ∀ (g : G) (i : (s : S) → LegIdx C chg s),
    ∑ j : (s : S) → LegIdx C chg s, (∏ s, legMatrix C dir chg s g (i s) (j s)) * T j = T i

end SymTensorNet
