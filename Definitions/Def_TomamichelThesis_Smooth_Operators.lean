import Mathlib
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_TomamichelThesis_MinMax_Operators
import Definitions.Def_TomamichelThesis_PurDist_IsSubNormalized

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-!
# States, Kraus CPMs, isometries, the generalized fidelity and the purified distance

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Section 2.1 (pp. 31–33), Section 2.2.1 (p. 35), Definition 3.2 (p. 48), Definition 3.3 (p. 49),
Table 4.1 vi (p. 66).

* A finite-dimensional Hilbert space `H_A` is `ℂ^a` for a finite index type `a`; operators on it
  are `Matrix a a ℂ`. A bipartite operator on `H_A ⊗ H_B` is indexed by `a × b` (Mathlib's
  Kronecker convention `⊗ₖ`). The partial traces are the published `WildeQIT.partialTraceRight`
  (`tr_B`) and `WildeQIT.partialTraceLeft` (`tr_A`).
* The operator inequality `X ≤ Y` is `(Y - X).PosSemidef`.
* A completely positive map (CPM, Definition 2.2) from `H` to `H'` is given by a finite family of
  Kraus operators `E : κ → Matrix n' n ℂ`, `E[X] = ∑ₖ Eₖ X Eₖ†` (Lemma 2.3: every CPM has such a
  representation and every such map is a CPM).
-/

/-- The image `V ρ V†` of an operator under a linear map `V : H → H′` (for an isometry `V`, the
embedded state). -/
def conjBy {n n' : Type} [Fintype n] (V : Matrix n' n ℂ) (ρ : Matrix n n ℂ) : Matrix n' n' ℂ :=
  V * ρ * Vᴴ

/-- **Definition 3.2** (p. 48, Eq. (3.5)): the generalized fidelity
`F(ρ, τ) := sup_{H′} sup_{ρ̄, τ̄ ∈ S=(H′)} ‖√ρ̄ √τ̄‖₁`, the supremum taken over all embeddings
`V : H → H′` (`V† V = 1`) and all normalized `ρ̄, τ̄` on `H′` with `V† ρ̄ V = ρ` and
`V† τ̄ V = τ`. `H′ = ℂ^k` ranges over all finite index types `k`. This is the root (unsquared)
fidelity. -/
noncomputable def genFidelity {n : Type} [Fintype n] [DecidableEq n] (ρ τ : Matrix n n ℂ) : ℝ :=
  sSup {f : ℝ | ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (V : Matrix k n ℂ)
    (ρb τb : Matrix k k ℂ), TomamichelThesis.MinMax.IsIsometry V ∧ TomamichelThesis.PurDist.IsNormalized ρb ∧ TomamichelThesis.PurDist.IsNormalized τb ∧
      Vᴴ * ρb * V = ρ ∧ Vᴴ * τb * V = τ ∧ f = TomamichelThesis.MinMax.traceNorm (TomamichelThesis.MinMax.msqrt ρb * TomamichelThesis.MinMax.msqrt τb)}

/-- **Definition 3.3** (p. 49): the purified distance `P(ρ, τ) := √(1 − F(ρ, τ)²)`. -/
noncomputable def purifiedDist {n : Type} [Fintype n] [DecidableEq n] (ρ τ : Matrix n n ℂ) : ℝ :=
  Real.sqrt (1 - genFidelity ρ τ ^ 2)

/-- Trace preserving (p. 32): `tr E[M] = tr M` for all `M ∈ L(H)`. -/
def IsTracePreserving {n n' κ : Type} [Fintype n] [Fintype n'] [Fintype κ]
    (E : κ → Matrix n' n ℂ) : Prop :=
  ∀ M : Matrix n n ℂ, (TomamichelThesis.MinMax.krausMap E M).trace = M.trace

/-- The product CPM `E ⊗ F ⊗ G` from `H_A ⊗ H_B ⊗ H_C` (index `(a × b) × c`) to
`H_{A′} ⊗ H_{B′} ⊗ H_{C′}`, i.e. `G ∘ F ∘ E` with each map acting on its own factor; its Kraus
operators are `Eₖ ⊗ F_l ⊗ G_m`. -/
def tripleKraus {a b c a' b' c' κE κF κG : Type} (E : κE → Matrix a' a ℂ)
    (F : κF → Matrix b' b ℂ) (G : κG → Matrix c' c ℂ) :
    κE × κF × κG → Matrix ((a' × b') × c') ((a × b) × c) ℂ :=
  fun k => (E k.1 ⊗ₖ F k.2.1) ⊗ₖ G k.2.2

end TomamichelThesis.Smooth
