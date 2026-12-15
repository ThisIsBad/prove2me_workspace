import Mathlib
import Definitions.Def_AdvFTQC_AlphabetReduction_FieldExt
import Definitions.Def_AdvFTQC_AlphabetReduction_SuitableFamily
import Definitions.Def_AdvFTQC_AlphabetReduction_RestrictedCode
import Definitions.Def_AdvFTQC_AlphabetReduction_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# The simulation circuits `Q_{G, D_in, D_out, T}` of Definition 7.6

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 7.6 (pp. 88-89), Remark 7.7 (p. 89), Definition 6.4 (p. 66),
Theorem 6.1 (p. 65), footnote 17 (`|a − B|`, p. 62).

**Formalization Note.**
* `D_α = (C(q, u, n, k, K), Enc, 2^{[n]^u}|_{≥λ_α}) ∈ D(q, u, n, k, λ_run)` (Definition 6.4) with
  `C(q, u, n, k, K) = C₀|_K` for the fixed code `(C₀, Enc_{C₀}) ∈ C^{[u]}` of Definition 6.9 is
  `simCode C₀ K λ_α`; its physical qudits are `[n]^u = Fin u → Fin n`, its logical qudits the set
  `K ⊆ [k]^u` itself (the paper's fixed isomorphism `K ≅ [κ]` is absorbed into `φ : F_q^K ≅ F_{q'}`).
  `D^{⊔b̄}` is `simCodePow C₀ K b̄ λ` (Definition 3.26), on `Σ _ : Fin b̄, [n]^u`.
* "The mending fault-tolerant gadget `(Q, E_run, D_in, D_out)` for `Ō` given by Item 2 in Theorem 6.1"
  is a circuit using gate set `G` that is a mending fault-tolerant gadget from `D_in` (bad sets
  `≥ λ_max`) to `D_out` (bad sets `≥ λ_min(u, n, λ_run)`) for every `λ_run ∈ [0, λ̄_run]`, the same
  circuit for all of them (Remark 7.7): `IsUniformMending`.
* Item 1: `idleSeq Q₁ Q₂ T` applies `Q₁` in time steps `1, …, T₁`, idles, and applies `Q₂` in the
  last `T₂` steps (time step `t` of the paper is index `t − 1`). `Q₁` and `Q₂` act on the same qudits
  `N'`, the outputs of `Q₁` being the inputs of `Q₂`.
* Item 2: the qudits `(N₀ ⊔ N'₁)^{⊔b̄}` are `CFQudits b̄ V A₁ = Σ _ : Fin b̄, V ⊕ (V ⊕ A₁)` with
  `N₀ = V = [n]^u` (`Sum.inl`) and `N'₁ = N₁ ⊔ A₁`, `N₁ = V` (`Sum.inr ∘ Sum.inl`); footnote 24's
  convention that `Q₁`, `Q₂` have inputs and outputs `N₁` is `Q.inE = Q.outE = Sum.inl`. The
  postselection coordinates are `F^{N₀^{⊔b̄}}` (the `CF_{Z,F}` gate of step 1) and `b̄` copies of those
  of `Q₁` and of `Q₂`.
* `Enc₀` is any linear map with `Enc₀(x) ∈ Enc(x)` (`IsEnc0`); `x_min` is any map satisfying (54)
  (a minimizer of `|y₀ − Enc(x)| = min_{y ∈ Enc(x)} |y₀ − y|`) and (55) (consistent tie-breaking on
  cosets of `C_Z`). Equation (55) prints `y'₀ ∈ Enc(x)`, a typo for `Enc(x'₀)`.
* `F` of (56) is `cfMap`; `(Enc₀)^{⊔b̄}`, `x_min^{⊔b̄}` act blockwise.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Codes

variable {u n k : ℕ} {K₀' : Type} [Fintype K₀'] [DecidableEq K₀']

/-- **`D ∈ D(q, u, n, k, λ_run)` with `K(D) = K`** (Definition 6.4):
`(C(q, u, n, k, K), Enc_{C(q,u,n,k,K)}, 2^{[n]^u}|_{≥λ})` with `C(q, u, n, k, K) = C₀|_K`
(Definition 6.9) for the fixed code `C₀ ∈ C^{[u]}`. -/
def simCode (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin k) K₀')
    (K : Finset (Fin u → Fin k)) (lam : ℝ) : DecoratedCode F (Fin u → Fin n) ↥K Empty :=
  ⟨restrictCode C₀ K, {1}, atLeast (allSubsets _) lam⟩

/-- `D^{⊔b̄} = D ⊔ ⋯ ⊔ D` (`b̄` copies, Definition 3.26) of `simCode C₀ K λ`. -/
def simCodePow (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin k) K₀')
    (K : Finset (Fin u → Fin k)) (b : ℕ) (lam : ℝ) :
    DecoratedCode F (Σ _ : Fin b, Fin u → Fin n) (Σ _ : Fin b, ↥K) (Σ _ : Fin b, Empty) :=
  unionCode fun _ => simCode C₀ K lam

end Codes

section Uniform

variable {N I O M Kin K'in Kout K'out : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I]
  [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype Kin] [DecidableEq Kin] [Fintype K'in]
  [DecidableEq K'in] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]

/-- **A gadget as given by Item 2 of Theorem 6.1** (with Remark 7.7): for every
`λ_run ∈ [0, λ̄]`, `(Q, 2^N|^{⊔T}_{≥λ_run}, D_in, D_out(λ_run))` is a mending fault-tolerant gadget
for `Ō`, with one circuit `Q` for all `λ_run`. -/
def IsUniformMending (Q : Circuit F N I O M T) (lamBar : ℝ) (Din : DecoratedCode F I Kin K'in)
    (Dout : ℝ → DecoratedCode F O Kout K'out) (Ob : Set (AdvFTQC.Gadgets.SupOp F Kin Kout)) : Prop :=
  ∀ lamRun : ℝ, 0 ≤ lamRun → lamRun ≤ lamBar →
    IsMending Q (badPow (atLeast (allSubsets N) lamRun) T) Din (Dout lamRun) Ob

end Uniform

section Item1

variable {N' I O O' M₁ M₂ : Type} [Fintype N'] [DecidableEq N']

/-- **The circuit `Q_{G, D_in, D_out, T}` of Definition 7.6, Item 1**: on the qudits `N'`, apply
`Q₁` in time steps `1, …, T₁`, idle in `T₁ + 1, …, T − T₂`, and apply `Q₂` in
`T − T₂ + 1, …, T` (indices `0, …, T − 1`); inputs of `Q₁`, outputs of `Q₂`, postselection
coordinates `M₁ ⊔ M₂`. -/
noncomputable def idleSeq {T₁ T₂ : ℕ} (Q₁ : Circuit F N' I O M₁ T₁) (Q₂ : Circuit F N' O O' M₂ T₂)
    (T : ℕ) : Circuit F N' I O' (M₁ ⊕ M₂) T where
  inE := Q₁.inE
  outE := Q₂.outE
  step t ζ :=
    if h₁ : t.val < T₁ then Q₁.step ⟨t.val, h₁⟩ (fun j => ζ (Sum.inl j))
    else if h₂ : T - T₂ ≤ t.val then
      Q₂.step ⟨t.val - (T - T₂), by have := t.isLt; omega⟩ (fun j => ζ (Sum.inr j))
    else LinearMap.id

end Item1

section Item2

variable {V K A₁ : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype A₁]
  [DecidableEq A₁]

/-- The qudits `N' = (N₀ ⊔ N'₁)^{⊔b̄}` of Definition 7.6, Item 2, with `N₀ = V` (`Sum.inl`) and
`N'₁ = N₁ ⊔ A₁`, `N₁ = V` (`Sum.inr ∘ Sum.inl`), `A₁` the other qudits of `Q₁`, `Q₂`. -/
abbrev CFQudits (b : ℕ) (V A₁ : Type) : Type := Σ _ : Fin b, V ⊕ (V ⊕ A₁)

/-- The qudits `N₀^{⊔b̄}` (the inputs `N_in`). -/
def n0Emb (b : ℕ) : (Σ _ : Fin b, V) ↪ CFQudits b V A₁ :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _) fun _ => Function.Embedding.inl

/-- The qudits `N'₁^{⊔b̄}`. -/
def n1pEmb (b : ℕ) : (Σ _ : Fin b, V ⊕ A₁) ↪ CFQudits b V A₁ :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _) fun _ => Function.Embedding.inr

/-- The qudits `N₁^{⊔b̄} ⊆ N'₁^{⊔b̄}` (the outputs `N_out`). -/
def n1Emb (b : ℕ) : (Σ _ : Fin b, V) ↪ CFQudits b V A₁ :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _)
    fun _ => Function.Embedding.inl.trans Function.Embedding.inr

/-- The basis map of `CX^{⊗([n]^u)^{⊔b̄}}` with controls `N₀^{⊔b̄}` and targets `N₁^{⊔b̄}`
(Definition 7.6, Item 2(c)): `x_{(b, N₁, v)} ↦ x_{(b, N₁, v)} + x_{(b, N₀, v)}`. -/
def cfCXMap {b : ℕ} (x : CFQudits b V A₁ → F) : CFQudits b V A₁ → F
  | ⟨i, Sum.inr (Sum.inl v)⟩ => x ⟨i, Sum.inr (Sum.inl v)⟩ + x ⟨i, Sum.inl v⟩
  | p => x p

/-- The postselection coordinates of `Q_{G, D_in, D_out, T}` (Definition 7.6, Item 2): the block
`F^{N₀^{⊔b̄}}` of the `CF_{Z,F}` gate and `b̄` copies of those of `Q₁` and of `Q₂`. -/
abbrev CFPost (F : Type) (b : ℕ) (V M₁ M₂ : Type) : Type :=
  ((Σ _ : Fin b, V) → F) ⊕ ((Σ _ : Fin b, M₁) ⊕ (Σ _ : Fin b, M₂))

/-- **The circuit `Q_{G, D_in, D_out, T}` of Definition 7.6, Item 2** (for `G = CF_{Z,f}` on `b̄`
qudits), given the function `F` of Equation (56), the gadgets `Q₁` (for `Init_Z^{⊗K}`) and `Q₂`
(for `I_K`) on `N'₁ = V ⊕ A₁`, and `T ≥ T₁ + T₂ + 3`. Time step `t` of the paper is index `t − 1`:
(a) step 1: `Init_Z` on `N'₁^{⊔b̄}` and `CF_{Z,F}` on `N₀^{⊔b̄}`; (b) steps `2, …, T₁ + 1`:
`(Q₁)^{⊔b̄}` on `N'₁^{⊔b̄}`; (c) step `T₁ + 2`: transversal `CX` from `N₀^{⊔b̄}` to `N₁^{⊔b̄}`;
(d) step `T₁ + 3`: `Init_Z` on `N₀^{⊔b̄}`, then idle; (e) steps `T − T₂ + 1, …, T`: `(Q₂)^{⊔b̄}`. -/
noncomputable def cfCircuit (b : ℕ) {M₁ M₂ : Type} {T₁ T₂ : ℕ}
    (Fmap : ((Σ _ : Fin b, V) → F) → ((Σ _ : Fin b, V) → F))
    (Q₁ : Circuit F (V ⊕ A₁) V V M₁ T₁) (Q₂ : Circuit F (V ⊕ A₁) V V M₂ T₂) (T : ℕ) :
    Circuit F (CFQudits b V A₁) (Σ _ : Fin b, V) (Σ _ : Fin b, V) (CFPost F b V M₁ M₂) T where
  inE := n0Emb b
  outE := n1Emb b
  step t ζ :=
    if h₀ : t.val = 0 then
      placeSup (n0Emb b) (AdvFTQC.ErrorCorrection.cfZOn Fmap fun y => ζ (Sum.inl y)) ∘ₗ placeSup (n1pEmb b) (AdvFTQC.Gadgets.initZ _)
    else if h₁ : t.val ≤ T₁ then
      placeSup (n1pEmb b) (AdvFTQC.Gadgets.supPi fun i =>
        Q₁.step ⟨t.val - 1, by omega⟩ fun j => ζ (Sum.inr (Sum.inl ⟨i, j⟩)))
    else if t.val = T₁ + 1 then AdvFTQC.Gadgets.sandwich (basisMapOp cfCXMap) (basisMapOp cfCXMap)ᴴ
    else if t.val = T₁ + 2 then placeSup (n0Emb b) (AdvFTQC.Gadgets.initZ _)
    else if h₂ : T - T₂ ≤ t.val then
      placeSup (n1pEmb b) (AdvFTQC.Gadgets.supPi fun i =>
        Q₂.step ⟨t.val - (T - T₂), by have := t.isLt; omega⟩ fun j => ζ (Sum.inr (Sum.inr ⟨i, j⟩)))
    else LinearMap.id

/-- `Enc₀ : F^K → C_Z` is linear with `Enc₀(x) ∈ Enc(x)` for every `x` (Definition 7.6, Item 2(a)). -/
def IsEnc0 (D : EncodedCode F V K Empty) (Enc0 : (K → F) →ₗ[F] (V → F)) : Prop :=
  ∀ x, Enc0 x - D.enc (Sum.elim x 0) ∈ D.stab

/-- `|y₀ − Enc(x)| = min_{y ∈ Enc(x)} |y₀ − y|`, the Hamming distance from `y₀` to the coset
`Enc(x)` (footnote 17). -/
noncomputable def cosetDist (D : EncodedCode F V K Empty) (y : V → F) (x : K → F) : ℕ :=
  ⨅ s : D.stab, hammingDist y (D.enc (Sum.elim x 0) + s)

/-- `x_min` satisfies Equation (54) (`x_min(y₀) ∈ argmin_x |y₀ − Enc(x)|`) and Equation (55)
(`x_min(y₀ + y'₀) = x_min(y₀) + x'₀` whenever `y'₀ ∈ Enc(x'₀)`), Definition 7.6, Item 2(a). -/
def IsXmin (D : EncodedCode F V K Empty) (xmin : (V → F) → (K → F)) : Prop :=
  (∀ y x, cosetDist D y (xmin y) ≤ cosetDist D y x) ∧
  ∀ y x₀ y₀, y₀ - D.enc (Sum.elim x₀ 0) ∈ D.stab → xmin (y + y₀) = xmin y + x₀

/-- `x_min^{⊔b̄}`: `x_min` applied to each block. -/
def xminPow (b : ℕ) (xmin : (V → F) → (K → F)) (y : (Σ _ : Fin b, V) → F) :
    (Σ _ : Fin b, K) → F :=
  fun p => xmin (fun v => y ⟨p.1, v⟩) p.2

/-- `(Enc₀)^{⊔b̄}`: `Enc₀` applied to each block. -/
def enc0Pow (b : ℕ) (Enc0 : (K → F) →ₗ[F] (V → F)) (x : (Σ _ : Fin b, K) → F) :
    (Σ _ : Fin b, V) → F :=
  fun p => Enc0 (fun κ => x ⟨p.1, κ⟩) p.2

/-- **The function `F` of Equation (56)**:
`F = (Enc₀)^{⊔b̄} ∘ (ϕ^{-1}_{q,q'})^{⊔b̄} ∘ f ∘ ϕ^{⊔b̄}_{q,q'} ∘ (x_min)^{⊔b̄}`. -/
def cfMap {F' : Type} [Field F'] [Algebra F F'] (b : ℕ) (Enc0 : (K → F) →ₗ[F] (V → F))
    (φ : (K → F) ≃ₗ[F] F') (f : (Fin b → F') → (Fin b → F')) (xmin : (V → F) → (K → F))
    (y : (Σ _ : Fin b, V) → F) : (Σ _ : Fin b, V) → F :=
  enc0Pow b Enc0 ((phiLabels (Fin b) φ).symm (f (phiLabels (Fin b) φ (xminPow b xmin y))))

end Item2

end AdvFTQC.AlphabetReduction
