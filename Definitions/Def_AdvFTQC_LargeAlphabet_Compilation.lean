import Mathlib
import Definitions.Def_AdvFTQC_LargeAlphabet_LogicalOps

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-!
# Logical circuit compilation: hypercube blocks, transversal applications and postselected runs

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 6.10 (p. 69), Lemma 6.11 (transversal structure, p. 69),
Lemma 6.12 (the gate `Swap`, p. 69), Fact 6.13 (p. 70), Claim 6.14 and the proof of Lemma 6.11
(hypercube arrangement of the data blocks, p. 70), Definition 3.18 (`Q[ζ](·)`, `Q[*]`, p. 26).

**Formalization Note.**
* `b̄ = 2 · 4^u`; the logical qudits `K_{[b̄]} = K_1 ⊔ ⋯ ⊔ K_{b̄}`, `K_b = [k]^u`, are
  `Lg u k = Fin b̄ × (Fin u → Fin k)` (block `b`, position `κ`), and `K_{[3]} = Fin 3 × (Fin u → Fin k)`
  is the sub-register of the first three blocks (`emb3`).
* `K|_{i→j} = {κ : κ_i = j}` (Definition 6.10); the transversal application of an `m`-qudit gate to
  `K_{b_1}|_{i→j_1}, …, K_{b_m}|_{i→j_m}` applies it to the `m`-tuples
  `((b_1, κ[i ↦ j_1]), …, (b_m, κ[i ↦ j_m]))` for every `κ ∈ [k]^{[u]∖{i}}` (labels agreeing off `i`).
  `transPos i j κ` is `κ[i ↦ j]`.
* `IsTransversalLayer` is the structure required of every time step `Q̄'_t` in Lemma 6.11: all
  gates are `X*` gates; or all are `Z*` gates; or all are calls to one gate `G` of
  `{H, H†, CX^a, CCX^a, Init_X, Init_Z}` (`a` fixed) forming complete transversal applications to
  sets `K_b|_{i→j}` for one direction `i`; or the step is a single gate `CF_{α,f}` with
  `f : F_q^{K_B} → F_q^{K_B}` on the qudits `K_B = ⊔_{b ∈ B} K_b` of a set `B` of blocks.
* `Q.postRun ζ` is the superoperator `Q[ζ](·) : C^{F^{N_in}×F^{N_in}} → C^{F^{N_out}×F^{N_out}}` of the
  `ζ`-postselected circuit (no fault), `ρ ↦ tr_{N∖N_out}(Q_T[ζ] ⋯ Q_1[ζ](ρ ⊗ |0⟩⟨0|_{N∖N_in}))`;
  the set `Q̄[*](·)` of footnote 18 is `{Q.postRun ζ : ζ}`.
* Lemma 6.12's circuits over `{Swap}` are given by their layers of disjoint pairs of qudits;
  `Swap|x_1, x_2⟩ = |x_2, x_1⟩`.
* A sequence of gates `g_1, …, g_m` applied one after the other is `gateSeqSup [g_1, …, g_m]`
  (`g_1` first).
* The hypercube arrangement of the proof of Lemma 6.11: the data blocks `K_1, …, K_{4^u}` form a
  `u`-dimensional hypercube of side 4, `[4k]^u ≅ ([4] × [k])^u ≅ K_data` (block `(⌊x_i/k⌋)_i ∈ [4]^u`
  numbered in base 4, position `(x_i mod k)_i`), and `[2^s]^u ⊆ [4k]^u` for `2^s ≤ 4k`.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `b̄ = 2 · 4^u` (Lemma 6.11). -/
abbrev bbar (u : ℕ) : ℕ := 2 * 4 ^ u

/-- The logical qudits `K_{[b̄]} = K_1 ⊔ ⋯ ⊔ K_{b̄}`, `K_b = [k]^u`. -/
abbrev Lg (u k : ℕ) : Type := Fin (bbar u) × (Fin u → Fin k)

/-- `K_{[3]} ⊆ K_{[b̄]}`: the first three blocks (`3 ≤ b̄` for `u ≥ 1`). -/
def emb3 {u : ℕ} (k : ℕ) (hu : 4 ≤ u) : (Fin 3 × (Fin u → Fin k)) ↪ Lg u k :=
  (Fin.castLEEmb (by
      have h : 4 ^ 1 ≤ 4 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [pow_one] at h
      show 3 ≤ 2 * 4 ^ u
      omega)).prodMap (Function.Embedding.refl _)

/-- **`K|_{i→j} = {κ ∈ K : κ_i = j}`** (Definition 6.10, p. 69). -/
def kSlice {u k : ℕ} (i : Fin u) (j : Fin k) : Finset (Fin u → Fin k) :=
  Finset.univ.filter fun κ => κ i = j

/-- `κ[i ↦ j]`: the position of `K|_{i→j}` whose other coordinates are `κ`. -/
def transPos {u k : ℕ} (i : Fin u) (j : Fin k) (κ : {i' // i' ≠ i} → Fin k) : Fin u → Fin k :=
  fun i' => if h : i' = i then j else κ ⟨i', h⟩

section Layers

variable {u k : ℕ} {M : Type}

/-- A time step (list of gates) with the **transversal structure** of Lemma 6.11 (p. 69). -/
def IsTransversalLayer (layer : List (Gate F (Lg u k) M)) : Prop :=
  layer.Nodup ∧
  ((∀ g ∈ layer, ∃ a v, g = Gate.pauliX a v) ∨
   (∀ g ∈ layer, ∃ a v, g = Gate.pauliZ a v) ∨
   (∃ (dg : Bool) (i : Fin u) (S : Finset (Fin (bbar u) × Fin k)), ∀ g,
      g ∈ layer ↔ ∃ s ∈ S, ∃ κ, g = Gate.had dg (s.1, transPos i s.2 κ)) ∨
   (∃ (α : Bool) (i : Fin u) (S : Finset (Fin (bbar u) × Fin k)), ∀ g,
      g ∈ layer ↔ ∃ s ∈ S, ∃ κ, g = Gate.init α (s.1, transPos i s.2 κ)) ∨
   (∃ (a : F) (i : Fin u) (S : Finset (Fin 2 → Fin (bbar u) × Fin k)), ∀ g,
      g ∈ layer ↔ ∃ s ∈ S, ∃ κ, ∃ e : Fin 2 ↪ Lg u k,
        (∀ r, e r = ((s r).1, transPos i (s r).2 κ)) ∧ g = Gate.cx a e) ∨
   (∃ (a : F) (i : Fin u) (S : Finset (Fin 3 → Fin (bbar u) × Fin k)), ∀ g,
      g ∈ layer ↔ ∃ s ∈ S, ∃ κ, ∃ e : Fin 3 ↪ Lg u k,
        (∀ r, e r = ((s r).1, transPos i (s r).2 κ)) ∧ g = Gate.ccx a e) ∨
   (∃ (α : Bool) (B : Finset (Fin (bbar u))) (m : ℕ) (f : (Fin m → F) → (Fin m → F))
      (e : Fin (max m m) ↪ Lg u k) (b : (Fin (max m m) → F) ↪ M),
      (∀ x, x ∈ Set.range e ↔ x.1 ∈ B) ∧ layer = [Gate.cf α m m f e b]))

/-- `Q` has **transversal structure** (Lemma 6.11): `Q` uses gate set `G` (Definition 3.18) through
time steps that each have the transversal structure. -/
def Circuit.HasTransversalStructure {I O : Type} {T : ℕ} (Q : Circuit F (Lg u k) I O M T) : Prop :=
  ∃ layers : Fin T → List (Gate F (Lg u k) M),
    (∀ t, (layers t).Pairwise fun g h => Disjoint g.qudits h.qudits) ∧
    (∀ t ζ, Q.step t ζ = layerSup (layers t) ζ) ∧
    (∀ x : M, ∃! p : Σ t : Fin T, Fin (layers t).length,
      x ∈ ((layers p.1).get p.2).postCoords) ∧
    ∀ t, IsTransversalLayer (layers t)

end Layers

section GateSets

variable {N M : Type}

/-- The full gate set `G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}` (Theorem 6.1). -/
def IsGateG (_ : Gate F N M) : Prop := True

/-- The gate set `{Init_Z, X*, CCX*}` (Claim 6.14). -/
def IsInitZXCCX : Gate F N M → Prop
  | Gate.init false _ => True
  | Gate.pauliX _ _ => True
  | Gate.ccx _ _ => True
  | _ => False

/-- The gate set `{X*, Z*, CX*, CCX*, Init*, CF*}` (Lemma 6.19): every gate of `G` except `H*`. -/
def IsGateNoH : Gate F N M → Prop
  | Gate.had _ _ => False
  | _ => True

end GateSets

section Runs

variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- The superoperator `Q[ζ](·)` of the `ζ`-postselected circuit without faults (Definition 3.18,
p. 26): `ρ ↦ tr_{N∖N_out}((Q_T[ζ] ∘ ⋯ ∘ Q_1[ζ])(ρ ⊗ |0⟩⟨0|_{N∖N_in}))`, through its action on the
matrix units `|x⟩⟨x'|`. -/
noncomputable def Circuit.postRun (Q : Circuit F N I O M T) (ζ : M → ℂ) : SupOp F I O :=
  ofLiouville fun aa xx =>
    ptraceTo Q.outE ((List.finRange T).foldl (fun X t => Q.step t ζ X)
      (embedZero Q.inE (Matrix.single xx.1 xx.2 1))) aa.1 aa.2

/-- The gates `g_1, …, g_m` applied one after the other (`g_1` first), with postselection `ζ`. -/
noncomputable def gateSeqSup (gs : List (Gate F N M)) (ζ : M → ℂ) : SupOp F N N :=
  gs.foldl (fun acc g => g.sup ζ ∘ₗ acc) LinearMap.id

end Runs

section Swaps

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The gate `Swap` on the qudits `a, b`: `Swap|x_a, x_b⟩ = |x_b, x_a⟩` (Lemma 6.12, p. 69), as the
channel `ρ ↦ U ρ U†`. -/
noncomputable def swapSup (a b : S) : SupOp F S S :=
  sandwich (basisMapOp fun x : S → F => x ∘ Equiv.swap a b)
    (basisMapOp fun x : S → F => x ∘ Equiv.swap a b)ᴴ

/-- One time step of `Swap` gates on the listed pairs of qudits. -/
noncomputable def swapLayerSup (ps : List (S × S)) : SupOp F S S :=
  ps.foldr (fun p acc => swapSup p.1 p.2 ∘ₗ acc) LinearMap.id

/-- The circuit over `{Swap}` with time steps `layers 0, …, layers (T−1)`, as a superoperator. -/
noncomputable def swapCircuitSup {T : ℕ} (layers : Fin T → List (S × S)) : SupOp F S S :=
  (List.finRange T).foldl (fun acc t => swapLayerSup (layers t) ∘ₗ acc) LinearMap.id

end Swaps

section Hypercube

/-- The hypercube arrangement of the data blocks (proof of Lemma 6.11, p. 70): the position
`x ∈ [2^s]^u ⊆ [4k]^u` (for `2^s ≤ 4k`) is the logical qudit of block `(⌊x_i / k⌋)_{i} ∈ [4]^u`
(numbered in base 4 among the first `4^u` blocks, the data blocks) at position
`(x_i mod k)_i ∈ [k]^u`. -/
def hyperEmb {u k s : ℕ} (h : 2 ^ s ≤ 4 * k) : (Fin u → Fin (2 ^ s)) ↪ Lg u k :=
  (Function.Embedding.piCongrRight fun _ => Fin.castLEEmb h).trans
    ((Equiv.arrowCongr (Equiv.refl (Fin u)) finProdFinEquiv.symm).toEmbedding.trans
      ((Equiv.arrowProdEquivProdArrow (Fin u) (fun _ => Fin 4) (fun _ => Fin k)).toEmbedding.trans
        (((finFunctionFinEquiv).toEmbedding.trans (Fin.castLEEmb (by show 4 ^ u ≤ 2 * 4 ^ u; omega))).prodMap
          (Function.Embedding.refl _))))

end Hypercube

section Channels

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Classical in
/-- `ρ ↦ ρ ⊗ |0⟩⟨0|^{⊗ Y ∖ e(X)}`: the qudits `X` placed on `e(X) ⊆ Y`, the other qudits of `Y`
initialized to `|0⟩⟨0|` (Lemma 6.19, `Ō_{D→D'}`). -/
noncomputable def padSup (e : X ↪ Y) : SupOp F X Y :=
  ofLiouville fun yy xx =>
    if yy.1 ∘ e = xx.1 ∧ yy.2 ∘ e = xx.2 ∧ ∀ v, v ∉ Set.range e → yy.1 v = 0 ∧ yy.2 v = 0
    then 1 else 0

open Classical in
/-- `ρ ↦ tr_{Y ∖ e(X)}(ρ)`: the partial trace onto the qudits `e(X) ⊆ Y`, relabelled by `X`
(Lemma 6.19, `Ō_{D'→D}`). -/
noncomputable def ptraceSup (e : X ↪ Y) : SupOp F Y X :=
  ofLiouville fun aa yy =>
    if yy.1 ∘ e = aa.1 ∧ yy.2 ∘ e = aa.2 ∧ ∀ v, v ∉ Set.range e → yy.1 v = yy.2 v then 1 else 0

/-- `⊗_{x ∈ X} O_x`: single-qudit superoperators `O_x` applied to every qudit `x`. -/
noncomputable def prodSup (O : X → SupOp F Unit Unit) : SupOp F X X :=
  ofLiouville fun yy xx => ∏ x, liouville (O x) ((fun _ => yy.1 x), (fun _ => yy.2 x))
    ((fun _ => xx.1 x), (fun _ => xx.2 x))

end Channels

end AdvFTQC.LargeAlphabet
