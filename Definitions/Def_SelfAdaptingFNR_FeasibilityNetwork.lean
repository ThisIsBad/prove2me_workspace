import Mathlib
import Definitions.Def_SelfAdaptingFNR_WDP

open scoped Classical

namespace SelfAdaptingFNR

variable {J K T : ℕ}

/-- A **layered network for period `t`** of a WDP (Nadarajah & Cire, *Self-Adapting Network
Relaxations for Weakly Coupled MDPs*, SSRN 4081430, Aug. 2023, §3.1, p.12, and §4.1, pp.16–17):
`J + 1` finite layers `𝒱_{t,1}, …, 𝒱_{t,J+1}`, a single root forming the first layer, and arcs
`(vⱼ, sⱼ, aⱼ, vⱼ₊₁)` from layer `j` to layer `j + 1`, each labelled by a component state–action
pair `(sⱼ, aⱼ)` with `aⱼ ∈ 𝒜_{t,j}(sⱼ)`.

**Formalization Note.** Layers are indexed by `Fin (J + 1)` (the paper's layer `j` is the index
`+ 1`); the arcs of component `j : Fin J` go from layer `j.castSucc` to layer `j.succ`. Arcs are
given by the partial successor map `succ j v s a : Option (V j.succ)`: a node–state–action triple
`(v, sⱼ, aⱼ)` carries at most one arc, as p.17 states ("each node-state-action triple is unique"),
and the FNR variables `y_{t,j}(v, sⱼ, aⱼ)` are indexed by such triples. The single root is the
paper's `|𝒱_{t,1}| = 1` (p.ec8). -/
structure LayeredNetwork (M : WDP J K T) (t : ℕ) where
  /-- The node layers `𝒱_{t,1}, …, 𝒱_{t,J+1}`. -/
  V : Fin (J + 1) → Type
  instFintypeV : ∀ i, Fintype (V i)
  /-- The root, the unique node of the first layer. -/
  root : V 0
  root_unique : ∀ v : V 0, v = root
  /-- `succ j v s a = some v'` iff `(v, s, a, v')` is an arc of component `j`. -/
  succ : (j : Fin J) → V j.castSucc → M.S t j → M.Act t j → Option (V j.succ)
  /-- Arc labels are component-feasible state–action pairs. -/
  succ_feasible : ∀ (j : Fin J) (v : V j.castSucc) (s : M.S t j) (a : M.Act t j) (v' : V j.succ),
    succ j v s a = some v' → a ∈ M.A t j s

attribute [instance] LayeredNetwork.instFintypeV

/-- A **path** of a layered network: a sequence of `J` arcs `((vⱼ, sⱼ, aⱼ, vⱼ₊₁), j ∈ 𝒥)` starting
at the root (layer 1) and ending at layer `J + 1` (p.12). It is recorded by its nodes
`node i` (one per layer) and its labels `(st j, act j)`. -/
def LayeredNetwork.Path {M : WDP J K T} {t : ℕ} (N : LayeredNetwork M t) : Type :=
  {q : ((i : Fin (J + 1)) → N.V i) × ((j : Fin J) → M.S t j) × ((j : Fin J) → M.Act t j) //
    q.1 0 = N.root ∧ ∀ j : Fin J, N.succ j (q.1 j.castSucc) (q.2.1 j) (q.2.2 j) = some (q.1 j.succ)}

noncomputable instance LayeredNetwork.instFintypePath {M : WDP J K T} {t : ℕ}
    (N : LayeredNetwork M t) : Fintype N.Path := by
  unfold LayeredNetwork.Path; infer_instance

/-- The nodes of a path, one per layer. -/
def LayeredNetwork.Path.node {M : WDP J K T} {t : ℕ} {N : LayeredNetwork M t} (p : N.Path) :
    (i : Fin (J + 1)) → N.V i := p.1.1

/-- The component states of a path's labels. -/
def LayeredNetwork.Path.st {M : WDP J K T} {t : ℕ} {N : LayeredNetwork M t} (p : N.Path) :
    (j : Fin J) → M.S t j := p.1.2.1

/-- The component actions of a path's labels. -/
def LayeredNetwork.Path.act {M : WDP J K T} {t : ℕ} {N : LayeredNetwork M t} (p : N.Path) :
    (j : Fin J) → M.Act t j := p.1.2.2

/-- The **state–action pair represented by a path**: the sequence of its arc labels
`((s₁,a₁), …, (s_J,a_J))`, read as the WDP pair `(s, a)`. -/
def LayeredNetwork.Path.labels {M : WDP J K T} {t : ℕ} {N : LayeredNetwork M t} (p : N.Path) :
    ((j : Fin J) → M.S t j) × ((j : Fin J) → M.Act t j) := (p.st, p.act)

/-- **Feasibility network of `𝓕_t`** (pp.3, 12, 16): a layered network whose paths represent the
feasible state–action pairs of the WDP and vice versa (p.3: "each of its paths represents a
feasible state–action pair of the WDP and vice versa"), i.e. the map sending a path to its labels
is a bijection from the path set `𝒫_t` onto `𝓕_t`. -/
def LayeredNetwork.IsFeasibilityNetwork {M : WDP J K T} {t : ℕ} (N : LayeredNetwork M t) : Prop :=
  Function.Injective (fun p : N.Path => p.labels) ∧
    Set.range (fun p : N.Path => p.labels) = M.feasiblePairs t

end SelfAdaptingFNR
