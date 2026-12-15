import Mathlib
set_option autoImplicit false

namespace ObliviousAdaptive172.Parallel

/-- An online transition system. Histories retain the past, as needed for the synthetic
quantile property in §3.3. No information about the algorithm occurs in legality. -/
structure HistoryModel (U : Type) where
  permitted : List U → U → Prop

variable {U W : Type}

def HistoryModel.Legal (M : HistoryModel U) (h : List U) : Prop :=
  ∀ i (hi : i < h.length), M.permitted (h.take i) (h[i]'hi)

def HistoryModel.Monotone (M : HistoryModel U) (P : List U → Prop) : Prop :=
  ∀ h e, M.Legal (h ++ e) → P h → P (h ++ e)

def HistoryModel.Stable (M : HistoryModel U) (valid : List U → W → Prop)
    (h : List U) (w : W) : Prop :=
  ∀ e, M.Legal (h ++ e) → valid (h ++ e) w

/-- Specialization to ordinary legal insertions or deletions on a fixed vertex set.
The generic theorems also allow directed graphs, fixed weighted graphs, and history states. -/
inductive GraphMode
  | incremental | decremental

noncomputable def edgeUpdate {n : ℕ} (mode : GraphMode) (G : SimpleGraph (Fin n))
    (u : Fin n × Fin n) : SimpleGraph (Fin n) :=
  match mode with
  | .incremental => SimpleGraph.fromEdgeSet (insert (Sym2.mk u.1 u.2) G.edgeSet)
  | .decremental => SimpleGraph.fromEdgeSet (G.edgeSet \ {Sym2.mk u.1 u.2})

noncomputable def graphHistoryModel {n : ℕ} (mode : GraphMode)
    (G₀ : SimpleGraph (Fin n)) : HistoryModel (Fin n × Fin n) where
  permitted h u :=
    let G := h.foldl (edgeUpdate mode) G₀
    u.1 ≠ u.2 ∧ match mode with
      | .incremental => ¬ G.Adj u.1 u.2
      | .decremental => G.Adj u.1 u.2

/-- Optional deadline, including time zero. `none` means no hit in the finite run. -/
noncomputable def firstHit (P : List U → Prop) (h : List U) : Option ℕ := by
  classical
  exact (List.range (h.length + 1)).find? (fun t => P (h.take t))

end ObliviousAdaptive172.Parallel
