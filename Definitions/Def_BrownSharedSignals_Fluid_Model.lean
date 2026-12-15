import Definitions.Def_BrownSharedSignals_Fluid_ControlledProcess

open scoped BigOperators
noncomputable section

namespace BrownSharedSignals.Fluid

/-- §2. Finite nonempty carriers are numbered by `Fin (size + 1)`.
Period `t = 0` is the source's period 1; `T` is terminal. -/
structure Model (N T : ℕ) where
  horizon_pos : 0 < T
  stateSize : Fin N → ℕ
  signalSize : ℕ
  project : (i : Fin N) → ControlledProcess (Fin (stateSize i + 1)) (Fin (signalSize + 1))
  signal : ℕ → Fin (signalSize + 1) → Arlib.Probability.FinDist (Fin (signalSize + 1))
  consumption : (t : ℕ) → (i : Fin N) → Fin (stateSize i + 1) → Fin (signalSize + 1) → ℝ → ℝ
  consumption_zero : ∀ t i s z, consumption t i s z 0 = 0
  consumption_pos : ∀ t i s z a, a ∈ (project i).actions t s z → a ≠ 0 → 0 < consumption t i s z a
  budget : ℕ → Fin (signalSize + 1) → ℝ
  budget_nonneg : ∀ t z, 0 ≤ budget t z
  initialState : (i : Fin N) → Fin (stateSize i + 1)
  initialSignal : Fin (signalSize + 1)

variable {N T : ℕ}
abbrev State (M : Model N T) := (i : Fin N) → Fin (M.stateSize i + 1)
abbrev Signal (M : Model N T) := Fin (M.signalSize + 1)
abbrev History (M : Model N T) (t : ℕ) := Fin (t + 1) → Signal M
abbrev current (M : Model N T) {t : ℕ} (h : History M t) := h (Fin.last t)
abbrev Action (M : Model N T) (t : ℕ) (i : Fin N) (s : Fin (M.stateSize i + 1)) (z : Signal M) :=
  {a : ℝ // a ∈ (M.project i).actions t s z}
abbrev Actions (M : Model N T) (t : ℕ) (s : State M) (z : Signal M) :=
  (i : Fin N) → Action M t i (s i) z

instance actionFintype (M : Model N T) (t : ℕ) (i : Fin N)
    (s : Fin (M.stateSize i + 1)) (z : Signal M) : Fintype (Action M t i s z) :=
  Finset.fintypeCoeSort ((M.project i).actions t s z)

abbrev actionVector (M : Model N T) {t : ℕ} {s : State M} {z : Signal M}
    (a : Actions M t s z) : Fin N → ℝ := fun i => (a i).val

def reward (M : Model N T) (t : ℕ) (s : State M) (z : Signal M) (a : Fin N → ℝ) : ℝ :=
  ∑ i, (M.project i).reward t (s i) z (a i)
def consumption (M : Model N T) (t : ℕ) (s : State M) (z : Signal M) (a : Fin N → ℝ) : ℝ :=
  ∑ i, M.consumption t i (s i) z (a i)
def FeasibleAction (M : Model N T) (t : ℕ) (s : State M) (z : Signal M) (a : Actions M t s z) : Prop :=
  consumption M t s z (actionVector M a) ≤ M.budget t z

/-- The actual one-step law: the exogenous signal law times the local product. -/
def transition (M : Model N T) (t : ℕ) (s : State M) (z : Signal M)
    (a : Fin N → ℝ) (s' : State M) (z' : Signal M) : ℝ :=
  M.signal t z z' * ∏ i, (M.project i).transition t (s i) z (a i) (s' i)

def initialHistory (M : Model N T) : History M 0 := fun _ => M.initialSignal

/-- Rooted signal-history probability. This is zero on histories with a different initial signal. -/
def historyProb (M : Model N T) : (t : ℕ) → History M t → ℝ
  | 0, h => if h 0 = M.initialSignal then 1 else 0
  | t + 1, h => historyProb M t (Fin.init h) * M.signal t (h (Fin.last t).castSucc) (h (Fin.last (t+1)))

/-- Uniform-in-N bounds are supplied outside a family; only actual periods and actions count. -/
def Bounded (M : Model N T) (rlo rhi blo bhi : ℝ) : Prop :=
  rlo ≤ rhi ∧ 0 < blo ∧ blo ≤ bhi ∧
  ∀ t < T, ∀ i s z (a : Action M t i s z),
    (rlo ≤ (M.project i).reward t s z a.val ∧ (M.project i).reward t s z a.val ≤ rhi) ∧
    (a.val ≠ 0 → blo ≤ M.consumption t i s z a.val ∧ M.consumption t i s z a.val ≤ bhi)

end BrownSharedSignals.Fluid
