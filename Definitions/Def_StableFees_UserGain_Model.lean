import Mathlib
open MeasureTheory

namespace StableFees.UserGain

/-- The k-th highest of a finite vector, counting repeated entries. Used with `1 ≤ k ≤ m`. -/
noncomputable def kthHighest {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  sSup {t : ℝ | k ≤ (Finset.univ.filter (fun j => t ≤ x j)).card}

/-- A bidder wins precisely when their bid beats the K-th highest other bid.
The uniform price is the lowest winning bid. -/
noncomputable def payoff (K : ℕ) {m : ℕ} (v b : ℝ) (x : Fin m → ℝ) : ℝ :=
  if kthHighest x K < b then v - min b (kthHighest x (K - 1)) else 0

/-- Best attainable payoff over admissible bids, less the truthful payoff. -/
noncomputable def gain (K : ℕ) (Vbar : ℝ) {m : ℕ} (v : ℝ) (x : Fin m → ℝ) : ℝ :=
  (⨆ b : Set.Icc (0 : ℝ) Vbar, payoff K v (b : ℝ) x) - payoff K v v x

/-- Expected gain from strategic bidding of a bidder with value `v` facing `m` other active
users whose values are i.i.d. with law `μ` and who bid truthfully: the best expected payoff over
bids `b ∈ [0, V̄]`, chosen without seeing the others' bids, less the expected truthful payoff. -/
noncomputable def expectedGain (K : ℕ) (Vbar : ℝ) (μ : Measure ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  (⨆ b : Set.Icc (0 : ℝ) Vbar,
      ∫ x, payoff K v (b : ℝ) x ∂(Measure.pi fun _ : Fin m => μ)) -
    ∫ x, payoff K v v x ∂(Measure.pi fun _ : Fin m => μ)

/-- Distribution of one active user's value. -/
noncomputable def valueLaw (Vbar : ℝ) (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 Vbar)).withDensity (fun v => ENNReal.ofReal (g v))

/-- The paper's standing assumptions on a continuous, strictly positive density. -/
def ValueDensity (Vbar : ℝ) (g : ℝ → ℝ) (ε : ℝ) : Prop :=
  0 < Vbar ∧ ContinuousOn g (Set.Icc 0 Vbar) ∧ 0 < ε ∧
    (∀ v ∈ Set.Icc 0 Vbar, ε ≤ g v) ∧ ∫ v in Set.Icc 0 Vbar, g v = 1

end StableFees.UserGain
