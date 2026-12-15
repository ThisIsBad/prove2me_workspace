import Mathlib
import Definitions.Def_LPCommunity_LPRecovery_Setting
import Definitions.Def_LPCommunity_MinBisect_Setting

open Finset
open scoped Classical

namespace LPCommunity.SBMRecovery

/-! §4 of Del Pia, Khajavirad, Kunisky, *Linear Programming and Community Detection*
(arXiv:2006.03213v2): the random-graph laws of pp. 13–14, the Erdős–Rényi law `G_{n,p}` and the
stochastic block model `G_{n,p,q}` (a uniformly random bisection, then independent edges).
Bisections and `sameSide` come from `LPCommunity.MinBisect`; the metric relaxation (LP-P) and LP
recovery from `LPCommunity.LPRecovery`. Vertices are `Fin n` (the paper's {1,…,n}, shifted to
0-based). -/

/-- A real number clamped into `[0, 1]`, used as an edge probability. -/
noncomputable def clamp01 (p : ℝ) : ℝ := max 0 (min 1 p)

/-- The unordered pairs `{i, j}` of `Fin n`, listed as `(i, j)` with `i < j`. -/
noncomputable def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p : Fin n × Fin n => p.1 < p.2

/-- Probability of the graph `G` when each pair `{i, j}` (`i < j`) is an edge independently with
probability `r i j` (clamped into `[0, 1]`). -/
noncomputable def edgeWeight {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n → Fin n → ℝ) : ℝ :=
  ∏ p ∈ pairs n, if G.Adj p.1 p.2 then clamp01 (r p.1 p.2) else 1 - clamp01 (r p.1 p.2)

/-- `ℙ_{G ∼ G_{n,p}}[E(G)]`: the probability of the event `E` under the Erdős–Rényi law `G_{n,p}`
(every pair is an edge independently with probability `p`). -/
noncomputable def erProb (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G : SimpleGraph (Fin n), edgeWeight G (fun _ _ => p) * (if E G then 1 else 0)

/-- The bisections of `Fin n`, each recorded by its side `V1`. -/
noncomputable def bisections (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun S : Finset (Fin n) => LPCommunity.MinBisect.IsBisection n S

/-- `ℙ_{G ∼ G_{n,p,q}}[E(V1, G)]` (p. 13): choose a bisection `V1, V1ᶜ` uniformly at random, then
draw each pair inside a side with probability `p` and each pair across with probability `q`,
independently. The event may depend on the drawn planted side `V1` and on the graph `G`. -/
noncomputable def sbmProb (n : ℕ) (p q : ℝ) (E : Finset (Fin n) → SimpleGraph (Fin n) → Prop) : ℝ :=
  (1 / ((bisections n).card : ℝ)) *
    ∑ V1 ∈ bisections n, ∑ G : SimpleGraph (Fin n),
      edgeWeight G (fun i j => if LPCommunity.MinBisect.sameSide V1 i j then p else q) * (if E V1 G then 1 else 0)

end LPCommunity.SBMRecovery
