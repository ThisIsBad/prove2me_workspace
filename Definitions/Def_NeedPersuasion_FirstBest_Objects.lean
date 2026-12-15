import Mathlib
import Definitions.Def_NeedPersuasion_FirstBest_Model

namespace NeedPersuasion.FirstBest

/-- W_L(x) = W_L(π_x), the low-need welfare of the threshold policy x (p. 16). -/
noncomputable def WLx (M : Model) (x : ℝ) : ℝ := WL M (thresholdPolicy M x)

/-- W_H(x) = W_H(π_x), the high-need welfare of the threshold policy x (p. 16). -/
noncomputable def WHx (M : Model) (x : ℝ) : ℝ := WH M (thresholdPolicy M x)

/-- J(x) = J(π_x), the (JOIN) value of the threshold policy x (p. 16). -/
noncomputable def joinValx (M : Model) (x : ℝ) : ℝ := joinVal M (thresholdPolicy M x)

/-- L(x) = L(π_x), the (LEAVE) value of the threshold policy x (p. 16). -/
noncomputable def leaveValx (M : Model) (x : ℝ) : ℝ := leaveVal M (thresholdPolicy M x)

/-- π(p), the steady state when every low-need user joins with probability p regardless of the
queue length (Lemma 4, p. 37; (b), p. 13): π_n(p) = (1 − λ_L p − λ_H)(λ_L p + λ_H)^n. -/
noncomputable def niDist (M : Model) (p : ℝ) : ℕ → ℝ :=
  fun n => (1 - (M.lamL * p + M.lamH)) * (M.lamL * p + M.lamH) ^ n

/-- `p` is a symmetric equilibrium joining probability of the no-information mechanism ni
((b), p. 13; Lemma 4 and its proof, p. 37): p ∈ [0, 1], π(p) is an admission policy, and joining
with probability p is a best response of a low-need user, whose expected utility for joining is
∑_n π_n(p) u_L(n) against the outside option 0: if p > 0 joining is weakly preferred, and if p < 1
leaving is weakly preferred. -/
def IsNIEquilibrium (M : Model) (p : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ niDist M p ∈ PiAP M ∧
    (0 < p → 0 ≤ ∑' n, niDist M p n * M.uL n) ∧
    (p < 1 → ∑' n, niDist M p n * M.uL n ≤ 0)

/-- g(x) = ∑_{k ∈ N₀} (1 − x) x^k u_L(k) (Proposition 3(3), p. 18; App. C, p. 42). -/
noncomputable def g (M : Model) (x : ℝ) : ℝ := ∑' k, (1 - x) * x ^ k * M.uL k

/-- Finite high-need welfare under every geometric queue-length law: for every r ∈ [0, 1),
∑_k r^k u_H(k) converges. (The analogous property of u_L follows from Assumption 1.) -/
def FiniteHWelfare (M : Model) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k => r ^ k * M.uH k)

/-- The set of maximizers of W(·, θ) over a class `S` (p. 13). -/
def argmaxW (M : Model) (S : Set (ℕ → ℝ)) (θ : ℝ) : Set (ℕ → ℝ) :=
  {π | π ∈ S ∧ ∀ π' ∈ S, W M θ π' ≤ W M θ π}

/-- Lexicographic maximizers over `S` (footnote 12, p. 13): first maximize `f`, then, among the
maximizers of `f`, maximize `h`. -/
def lexArgmax (S : Set (ℕ → ℝ)) (f h : (ℕ → ℝ) → ℝ) : Set (ℕ → ℝ) :=
  {π | π ∈ S ∧ (∀ π' ∈ S, f π' ≤ f π) ∧ ∀ π' ∈ S, f π' = f π → h π' ≤ h π}

/-- The set of optimal elements of `S` for the weight θ (p. 20 and footnotes 12, 14): for
θ ∈ (0, 1) all maximizers of W(·, θ); for θ = 0, maximize W_H and then W_L; for θ = 1, maximize
W_L and then W_H. -/
noncomputable def optSet (M : Model) (S : Set (ℕ → ℝ)) (θ : ℝ) : Set (ℕ → ℝ) :=
  if θ = 0 then lexArgmax S (WH M) (WL M)
  else if θ = 1 then lexArgmax S (WL M) (WH M)
  else argmaxW M S θ

/-- sm(θ), the set of signaling mechanisms optimal for the weight θ (p. 20, footnote 14). -/
noncomputable def smSet (M : Model) (θ : ℝ) : Set (ℕ → ℝ) := optSet M (PiSM M) θ

/-- ap(θ), the set of admission policies optimal for the weight θ, the "first-best"
(pp. 13, 20, footnote 14). -/
noncomputable def apSet (M : Model) (θ : ℝ) : Set (ℕ → ℝ) := optSet M (PiAP M) θ

end NeedPersuasion.FirstBest
