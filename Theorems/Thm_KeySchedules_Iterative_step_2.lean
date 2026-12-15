import Mathlib
import Definitions.Def_KeySchedules_Iterative_Schedule

namespace KeySchedules.Iterative

/-- Proof of Lemma 3.2, Step 2 (p. 12): for a master key `s` and a state path `z` with
`Pr_φ[E_{s,z}] > 0`, where `E_{s,z} = {Path_φ(s) = z}`:
* the event is the conjunction of the constraints `φ(a_j) = b_j` listed by `constraints s z`
  (repetitions removed), there are `ℓ ≤ r` of them, the `a_j` are distinct and the `b_j` are
  distinct;
* the image-exchange procedure always produces a permutation in `E_{s,z}`, and applied to a
  uniform permutation it produces a uniform permutation conditioned on `E_{s,z}`: every `ψ`
  in `E_{s,z}` is produced with probability `1/|E_{s,z}|`;
* its output differs from its input by at most `ℓ` image exchanges;
* one image exchange `φ ↦ φ ∘ (a x)` changes `X` by at most `2r/|S|`, and the procedure
  changes `X` by at most `2r²/|S|` (for `h : G^r → [0, 1]`). -/
theorem step_2 {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (s : S) (z : Fin r → S) (hpos : ∃ φ : Equiv.Perm S, statePath φ r s = z) :
    (∀ φ : Equiv.Perm S, statePath φ r s = z ↔ ∀ c ∈ constraints s z, φ c.1 = c.2) ∧
    (constraints s z).length ≤ r ∧
    ((constraints s z).map Prod.fst).Nodup ∧
    ((constraints s z).map Prod.snd).Nodup ∧
    (∀ φ : Equiv.Perm S, statePath (exchange s z φ) r s = z) ∧
    (∀ ψ : Equiv.Perm S, statePath ψ r s = z →
      ({φ : Equiv.Perm S | exchange s z φ = ψ}.ncard : ℝ) / (Fintype.card (Equiv.Perm S) : ℝ)
        = 1 / ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ)) ∧
    (∀ φ : Equiv.Perm S, ∃ l : List (S × S), l.length ≤ (constraints s z).length ∧
      exchange s z φ = φ * (l.map (fun c => Equiv.swap c.1 c.2)).prod) ∧
    (∀ (φ : Equiv.Perm S) (a x : S),
      |avgX Out h (φ * Equiv.swap a x) - avgX Out h φ| ≤ 2 * (r : ℝ) / (Fintype.card S : ℝ)) ∧
    (∀ φ : Equiv.Perm S,
      |avgX Out h (exchange s z φ) - avgX Out h φ|
        ≤ 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ)) := by sorry

end KeySchedules.Iterative

