import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic

namespace QCopyMono

open QAlgorithms Matrix
open scoped ComplexOrder

/-! # Quantum function states, distance from monotone, and monotonicity testers

P. Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), §1, p.3 (distance, monotone, state (1)) and §2,
p.6 (copy model).

**Formalization Note.**
* The input `x ∈ {0,1}ⁿ` is `QAlgorithms.Qubits n = Fin n → Bool`, with `false = 0` and
  `true = 1`. Mathlib's `Monotone` on `Qubits n → Bool` uses the coordinate-wise order of the
  pi type and the order `false < true` on `Bool`, which is the printed order `x ⪯ y`, `0 ≤ 1`.
* The register of one copy is `X n = Qubits n × Bool`: the `n` input qubits and the qubit
  holding the function value. The `t`-copy register is indexed by `Fin t → X n`, so the
  `t`-fold tensor power is the product of the `t` one-copy amplitudes.
* A tester that uses `t` copies and answers "monotone" or "far" is represented by the effect
  `E` (`0 ⪯ E ⪯ 1`) of its "accept" answer on the `t`-copy register: every joint measurement on
  `|ψ_f⟩^{⊗t}` followed by a yes/no decision induces such an effect, and every such effect is a
  two-outcome joint measurement. The paper counts copies only; no gate or time bound is part of
  the model.
* "ε-far" is `∀ g monotone, ε ≤ dist(f,g)`, which is `dist(f, MONₙ) ≥ ε` because `MONₙ` is a
  finite nonempty set (the minimum is attained). -/

/-- The register of one copy: `n` input qubits and the qubit of the function value. -/
abbrev X (n : ℕ) := Qubits n × Bool

/-- p.3: `dist(f, g) = Pr_{x∼Unif({0,1}ⁿ)}[f(x) ≠ g(x)]`. -/
noncomputable def relDist {n : ℕ} (f g : Qubits n → Bool) : ℝ :=
  ((Finset.univ.filter fun x => f x ≠ g x).card : ℝ) / 2 ^ n

/-- p.3: `f` is `ε`-far from monotone, `dist(f, MONₙ) ≥ ε`, written as `ε ≤ dist(f, g)` for
every monotone `g` (the minimum over the finite nonempty set `MONₙ`). -/
def IsFar {n : ℕ} (ε : ℝ) (f : Qubits n → Bool) : Prop :=
  ∀ g : Qubits n → Bool, Monotone g → ε ≤ relDist f g

/-- p.3, eq. (1): the quantum function state `|ψ_f⟩ = 2^{-n/2} ∑ₓ |x, f(x)⟩`, as its amplitude
vector on `X n`: `2^{-n/2}` at `(x, f x)` and `0` elsewhere. -/
noncomputable def fnState {n : ℕ} (f : Qubits n → Bool) : X n → ℂ :=
  fun z => if z.2 = f z.1 then (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) else 0

/-- p.6: the `t`-copy state `|ψ_f⟩^{⊗t}` on the index `Fin t → X n`, the product of the
one-copy amplitudes. For `t = 0` it is the scalar `1` on the one-point index. -/
noncomputable def copyState {n : ℕ} (f : Qubits n → Bool) (t : ℕ) : (Fin t → X n) → ℂ :=
  fun z => ∏ j, fnState f (z j)

/-- An effect (a POVM element): `0 ⪯ E ⪯ 1`. -/
def IsEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- The probability `⟨ψ_f^{⊗t}| E |ψ_f^{⊗t}⟩` that the two-outcome measurement with accepting
effect `E` accepts on `t` copies of `|ψ_f⟩`. -/
noncomputable def acceptProb {n t : ℕ} (E : Matrix (Fin t → X n) (Fin t → X n) ℂ)
    (f : Qubits n → Bool) : ℝ :=
  (star (copyState f t) ⬝ᵥ (E *ᵥ copyState f t)).re

/-- Theorem 1, pp.3–4: a quantum algorithm on `t` copies of `|ψ_f⟩` that decides, with success
probability at least `1 - δ`, whether `f` is monotone or `ε`-far from monotone. `E` is the
accepting ("monotone") effect; it is fixed before `f`. -/
def IsMonoTester {n : ℕ} (ε δ : ℝ) (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ) : Prop :=
  IsEffect E ∧
    (∀ f : Qubits n → Bool, Monotone f → 1 - δ ≤ acceptProb E f) ∧
    (∀ f : Qubits n → Bool, IsFar ε f → acceptProb E f ≤ δ)

end QCopyMono
