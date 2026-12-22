import Mathlib
import Definitions.Def_ShallowShadows_ShadowNorm_IsClifford

open ClassicalShadow.Linear

namespace ShallowShadows.ShadowNorm

/-- Two Clifford unitaries are identified when they act identically by conjugation,
`U X U† = V X V†` for every operator `X`, i.e. when they differ by a global phase. -/
def cliffordPhaseSetoid (k : ℕ) : Setoid {U : Matrix.unitaryGroup (Bits k) ℂ // IsClifford U} where
  r U V := ∀ X : Op k, (U.1 : Op k) * X * star (U.1 : Op k) = (V.1 : Op k) * X * star (V.1 : Op k)
  iseqv := ⟨fun _ _ => rfl, fun h X => (h X).symm, fun h1 h2 X => (h1 X).trans (h2 X)⟩

/-- Bertoni, Haferkamp, Hinsche, Ioannou, Eisert, Pashayan, *Shallow shadows: Expectation
estimation using low-depth random Clifford circuits*, arXiv:2209.12924v3, §III, p. 3 and §V,
p. 4: the `k`-qubit Clifford group modulo global phase, the set over which "uniformly random"
Clifford gates (single-qubit, two-qubit, and the global `n`-qubit Cliffords of `𝒰_∞`) are drawn.

**Formalization Note.** The Clifford group with all `U(1)` phases is infinite; the measurement
channel, `t_{λ,d}`, `τ_{(λ,λ'),d}` and both shadow norms depend on a unitary `U` only through the
conjugation `X ↦ U X U†`. The uniform distribution over Cliffords is therefore the uniform
distribution over this quotient, which is finite. Its finiteness is not proved here: every
statement takes `[Fintype (CliffordLabel k)]` as an instance argument (the published pattern of
`QAlgorithms.Clifford.uniformGlobalEnsemble`), and since `Fintype` is a subsingleton the uniform
law does not depend on the instance supplied. Pattern: `QAlgorithms.Clifford.ProjectiveGroup`,
on `Bits k` instead of `Fin k → Bool`. -/
def CliffordLabel (k : ℕ) : Type := Quotient (cliffordPhaseSetoid k)

/-- A representative unitary of a Clifford label (`Quotient.out`). Every quantity of the mission
uses it only through `X ↦ U X U†` or `U† X U`, which do not depend on the representative. -/
noncomputable def CliffordLabel.rep {k : ℕ} (c : CliffordLabel k) : Matrix.unitaryGroup (Bits k) ℂ :=
  (Quotient.out c).1

/-- The representative of a label is a Clifford unitary. -/
theorem CliffordLabel.rep_isClifford {k : ℕ} (c : CliffordLabel k) : IsClifford c.rep :=
  (Quotient.out c).2

/-- The identity class: `CliffordLabel k` is nonempty. -/
instance CliffordLabel.instNonempty (k : ℕ) : Nonempty (CliffordLabel k) :=
  ⟨Quotient.mk (cliffordPhaseSetoid k) ⟨1, fun lam => ⟨lam, Or.inl (by simp)⟩⟩⟩

end ShallowShadows.ShadowNorm
