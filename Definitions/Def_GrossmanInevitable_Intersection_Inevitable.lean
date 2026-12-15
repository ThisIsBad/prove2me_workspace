import Mathlib
import Definitions.Def_OneOfManyCC_Protocol
import Definitions.Def_GrossmanInevitable_Intersection_Transcript
import Definitions.Def_GrossmanInevitable_Intersection_Relation
import Definitions.Def_GrossmanInevitable_Intersection_LasVegas

namespace GrossmanInevitable.Intersection

open OneOfManyCC

/-- **`α`-inevitable** (Definition 3.1, printed p. 17 / PDF 19). `f : A → B → C`, a relation
`R ⊆ A × B × W` and `α : A × B → [0, ∞]`, with finite input domains as in §2. For every deterministic protocol `πf` computing `f`
(`val(πf(a, b)) = f(a, b)` for every `(a, b)`) there is a deterministic protocol with advice `πR`
(a family of protocols indexed by the advice string `σ`) such that for every input `(a, b)` with
`α(a, b) < ∞`, run with the advice `σ = πf(a, b)` (the transcript of `πf`), its output
`w = val(πR(a, b, πf(a, b)))` is an `R`-witness of `(a, b)` if `(a, b)` has one and `⊥` otherwise,
and `|πR(a, b, πf(a, b))| ≤ α(a, b)`. Inputs with `α(a, b) = ∞` impose no requirement.

The source takes `α` with values in `ℕ ∪ {∞}`; here `α` takes values in `[0, ∞]`, which contains
it and means the same on it (a cost in `ℕ` is `≤ α` iff it is `≤ ⌊α⌋`). -/
def IsInevitable {A B C W : Type} [Finite A] [Finite B] (f : A → B → C) (R : A → B → W → Prop)
    (α : A → B → ENNReal) : Prop :=
  ∀ πf : Protocol A B C, (∀ a b, πf.eval a b = f a b) →
    ∃ πR : List Bool → Protocol A B (Option W), ∀ a b, α a b ≠ ⊤ →
      CorrectOut R a b ((πR (transcript πf a b)).eval a b) ∧
      ((cost (πR (transcript πf a b)) a b : ℕ) : ENNReal) ≤ α a b

/-- **`α`-R-inevitable** (Definition 3.1, printed p. 17 / PDF 19): as `IsInevitable`, but `πR` is a
zero-error protocol using private randomness (`LVProtocol`): for every deterministic protocol `πf`
computing `f` there is a Las Vegas protocol with advice `πR` such that on every input `(a, b)` with
`α(a, b) < ∞`, given the advice `πf(a, b)`, it stops with probability 1 with a correct output
(`ZeroErrorOn`) and its expected communication is at most `α(a, b)`. -/
def IsRInevitable {A B C W : Type} [Finite A] [Finite B] (f : A → B → C) (R : A → B → W → Prop)
    (α : A → B → ENNReal) : Prop :=
  ∀ πf : Protocol A B C, (∀ a b, πf.eval a b = f a b) →
    ∃ πR : LVProtocol A B (Option W), ∀ a b, α a b ≠ ⊤ →
      πR.ZeroErrorOn R (transcript πf a b) a b ∧ πR.expCost (transcript πf a b) a b ≤ α a b

/-- **`α`-inevitable for a decision problem** (Definition 1.2, printed pp. 2–3 / PDF 4–5), for
`f : A → B → Bool` (`true` = 1) and a constant `α`: the special case of Definition 3.1 with
`α(a, b) = α` on `f⁻¹(1)` and `α(a, b) = ∞` on `f⁻¹(0)` (printed p. 17 / PDF 19). On `f⁻¹(1)`, where
Definition 1.2 assumes a witness exists, a correct output is a witness. -/
def IsInevitableBool {A B W : Type} [Finite A] [Finite B] (f : A → B → Bool) (R : A → B → W → Prop) (α : ENNReal) :
    Prop :=
  IsInevitable f R (fun a b => if f a b = true then α else ⊤)

/-- **`α`-R-inevitable for a decision problem** (Definition 1.2, printed p. 3 / PDF 5): a
zero-error private-randomness `πR` with expected communication at most `α` on every input in
`f⁻¹(1)`; the special case of `IsRInevitable` with `α` on `f⁻¹(1)` and `∞` on `f⁻¹(0)`. -/
def IsRInevitableBool {A B W : Type} [Finite A] [Finite B] (f : A → B → Bool) (R : A → B → W → Prop) (α : ENNReal) :
    Prop :=
  IsRInevitable f R (fun a b => if f a b = true then α else ⊤)

/-- The relation `R_g = {(a, b, g(a, b)) : (a, b) ∈ A × B}` of a function `g : A × B → W`
(Definition 3.2, printed p. 17 / PDF 19). "`g` is `α`-inevitable for `f`", or "computing `g` is
`α`-inevitable for `f`", means that `graphRel g` is `α`-inevitable for `f`. -/
def graphRel {A B W : Type} (g : A → B → W) : A → B → W → Prop :=
  fun a b w => w = g a b

end GrossmanInevitable.Intersection
