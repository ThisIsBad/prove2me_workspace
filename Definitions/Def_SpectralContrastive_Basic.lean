import Mathlib

/-!
HaoChen, Wei, Gaidon and Ma, *Provable Guarantees for Self-Supervised Deep Learning with Spectral
Contrastive Loss*, arXiv:2106.04156v7 (NeurIPS 2021): the finite natural/augmented data model,
the population augmentation graph, its normalized adjacency and Laplacian matrices and their
eigenvalues, Dirichlet conductance and sparsest partitions, the spectral contrastive and matrix
factorization losses, linear probes and their errors (Sections 3.1-3.3 and Appendix B), and the
empirical loss and Rademacher complexity of Section 4.1 and Appendix D.1.
-/

noncomputable section

namespace SpectralContrastive

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Section 3.1: the total weight (degree) `w_x = ∑_{x'} w_{xx'}` of a vertex. -/
def degree (w : V → V → ℝ) (x : V) : ℝ := ∑ x', w x x'

/-- Lemma B.4 (p. 27): `G = (V, w)` is a weighted graph: the edge weights are nonnegative and
symmetric, and every vertex has positive total weight (so that `D^{-1/2}` exists). -/
def IsWeightedGraph (w : V → V → ℝ) : Prop :=
  (∀ x x', 0 ≤ w x x') ∧ (∀ x x', w x x' = w x' x) ∧ (∀ x, 0 < degree w x)

/-- Eq. (3), p. 7: the normalized adjacency matrix `Ā = D^{-1/2} A D^{-1/2}`, with
`A_{xx'} = w_{xx'}` and `D = diag(w_x)`. -/
def normAdj (w : V → V → ℝ) : Matrix V V ℝ :=
  fun x x' => w x x' / Real.sqrt (degree w x * degree w x')

/-- Definition B.1, p. 26: the normalized Laplacian matrix `L = I - D^{-1/2} A D^{-1/2}`. -/
def normLap (w : V → V → ℝ) : Matrix V V ℝ := 1 - normAdj w

/-- Section 3.1, p. 7: `γ_i`, the `i`-th largest eigenvalue of `Ā` (`i = 1, 2, …`), counted with
multiplicity, as the roots of the characteristic polynomial sorted in decreasing order. Statements
only use `1 ≤ i ≤ |V|`. -/
def adjEig (w : V → V → ℝ) (i : ℕ) : ℝ :=
  ((normAdj w).charpoly.roots.sort (· ≥ ·)).getD (i - 1) 0

/-- Appendix B.1, p. 26: `λ_i`, the `i`-th smallest eigenvalue of `L` (`i = 1, 2, …`), counted
with multiplicity, as the roots of the characteristic polynomial sorted in increasing order.
Statements only use `1 ≤ i ≤ |V|`. -/
def lapEig (w : V → V → ℝ) (i : ℕ) : ℝ :=
  ((normLap w).charpoly.roots.sort (· ≤ ·)).getD (i - 1) 0

/-- Definition 3.3, p. 10: the Dirichlet conductance
`φ_G(S) = (∑_{x ∈ S, x' ∉ S} w_{xx'}) / (∑_{x ∈ S} w_x)`. -/
def conductance (w : V → V → ℝ) (S : Finset V) : ℝ :=
  (∑ x ∈ S, ∑ x' ∈ Sᶜ, w x x') / ∑ x ∈ S, degree w x

/-- Definition 3.4, p. 10: the sparsest `i`-partition
`ρ_i = min_{S_1, …, S_i} max_j φ_G(S_j)`, the minimum over partitions of `V` into `i` nonempty
sets. A partition is encoded by a surjective labelling `σ : V → Fin i`, with `S_j = σ⁻¹(j)`. -/
def sparsestPartition (w : V → V → ℝ) (i : ℕ) : ℝ :=
  ⨅ σ : {σ : V → Fin i // Function.Surjective σ},
    ⨆ j : Fin i, conductance w (Finset.univ.filter fun x => σ.1 x = j)

/-- Eq. (18), p. 26: `φ^ŷ = ∑_{x,x'} w_{xx'} 1[ŷ(x) ≠ ŷ(x')]` for an extended labeling
function `ŷ`. -/
def cutWeight {r : ℕ} (w : V → V → ℝ) (yhat : V → Fin r) : ℝ :=
  ∑ x, ∑ x', w x x' * if yhat x ≠ yhat x' then 1 else 0

end Graph

section Model

variable {Xbar X : Type*} [Fintype Xbar] [Fintype X] [DecidableEq X]

/-- Section 3, pp. 6-7: the finite data model. `P` is the population distribution `P_X̄` on the
natural data, `A x̄ x = 𝒜(x | x̄)` is the augmentation distribution of `x̄`, and the set `X` of
augmented data is the union of the supports of the `𝒜(· | x̄)`, `x̄` in the support of `P`. -/
def IsAugModel (P : Xbar → ℝ) (A : Xbar → X → ℝ) : Prop :=
  (∀ xb, 0 ≤ P xb) ∧ (∑ xb, P xb = 1) ∧ (∀ xb x, 0 ≤ A xb x) ∧ (∀ xb, ∑ x, A xb x = 1) ∧
    (∀ x, ∃ xb, 0 < P xb ∧ 0 < A xb x)

/-- Eq. (2), p. 7: the edge weights of the population augmentation graph,
`w_{xx'} = E_{x̄ ∼ P}[𝒜(x | x̄) 𝒜(x' | x̄)]`. -/
def augWeight (P : Xbar → ℝ) (A : Xbar → X → ℝ) (x x' : X) : ℝ :=
  ∑ xb, P xb * A xb x * A xb x'

/-- Eq. (6), p. 9 (written out on p. 26): the population spectral contrastive loss
`L(f) = -2 E_{x, x⁺}[f(x)ᵀ f(x⁺)] + E_{x, x⁻}[(f(x)ᵀ f(x⁻))²]`, where `x, x⁺ ∼ 𝒜(· | x̄)`
independently for `x̄ ∼ P`, and `x⁻ ∼ 𝒜(· | x̄')` for an independent `x̄' ∼ P`. -/
def scLoss {k : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (f : X → Fin k → ℝ) : ℝ :=
  -2 * (∑ xb, P xb * ∑ x, ∑ x', A xb x * A xb x' * ∑ i, f x i * f x' i) +
    ∑ xb, ∑ xb', P xb * P xb' * ∑ x, ∑ x', A xb x * A xb' x' * (∑ i, f x i * f x' i) ^ 2

/-- Eq. (4), p. 8: the matrix factorization loss `L_mf(F) = ‖Ā - F Fᵀ‖_F²` of an embedding
matrix `F ∈ ℝ^{N × k}` (row `x` of `F` is `F x`). -/
def mfLoss {k : ℕ} (w : X → X → ℝ) (F : X → Fin k → ℝ) : ℝ :=
  ∑ x, ∑ x', (normAdj w x x' - ∑ i, F x i * F x' i) ^ 2

/-- Section 3, p. 6: `i` is a prediction of the linear classifier `B ∈ ℝ^{k × r}` on the
representation `f(x)`, i.e. an index maximising `(f(x)ᵀ B)_i`. The paper breaks ties
arbitrarily; `g` is any such choice. -/
def IsProbePred {k r : ℕ} (f : X → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ)
    (g : X → Fin r) : Prop :=
  ∀ x i, Matrix.vecMul (f x) B i ≤ Matrix.vecMul (f x) B (g x)

/-- Section 3, p. 6: `Pr_{x ∼ 𝒜(·|x̄)}[g(x) = i]`, the vote of the augmentations of `x̄`
for class `i`. -/
def votes {r : ℕ} (A : Xbar → X → ℝ) (g : X → Fin r) (xb : Xbar) (i : Fin r) : ℝ :=
  ∑ x, A xb x * if g x = i then 1 else 0

/-- Section 3, p. 6: `ḡ(x̄) = argmax_i Pr_{x ∼ 𝒜(·|x̄)}[g(x) = i]`, the ensembled prediction on
natural data (ties broken arbitrarily; `gbar` is any such choice). -/
def IsEnsemblePred {r : ℕ} (A : Xbar → X → ℝ) (g : X → Fin r) (gbar : Xbar → Fin r) : Prop :=
  ∀ xb i, votes A g xb i ≤ votes A g xb (gbar xb)

/-- Section 3, p. 6: `Pr_{x̄ ∼ P}[y(x̄) ≠ ḡ(x̄)]`. -/
def ensembleError {r : ℕ} (P : Xbar → ℝ) (y : Xbar → Fin r) (gbar : Xbar → Fin r) : ℝ :=
  ∑ xb, P xb * if gbar xb ≠ y xb then 1 else 0

/-- Section 3, p. 6: the error `E(f, B) = Pr_{x̄ ∼ P}[y(x̄) ≠ ḡ_{f,B}(x̄)]` of the representation
`f` with the linear head `B`. Since the paper breaks ties arbitrarily, this is the largest error
over all tie-breaking choices, so that a bound on it holds for every tie-breaking rule. -/
def probeError {k r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (y : Xbar → Fin r)
    (f : X → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ) : ℝ :=
  ⨆ c : {c : (X → Fin r) × (Xbar → Fin r) // IsProbePred f B c.1 ∧ IsEnsemblePred A c.1 c.2},
    ensembleError P y c.1.2

/-- Eq. (1), p. 6: the linear probe error `E(f) = min_{B ∈ ℝ^{k × r}} E(f, B)`. -/
def linearProbeError {k r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (y : Xbar → Fin r)
    (f : X → Fin k → ℝ) : ℝ :=
  ⨅ B : Matrix (Fin k) (Fin r) ℝ, probeError P A y f B

/-- Eq. (19), p. 26: `Δ(y, ŷ) = Pr_{x̄ ∼ P, x ∼ 𝒜(·|x̄)}(ŷ(x) ≠ y(x̄))`. With `ŷ = g` this is
also the error of a classifier `g` on augmented data (Assumption 3.6, p. 11). -/
def labelDisagree {r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (y : Xbar → Fin r)
    (yhat : X → Fin r) : ℝ :=
  ∑ xb, P xb * ∑ x, A xb x * if yhat x ≠ y xb then 1 else 0

/-- Theorem B.3, p. 27: the squared error `E_{x̄ ∼ P, x ∼ 𝒜(·|x̄)} ‖y⃗(x̄) - Bᵀ f(x)‖²` of the
linear head on the one-hot label `y⃗(x̄)`. -/
def probeSqLoss {k r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (y : Xbar → Fin r)
    (f : X → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ) : ℝ :=
  ∑ xb, P xb * ∑ x, A xb x *
    ∑ c, ((if c = y xb then 1 else 0) - Matrix.vecMul (f x) B c) ^ 2

/-- Frobenius norm `‖B‖_F` of a real matrix (Theorem B.3, p. 27). -/
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, B i j ^ 2)

/-- Section 4.1, p. 14 (Definition D.1, p. 37): the empirical spectral contrastive loss on a
dataset `x̄_1, …, x̄_n`:
`L̂_n(f) = -(2/n) ∑_i E_{x, x⁺ ∼ 𝒜(·|x̄_i)}[f(x)ᵀ f(x⁺)]
  + (1/(n(n-1))) ∑_{i ≠ j} E_{x ∼ 𝒜(·|x̄_i), x⁻ ∼ 𝒜(·|x̄_j)}[(f(x)ᵀ f(x⁻))²]`. -/
def empLoss {k n : ℕ} (A : Xbar → X → ℝ) (d : Fin n → Xbar) (f : X → Fin k → ℝ) : ℝ :=
  -(2 / n) * (∑ i, ∑ x, ∑ x', A (d i) x * A (d i) x' * ∑ l, f x l * f x' l) +
    (1 / (n * (n - 1) : ℝ)) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      ∑ x, ∑ x', A (d i) x * A (d j) x' * (∑ l, f x l * f x' l) ^ 2

/-- Section 4.1, p. 14: the Rademacher complexity of a class `ℱ` of maps `X → ℝ^k` on `m` data,
`R̂_m(ℱ) = max_{x_1, …, x_m ∈ X} E_σ[sup_{f ∈ ℱ, i ∈ [k]} (1/m) ∑_j σ_j f_i(x_j)]`, with `σ`
uniform on `{-1, 1}^m` (encoded by `Bool`). -/
def rademacher {k : ℕ} (F : Set (X → Fin k → ℝ)) (m : ℕ) : ℝ :=
  ⨆ xs : Fin m → X, (1 / 2 ^ m : ℝ) * ∑ σ : Fin m → Bool,
    ⨆ p : F × Fin k, (1 / m : ℝ) * ∑ j, (if σ j then 1 else -1) * p.1.1 (xs j) p.2

open Classical in
/-- Section 4.1, p. 14: the probability, under a dataset `x̄_1, …, x̄_n` drawn i.i.d. from `P`,
of an event `E` of the dataset. -/
def datasetProb {n : ℕ} (P : Xbar → ℝ) (E : (Fin n → Xbar) → Prop) : ℝ :=
  ∑ d : Fin n → Xbar, (∏ i, P (d i)) * if E d then 1 else 0

end Model

end SpectralContrastive
