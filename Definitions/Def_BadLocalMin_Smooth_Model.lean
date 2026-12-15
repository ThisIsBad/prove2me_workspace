import Mathlib

namespace BadLocalMin.Smooth

/-- The parameter vector Θ = (W₁, b₁, W₂, b₂, …, W_H, b_H, W_{H+1}) of eq. (10).
Widths: `d 0` is the input width d₀, `d h` (1 ≤ h ≤ H) the width of hidden layer h, and
`d (H + 1)` the output width d_{H+1}. `θ.1 k` is the weight matrix W_{k+1}
(entry `θ.1 k i j` = w_{k+1,i+1,j+1}), for k = 0, …, H; `θ.2 k` is the bias vector b_{k+1},
for k = 0, …, H − 1. The output layer has no bias. -/
abbrev Params (d : ℕ → ℕ) (H : ℕ) : Type :=
  ((k : Fin (H + 1)) → Fin (d (k.val + 1)) → Fin (d k.val) → ℝ) ×
  ((k : Fin H) → Fin (d (k.val + 1)) → ℝ)

/-- Post-activations on the N samples, eqs. (2)–(3): `post σ X θ 0 _ = X` (T₀ = X), and for
1 ≤ k + 1 ≤ H, `post σ X θ (k + 1) _ i n = σ (∑ⱼ w_{k+1,i,j} · t_{k,j,n} + b_{k+1,i})`. -/
noncomputable def post (σ : ℝ → ℝ) {d : ℕ → ℕ} {H N : ℕ} (X : Fin (d 0) → Fin N → ℝ)
    (θ : Params d H) : (k : ℕ) → k ≤ H → Fin (d k) → Fin N → ℝ
  | 0, _ => X
  | k + 1, hk => fun i n =>
      σ ((∑ j, θ.1 ⟨k, by omega⟩ i j * post σ X θ k (by omega) j n) + θ.2 ⟨k, by omega⟩ i)

/-- The network output T_{H+1} = W_{H+1} T_H, eq. (4) (no output bias). -/
noncomputable def output (σ : ℝ → ℝ) {d : ℕ → ℕ} {H N : ℕ} (X : Fin (d 0) → Fin N → ℝ)
    (θ : Params d H) : Fin (d (H + 1)) → Fin N → ℝ :=
  fun i n => ∑ j, θ.1 (Fin.last H) i j * post σ X θ H le_rfl j n

/-- The empirical squared loss E(Θ) = ‖Y − T_{H+1}(Θ)‖²_F, eq. (11). -/
noncomputable def loss (σ : ℝ → ℝ) {d : ℕ → ℕ} {H N : ℕ} (X : Fin (d 0) → Fin N → ℝ)
    (Y : Fin (d (H + 1)) → Fin N → ℝ) (θ : Params d H) : ℝ :=
  ∑ i, ∑ n, (Y i n - output σ X θ i n) ^ 2

/-- The intermediate configuration Θ̃′ of eq. (30): the first-layer weights W₁ are taken from
Θ, all other weights and all biases from Θ′. -/
def tilde {d : ℕ → ℕ} {H : ℕ} (θ θ' : Params d H) : Params d H :=
  (Function.update θ'.1 0 (θ.1 0), θ'.2)

/-- The vectors of the set 𝒳 in eq. (12): the all-ones vector 1_N (`none`), the rows X(i,:)
(`some (inl i)`), and the Hadamard products X(i,:) ∘ X(j,:) for unordered pairs, indexed by
i ≤ j (`some (inr ⟨(i, j), _⟩)`). -/
def features {d0 N : ℕ} (X : Fin d0 → Fin N → ℝ) :
    Option (Fin d0 ⊕ {p : Fin d0 × Fin d0 // p.1 ≤ p.2}) → Fin N → ℝ
  | none => fun _ => 1
  | some (Sum.inl i) => X i
  | some (Sum.inr p) => fun n => X p.1.1 n * X p.1.2 n

/-- Assumption 1 (p. 12): (a) d₀²/2 + 3d₀/2 < N, written over ℕ as d₀² + 3d₀ < 2N;
(b) the vectors of 𝒳 are linearly independent. -/
def Assumption1 {d0 N : ℕ} (X : Fin d0 → Fin N → ℝ) : Prop :=
  d0 * d0 + 3 * d0 < 2 * N ∧ LinearIndependent ℝ (features X)

/-- Assumption 2 (p. 12) at a given point a and radius δ: δ > 0, σ is twice continuously
differentiable on [a − δ, a + δ], and σ(a), σ′(a), σ″(a) are all nonzero. -/
def Assumption2At (σ : ℝ → ℝ) (a δ : ℝ) : Prop :=
  0 < δ ∧ ContDiffOn ℝ 2 σ (Set.Icc (a - δ) (a + δ)) ∧
    σ a ≠ 0 ∧ deriv σ a ≠ 0 ∧ deriv (deriv σ) a ≠ 0

/-- Assumption 2 (p. 12): there exist a ∈ ℝ and δ > 0 at which `Assumption2At` holds. -/
def Assumption2 (σ : ℝ → ℝ) : Prop :=
  ∃ a δ : ℝ, Assumption2At σ a δ

/-- Conditions (19a)–(19d) on the hidden layers (p. 19): W₁ = 0 (19a); b₁ = a · 1 (19b); and
for 2 ≤ h ≤ H (Lean index k = h − 1): w_{h,i,j} > 0 (19c) and
b_{h,i} = a − σ(a) ∑ⱼ w_{h,i,j} (19d). -/
def Constr19ad (σ : ℝ → ℝ) (a : ℝ) {d : ℕ → ℕ} {H : ℕ} (θ : Params d H) : Prop :=
  (∀ i j, θ.1 ⟨0, Nat.succ_pos H⟩ i j = 0) ∧
  (∀ (hH : 0 < H) i, θ.2 ⟨0, hH⟩ i = a) ∧
  (∀ (k : ℕ) (hk : k < H), 1 ≤ k → ∀ i : Fin (d (k + 1)),
    (∀ j : Fin (d k), 0 < θ.1 ⟨k, by omega⟩ i j) ∧
    θ.2 ⟨k, hk⟩ i = a - σ a * ∑ j, θ.1 ⟨k, by omega⟩ i j)

/-- Condition (19e) on the output layer (p. 19): W_{H+1} = (1/d_H) · 1_{d_{H+1} × d_H}. -/
def Constr19e {d : ℕ → ℕ} {H : ℕ} (θ : Params d H) : Prop :=
  ∀ i j, θ.1 (Fin.last H) i j = 1 / (d H : ℝ)

/-- Conditions (23a)–(23d) on the rows of ΔY (p. 19), with sign factor κ (in the paper
κ = [σ′(a)]^{H−1} σ″(a)): for every row i and all j ≠ j′,
⟨ΔY(i,:), 1⟩ = 0, ⟨ΔY(i,:), X(j,:)⟩ = 0, ⟨ΔY(i,:), X(j,:) ∘ X(j′,:)⟩ = 0, and
κ ⟨ΔY(i,:), X(j,:) ∘ X(j,:)⟩ > 0. -/
def Cond23 {d0 m N : ℕ} (X : Fin d0 → Fin N → ℝ) (κ : ℝ) (dY : Fin m → Fin N → ℝ) : Prop :=
  ∀ i, (∑ n, dY i n = 0) ∧ (∀ j, ∑ n, dY i n * X j n = 0) ∧
    (∀ j j', j ≠ j' → ∑ n, dY i n * (X j n * X j' n) = 0) ∧
    (∀ j, 0 < κ * ∑ n, dY i n * (X j n * X j n))

end BadLocalMin.Smooth
