import Mathlib

/-!
# Lichtman, *Primes in arithmetic progressions to large moduli and shifted primes without large prime factors*:
# definitions

Definitions for the mission on J. D. Lichtman, *Primes in arithmetic progressions to large moduli and shifted primes
without large prime factors* (arXiv:2211.09641v1): the dyadic ranges `n ∼ N`, the divisor function, `π(x; q, a)` and
its discrepancy, the sequences `S_n`, `S_d(z)` of the sieve decomposition (Section 5), the restricted sums `∑*`, the
Siegel–Walfisz condition (4.1), the discrepancies `Δ(q)`, `Δ_B(q)`, `Δ_K(q)` of Sections 8 to 12, the Fourier
transform and the additive character `e(t)`, and the fixed smooth function `ψ₀` of Section 4.

Conventions where Lean says more than the source:
* `n ∼ N` means `N < n ≤ 2N` for a real `N`; `dyad N` is the finite set of these positive integers.
* `∑_{q ≤ Q}` is the sum over the integers `1 ≤ q ≤ ⌊Q⌋`.
* A sequence is a function `ℕ → ℂ`; "`|c_n| ≤ τ(n)^{B₀}`" is `DivBdd B₀ c`.
* `P⁻(n) > z` is `PminGt n z`: every prime factor of `n` exceeds `z` (vacuous for `n = 1`).
* The source's restriction `∑*` ("O(1) inequalities of the form `p₁^{α₁} ⋯ p_J^{α_J} ≤ B`") is `starSum`: a fixed finite
  family of real exponent vectors `cs k`, and real bounds `Bs k` that vary freely; the implied constants may depend
  on the exponents and on how many there are, and not on the bounds.
* The inverse `n̄` of `n` modulo `m` is read in `ZMod m` and written `invFrac n m = (n⁻¹ mod m) / m`, so that
  `e(a h n̄ / m)` is `eC (a * h * invFrac n m)`.
* `Complex`-valued sums are written with explicit casts of real quantities.
-/

namespace LichtmanLargeModuli

noncomputable section

open Finset

/-- `n ∼ N`: the positive integers `n` with `N < n ≤ 2N` (for real `N ≥ 0`; empty for `N < 0`). -/
def dyad (N : ℝ) : Finset ℕ := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊

/-- The divisor function `τ(n)` as a real number (`τ(0) = 0`). -/
def tauR (n : ℕ) : ℝ := (n.divisors.card : ℝ)

/-- `|c_n| ≤ τ(n)^{B₀}` for all `n`. -/
def DivBdd (B₀ : ℝ) (c : ℕ → ℂ) : Prop := ∀ n : ℕ, ‖c n‖ ≤ tauR n ^ B₀

/-- `P⁻(n) ≥ z`: every prime factor of `n` is at least `z`. -/
def PminGe (n : ℕ) (z : ℝ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p

/-- `P⁻(n) > z`: every prime factor of `n` is larger than `z`. -/
def PminGt (n : ℕ) (z : ℝ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < p

/-- `π(x; q, a)`: the number of primes `p ≤ x` with `p ≡ a (mod q)`. -/
def piAP (x : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ)

/-- `π(x; q, a) - π(x)/φ(q)`, the quantity of Theorem 1.4. -/
def piDisc (x : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  piAP x q a - (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ)

open Classical in
/-- `S_n = 1_{n ≡ a (mod q)} - 1_{(n,q)=1}/φ(q)` (Section 5). -/
def Sn (a : ℤ) (q n : ℕ) : ℝ :=
  (if (n : ℤ) ≡ a [ZMOD (q : ℤ)] then (1 : ℝ) else 0) -
    (if Nat.Coprime n q then 1 / (q.totient : ℝ) else 0)

open Classical in
/-- `S_d(z) = ∑_{n ∼ x/d, P⁻(n) > z} S_{dn}` (Section 5), for the modulus `q`. -/
def Sd (a : ℤ) (q : ℕ) (x z : ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ dyad (x / d), if PminGt n z then Sn a q (d * n) else 0

/-- The restriction of `∑*`: `∏_i p_i^{cs k i} ≤ Bs k` for each of the `m` inequalities `k`. -/
def StarOK {r m : ℕ} (cs : Fin m → Fin r → ℝ) (Bs : Fin m → ℝ) (p : Fin r → ℕ) : Prop :=
  ∀ k : Fin m, ∏ i, (p i : ℝ) ^ cs k i ≤ Bs k

/-- The tuples of primes `(p₀, …, p_{r-1})` with `p_i ∼ P_i`. -/
def primeBox {r : ℕ} (P : Fin r → ℝ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun i => (dyad (P i)).filter Nat.Prime)

open Classical in
/-- `∑*_{p_i ∼ P_i, p_i prime} F(p)`: the sum over tuples of primes `p_i ∼ P_i` that satisfy the `m` inequalities. -/
def starSum {r m : ℕ} (cs : Fin m → Fin r → ℝ) (Bs : Fin m → ℝ) (P : Fin r → ℝ)
    (F : (Fin r → ℕ) → ℝ) : ℝ :=
  ∑ p ∈ primeBox P, if StarOK cs Bs p then F p else 0

open Classical in
/-- `∑*_{n_i ∼ N_i} F(n)` over tuples of integers (not necessarily prime) `n_i ∼ N_i` satisfying the `m` inequalities
`∏_i n_i^{cs k i} ≤ Bs k`. -/
def starSumN {r m : ℕ} (cs : Fin m → Fin r → ℝ) (Bs : Fin m → ℝ) (N : Fin r → ℝ)
    (F : (Fin r → ℕ) → ℂ) : ℂ :=
  ∑ n ∈ Fintype.piFinset (fun i => dyad (N i)), if StarOK cs Bs n then F n else 0

/-- `∑_{n_i ∈ [lo_i, hi_i]} F(n)`: the sum over tuples of positive integers with `lo_i ≤ n_i ≤ hi_i`. -/
def intervalSum {r : ℕ} (lo hi : Fin r → ℝ) (F : (Fin r → ℕ) → ℂ) : ℂ :=
  ∑ n ∈ Fintype.piFinset (fun i => (Finset.Icc 1 ⌊hi i⌋₊).filter (fun k : ℕ => lo i ≤ (k : ℝ))), F n

/-- `sm(n; z) = ∏_{p ≤ z} p^{ν_p(n)}`, the `z`-smooth part of `n`. -/
def smoothPart (n : ℕ) (z : ℝ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), p ^ n.factorization p

/-- Definition 4.1, the Siegel–Walfisz condition for the sequence `α` at the scale `N`, with the constants `Csw A`
for each `A > 1`: for all `d, q ≥ 1`, `(a, q) = 1`:
`|∑_{n ∼ N, n ≡ a (q), (n,d)=1} α_n - φ(q)⁻¹ ∑_{n ∼ N, (n,dq)=1} α_n| ≤ Csw(A) N τ(d)^{B₀} / (log N)^A`. -/
def SiegelWalfisz (α : ℕ → ℂ) (N B₀ : ℝ) (Csw : ℝ → ℝ) : Prop :=
  ∀ (d q : ℕ) (a : ℤ), 1 ≤ d → 1 ≤ q → Int.gcd a q = 1 → ∀ A : ℝ, 1 < A →
    ‖(∑ n ∈ (dyad N).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ Nat.Coprime n d), α n) -
        (1 / (q.totient : ℂ)) * ∑ n ∈ (dyad N).filter (fun n : ℕ => Nat.Coprime n (d * q)), α n‖ ≤
      Csw A * N * tauR d ^ B₀ / Real.log N ^ A

/-- `Δ(q) = ∑_{m ∼ M} ∑_{n ∼ N} α_n β_m S_{mn}` for the modulus `q` (Propositions 8.3, 11.1, 11.2). -/
def Delta (a : ℤ) (α β : ℕ → ℂ) (M N : ℝ) (q : ℕ) : ℂ :=
  ∑ m ∈ dyad M, ∑ n ∈ dyad N, α n * β m * ((Sn a q (m * n) : ℝ) : ℂ)

/-- `Δ_B(q) = ∑_{k ∼ K} ∑_{ℓ ∼ L} ∑_{m ∼ M} η_k λ_ℓ α_m S_{kℓm}` (Proposition 10.1). -/
def DeltaB (a : ℤ) (η lam α : ℕ → ℂ) (K L M : ℝ) (q : ℕ) : ℂ :=
  ∑ k ∈ dyad K, ∑ l ∈ dyad L, ∑ m ∈ dyad M, η k * lam l * α m * ((Sn a q (k * l * m) : ℝ) : ℂ)

open Classical in
/-- `Δ_K(q) = ∑_{m ∼ M} α_m ∑_{n₁ ∈ I₁, n₂ ∈ I₂, n₃ ∈ I₃, P⁻(n₁n₂n₃) ≥ z₀} S_{m n₁ n₂ n₃}` (Lemma 12.1, Proposition 12.2);
the intervals are `[lo_j, hi_j]`, and `P⁻(n₁n₂n₃) ≥ z₀` is "every prime factor of `n₁n₂n₃` is at least `z₀`". -/
def DeltaK (a : ℤ) (α : ℕ → ℂ) (M z₀ : ℝ) (lo hi : Fin 3 → ℝ) (q : ℕ) : ℂ :=
  ∑ m ∈ dyad M, α m *
    ∑ n₁ ∈ (Finset.Icc 1 ⌊hi 0⌋₊).filter (fun n : ℕ => lo 0 ≤ (n : ℝ)),
      ∑ n₂ ∈ (Finset.Icc 1 ⌊hi 1⌋₊).filter (fun n : ℕ => lo 1 ≤ (n : ℝ)),
        ∑ n₃ ∈ (Finset.Icc 1 ⌊hi 2⌋₊).filter (fun n : ℕ => lo 2 ≤ (n : ℝ)),
          if ∀ p : ℕ, p.Prime → p ∣ n₁ * n₂ * n₃ → z₀ ≤ p then ((Sn a q (m * n₁ * n₂ * n₃) : ℝ) : ℂ) else 0

/-- The additive character `e(t) = exp(2πit)`. -/
def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- The Kloosterman sum `S(m, n; c) = ∑_{b (mod c), (b,c)=1} e((m b + n b̄)/c)`, `b̄` the inverse of `b` modulo `c`. -/
def kloo (m n : ℤ) (c : ℕ) : ℂ :=
  ∑ b ∈ (Finset.range c).filter (fun b : ℕ => Nat.Coprime b c),
    eC (((m * (b : ℤ) + n * ((((b : ZMod c))⁻¹ : ZMod c).val : ℤ) : ℤ) : ℝ) / (c : ℝ))

/-- The Fourier transform `ψ̂(ξ) = ∫ ψ(t) e(-ξt) dt` of a real function `ψ`. -/
def ftC (ψ : ℝ → ℝ) (ξ : ℝ) : ℂ := ∫ t : ℝ, (ψ t : ℂ) * eC (-(ξ * t))

/-- `n̄ / m` (meaningful when `n` is coprime to `m`; otherwise a junk value): the inverse of `n` modulo `m` (as a representative in `[0, m)`) divided by `m`. -/
def invFrac (n m : ℕ) : ℝ := ((((n : ZMod m))⁻¹ : ZMod m).val : ℝ) / (m : ℝ)

/-- The nonzero integers `h` with `|h| ≤ H`, that is `1 ≤ |h| ≤ H`. -/
def hRange (H : ℝ) : Finset ℤ := (Finset.Icc (-(⌊H⌋₊ : ℤ)) (⌊H⌋₊ : ℤ)).filter (fun h : ℤ => h ≠ 0)

open scoped ContDiff in
/-- A smooth function `ψ₀ : ℝ → ℝ` as in Section 4 (the predicate that `ψ` is such a function): supported in `[1/2, 5/2]`, equal to `1` on `[1, 2]`, with
`‖ψ₀^{(j)}‖_∞ ≤ Cψ (4^j j!)²` for all `j ≥ 0`. -/
def IsPsi0 (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ Function.support ψ ⊆ Set.Icc (1 / 2) (5 / 2) ∧ (∀ y ∈ Set.Icc (1 : ℝ) 2, ψ y = 1) ∧
    ∃ Cψ : ℝ, ∀ (j : ℕ) (y : ℝ), |iteratedDeriv j ψ y| ≤ Cψ * ((4 : ℝ) ^ j * (j.factorial : ℝ)) ^ 2

end

end LichtmanLargeModuli