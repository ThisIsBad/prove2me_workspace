import Mathlib

namespace AdvanceSales.Pricing

noncomputable def phi (x : ℝ) : ℝ :=
  if x = 0 then 1 else (1 - Real.exp (-x)) / x

noncomputable def u1 (v k p x : ℝ) : ℝ :=
  -1 + (v - p - k) * phi x

noncomputable def u2 (v p x y : ℝ) : ℝ :=
  -1 + Real.exp (-x) * (v - p) * phi y

def IsEq (v k p x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧
  (x = 0 → u1 v k p x ≤ 0) ∧ (0 < x → u1 v k p x = 0) ∧
  (y = 0 → u2 v p x y ≤ 0) ∧ (0 < y → u2 v p x y = 0)

noncomputable def profit (p x y : ℝ) : ℝ :=
  p * (1 - Real.exp (-(x + y)))

def Profits (v k : ℝ) : Set ℝ :=
  {z | ∃ p x y : ℝ, 0 ≤ p ∧ IsEq v k p x y ∧ z = profit p x y}

noncomputable def lambertW (a : ℝ) : ℝ :=
  by classical exact if h : ∃ w : ℝ, -1 ≤ w ∧ w * Real.exp w = a then Classical.choose h else 0

noncomputable def R (a : ℝ) : ℝ :=
  lambertW (-a * Real.exp (-a))

noncomputable def A (v k p : ℝ) : ℝ :=
  -(v - p - k + k) * Real.exp (-(v - p - k) + k / (v - p - k) * R (v - p - k))

noncomputable def Wk (k : ℝ) : ℝ :=
  lambertW (-(k + 1) * Real.exp (-(k + 1)))

noncomputable def f (k v : ℝ) : ℝ :=
  (1 - v / (k + 1)) * Wk k - Real.log (v - k)

noncomputable def vf (k : ℝ) : ℝ :=
  by classical exact if h : ∃ v : ℝ, k + 1 < v ∧ f k v = 0 then Classical.choose h else 0

noncomputable def vOf (k : ℝ) : ℝ :=
  by classical exact if h : ∃ v : ℝ, 1 < v ∧ k = v - Real.log v / (1 - 1 / v)
    then Classical.choose h else 0

noncomputable def p2 (v : ℝ) : ℝ := v - Real.log v / (1 - 1 / v)
noncomputable def p3 (v k : ℝ) : ℝ := v - k - 1
noncomputable def p4 (v k : ℝ) : ℝ :=
  v - k - Real.log (v - k) / (1 - 1 / (v - k))
noncomputable def pi2 (v : ℝ) : ℝ := v - 1 - Real.log v
noncomputable def pi3 (v k : ℝ) : ℝ :=
  (v - k - 1) * (1 - Real.exp (-(Wk k + k + 1)))
noncomputable def pi4 (v k : ℝ) : ℝ := v - k - 1 - Real.log (v - k)

end AdvanceSales.Pricing
