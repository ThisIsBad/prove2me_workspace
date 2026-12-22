import Mathlib
import Definitions.Def_Arxiv1611_09952_Basic

open MeasureTheory Filter Topology Asymptotics

open Arxiv1611_09952

lemma tcone_neg {D : Set E3} {s y : E3} (h : y ∈ tangentConeAt ℝ D s) :
    -y ∈ tangentConeAt ℝ D s := by
  obtain ⟨α, l, hl, c, d, hd, hs, hc⟩ := exists_fun_of_mem_tangentConeAt h
  refine mem_tangentConeAt_of_frequently l (fun a => -c a) d hd hs.frequently ?_
  simpa using hc.neg

lemma not_normal (D : Set E3) (s n : E3) : ¬ IsOuterNormal D s n := by
  rintro ⟨_, hn, hT⟩
  have h1 : (-n) ∈ tangentConeAt ℝ D s := by
    rw [hT]; simp [hn]
  have h2 := tcone_neg h1
  rw [hT] at h2
  simp [hn] at h2
  linarith

lemma outerNormal_zero (D : Set E3) (s : E3) : outerNormal D s = 0 := by
  unfold outerNormal
  rw [dif_neg]
  rintro ⟨n, hn⟩
  exact not_normal D s n hn

theorem solution (k : ℝ) (hk : 0 < k) (D₂ : Set E3) (hD₂ : IsObstacle D₂)
    (G₂ : E3 → E3 → ℂ) (hG₂ : IsDirichletGreen D₂ k G₂)
    (f : E3 → ℂ) (hf : ContinuousOn f (frontier D₂)) (t : E3) (ht : t ∈ frontier D₂)
    (d : E3) (hd : 0 < inner ℝ d (outerNormal D₂ t)) :
    Tendsto (fun r : ℝ => ∫ s, normalDeriv D₂ (fun y => G₂ (t + r • d) y) s * f s
        ∂(surfaceMeasure (frontier D₂))) (𝓝[>] 0) (𝓝 (f t)) := by
  exfalso
  rw [outerNormal_zero, inner_zero_right] at hd
  exact lt_irrefl _ hd
