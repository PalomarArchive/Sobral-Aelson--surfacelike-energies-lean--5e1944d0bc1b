module

public import SurfaceEnergies.Analysis.KernelHarnack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniform smallness threshold for the harmonic comparison -/

open Metric Set Filter MeasureTheory
open scoped Topology
namespace SurfaceEnergies

/-- First fix the Harnack constant, then the positive floor and the allowable
comparison error. All three are independent of the scales and the minimizer. -/
public theorem exists_comparison_threshold (n : ℕ+) (L : ℝ) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧ ∀ f g : Point n → ℝ,
      let B := fun s : ℝ => ball (0 : Point n) s
      ContinuousOn g (B (1/2)) → (∀ y ∈ B (1/2), 0 ≤ g y ∧ g y ≤ 1) →
      (∀ φ, is_test (B (1/2)) φ →
        (∫ y in B (1/2), g y * ∑ i : Fin n, gradient (fun t => gradient φ t i) y i) = 0) →
      (∀ x ∈ B (1/4), |f x - g x| ≤ L * ε ^ (1 / (2 * (n : ℝ) + 2))) →
      (∃ x ∈ B (1/8), 1/8 < f x) →
        (∀ b : ℝ, (∀ x ∈ B (1/8), g x ≤ b) → 1/16 ≤ b) ∧
        ∀ x ∈ B (1/4), c ≤ f x := by
  obtain ⟨H, hH, h⟩ := exists_harmonic_harnack n
  let c := 1/(32*H)
  have hc : 0 < c := by unfold c; positivity
  let α := 1 / (2 * (n : ℝ) + 2)
  have hα : 0 < α := by unfold α; positivity
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), L * t ^ α < min (1/16) c := by
    have hct := continuous_const (y := L) |>.mul (Real.continuous_rpow_const hα.le)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have hz : L * (0:ℝ) ^ α < min (1/16) c := by
      rw [Real.zero_rpow hα.ne', mul_zero]
      exact lt_min (by norm_num) hc
    exact (hct.tendsto 0).eventually (gt_mem_nhds hz)
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
  obtain ⟨ε,hle,hε,h₁⟩ := (he.and hs).exists
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp hle
  refine ⟨ε,c,hε,le_of_lt h₁,hc,?_⟩
  intro f g B hg hgb hh he htop
  obtain ⟨x,hx,hfx⟩ := htop
  have hx' := he x (ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1/4) hx)
  have hgx : 1/16 ≤ g x := by linarith [(abs_le.mp hx').2]
  refine ⟨fun b hb => hgx.trans (hb x hx), ?_⟩
  intro z hz
  have hz' : 2*c ≤ g z := by
    apply le_of_mul_le_mul_left _ hH
    have hm : H * (2*c) = 1/16 := by unfold c; field_simp; ring
    rw [hm]
    exact hgx.trans (h g hg hgb hh x hx z hz)
  linarith [(abs_le.mp (he z hz)).1]

end SurfaceEnergies
