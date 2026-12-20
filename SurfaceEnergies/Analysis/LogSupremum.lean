module

public import SurfaceEnergies.Supporting.SubharmonicExcess
import SurfaceEnergies.Analysis.SubsolutionMean
import Mathlib.Tactic.Linarith

/-! # The localized scalar norm bound in the proof of Theorem 5.2 -/

open MeasureTheory Set Metric
open scoped ENNReal
namespace SurfaceEnergies

/-- Apply the submean inequality strictly inside each testing ball.
This permits both interior norm conventions with a common constant. -/
public theorem exists_log_interior_bound (n : ℕ+) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        ContinuousOn u (ball 0 1) → (∀ x ∈ ball (0 : Point n) 1, 0 ≤ u x) →
        local_minimizer logPotential (ball 0 1) u G →
        ∀ z ∈ ball (0 : Point n) (3/4), ∀ M : ℝ, 0 ≤ M →
          eLpNorm u 2 (volume.restrict (ball z (1/8))) ≤ ENNReal.ofReal M →
          u z ≤ K * (1 + M) := by
  obtain ⟨C, hC, h⟩ := subsolution_L2_estimate n (1/16) (by norm_num)
  refine ⟨1 + C, by positivity, ?_⟩
  intro u G hc hn hu z hz M hM hnorm
  let B := ball (0 : Point n) 1
  let f := fun x => max (u x - 1) 0
  have hf : ContinuousOn f B := (hc.sub continuousOn_const).sup continuousOn_const
  have ht : ∀ᵐ x ∂volume.restrict B, 0 ≤ u x :=
    (ae_restrict_mem measurableSet_ball).mono hn
  have hd := subharmonic_excess n u G ht hu
  have hs : closedBall z (1/16) ⊆ B := by
    intro y hy
    apply mem_ball.mpr
    linarith [mem_closedBall.mp hy, dist_triangle y z 0, mem_ball.mp hz]
  have hl : eLpNorm f 2 (volume.restrict (closedBall z (1/16))) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ ((eLpNorm_mono_measure u (Measure.restrict_mono_set volume
      (closedBall_subset_ball (by norm_num : (1/16 : ℝ) < 1/8)))).trans hnorm)
    apply eLpNorm_mono_ae ((hf.mono hs).aestronglyMeasurable measurableSet_closedBall)
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have hx' := hn x (hs hx)
    rw [Real.norm_of_nonneg (show 0 ≤ f x from le_max_right _ _), Real.norm_of_nonneg hx']
    exact max_le (sub_le_self _ zero_le_one) hx'
  have hle := h B f hf (fun _ _ => le_max_right _ _) hd z hs M hM hl
  have hl' : u z - 1 ≤ f z := le_max_left _ _
  linarith

end SurfaceEnergies
