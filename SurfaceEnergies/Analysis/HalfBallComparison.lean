module

public import SurfaceEnergies.Analysis.Sobolev
public import SurfaceEnergies.Analysis.SubballMean
import SurfaceEnergies.Analysis.MeanPoincare
import SurfaceEnergies.Supporting.BallAverageEstimates
import Mathlib.Tactic.Linarith

/-! # Comparing scalar means on balls of half the radius

The same outer gradient average controls both the concentric and shifted
comparisons, including a subball tangent to the outer sphere.
-/

open MeasureTheory Set Metric
namespace SurfaceEnergies

/-- Comparison on the original weak pair. The concentric case is (3.10).
For a shifted center the ratio of the two volumes contributes 2ⁿ. -/
public theorem exists_half_ball_comparison (n : ℕ+) :
    ∃ A : ℝ, 0 < A ∧ ∀ (u : Point n → ℝ) (G : Point n → Point n),
      ASU.wp_loc 2 (ball (0 : Point n) 1) u G →
      ∀ x ∈ ball (0 : Point n) (1/4), ∀ s ∈ Ioc (0 : ℝ) (1/2),
        let a := fun (z : Point n) r => ⨍ y in ball z r, u y
        let b := A * s * (⨍ y in ball x s, ‖G y‖)
        |a x s - a x (s/2)| ≤ b ∧
          ∀ z : Point n, ball z (s/2) ⊆ ball x s → |a x s - a z (s/2)| ≤ b := by
  obtain ⟨C, hC, hc⟩ := ball_average_estimates n
  obtain ⟨K, _, hk⟩ := exists_mean_poincare n
  let A := max C ((2 : ℝ) ^ n.val * K)
  refine ⟨A, hC.trans_le (le_max_left _ _), ?_⟩
  intro u G h x hx s hs a b
  have hsub : ASU.interior_region (ball x s) (ball (0 : Point n) 1) := by
    refine ⟨isOpen_ball, isBounded_ball.isCompact_closure, ?_⟩
    intro y hy
    apply mem_ball.mpr
    refine (dist_triangle y x 0).trans_lt ?_
    linarith only [mem_closedBall.mp (closure_ball_subset_closedBall hy), hs.2, mem_ball.mp hx]
  obtain ⟨v, hu, hG⟩ := exists_h1_of_wp (n := n) (h.2.2 _ hsub)
  have hnorm : (fun y => ‖G y‖) =ᵐ[volume.restrict (ball x s)] fun y => ‖v.val.2 y‖ :=
    hG.mono fun _ hy => congrArg norm hy
  let m := ⨍ y in ball x s, ‖v.val.2 y‖
  have hm : 0 ≤ m := average_nonneg fun _ => norm_nonneg _
  have hb {c : ℝ} (hca : c ≤ A) : c * s * m ≤ b := by
    dsimp only [b]
    rw [average_congr hnorm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hca hs.1.le) hm
  have hz (z : Point n) (hi : ball z (s/2) ⊆ ball x s) :
      a z (s/2) = ⨍ y in ball z (s/2), v.val.1 y :=
    average_congr (ae_restrict_of_ae_restrict_of_subset hi hu)
  have hx' : a x s = ⨍ y in ball x s, v.val.1 y := average_congr hu
  constructor
  · rw [hx', hz x (ball_subset_ball (half_le_self hs.1.le))]
    refine le_trans ?_ (hb (le_max_left _ _))
    simpa only [m, setAverage_eq, smul_eq_mul] using (hc x s hs.1 v).2
  · intro z hi
    rw [hx', hz z hi]
    have : IsFiniteMeasure (volume.restrict (ball x s)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hv : IntegrableOn v.val.1 (ball x s) := (Lp.memLp v.val.1).integrable one_le_two
    refine (abs_mean_sub_subball hs.1 hi hv).trans ?_
    refine (mul_le_mul_of_nonneg_left (hk x s hs.1 v) (pow_nonneg zero_le_two n.val)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact hb (le_max_right _ _)

end SurfaceEnergies
