module

public import SurfaceEnergies.Frozen.H1
import SurfaceEnergies.Analysis.BarrierDerivative
import SurfaceEnergies.Analysis.RadialPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Failure of square integrability for the power barrier

At α = 1/2 the squared radial derivative already has a logarithmically
divergent integral. The divergence occurs in the outer half of the ball.
-/

open MeasureTheory Set Metric
open scoped ENNReal
namespace SurfaceEnergies.Providers

/-- The squared radial derivative has infinite mass on the outer annulus. -/
private theorem barrier_gradient_energy_top (n : ℕ+) {R α : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    (∫⁻ x in ball (0 : Point n) R \ closedBall 0 (R / 2),
      ENNReal.ofReal (α ^ 2 * (R - ‖x‖) ^ (2 * α - 2))) = ∞ := by
  let A := ball (0 : Point n) R \ closedBall 0 (R / 2)
  let f := fun x : Point n => (R - ‖x‖) ^ (2 * α - 2)
  have hm : Measurable f := (measurable_const.sub measurable_id.norm).pow_const _
  have hn : 0 ≤ᵐ[volume.restrict A] (fun x => α ^ 2 * f x) := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_closedBall)] with x hx
    have hxr : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx.1
    exact mul_nonneg (sq_nonneg α) (Real.rpow_nonneg (sub_nonneg.mpr hxr.le) _)
  have hc : IntegrableOn f (closedBall 0 (R / 2)) := by
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    apply (continuousOn_const.sub continuous_norm.continuousOn).rpow_const
    intro x hx
    have hxr : ‖x‖ ≤ R / 2 := by simpa only [mem_closedBall, dist_zero_right] using hx
    exact Or.inl (sub_pos.mpr (hxr.trans_lt (half_lt_self hR))).ne'
  by_contra hfin
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (measurable_const.mul hm).aestronglyMeasurable hn).mp hfin
  have ha : IntegrableOn f A :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hα.ne')) f).mp hi
  have hb := (ha.union hc).mono_set (subset_sdiff_union (ball (0 : Point n) R) _)
  have he := (integrableOn_ball_sub_norm_rpow_iff (n := n) hR (2 * α - 2)).mp hb
  linarith only [hhalf, he]

/-- Remark 3.2, necessity for this barrier only. -/
public theorem barrier_not_mem :
    ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ R : ℝ, 0 < R →
      let B := ball (0 : Point n) R
      ¬ ∃ w : H1 B, ∀ᵐ x ∂volume.restrict B, w.val.1 x = (R - ‖x‖) ^ min (1 / p) 1 := by
  intro n p hp R hR B
  rintro ⟨w, hw⟩
  let α := min (1 / p) 1
  have hα : 0 < α := lt_min (one_div_pos.mpr (zero_lt_two.trans_le hp)) zero_lt_one
  have hhalf : α ≤ 1 / 2 := (min_le_left _ _).trans (one_div_le_one_div_of_le zero_lt_two hp)
  have hg := ae_norm_gradient_barrier hR hα w hw
  have hi : IntegrableOn (fun x => α ^ 2 * (R - ‖x‖) ^ (2 * α - 2)) B := by
    refine (Lp.memLp w.val.2).norm.integrable_sq.congr ?_
    filter_upwards [hg, ae_restrict_mem measurableSet_ball] with x hx hxB
    have hxr : ‖x‖ < R := by simpa only [B, mem_ball, dist_zero_right] using hxB
    rw [hx, mul_pow, show 2 * α - 2 = (α - 1) * 2 by ring,
      Real.rpow_mul (sub_nonneg.mpr hxr.le), Real.rpow_two]
  have ha := hi.mono_set (sdiff_subset (t := closedBall 0 (R / 2)))
  have hlt := (hasFiniteIntegral_iff_norm _).mp ha.integrable.hasFiniteIntegral
  refine (ne_of_lt ?_) (barrier_gradient_energy_top n hR hα hhalf)
  refine lt_of_le_of_lt (lintegral_mono ?_) hlt
  intro x
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end SurfaceEnergies.Providers
