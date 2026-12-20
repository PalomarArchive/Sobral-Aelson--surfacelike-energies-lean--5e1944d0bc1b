/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
import Mathlib.MeasureTheory.Function.L2Space
public import ASU.Background.STU.Definitions.OpenBall
import ASU.Background.STU.Analysis.InnerBallMeanComparison

/-! Three estimates for actual mean squares on concentric balls. -/

public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace STU

/-- Restriction costs exactly the ratio of the volumes. -/
theorem ball_mean_sq_le_scaled {n : ℕ} {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) {f : E n → E n}
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : E n) R))) :
    (volume.real (Metric.ball (0 : E n) (θ*R)))⁻¹ *
      (∫ x in Metric.ball (0 : E n) (θ*R), ‖f x‖ ^ 2) ≤
      θ⁻¹ ^ n * ((volume.real (Metric.ball (0 : E n) R))⁻¹ *
        ∫ x in Metric.ball (0 : E n) R, ‖f x‖ ^ 2) := by
  have he := inner_ball_mean_le_of_integral_le
    (mul_pos hθ hR) (mul_le_of_le_one_left hR.le hθ1) (inv_pos.mpr hθ)
    (inv_mul_cancel_left₀ hθ.ne' R) (show (0 : ℝ) ≤ 1 by norm_num)
    (f := fun x => ‖f x‖ ^ 2) (g := fun x => ‖f x‖ ^ 2)
    hf.norm.integrable_sq (fun _ => sq_nonneg _) (by rw [one_mul])
  rw [mul_one] at he
  exact he

/-- Split the error to a constant through a second L² field. -/
theorem ball_mean_sq_sub_le {n : ℕ} {R : ℝ} {u v : E n → E n}
    (hu : MemLp u 2 (volume.restrict (Metric.ball (0 : E n) R)))
    (hv : MemLp v 2 (volume.restrict (Metric.ball (0 : E n) R))) (b : E n) :
    let B := Metric.ball (0 : E n) R
    (volume.real B)⁻¹ * (∫ x in B, ‖u x - b‖ ^ 2) ≤
      2 * ((volume.real B)⁻¹ * ∫ x in B, ‖u x - v x‖ ^ 2) +
      2 * ((volume.real B)⁻¹ * ∫ x in B, ‖v x - b‖ ^ 2) := by
  intro B
  let μ := volume.restrict B
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hb : MemLp (fun _ => b) 2 μ := memLp_const b
  have h₁ : Integrable (fun x => ‖u x - v x‖ ^ 2) μ := (hu.sub hv).norm.integrable_sq
  have h₂ : Integrable (fun x => ‖v x - b‖ ^ 2) μ := (hv.sub hb).norm.integrable_sq
  have h₃ : Integrable (fun x => ‖u x - b‖ ^ 2) μ := (hu.sub hb).norm.integrable_sq
  have he : (∫ x, ‖u x - b‖ ^ 2 ∂μ) ≤
      ∫ x, 2 * (‖u x - v x‖ ^ 2 + ‖v x - b‖ ^ 2) ∂μ := by
    apply integral_mono h₃ ((h₁.add h₂).const_mul 2)
    intro x
    have ht : ‖u x - b‖ ≤ ‖u x - v x‖ + ‖v x - b‖ := by
      simpa only [dist_eq_norm] using dist_triangle (u x) (v x) b
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (‖u x - v x‖ - ‖v x - b‖)])
  rw [integral_const_mul, integral_add h₁ h₂] at he
  refine (mul_le_mul_of_nonneg_left he
    (inv_nonneg.mpr (show 0 ≤ volume.real B from ENNReal.toReal_nonneg))).trans_eq ?_
  dsimp only [μ]
  ring

/-- An everywhere bound on a ball also bounds its mean. -/
theorem ball_mean_sq_le_of_pointwise {n : ℕ} {R A : ℝ} (hR : 0 < R)
    {v : E n → E n} (hv : MemLp v 2 (volume.restrict (Metric.ball (0 : E n) R)))
    (h : ∀ x ∈ Metric.ball (0 : E n) R, ‖v x‖ ^ 2 ≤ A) :
    (volume.real (Metric.ball (0 : E n) R))⁻¹ *
      (∫ x in Metric.ball (0 : E n) R, ‖v x‖ ^ 2) ≤ A := by
  let B := Metric.ball (0 : E n) R
  let : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hB : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : E n) hR).ne' Metric.isBounded_ball.measure_lt_top.ne
  have he : (∫ x in B, ‖v x‖ ^ 2) ≤ ∫ _ in B, A := by
    apply integral_mono_ae hv.norm.integrable_sq (integrable_const _)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact h x hx
  rw [setIntegral_const, smul_eq_mul] at he
  exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hB.le)).trans_eq
    (inv_mul_cancel_left₀ hB.ne' A)

end STU
