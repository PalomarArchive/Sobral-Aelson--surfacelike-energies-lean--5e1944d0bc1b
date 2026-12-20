module

public import SurfaceEnergies.Frozen.Point
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Comparing means on nested balls with different centers

The estimate uses the exact volume ratio, as in the doubling argument of
`SurfaceEnergies.Analysis.GradientMeans`, here with first absolute moments.
-/

open MeasureTheory Metric
open scoped ENNReal
namespace SurfaceEnergies

/-- The smaller ball may be tangent to the larger ball from within. -/
public theorem abs_mean_sub_subball {n : ℕ+} {x z : Point n} {s : ℝ} {u : Point n → ℝ}
    (hs : 0 < s) (hsub : ball z (s / 2) ⊆ ball x s) (hu : IntegrableOn u (ball x s)) :
    |(⨍ y in ball x s, u y) - (⨍ y in ball z (s / 2), u y)| ≤
      (2 : ℝ) ^ n.val * (⨍ y in ball x s, |u y - (⨍ w in ball x s, u w)|) := by
  let m := ⨍ w in ball x s, u w
  have hp := (measure_ball_pos volume z (half_pos hs)).ne'
  have hf : volume (ball z (s / 2)) ≠ ⊤ := measure_ball_lt_top.ne
  have hc : IntegrableOn (fun _ => m) (ball x s) := integrableOn_const measure_ball_lt_top.ne
  have hm : |m - (⨍ y in ball z (s / 2), u y)| ≤ ⨍ y in ball z (s / 2), |u y - m| := by
    rw [abs_sub_comm, ← setAverage_const hp hf m, ← setAverage_sub (hu.mono_set hsub)
      (hc.mono_set hsub), setAverage_const hp hf m]
    simp only [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have hv : volume.real (ball x s) = (2 : ℝ) ^ n.val * volume.real (ball z (s / 2)) := by
    conv_lhs => rw [← mul_div_cancel₀ s (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [Measure.addHaar_real_ball_center volume z (s / 2), measureReal_def,
      Measure.addHaar_ball_mul_of_pos volume x zero_lt_two (s / 2), finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos zero_lt_two n.val).le]
    rfl
  refine hm.trans ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hv, mul_inv, ← mul_assoc,
    mul_inv_cancel_left₀ (pow_pos zero_lt_two n.val).ne']
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (hu.sub hc).abs (.of_forall fun _ => abs_nonneg _) (.of_forall hsub))
    (inv_nonneg.mpr measureReal_nonneg)

end SurfaceEnergies
