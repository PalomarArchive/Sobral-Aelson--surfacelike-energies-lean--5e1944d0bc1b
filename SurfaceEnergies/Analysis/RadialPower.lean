module

public import SurfaceEnergies.Frozen.Point
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Powers of the distance to the boundary of a ball

In polar coordinates the distance variable is t = R − ‖x‖. On the outer
half of the ball the remaining radial weight is bounded away from zero.
-/

open MeasureTheory Set Metric
namespace SurfaceEnergies

variable {n : ℕ+} {R : ℝ}

/-- The radial weight in the distance variable, including dimension one. -/
public theorem integrableOn_ball_sub_norm_iff (n : ℕ+) (hR : 0 < R) (f : ℝ → ℝ) :
    IntegrableOn (fun x : Point n => f (R - ‖x‖)) (ball 0 R) ↔
      IntegrableOn (fun t => (R - t) ^ (n.val - 1) * f t) (Ioo 0 R) := by
  have href := IntervalIntegrable.comp_sub_left_iff (a := 0) (b := R)
    (f := fun r => r ^ (n.val - 1) * f (R - r)) R
  rw [sub_zero, sub_self, IntervalIntegrable.symm_iff,
    intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le,
    intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le] at href
  simp only [sub_sub_cancel] at href
  refine Iff.trans (integrableOn_fun_norm_addHaar volume (f := fun r => f (R - r))) ?_
  simpa only [Point, finrank_euclideanSpace_fin, smul_eq_mul] using href.symm

private theorem weighted_power_integrable_iff (hR : 0 < R) (k : ℕ) (a : ℝ) :
    IntegrableOn (fun t : ℝ => (R - t) ^ k * t ^ a) (Ioo 0 R) ↔ -1 < a := by
  have hm : Measurable (fun t : ℝ => t ^ a) := measurable_id.pow_const a
  constructor
  · intro h
    apply (intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos hR)).mp
    have hh := h.mono_set (Ioo_subset_Ioo le_rfl (half_lt_self hR).le)
    refine (hh.const_mul ((R / 2) ^ k)⁻¹).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
      le_inv_mul_iff₀ (pow_pos (half_pos hR) k)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (half_pos hR).le (by linarith only [ht.2]) k)
      (Real.rpow_nonneg ht.1.le _)
  · intro ha
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr ha
    have hw : Measurable (fun t : ℝ => (R - t) ^ k * t ^ a) :=
      ((measurable_const.sub measurable_id).pow_const k).mul hm
    refine (h.const_mul (R ^ k)).mono' hw.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htR := (sub_pos.mpr ht.2).le
    have hta := Real.rpow_nonneg ht.1.le a
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg htR _) hta)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ htR (sub_le_self R ht.1.le) k) hta

/-- A radial power is integrable exactly above the logarithmic divergence threshold. -/
public theorem integrableOn_ball_sub_norm_rpow_iff (hR : 0 < R) (a : ℝ) :
    IntegrableOn (fun x : Point n => (R - ‖x‖) ^ a) (ball 0 R) ↔ -1 < a :=
  (integrableOn_ball_sub_norm_iff n hR (fun t => t ^ a)).trans
    (weighted_power_integrable_iff hR (n.val - 1) a)

/-- Polar integration over a ball in the distance variable t = R − ‖x‖. -/
public theorem integral_ball_sub_norm_eq (n : ℕ+) (hR : 0 < R) (f : ℝ → ℝ) :
    (∫ x in ball (0 : Point n) R, f (R - ‖x‖)) =
      (n : ℝ) * volume.real (ball (0 : Point n) 1) *
        ∫ t in Ioo 0 R, (R - t) ^ (n.val - 1) * f t := by
  let g := (Iio R).indicator (fun t => f (R - t))
  have hball : (ball (0 : Point n) R).indicator (fun x => f (R - ‖x‖)) =
      fun x => g ‖x‖ := by
    funext x
    simp only [g, indicator, mem_ball, dist_zero_right, mem_Iio]
  have hi (r : ℝ) : r ^ (n.val - 1) * g r =
      (Iio R).indicator (fun t => t ^ (n.val - 1) * f (R - t)) r := by
    by_cases hr : r ∈ Iio R
    · rw [indicator_of_mem hr]
      simp only [g, indicator_of_mem hr]
    · simp only [g, indicator_of_notMem hr, mul_zero]
  have href := intervalIntegral.integral_comp_sub_left (a := 0) (b := R)
    (fun t => (R - t) ^ (n.val - 1) * f t) R
  simp only [sub_self, sub_zero, sub_sub_cancel, intervalIntegral.integral_of_le hR.le,
    integral_Ioc_eq_integral_Ioo] at href
  rw [← integral_indicator measurableSet_ball, hball, integral_fun_norm_addHaar volume g]
  simp only [Point, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, hi,
    integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm (Iio R), Ioi_inter_Iio, href, mul_assoc]

/-- Explicit power bound for the radial factor in the gradient energy. -/
public theorem integral_ball_sub_norm_rpow_le (n : ℕ+) (hR : 0 < R) {a : ℝ} (ha : -1 < a) :
    (∫ x in ball (0 : Point n) R, (R - ‖x‖) ^ a) ≤
      (n : ℝ) * volume.real (ball (0 : Point n) 1) / (a + 1) * R ^ ((n : ℝ) + a) := by
  rw [integral_ball_sub_norm_eq n hR (fun t => t ^ a)]
  have hw := (weighted_power_integrable_iff hR (n.val - 1) a).mpr ha
  have hp := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr ha
  have hle : (∫ t in Ioo 0 R, (R - t) ^ (n.val - 1) * t ^ a) ≤
      ∫ t in Ioo 0 R, R ^ (n.val - 1) * t ^ a := by
    apply setIntegral_mono_on hw (hp.const_mul _) measurableSet_Ioo
    intro t ht
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le) (sub_le_self R ht.1.le) _)
      (Real.rpow_nonneg ht.1.le _)
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  have ha' : 0 < a + 1 := by linarith only [ha]
  have he : (n : ℝ) + a = ((n.val - 1 : ℕ) : ℝ) + (a + 1) := by
    rw [Nat.cast_sub n.pos, Nat.cast_one]
    ring
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (.inl ha), Real.zero_rpow ha'.ne', sub_zero, he,
    Real.rpow_add hR ((n.val - 1 : ℕ) : ℝ) (a + 1), Real.rpow_natCast]
  ring

private theorem radial_rescale (R : ℝ) (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    (R - R * t) ^ k * f (R * t) =
      R ^ k * (f (R * t) * (1 - t) ^ k) := by
  rw [show R - R * t = R * (1 - t) by rw [mul_sub, mul_one], mul_pow, mul_assoc,
    mul_comm ((1 - t) ^ k)]

/-- Rescale to the interval used in the oscillation weight. -/
public theorem integrableOn_ball_sub_norm_unit_iff (n : ℕ+) (hR : 0 < R) (f : ℝ → ℝ) :
    IntegrableOn (fun x : Point n => f (R - ‖x‖)) (ball 0 R) ↔
      IntegrableOn (fun t => f (R * t) * (1 - t) ^ (n.val - 1)) (Ioo 0 1) := by
  have hscale := IntervalIntegrable.comp_mul_left_iff (a := 0) (b := R)
    (f := fun t => (R - t) ^ (n.val - 1) * f t) hR.ne'
  rw [zero_div, div_self hR.ne', intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le] at hscale
  simp only [radial_rescale] at hscale
  rw [integrableOn_ball_sub_norm_iff n hR, ← hscale]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hR.ne')) _

/-- The dimension factor is the surface measure of the unit sphere. -/
public theorem integral_ball_sub_norm_unit_eq (n : ℕ+) (hR : 0 < R) (f : ℝ → ℝ) :
    (∫ x in ball (0 : Point n) R, f (R - ‖x‖)) =
      (n : ℝ) * volume.real (ball (0 : Point n) 1) * R ^ n.val *
        ∫ t in Ioo 0 1, f (R * t) * (1 - t) ^ (n.val - 1) := by
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => (R - t) ^ (n.val - 1) * f t) R
  simp only [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo, radial_rescale,
    integral_const_mul, smul_eq_mul] at hscale
  have hp : R * R ^ (n.val - 1) = R ^ n.val := by
    rw [← pow_succ', Nat.sub_add_cancel n.pos]
  rw [integral_ball_sub_norm_eq n hR, ← hscale, ← mul_assoc R, hp]
  simp only [mul_assoc]

end SurfaceEnergies
