module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-variable profile of the annular barrier -/

open Real Set Filter
open scoped Topology
namespace SurfaceEnergies

variable {τ a r : ℝ}

private theorem annular_sqrt_deriv (hτ : 0 < τ) (hd : 0 < τ - r)
    (hL : 0 < log (τ / (τ - r))) :
    HasDerivAt (fun t => sqrt (log (τ / (τ - t))))
      (1 / (τ - r) / (2 * sqrt (log (τ / (τ - r))))) r := by
  refine HasDerivAt.sqrt (f := fun t => log (τ / (τ - t))) ?_ hL.ne'
  have hf := ((hasDerivAt_const r τ).div ((hasDerivAt_id' r).const_sub τ) hd.ne').log
    (div_pos hτ hd).ne'
  convert hf using 1
  dsimp
  field_simp
  ring

private theorem annular_tangential_bound {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    (he : w ^ 2 = log (τ / d)) (hτ : 0 < τ) :
    a * d * w * -(a * (1 / 2 / w - w)) ≤ a ^ 2 * (τ - d) := by
  calc
    _ = a ^ 2 * (d * (w ^ 2 - 1 / 2)) := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [he]
      have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hτ hd)) hd.le
      rw [mul_sub, mul_div_cancel₀ _ hd.ne'] at h
      linarith

private theorem annular_radial_bound {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    (he : 1 ≤ w ^ 2) :
    a * d * w * -(a * ((0 * w - 1 / 2 * (1 / d / (2 * w))) / w ^ 2 -
      1 / d / (2 * w))) ≤ a ^ 2 := by
  calc
    _ = a ^ 2 * (1 / 2 + 1 / 4 / w ^ 2) := by field_simp; ring
    _ ≤ a ^ 2 * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 4) he]
    _ = _ := mul_one _

/-- The profile has the prescribed first derivative and satisfies both scalar
inequalities needed for the radial Laplacian. -/
public theorem annular_profile_bounds (a : ℝ) (hτ : 0 < τ) (hr : r < τ)
    (hL : 1 ≤ log (τ / (τ - r))) :
    let w := fun t => sqrt (log (τ / (τ - t)))
    let F := fun t => a * (τ - t) * w t
    let G := fun t => a * (1 / 2 / w t - w t)
    HasDerivAt F (G r) r ∧ F r * (-G r) ≤ a ^ 2 * r ∧
      ∃ b : ℝ, HasDerivAt G b r ∧ F r * (-b) ≤ a ^ 2 := by
  intro w F G
  have hd := sub_pos.mpr hr
  have hL' := zero_lt_one.trans_le hL
  have hw : 0 < w r := Real.sqrt_pos.mpr hL'
  have he : w r ^ 2 = log (τ / (τ - r)) := Real.sq_sqrt hL'.le
  have hw' := annular_sqrt_deriv hτ hd hL'
  refine ⟨?_, ?_, _, (((hasDerivAt_const r ((1 : ℝ) / 2)).div hw' hw.ne').sub hw').const_mul a,
    annular_radial_bound hd hw (by rwa [he])⟩
  · have h := (((hasDerivAt_id' r).const_sub τ).const_mul a).mul hw'
    convert h using 1
    change a * (1 / 2 / w r - w r) = a * -1 * w r + a * (τ - r) * (1 / (τ - r) / (2 * w r))
    field_simp
    ring
  · simpa only [sub_sub_cancel] using (annular_tangential_bound (a := a) hd hw he hτ)

/-- Continuity includes the outer boundary. Squaring the factor containing
the logarithm reduces the limit there to continuity of t log t at zero. -/
public theorem continuousOn_annular_profile (a : ℝ) (hτ : 0 < τ) :
    ContinuousOn (fun t => a * (τ - t) * sqrt (log (τ / (τ - t)))) (Iic τ) := by
  let d := fun t => τ - t
  have hd : Continuous d := continuous_const.sub continuous_id
  have h : Continuous (fun t => a * sqrt (d t * (d t * log τ - d t * log (d t)))) :=
    continuous_const.mul (hd.mul ((hd.mul continuous_const).sub
      (Real.continuous_mul_log.comp hd))).sqrt
  refine h.continuousOn.congr ?_
  intro t ht
  have ht' : 0 ≤ d t := sub_nonneg.mpr ht
  change a * d t * sqrt (log (τ / d t)) = _
  rcases ht'.eq_or_lt with hd₀ | hd₀
  · simp only [← hd₀, mul_zero, zero_mul, Real.sqrt_zero]
  dsimp only
  rw [Real.log_div hτ.ne' hd₀.ne', ← mul_sub, ← mul_assoc (d t), ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht', mul_assoc]

/-- On the selected annulus the logarithm is at least one. -/
public theorem one_le_annular_log (hr : r < τ)
    (hR : τ * (1 - (Real.exp 1)⁻¹) ≤ r) : 1 ≤ log (τ / (τ - r)) := by
  have h : τ - r ≤ τ / Real.exp 1 := by
    rw [div_eq_mul_inv]
    linarith
  have h' := (le_div_iff₀ (Real.exp_pos 1)).mp h
  rw [mul_comm] at h'
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (sub_pos.mpr hr)).mpr h'))

end SurfaceEnergies
