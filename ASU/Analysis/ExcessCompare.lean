/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

public import ASU.Frozen.E
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-! # ASU. Comparison of unnormalized gradient excesses -/

open MeasureTheory Set Filter

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)} {F : E n → E n}

private theorem excess_integrable (hp : 2 ≤ p) (hμ : volume U < ⊤)
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict U)) (c : E n) :
    IntegrableOn (fun x => ‖F x - c‖ ^ p) U := by
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hμ.ne
  simpa only [IntegrableOn, Pi.sub_apply, ENNReal.toReal_ofReal (zero_le_two.trans hp)] using
    (hF.sub (memLp_const c)).integrable_norm_rpow'

private theorem excess_power_convex (hp : 2 ≤ p) :
    ConvexOn ℝ univ (fun x : E n => ‖x‖ ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (Real.rpow_le_rpow (norm_nonneg _) (convexOn_univ_norm.2 hx hy ha hb hab)
    (zero_le_two.trans hp)).trans
    ((convexOn_rpow (one_le_two.trans hp)).2 (norm_nonneg _) (norm_nonneg _) ha hb hab)

/-- Jensen controls the power of the mean error by the mean of its power. -/
private theorem excess_mean_error (hp : 2 ≤ p) (hU : 0 < volume U) (hμ : volume U < ⊤)
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict U)) (c : E n) :
    (∫ _ in U, ‖(⨍ y in U, F y) - c‖ ^ p) ≤ ∫ x in U, ‖F x - c‖ ^ p := by
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hμ.ne
  have hi := hF.integrable (ENNReal.one_le_ofReal.mpr (one_le_two.trans hp))
  have hc : Continuous (fun x : E n => ‖x‖ ^ p) :=
    (Real.continuous_rpow_const (zero_le_two.trans hp)).comp continuous_norm
  have hj := (excess_power_convex hp).map_set_average_le hc.continuousOn isClosed_univ
    hU.ne' hμ.ne (.of_forall fun _ => mem_univ _) (hi.sub (integrable_const c))
    (excess_integrable hp hμ hF c)
  rw [setAverage_sub hi (integrable_const c), setAverage_const hU.ne' hμ.ne] at hj
  rw [setIntegral_const, ← measure_smul_setAverage _ hμ.ne]
  exact smul_le_smul_of_nonneg_left hj measureReal_nonneg

private theorem excess_sub_bound (hp : 2 ≤ p) (x y : E n) :
    ‖x - y‖ ^ p ≤ (2 : ℝ) ^ p * ((‖x‖ ^ p + ‖y‖ ^ p) / 2) := by
  have hm := (excess_power_convex hp).2 (mem_univ x) (mem_univ (-y))
    one_half_pos.le one_half_pos.le (add_halves 1)
  dsimp only at hm
  rw [← smul_add, ← sub_eq_add_neg, norm_neg, smul_eq_mul, smul_eq_mul,
    ← mul_add, one_div, ← div_eq_inv_mul] at hm
  have ht := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg zero_le_two p)
  rw [← Real.mul_rpow zero_le_two (norm_nonneg _), ← norm_smul_of_nonneg zero_le_two,
    smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at ht
  exact ht

/-- Centering at the average costs at most `2 ^ p` relative to any constant. -/
public theorem excess_le_const (hp : 2 ≤ p) (hU : 0 < volume U) (hμ : volume U < ⊤)
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict U)) (c : E n) :
    (∫ x in U, ‖F x - (⨍ y in U, F y)‖ ^ p) ≤ (2 : ℝ) ^ p * ∫ x in U, ‖F x - c‖ ^ p := by
  let m := ⨍ y in U, F y
  have hA := excess_integrable hp hμ hF c
  have hB : IntegrableOn (fun _ : E n => ‖m - c‖ ^ p) U := integrableOn_const hμ.ne
  have hle := integral_mono (excess_integrable hp hμ hF m)
    (((hA.add hB).div_const 2).const_mul ((2 : ℝ) ^ p)) (by
      intro x
      have h := excess_sub_bound hp (F x - c) (m - c)
      rw [sub_sub_sub_cancel_right] at h
      exact h)
  rw [integral_const_mul, integral_div, integral_add' hA hB] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p))
  rw [div_le_iff₀ zero_lt_two, mul_two]
  exact add_le_add le_rfl (excess_mean_error hp hU hμ hF c)

end ASU
