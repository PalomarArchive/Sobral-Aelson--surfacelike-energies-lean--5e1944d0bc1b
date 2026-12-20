module

public import ASU.Frozen.E
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Power errors about a fixed center for Lemma 2.3 and Theorem 2.4 -/

open MeasureTheory Set

namespace ASU

variable {n : ℕ} {p : ℝ} {U V : Set (E n)} {F G : E n → E n}

/-- Compare the power error about a fixed center through an intermediate vector. -/
public theorem power_error_triangle (hp : 2 ≤ p) (x y c : E n) :
    ‖x - c‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖x - y‖ ^ p + ‖y - c‖ ^ p) := by
  have ht : ‖x - c‖ ≤ ‖x - y‖ + ‖y - c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - c)
  refine (Real.rpow_le_rpow (norm_nonneg _) ht (zero_le_two.trans hp)).trans ?_
  simpa only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm]
    using NNReal.coe_le_coe.mpr
      (NNReal.rpow_add_le_mul_rpow_add_rpow ‖x - y‖₊ ‖y - c‖₊ (one_le_two.trans hp))

private theorem integrable_power_difference (hp : 2 ≤ p)
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict U))
    (hG : MemLp G (ENNReal.ofReal p) (volume.restrict U)) :
    IntegrableOn (fun x => ‖F x - G x‖ ^ p) U := by
  have hp₀ := zero_lt_two.trans_le hp
  simpa only [IntegrableOn, ENNReal.toReal_ofReal hp₀.le, Pi.sub_apply] using
    (hF.sub hG).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top

/-- The integrated comparison separates the discrepancy of the fields from the error of G. -/
public theorem integral_power_error_triangle (hp : 2 ≤ p) (hμ : volume U < ⊤)
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict U))
    (hG : MemLp G (ENNReal.ofReal p) (volume.restrict U)) (c : E n) :
    (∫ x in U, ‖F x - c‖ ^ p) ≤ (2 : ℝ) ^ (p - 1) *
      ((∫ x in U, ‖F x - G x‖ ^ p) + ∫ x in U, ‖G x - c‖ ^ p) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hμ.ne
  have hFG := integrable_power_difference hp hF hG
  have hGc := integrable_power_difference hp hG (memLp_const c)
  have hFc := integrable_power_difference hp hF (memLp_const c)
  rw [← integral_add hFG hGc, ← integral_const_mul]
  exact integral_mono hFc ((Integrable.add hFG hGc).const_mul _)
    (fun x => power_error_triangle hp (F x) (G x) c)

/-- Shrinking the domain can only decrease the error when the center stays fixed. -/
public theorem integral_power_mono (hp : 2 ≤ p) (hμ : volume U < ⊤)
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict U)) (hV : V ⊆ U) (c : E n) :
    (∫ x in V, ‖F x - c‖ ^ p) ≤ ∫ x in U, ‖F x - c‖ ^ p := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hμ.ne
  exact setIntegral_mono_set (integrable_power_difference hp hF (memLp_const c))
    (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (.of_forall fun _ hx => hV hx)

end ASU
