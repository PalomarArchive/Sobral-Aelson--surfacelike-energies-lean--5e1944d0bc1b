module

public import ASU.Frozen.Replacement
import ASU.Analysis.PowerConvex
import ASU.Analysis.WeakTestExtension

/-! # ASU. Shift-independent energy gap for replacements -/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace ASU

variable {n : ℕ} {U : Set (E n)} {p : ℝ} {q : E n}
  {ψ h : E n → ℝ} {P H : E n → E n}

/-- The same estimate holds for each competitor in the trace class of the solution.
The constant is independent of the shift and the region. -/
public theorem replacement.shifted_gap (hr : replacement p q U ψ P h H)
    (hμ : volume U ≠ ⊤) (hψ : wp p U ψ P) :
    (2 : ℝ) ^ (1 - p) * (∫ x in U, ‖P x - H x‖ ^ p) ≤
      ∫ x in U, (‖P x + q‖ ^ p - ‖H x + q‖ ^ p) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hμ
  have hp := hr.1.1
  have hp₀ : 0 ≤ p := zero_le_two.trans hp
  have hP := hψ.2.2.2.1
  have hH := hr.1.2.2.2.1
  have norm_int {F : E n → E n} (hf : MemLp F (ENNReal.ofReal p) (volume.restrict U)) :
      Integrable (fun x => ‖F x‖ ^ p) (volume.restrict U) := by
    simpa only [ENNReal.toReal_ofReal hp₀] using hf.integrable_norm_rpow'
  have hleft := (norm_int (hP.sub hH)).const_mul ((2 : ℝ) ^ (1 - p))
  have hright := (norm_int (hP.add (memLp_const q))).sub (norm_int (hH.add (memLp_const q)))
  obtain ⟨hi, hz⟩ := hr.test_zero hμ hr.2.1
  have hle := integral_mono hleft (hright.add (hi.const_mul p)) (by
    intro x
    have h := power_gap hp (P x + q) (H x + q)
    rw [add_sub_add_right_eq_sub, ← neg_sub (H x) (P x), inner_neg_right, mul_neg,
      mul_neg, sub_neg_eq_add] at h
    rw [norm_neg, norm_sub_rev] at h
    exact h)
  rw [integral_add' hright (hi.const_mul p), integral_const_mul, integral_const_mul, hz,
    mul_zero, add_zero] at hle
  exact hle

end ASU
