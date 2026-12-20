module

public import ASU.Frozen.E
import ASU.Analysis.PowerError
import ASU.Analysis.ExcessCompare

/-! # Transferring centered decay from a comparison field -/

open MeasureTheory Set

namespace ASU

private theorem combine_transfer {d k D t A B : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hD : 0 ≤ D) (ht : 0 ≤ t) (ht' : t ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    d * (k * (B + D * t * (k * (B + A)))) ≤
      d * k * (1 + D * k) * t * A + d * k * (1 + D * k) * B := by
  have h₁ : 0 ≤ d * k * t * A := by positivity
  have h₂ : 0 ≤ d * k * D * k * (1 - t) * B := by
    have := sub_nonneg.mpr ht'
    positivity
  rw [← sub_nonneg]
  convert add_nonneg h₁ h₂ using 1
  ring

/-- Transfer the estimate with one constant for both terms. The comparison center
on the smaller set can be arbitrary and may depend on the larger-set center. -/
public theorem excess_transfer {n : ℕ} {U V : Set (E n)} {F G : E n → E n}
    {p D t : ℝ} (hp : 2 ≤ p) (hU : 0 < volume U) (hV : volume V < ⊤)
    (hUV : U ⊆ V) (hF : MemLp F (ENNReal.ofReal p) (volume.restrict V))
    (hG : MemLp G (ENNReal.ofReal p) (volume.restrict V))
    (hD : 0 ≤ D) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hdec : ∀ a : E n, ∃ b : E n, (∫ x in U, ‖G x - b‖ ^ p) ≤
      D * t * (∫ x in V, ‖G x - a‖ ^ p)) :
    let C := (2 : ℝ) ^ p * 2 ^ (p - 1) * (1 + D * 2 ^ (p - 1))
    (∫ x in U, ‖F x - (⨍ y in U, F y)‖ ^ p) ≤
      C * t * (∫ x in V, ‖F x - (⨍ y in V, F y)‖ ^ p) +
      C * (∫ x in V, ‖F x - G x‖ ^ p) := by
  let a := ⨍ y in V, F y
  obtain ⟨b, hb⟩ := hdec a
  have hμ := (measure_mono hUV).trans_lt hV
  have hf := hF.mono_measure (Measure.restrict_mono hUV le_rfl)
  have hg := hG.mono_measure (Measure.restrict_mono hUV le_rfl)
  have h₁ := integral_power_mono hp hV (hF.sub hG) hUV 0
  simp only [Pi.sub_apply, sub_zero] at h₁
  have h₂ := integral_power_error_triangle hp hV hG hF a
  simp_rw [show ∀ x, ‖G x - F x‖ = ‖F x - G x‖ from fun x => norm_sub_rev _ _] at h₂
  have hd := Real.rpow_nonneg (zero_le_two (α := ℝ)) p
  have hk := Real.rpow_nonneg (zero_le_two (α := ℝ)) (p - 1)
  refine (excess_le_const hp hU hμ hf b).trans ?_
  refine (mul_le_mul_of_nonneg_left (integral_power_error_triangle hp hμ hf hg b) hd).trans ?_
  have h₃ := hb.trans (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hD ht))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hk) hd).trans ?_
  exact combine_transfer hd hk hD ht ht' (integral_nonneg fun x =>
    Real.rpow_nonneg (norm_nonneg _) _) (integral_nonneg fun x =>
    Real.rpow_nonneg (norm_nonneg _) _)

end ASU
