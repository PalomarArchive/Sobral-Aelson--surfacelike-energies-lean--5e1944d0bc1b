module

public import SurfaceEnergies.Supporting.WeightLeBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Monotonicity of the oscillation weight -/

open MeasureTheory Set
namespace SurfaceEnergies

variable {n : ℕ+} {σ : ℝ → ℝ} {p s r u v : ℝ}

/-- The value is determined by the integral on the unit interval. -/
public theorem has_weight.unique (hu : has_weight n σ p s u) (hv : has_weight n σ p s v) :
    u = v :=
  hu.2.2.2.2.trans hv.2.2.2.2.symm

/-- Both terms decrease with the scale. -/
public theorem has_weight.antitone (h : admissible_at σ p) (hr : has_weight n σ p r u)
    (hs : has_weight n σ p s v) (hrs : r ≤ s) : v ≤ u := by
  let α := min (1 / p) 1
  have ha : 0 < α := lt_min (one_div_pos.mpr h.1) zero_lt_one
  have ha₁ : α ≤ 1 := min_le_right _ _
  have hr₀ := hr.2.1
  have hs₀ := hs.2.1
  rw [hr.2.2.2.2, hs.2.2.2.2]
  apply add_le_add
  · apply setIntegral_mono_on hs.2.2.2.1 hr.2.2.2.1 measurableSet_Ioo
    intro t ht
    have ht₀ := Real.rpow_pos_of_pos ht.1 α
    exact mul_le_mul_of_nonneg_right (h.2.2.2.1
      (mul_pos (Real.rpow_pos_of_pos hr₀ α) ht₀)
      (mul_pos (Real.rpow_pos_of_pos hs₀ α) ht₀)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr₀.le hrs ha.le) ht₀.le))
      (pow_nonneg (sub_nonneg.mpr ht.2.le) _)
  · exact Real.rpow_le_rpow_of_nonpos hr₀ hrs (by linarith only [ha₁] : 2 * α - 2 ≤ 0)

/-- One function works simultaneously at all scales, with no choice of a
value outside the defining interval. -/
public theorem admissible_at.exists_antitone_weight (h : admissible_at σ p) (n : ℕ+) :
    ∃ w : ↥(Ioo (0 : ℝ) 1) → ℝ,
      (∀ s : ↥(Ioo (0 : ℝ) 1), has_weight n σ p s.val (w s)) ∧ Antitone w := by
  have hex (s : ↥(Ioo (0 : ℝ) 1)) : ∃ w, has_weight n σ p s.val w := by
    obtain ⟨w, _, hw, _⟩ := weight_le_bracket n p σ h s.val s.property
    exact ⟨w, hw⟩
  choose w hw using hex
  exact ⟨w, hw, fun r s hrs => (hw r).antitone h (hw s) hrs⟩

end SurfaceEnergies
