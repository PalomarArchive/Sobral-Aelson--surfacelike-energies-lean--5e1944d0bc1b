module

public import SurfaceEnergies.Analysis.WeightEndpoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The radial weight at comparable radii

Changing variables from t to s t moves all dependence on s into an
increasing kernel and a power with positive exponent. This works up to s = 1.
-/

open MeasureTheory Set
namespace SurfaceEnergies

private theorem rescale_weight_integral {σ : ℝ → ℝ} {α s : ℝ} (k : ℕ) (hs : 0 < s)
    (hi : IntegrableOn (fun t => σ (s ^ α * t ^ α) * (1 - t) ^ k) (Ioo 0 1)) :
    let f := fun t : ℝ => σ (t ^ α) * (1 - t / s) ^ k
    IntegrableOn f (Ioo 0 s) ∧
      s * (∫ t in Ioo 0 1, σ (s ^ α * t ^ α) * (1 - t) ^ k) = ∫ t in Ioo 0 s, f t := by
  intro f
  have he : EqOn (fun t => f (s * t)) (fun t => σ (s ^ α * t ^ α) * (1 - t) ^ k)
      (Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only [f]
    rw [Real.mul_rpow hs.le ht.1.le, mul_div_cancel_left₀ _ hs.ne']
  have hscale := IntervalIntegrable.comp_mul_left_iff (a := 0) (b := s) (f := f) hs.ne'
  rw [zero_div, div_self hs.ne', intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le] at hscale
  refine ⟨hscale.mp (hi.congr_fun he.symm measurableSet_Ioo), ?_⟩
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f s
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo he, smul_eq_mul] at h
  exact h

/-- Monotonicity of s W(s), including the integral value at the unit radius. -/
public theorem monotoneOn_mul_weight {σ : ℝ → ℝ} {p : ℝ} (h : admissible_at σ p)
    (n : ℕ+) {w : ℝ → ℝ}
    (hw : ∀ s ∈ Ioc (0 : ℝ) 1,
      let α := min (1 / p) 1
      let g := fun t : ℝ => σ (s ^ α * t ^ α) * (1 - t) ^ (n.val - 1)
      IntegrableOn g (Ioo 0 1) ∧ w s = (∫ t in Ioo 0 1, g t) + s ^ (2 * α - 2)) :
    MonotoneOn (fun s => s * w s) (Ioc 0 1) := by
  let α := min (1 / p) 1
  have ha : 1 / 2 < α := lt_min (one_div_lt_one_div_of_lt h.1 h.2.1) (by norm_num)
  intro s hs R hR hsR
  obtain ⟨his, hes⟩ := rescale_weight_integral _ hs.1 (hw s hs).1
  obtain ⟨hiR, heR⟩ := rescale_weight_integral _ hR.1 (hw R hR).1
  dsimp only
  rw [(hw s hs).2, (hw R hR).2, mul_add, mul_add, hes, heR]
  apply add_le_add
  · have hsub : Ioo (0 : ℝ) s ⊆ Ioo 0 R := Ioo_subset_Ioo_right hsR
    refine (setIntegral_mono_on his (hiR.mono_set hsub) measurableSet_Ioo ?_).trans
      (setIntegral_mono_set hiR ?_ (.of_forall fun _ => @hsub _))
    · intro t ht
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hs.1).mpr ht.2.le))
          (sub_le_sub_left (div_le_div_of_nonneg_left ht.1.le hs.1 hsR) _) _) (h.2.2.1 _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (h.2.2.1 _) (pow_nonneg
        (sub_nonneg.mpr ((div_le_one hR.1).mpr ht.2.le)) _)
  · have he (t : ℝ) (ht : 0 < t) : t * t ^ (2 * α - 2) = t ^ (1 + (2 * α - 2)) := by
      rw [Real.rpow_add ht, Real.rpow_one]
    rw [he s hs.1, he R hR.1]
    exact Real.rpow_le_rpow hs.1.le hsR (by linarith only [ha])

end SurfaceEnergies
