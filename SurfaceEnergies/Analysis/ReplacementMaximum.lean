module

public import SurfaceEnergies.Frozen.IsReplacement
import SurfaceEnergies.Analysis.ReplacementMinimum
import ASU.Analysis.ZeroLinear
import SurfaceEnergies.Analysis.Energy
import ASU.Analysis.SobolevLinear

/-! # Two-sided bounds for harmonic replacements -/

open MeasureTheory Metric
open scoped RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {z : Point n} {R : ℝ} {u h : H1 (ball z R)}

/-- Apply the weak minimum principle to the negatives of both classes. -/
public theorem is_replacement.upper_bound (hr : is_replacement u h) (hR : 0 < R)
    {a : ℝ} (ha : ∀ᵐ x ∂volume.restrict (ball z R), u.val.1 x ≤ a) :
    ∀ᵐ x ∂volume.restrict (ball z R), h.val.1 x ≤ a := by
  obtain ⟨v, hv, _⟩ := exists_h1_of_wp (u.wp.const_smul (-1))
  obtain ⟨g, hg, hd⟩ := exists_h1_of_wp (h.wp.const_smul (-1))
  simp only [neg_one_mul, neg_one_smul] at hv hg hd
  have hdiff := ((is_replacement_iff_wp_zero u h).mp hr).2
  have hz := (hdiff.sub hdiff).sub hdiff
  rw [sub_self, sub_self, zero_sub, zero_sub] at hz
  have hn : is_replacement v g := by
    refine ⟨?_, ((zero_trace_iff_wp_zero hz.1).mpr hz).congr ?_⟩
    · intro φ hφ
      calc
        _ = ∫ x in ball z R, -⟪h.val.2 x, gradient φ x⟫ := by
          refine integral_congr_ae ?_
          filter_upwards [hd] with x hx
          rw [← hx, inner_neg_left]
        _ = 0 := by rw [integral_neg, hr.1 φ hφ, neg_zero]
    · filter_upwards [hv, hg] with x hx hy
      rw [← hx, ← hy, Pi.neg_apply, neg_sub, neg_sub_neg]
  have hh := hn.lower_bound hR (a := -a) (by
    filter_upwards [ha, hv] with x hx hy
    rw [← hy]
    exact neg_le_neg hx)
  filter_upwards [hh, hg] with x hx hy
  exact neg_le_neg_iff.mp (hx.trans_eq hy.symm)

end SurfaceEnergies
