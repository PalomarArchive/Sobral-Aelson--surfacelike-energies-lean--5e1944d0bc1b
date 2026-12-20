/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

/- Adapted from ASU at 93fbea6d. Set images are written explicitly. -/

public import ASU.Frozen.WpZero
import ASU.Analysis.ScalePull
import ASU.Analysis.ScaleRegion
import ASU.Analysis.ScaleTrace
import ASU.Analysis.SobolevLinear

/-! # Competitor transport to the original coordinates -/

namespace ASU

variable {n : ℕ} {a p : ℝ} {U : Set (E n)} {w : E n → ℝ} {H : E n → E n}

private theorem reciprocal_scale_apply (a : ℝ) (z y : E n) :
    -(a⁻¹ • z) + a⁻¹ • y = a⁻¹ • (y - z) := by
  rw [smul_sub, sub_eq_add_neg, add_comm]

private theorem reciprocal_scale_image (ha : 0 < a) (z : E n) (U : Set (E n)) :
    Set.image (fun y => -(a⁻¹ • z) + a⁻¹ • y) (Set.image (fun x => z + a • x) U) = U := by
  simp only [reciprocal_scale_apply, unscale_image_scale_image z ha]

/-- Returning to the original coordinates multiplies the weak gradient by `c / a`. -/
public theorem wp.scale_push (ha : 0 < a) (z : E n) (h : wp p U w H) (c : ℝ) :
    wp p (Set.image (fun x => z + a • x) U) (fun y => c * w (a⁻¹ • (y - z)))
      (fun y => (c / a) • H (a⁻¹ • (y - z))) := by
  rw [← reciprocal_scale_image ha z U] at h
  simpa only [reciprocal_scale_apply, div_eq_mul_inv, mul_smul] using
    (wp.scale_pull (inv_pos.mpr ha) h).const_smul c

/-- A competitor difference with zero trace retains zero trace on the image. -/
public theorem wp_zero.scale_push (ha : 0 < a) (z : E n) (h : wp_zero p U w H) (c : ℝ) :
    wp_zero p (Set.image (fun x => z + a • x) U) (fun y => c * w (a⁻¹ • (y - z)))
      (fun y => (c / a) • H (a⁻¹ • (y - z))) := by
  rw [← reciprocal_scale_image ha z U] at h
  simpa only [reciprocal_scale_apply, div_eq_mul_inv, mul_smul] using
    wp_zero.scale_pull (inv_pos.mpr ha) h c

end ASU
