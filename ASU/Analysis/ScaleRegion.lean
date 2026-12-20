module

public import ASU.Frozen.B
public import ASU.Frozen.InteriorRegion
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Change of test regions for Lemma 2.1 -/

open Metric Set

namespace ASU

variable {n : ℕ} {a : ℝ} {U V : Set (E n)}

/-- The spatial change of variables in Lemma 2.1, with its explicit inverse. -/
@[expose] public noncomputable def scale_homeomorph (z : E n) (ha : 0 < a) : E n ≃ₜ E n where
  toFun x := z + a • x
  invFun y := a⁻¹ • (y - z)
  left_inv x := by simp only [add_sub_cancel_left, inv_smul_smul₀ ha.ne']
  right_inv y := by simp only [smul_inv_smul₀ ha.ne', add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The forward change recovers the point in the original coordinates. -/
public theorem scale_unscale (z : E n) (ha : 0 < a) (y : E n) :
    z + a • (a⁻¹ • (y - z)) = y :=
  (scale_homeomorph z ha).apply_symm_apply y

/-- The inverse change recovers the point in the rescaled coordinates. -/
public theorem unscale_scale (z : E n) (ha : 0 < a) (x : E n) :
    a⁻¹ • (z + a • x - z) = x :=
  (scale_homeomorph z ha).symm_apply_apply x

/-- The forward image of the inverse image in rescaled coordinates is exactly the original set. -/
public theorem scale_image_unscale_image (z : E n) (ha : 0 < a) (V : Set (E n)) :
    (fun x => z + a • x) '' ((fun y => a⁻¹ • (y - z)) '' V) = V :=
  (scale_homeomorph z ha).toEquiv.image_symm_image V

/-- Rescaling a set and returning to unit coordinates recovers the whole set. -/
public theorem unscale_image_scale_image (z : E n) (ha : 0 < a) (U : Set (E n)) :
    (fun y => a⁻¹ • (y - z)) '' ((fun x => z + a • x) '' U) = U :=
  (scale_homeomorph z ha).toEquiv.symm_image_image U

/-- The full open unit ball maps onto the open ball of radius a. -/
public theorem scale_image_ball_one (z : E n) (ha : 0 < a) :
    (fun x => z + a • x) '' (B 1) = ball z a :=
  (image_image (z + ·) (a • ·) (B 1)).symm.trans (affinity_unitBall ha z)

/-- The inverse change maps the full original ball onto the open unit ball. -/
public theorem unscale_image_ball (z : E n) (ha : 0 < a) :
    (fun y => a⁻¹ • (y - z)) '' ball z a = B 1 := by
  rw [← scale_image_ball_one z ha, unscale_image_scale_image z ha]

private theorem interior_region.homeomorph_image {Ω : Set (E n)}
    (hU : interior_region U Ω) (e : E n ≃ₜ E n) :
    interior_region (e '' U) (e '' Ω) := by
  unfold interior_region
  rw [← e.image_closure]
  exact ⟨e.isOpenMap _ hU.1, hU.2.1.image e.continuous, image_mono hU.2.2⟩

/-- A test region compactly contained in the unit ball maps to one in the original ball. -/
public theorem interior_region.scale_image (hU : interior_region U (B 1))
    (z : E n) (ha : 0 < a) :
    interior_region ((fun x => z + a • x) '' U) (ball z a) := by
  rw [← scale_image_ball_one z ha]
  exact hU.homeomorph_image (scale_homeomorph z ha)

/-- Every test region compactly contained in the original ball returns to the unit ball. -/
public theorem interior_region.unscale_image {z : E n} (hV : interior_region V (ball z a))
    (ha : 0 < a) :
    interior_region ((fun y => a⁻¹ • (y - z)) '' V) (B 1) := by
  rw [← unscale_image_ball z ha]
  exact hV.homeomorph_image (scale_homeomorph z ha).symm

end ASU
