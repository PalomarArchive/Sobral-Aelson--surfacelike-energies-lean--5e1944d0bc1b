module

public import SurfaceEnergies.Frozen.ExistsUniqueReplacement
import SurfaceEnergies.Analysis.Sobolev
import ASU.Analysis.SobolevAffine

/-! # A nonconstant datum for the Dirichlet problem in dimension one -/

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace
namespace SurfaceEnergies.Examples

private theorem unit_axis {n : ℕ+} (i : Fin n) :
    ‖(EuclideanSpace.single i 1 : Point n)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

/-- The first coordinate on a translated interval has unit weak gradient.
The Dirichlet theorem applies to this actual Sobolev class. -/
public theorem affine_dirichlet_dim_one (z : Point 1) (R : ℝ) (hR : 0 < R) :
    ∃ u : H1 (ball z R),
      (∀ᵐ x ∂volume.restrict (ball z R), u.val.1 x = x.ofLp 0 ∧ ‖u.val.2 x‖ = 1) ∧
      ∃! h : H1 (ball z R), is_replacement u h := by
  let d : Point 1 := EuclideanSpace.single 0 1
  have hd : ‖d‖ = 1 := unit_axis (n := 1) 0
  have hp := ASU.wp_affine (p := 2) le_rfl (isOpen_ball (x := z) (ε := R)) isBounded_ball 0 d
  obtain ⟨u, hu, hg⟩ := exists_h1_of_wp hp
  refine ⟨u, ?_, existsUnique_replacement 1 z R hR u⟩
  filter_upwards [hu, hg] with x hx hG
  rw [← hx, ← hG, hd, zero_add]
  simp only [d, EuclideanSpace.inner_single_left, map_one, one_mul, and_true]

end SurfaceEnergies.Examples
