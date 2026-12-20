module

public import SurfaceEnergies.Analysis.KernelLaplacian
import SurfaceEnergies.Analysis.AnnularRadial
import SurfaceEnergies.Analysis.InteriorScale
import ASU.Analysis.ScaleMeasure
import ASU.Analysis.ScaleRegion

/-! # Local radial tests for a distributional Laplace equation -/

open MeasureTheory Set Metric
open scoped ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {r : ℝ} {K U : Set (Point n)}

public theorem kernel_support {φ : Point n → ℝ} (hφ : tsupport φ ⊆ closedBall 0 1)
    (x : Point n) (hr : 0 < r) :
    tsupport (fun y => φ (r⁻¹ • (y - x))) ⊆ closedBall x r := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  have ht := hφ (subset_closure (show r⁻¹ • (y - x) ∈ Function.support φ from hy))
  rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
    inv_mul_le_iff₀ hr, mul_one, ← dist_eq_norm, ← mem_closedBall] at ht

public theorem laplace_setIntegral {φ f : Point n → ℝ} (h : tsupport φ ⊆ U) :
    (∫ x in U, f x * ∑ i : Fin n, gradient (fun y => gradient φ y i) x i) =
      ∫ x, f x * ∑ i : Fin n, gradient (fun y => gradient φ y i) x i := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  simp_rw [annular_coord]
  exact image_eq_zero_of_notMem_tsupport
    (f := fun z => fderiv ℝ (fun v => fderiv ℝ φ v (EuclideanSpace.single i 1)) z
      (EuclideanSpace.single i 1))
    (fun ht => hy (h (tsupport_fderiv_apply_subset ℝ _ (tsupport_fderiv_apply_subset ℝ _ ht))))

public theorem image_closedBall_scale (x : Point n) (hr : 0 < r) :
    Set.image (fun y => x + r • y) (closedBall (0 : Point n) 1) = closedBall x r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hr.le).trans_eq (mul_one r)
  intro hy
  refine ⟨r⁻¹ • (y - x), ?_, ASU.scale_unscale x hr y⟩
  rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
    inv_mul_le_iff₀ hr, mul_one, ← dist_eq_norm, ← mem_closedBall]

/-- The radius change of variables holds on any integration set containing the kernel. -/
public theorem normalized_kernel_integral {φ : Point n → ℝ}
    (hφ : tsupport φ ⊆ closedBall 0 1) (hr : 0 < r) (hK : closedBall x r ⊆ K)
    (f : Point n → ℝ) :
    (∫ y in K, r⁻¹ ^ n.val * φ (r⁻¹ • (y - x)) * f y) =
      ∫ w in closedBall (0 : Point n) 1, φ w * f (x + r • w) := by
  let F := fun y => r⁻¹ ^ n.val * φ (r⁻¹ • (y - x)) * f y
  have he (U : Set (Point n)) (hU : closedBall x r ⊆ U) :
      (∫ y in U, F y) = ∫ y, F y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have h := image_eq_zero_of_notMem_tsupport
      (f := fun y => φ (r⁻¹ • (y - x))) (x := y)
      (fun ht => hy (hU (kernel_support hφ x hr ht)))
    simp only [F, h, mul_zero, zero_mul]
  change (∫ y in K, F y) = _
  rw [he K hK, ← he _ Subset.rfl, ← image_closedBall_scale x hr,
    ASU.integral_image_scale hr, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_closedBall fun w _ => ?_
  simp only [F, ASU.unscale_scale x hr, inv_pow]
  field_simp

end SurfaceEnergies
