module

public import SurfaceEnergies.Analysis.KernelMean
import SurfaceEnergies.Analysis.AnnularRadial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Distributional Laplacian of a smooth scalar function -/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {u φ : Point n → ℝ}

private theorem poisson_coordinate_smooth (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (fun y => gradient u y i) := by
  simp_rw [annular_coord]
  exact (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem poisson_coordinate_support (hc : HasCompactSupport φ) (i : Fin n) :
    HasCompactSupport (fun y => gradient φ y i) := by
  simp_rw [annular_coord]
  exact hc.fderiv_apply ℝ _

private theorem poisson_coordinate_integral (hu : ContDiff ℝ ∞ u)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin n) :
    (∫ y, u y * gradient φ y i) = -(∫ y, gradient u y i * φ y) := by
  simp_rw [annular_coord]
  let d := EuclideanSpace.single i (1 : ℝ)
  have hud := (hu.continuous_fderiv (by simp)).clm_apply (continuous_const (y := d))
  have hφd := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := d))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hud.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hu.continuous.mul hφd).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ d).mul_left)
    ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hu.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

/-- The smooth source for the representation formula is the negative Laplacian. -/
public theorem poisson_smooth_source (hu : ContDiff ℝ ∞ u) :
    let g := fun y => -(∑ i : Fin n, gradient (fun t => gradient u t i) y i)
    Continuous g ∧ ∀ φ, is_test univ φ →
      (∫ y in univ, u y * ∑ i : Fin n, gradient (fun t => gradient φ t i) y i) =
        -(∫ y in univ, φ y * g y) := by
  intro g
  have hdu (i : Fin n) := poisson_coordinate_smooth hu i
  have hddu (i : Fin n) := poisson_coordinate_smooth (hdu i) i
  refine ⟨(continuous_finsetSum _ (fun i _ => (hddu i).continuous)).neg, ?_⟩
  intro φ hφ
  have hdφ (i : Fin n) := poisson_coordinate_smooth hφ.1 i
  have hcφ (i : Fin n) := poisson_coordinate_support hφ.2.1 i
  simp only [g, Measure.restrict_univ, mul_neg, integral_neg, neg_neg, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [poisson_coordinate_integral hu (hdφ i) (hcφ i) i,
      poisson_coordinate_integral (hdu i) hφ.1 hφ.2.1 i, neg_neg]
    exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
  · exact fun i _ => (hφ.1.continuous.mul (hddu i).continuous).integrable_of_hasCompactSupport
      hφ.2.1.mul_right
  · exact fun i _ =>
      (hu.continuous.mul (poisson_coordinate_smooth (hdφ i) i).continuous).integrable_of_hasCompactSupport
        (poisson_coordinate_support (hcφ i) i).mul_left

end SurfaceEnergies
