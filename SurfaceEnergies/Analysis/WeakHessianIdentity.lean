module

public import SurfaceEnergies.Frozen.IsTest
public import ASU.Frozen.Test
import SurfaceEnergies.Analysis.AnnularRadial
import SurfaceEnergies.Analysis.LogLaplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # L² identity for rows of a compactly supported Hessian

Twice integrating by parts gives ∫ (∂ⱼ∂ᵢu)² = ∫ ∂ᵢᵢu ∂ⱼⱼu. Summing
the coordinate integrals avoids any estimate on the third derivatives.
-/

open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace
namespace SurfaceEnergies.WeakHessian

variable {n : ℕ+} {U : Set (Point n)} {u φ : Point n → ℝ}

/-- Smoothness of a first coordinate derivative. -/
public theorem coordinate_smooth (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (fun y => gradient u y i) := by
  simp_rw [annular_coord]
  exact (hu.fderiv_right (by simp)).clm_apply contDiff_const

/-- Differentiate the test in any fixed direction. -/
public theorem directional_test (hφ : ASU.test U φ) (d : Point n) :
    ASU.test U (fun x => fderiv ℝ φ x d) :=
  ⟨(hφ.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hφ.2.1.fderiv_apply ℝ d, (tsupport_fderiv_apply_subset ℝ d).trans hφ.2.2⟩

/-- Directional integration by parts needs smoothness only on the first
factor and compact test support on the second. -/
public theorem directional_integral (hu : ContDiff ℝ ∞ u) (hφ : ASU.test U φ)
    (d : Point n) :
    (∫ x in U, u x * fderiv ℝ φ x d) = -(∫ x in U, fderiv ℝ u x d * φ x) := by
  have ht := directional_test hφ d
  have hl (x : Point n) (hx : x ∉ U) : u x * fderiv ℝ φ x d = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hy => hx (hφ.2.2 hy)), zero_apply, mul_zero]
  have hr (x : Point n) (hx : x ∉ U) : fderiv ℝ u x d * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hφ.2.2 hy)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  have hd := (hu.continuous_fderiv (by simp)).clm_apply (continuous_const (y := d))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hd.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((hu.continuous.mul ht.1.continuous).integrable_of_hasCompactSupport ht.2.1.mul_left)
    ((hu.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun x _ => hu.differentiable (by simp) x) (fun x _ => hφ.1.differentiable (by simp) x)

private theorem coordinate_integral (hu : ContDiff ℝ ∞ u) (hφ : is_test univ φ)
    (i : Fin n) :
    (∫ x, u x * gradient φ x i) = -(∫ x, gradient u x i * φ x) := by
  simpa only [Measure.restrict_univ, annular_coord] using
    directional_integral hu hφ (EuclideanSpace.single i (1 : ℝ))

private theorem mixed_comm (hu : ContDiff ℝ ∞ u) (i j : Fin n) :
    (fun x => gradient (fun y => gradient u y i) x j) =
      (fun x => gradient (fun y => gradient u y j) x i) := by
  funext x
  have hd := (hu.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have hs := (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  simp only [annular_coord, fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hs.eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

private theorem integral_mixed_sq (hu : is_test univ u) (i j : Fin n) :
    (∫ x, (gradient (fun y => gradient u y i) x j) ^ 2) =
      ∫ x, gradient (fun y => gradient u y i) x i *
        gradient (fun y => gradient u y j) x j := by
  let v := fun k : Fin n => fun x => gradient u x k
  have hv (k : Fin n) : is_test univ (v k) := hu.gradient_coord k
  let w := fun x => gradient (v i) x j
  have hw : is_test univ w := (hv i).gradient_coord j
  have he : (fun x => gradient w x j) =
      (fun x => gradient (fun y => gradient (v j) y j) x i) := by
    have he₁ : w = (fun x => gradient (v j) x i) := mixed_comm hu.1 i j
    rw [he₁, mixed_comm (hv j).1 i j]
  have h := coordinate_integral (hv i).1 hw j
  rw [show (∫ x, v i x * gradient w x j) =
    ∫ x, v i x * gradient (fun y => gradient (v j) y j) x i from
      integral_congr_ae (.of_forall fun x => congrArg (v i x * ·) (congrFun he x)),
    coordinate_integral (hv i).1 ((hv j).gradient_coord j) i, neg_inj] at h
  simp only [sq]
  exact h.symm

/-- The energy of any one row is at most the full Hessian energy, which
coincides with the integral of the squared Laplacian. -/
public theorem integral_row_sq_le (hu : is_test univ u) (i : Fin n) :
    (∫ x, ‖gradient (fun y => gradient u y i) x‖ ^ 2) ≤
      ∫ x, (∑ j : Fin n, gradient (fun y => gradient u y j) x j) ^ 2 := by
  let A := fun i j : Fin n => fun x => gradient (fun y => gradient u y i) x j
  have hA (j k : Fin n) : is_test univ (A j k) := (hu.gradient_coord j).gradient_coord k
  have hi (j k : Fin n) : Integrable (fun x => A j j x * A k k x) volume :=
    ((hA j j).1.continuous.mul (hA k k).1.continuous).integrable_of_hasCompactSupport
      (hA j j).2.1.mul_right
  have hs (j k : Fin n) : Integrable (fun x => A j k x ^ 2) volume := by
    simp only [sq]
    exact ((hA j k).1.continuous.mul (hA j k).1.continuous).integrable_of_hasCompactSupport
      (hA j k).2.1.mul_right
  have he (x : Point n) :
      ‖gradient (fun y => gradient u y i) x‖ ^ 2 = ∑ j : Fin n, A i j x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [A, RCLike.inner_apply, conj_trivial, sq]
  have hΔ (x : Point n) :
      (∑ j : Fin n, gradient (fun y => gradient u y j) x j) ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n, A j j x * A k k x := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  simp_rw [he, hΔ]
  rw [integral_finsetSum _ (fun j _ => hs i j),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  have hrow (j : Fin n) :
      (∫ x, ∑ k : Fin n, A j j x * A k k x) = ∑ k : Fin n, ∫ x, A j k x ^ 2 := by
    rw [integral_finsetSum _ (fun k _ => hi j k)]
    exact Finset.sum_congr rfl fun k _ => (integral_mixed_sq hu j k).symm
  simp_rw [hrow]
  exact Finset.single_le_sum (f := fun j => ∑ k : Fin n, ∫ x, A j k x ^ 2)
    (fun j _ => Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _)
    (Finset.mem_univ i)

end SurfaceEnergies.WeakHessian
