module

public import SurfaceEnergies.Frozen.Point
import SurfaceEnergies.Analysis.AnnularRadial
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Laplacian of a scalar mollification

We use the derivative argument of ASU.Analysis.SmoothApproxOn twice, as in
ASU.Background.STU.Analysis.SmoothKernelDerivatives at 93fbea6d. Reflection of
the kernel changes the sign of each derivative, giving a positive sign after
two derivatives in the same coordinate.
-/

open MeasureTheory
open scoped ContDiff Convolution
namespace SurfaceEnergies

variable {n : ℕ+} {f k : Point n → ℝ}

private theorem annular_reflected_kernel (hk : ContDiff ℝ ∞ k)
    (x u v : Point n) :
    fderiv ℝ (fun z => k (x - z)) u v = -(fderiv ℝ k (x - u) v) := by
  have hd := ((hk.differentiable (by simp)).differentiableAt.hasFDerivAt).comp u
    ((hasFDerivAt_const x u).sub (hasFDerivAt_id u))
  change fderiv ℝ (k ∘ ((fun _ => x) - id)) u v = _
  rw [hd.fderiv]
  simp

private theorem annular_reflected_second (hk : ContDiff ℝ ∞ k)
    (x u v : Point n) :
    fderiv ℝ (fun w => fderiv ℝ (fun z => k (x - z)) w v) u v =
      fderiv ℝ (fun w => fderiv ℝ k w v) (x - u) v := by
  have hdk : ContDiff ℝ ∞ (fun w => fderiv ℝ k w v) :=
    (hk.fderiv_right (by simp)).clm_apply contDiff_const
  simp_rw [annular_reflected_kernel hk]
  rw [fderiv_fun_neg, neg_apply, annular_reflected_kernel hdk, neg_neg]

private theorem annular_deriv_convolution (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x v : Point n) :
    fderiv ℝ (fun w => ∫ z, f z * k (w - z)) x v =
      ∫ z, f z * fderiv ℝ k (x - z) v := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := hc.hasFDerivAt_convolution_right L hf (hk.of_le (by simp)) x
  change fderiv ℝ (f ⋆[L, volume] k) x v = _
  rw [h.fderiv, convolution_precompR_apply L hf (hc.fderiv ℝ)
    (hk.continuous_fderiv (by simp))]
  rfl

/-- Distributional testing against the reflected kernel gives the pointwise
coordinate Laplacian of the mollification. -/
public theorem annular_laplacian_convolution (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x : Point n) :
    let m := fun w => ∫ z, f z * k (w - z)
    let q := fun z => k (x - z)
    (∑ i : Fin n, gradient (fun w => gradient m w i) x i) =
      ∫ z, f z * (∑ i : Fin n, gradient (fun w => gradient q w i) z i) := by
  dsimp only
  simp_rw [annular_coord, annular_reflected_second hk, Finset.mul_sum]
  have hd (v : Point n) : ContDiff ℝ ∞ (fun w => fderiv ℝ k w v) :=
    (hk.fderiv_right (by simp)).clm_apply contDiff_const
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [annular_deriv_convolution hf hk hc]
    exact annular_deriv_convolution hf (hd _) (hc.fderiv_apply ℝ _) x _
  · intro i _
    let e : Point n := EuclideanSpace.single i 1
    have hdk := ((hd e).continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))
    exact (((hc.fderiv_apply ℝ e).fderiv_apply ℝ e).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hf hdk x).integrable

end SurfaceEnergies
