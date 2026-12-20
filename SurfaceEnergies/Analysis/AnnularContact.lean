module

public import SurfaceEnergies.Frozen.Point
import SurfaceEnergies.Analysis.AnnularRadial
import ASU.Background.STU.Analysis.LocalHessian

/-! # The second derivative test in Cartesian coordinates -/

open Set Metric Filter
open scoped Topology RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {f q : Point n → ℝ}

/-- Each summand of the coordinate Laplacian is the corresponding Hessian entry. -/
public theorem annular_second_coord (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    gradient (fun w => gradient f w i) x i =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  simp_rw [annular_coord]
  rw [fderiv_clm_apply hd (differentiableAt_const (EuclideanSpace.single i 1))]
  simp

/-- The Laplacian of a lower touching test cannot exceed that of a C² function. -/
public theorem laplacian_le_of_lower_contact (hf : ContDiffAt ℝ 2 f x)
    (hq : ContDiffAt ℝ 2 q x) (h : IsLocalMin (fun w => f w - q w) x) :
    (∑ i : Fin n, gradient (fun w => gradient q w i) x i) ≤
      ∑ i : Fin n, gradient (fun w => gradient f w i) x i := by
  have hd := hf.sub hq
  have hp := STU.isPositive_fderiv_gradient_of_isLocalMin hd h
  have he : fderiv ℝ (fun w => f w - q w) =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ q := by
    filter_upwards [hf.eventually (by simp), hq.eventually (by simp)] with w hfw hqw
    exact fderiv_fun_sub (hfw.differentiableAt (by simp)) (hqw.differentiableAt (by simp))
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hq' := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  refine Finset.sum_le_sum fun i _ => ?_
  let e : Point n := EuclideanSpace.single i 1
  have hs : 0 ≤ ⟪fderiv ℝ (gradient (fun w => f w - q w)) x e, e⟫ :=
    hp.re_inner_nonneg_left e
  rw [STU.inner_fderiv_gradient_at hd, he.fderiv_eq, fderiv_sub hf' hq',
    sub_apply, sub_apply] at hs
  rw [annular_second_coord hf i, annular_second_coord hq i]
  exact sub_nonneg.mp hs

end SurfaceEnergies
