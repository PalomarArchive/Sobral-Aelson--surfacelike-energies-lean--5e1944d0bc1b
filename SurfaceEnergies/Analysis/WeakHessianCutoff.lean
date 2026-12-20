module

public import SurfaceEnergies.Frozen.IsTest
import SurfaceEnergies.Analysis.AnnularRadial
import SurfaceEnergies.Analysis.LogLaplacian
import SurfaceEnergies.Analysis.PoissonBoundSmooth
import SurfaceEnergies.Analysis.WeakHessianIdentity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Ring

/-! # A local L² Hessian bound for smooth functions with bounded Laplacian

The Laplacian of the cutoff product is bounded by a fixed continuous function
on the compact support. This uses only a bound on the original function and
on its Laplacian, with the interior derivative bound supplied by the kernels.
-/

open MeasureTheory Metric Set
open scoped ContDiff
namespace SurfaceEnergies.WeakHessian

variable {n : ℕ+} {u η : Point n → ℝ}

private theorem coordinate_mul (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u)
    (i : Fin n) (x : Point n) :
    gradient (η * u) x i = η x * gradient u x i + u x * gradient η x i := by
  rw [annular_coord, annular_coord, annular_coord,
    fderiv_mul (hη.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  simp [add_comm]

private theorem coordinate_add (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u)
    (i : Fin n) (x : Point n) :
    gradient (η + u) x i = gradient η x i + gradient u x i := by
  rw [annular_coord, annular_coord, annular_coord,
    fderiv_add (hη.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  rfl

private theorem laplacian_mul (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u)
    (x : Point n) :
    (∑ i : Fin n, gradient (fun y => gradient (η * u) y i) x i) =
      η x * (∑ i : Fin n, gradient (fun y => gradient u y i) x i) +
      u x * (∑ i : Fin n, gradient (fun y => gradient η y i) x i) +
      ∑ i : Fin n, 2 * gradient η x i * gradient u x i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  let v := fun y => gradient u y i
  let w := fun y => gradient η y i
  have hv : ContDiff ℝ ∞ v := coordinate_smooth hu i
  have hw : ContDiff ℝ ∞ w := coordinate_smooth hη i
  have he : (fun y => gradient (η * u) y i) = η * v + u * w :=
    funext (coordinate_mul hη hu i)
  rw [he, coordinate_add (η := η * v) (u := u * w) (hη.mul hv) (hu.mul hw), coordinate_mul hη hv,
    coordinate_mul hu hw]
  unfold v w
  ring

private theorem laplacian_continuous (hu : ContDiff ℝ ∞ u) :
    Continuous (fun x => ∑ i : Fin n, gradient (fun y => gradient u y i) x i) :=
  continuous_finsetSum _ fun i _ => (coordinate_smooth (coordinate_smooth hu i) i).continuous

private theorem laplacian_mul_le (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u)
    {x : Point n} {U M C : ℝ} (hf : |u x| ≤ U)
    (hL : |∑ i : Fin n, gradient (fun t => gradient u t i) x i| ≤ M)
    (hG : ‖fderiv ℝ u x‖ ≤ C) :
    |∑ i : Fin n, gradient (fun y => gradient (η * u) y i) x i| ≤
      |η x| * M + U * |∑ i : Fin n, gradient (fun y => gradient η y i) x i| +
      ∑ i : Fin n, |2 * gradient η x i| * C := by
  rw [laplacian_mul hη hu]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul, annular_coord u]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ u x).le_opNorm (EuclideanSpace.single i (1 : ℝ))).trans ?_
    simpa [EuclideanSpace.single, PiLp.norm_single] using hG

/-- Given any gap between the radii, produce a smooth global test agreeing
with the input on the inner ball. Its row energies have a common bound. -/
public theorem exists_cutoff_bound (n : ℕ+) {r R U M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hU : 0 ≤ U) (hM : 0 ≤ M) :
    ∃ A : ℝ, ∀ u : Point n → ℝ, ContDiff ℝ ∞ u →
      (∀ y ∈ closedBall (0 : Point n) R, |u y| ≤ U ∧
        |∑ i : Fin n, gradient (fun t => gradient u t i) y i| ≤ M) →
      ∃ w : Point n → ℝ, is_test univ w ∧ EqOn w u (ball 0 r) ∧
        ∀ i : Fin n, (∫ x, ‖gradient (fun y => gradient w y i) x‖ ^ 2) ≤ A := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  obtain ⟨C, _, hC⟩ := poisson_smooth_gradient_bound n hsR hU hM
  let η : ContDiffBump (0 : Point n) := ⟨r, t, hr, hrt⟩
  have hη : ContDiff ℝ ∞ η := η.contDiff
  let K := closedBall (0 : Point n) t
  let W := fun x => |η x| * M +
    U * |∑ i : Fin n, gradient (fun y => gradient η y i) x i| +
    ∑ i : Fin n, |2 * gradient η x i| * C
  have hc : Continuous W :=
    ((hη.continuous.abs.mul continuous_const).add
      (continuous_const.mul (laplacian_continuous hη).abs)).add
      (continuous_finsetSum _ fun i _ => (continuous_const.mul
        (coordinate_smooth hη i).continuous).abs.mul continuous_const)
  refine ⟨∫ x in K, W x ^ 2, ?_⟩
  intro u hu hb
  let w := (⇑η) * u
  have hw : is_test K w := ⟨hη.mul hu, η.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans η.tsupport_eq.subset⟩
  have ht : is_test univ w := ⟨hw.1, hw.2.1, subset_univ _⟩
  refine ⟨w, ht, ?_, ?_⟩
  · intro x hx
    change η x * u x = u x
    rw [η.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  intro i
  refine (integral_row_sq_le ht i).trans ?_
  let L := fun x => ∑ j : Fin n, gradient (fun y => gradient w y j) x j
  have he (x : Point n) (hx : x ∉ K) : L x ^ 2 = 0 := by
    have hzero : L x = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j _
      have hs := (hw.gradient_coord j).2.2
      rw [annular_coord, fderiv_of_notMem_tsupport ℝ (fun hy => hx (hs hy)), zero_apply]
    rw [hzero, zero_pow (by decide)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine setIntegral_mono_on
    (((laplacian_continuous hw.1).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    ((hc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    measurableSet_closedBall ?_
  intro x hx
  have hy := closedBall_subset_ball hts hx
  obtain ⟨h₁, h₂⟩ := hb x (closedBall_subset_closedBall (hts.trans hsR).le hx)
  have hle : |L x| ≤ W x := laplacian_mul_le hη hu h₁ h₂ (hC u hu hb x hy)
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hle 2)

end SurfaceEnergies.WeakHessian
