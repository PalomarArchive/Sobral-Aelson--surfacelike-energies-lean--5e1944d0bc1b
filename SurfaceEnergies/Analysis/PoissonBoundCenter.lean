module

public import SurfaceEnergies.Analysis.PoissonBoundSource
public import SurfaceEnergies.Analysis.PoissonPotentialRadius
import Mathlib.Tactic.Linarith

/-! # A center derivative formula for smooth solutions with bounded source -/

open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {u g η ψ : Point n → ℝ} {s : ℝ} {V K : Set (Point n)} {x : Point n}

/-- Differentiate both terms with the derivative on the kernels, leaving the
data untouched. The common radius factor avoids division in the formula. -/
public theorem poisson_center_identity (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hsη : tsupport η ⊆ closedBall 0 1) (hsψ : tsupport ψ ⊆ closedBall 0 1)
    (he : ∀ y v, fderiv ℝ ψ y v = -η y * ⟪y, v⟫)
    (hu : ContDiff ℝ ∞ u) (hg : Continuous g)
    (h : ∀ φ, is_test univ φ →
      (∫ y in univ, u y * ∑ i : Fin n, gradient (fun t => gradient φ t i) y i) =
        -(∫ y in univ, φ y * g y))
    (hs : 0 < s) (hV : IsCompact V) (hK : IsCompact K)
    (hsub : ∀ z ∈ V, closedBall z s ⊆ K) (hx : x ∈ interior V) :
    let B := closedBall (0 : Point n) 1
    let m := ∫ y in B, η y
    (s * m) • fderiv ℝ u x =
      (∫ y in B, u (x + s • y) • (-fderiv ℝ η y)) +
      s • (∫ t in Icc (0 : ℝ) s, ∫ y in B, g (x + t • y) • (-fderiv ℝ ψ y)) := by
  intro B m
  have hsx : ∀ᶠ w in 𝓝 x, closedBall w s ⊆ K :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx) hsub
  have ha := (poisson_kernel_average hη hsη hs hK hu.continuous.continuousOn hsx).2
  have ht := poisson_radius_center hg.continuousOn hψ hsψ hV hK hsub hx
  have hd := ((hu.differentiable (by simp) x).hasFDerivAt.const_smul (s * m))
  apply hd.unique
  refine (ha.add (ht.const_smul s)).congr_of_eventuallyEq (.of_forall fun z => ?_)
  have heq := kernel_representation hη hψ hsη hsψ he hu.continuous.continuousOn
    hg.continuousOn h hs (subset_univ (closedBall z s))
  rw [intervalIntegral.integral_of_le hs.le, ← integral_Icc_eq_integral_Ioc] at heq
  exact (mul_assoc s m (u z)).trans ((congrArg (fun w => s * w) heq).trans (mul_add _ _ _))

/-- A single normalized kernel derivative is uniformly bounded for all
admissible radii, including zero. -/
public theorem poisson_center_norm {φ : Point n → ℝ} {U A t : ℝ}
    (hu : ∀ y ∈ K, |u y| ≤ U) (hU : 0 ≤ U)
    (ha : ∀ y ∈ closedBall (0 : Point n) 1, ‖fderiv ℝ φ y‖ ≤ A)
    (ht : t ∈ Icc (0 : ℝ) s) (hx : closedBall x s ⊆ K) :
    let B := closedBall (0 : Point n) 1
    ‖∫ y in B, u (x + t • y) • (-fderiv ℝ φ y)‖ ≤ U * A * volume.real B := by
  intro B
  refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top ?_
  intro y hy
  have hmem : x + t • y ∈ K := by
    refine hx ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_right ht.1 (mem_closedBall_zero_iff.mp hy)).trans ht.2
  rw [norm_smul, Real.norm_eq_abs, norm_neg]
  exact mul_le_mul (hu _ hmem) (ha y hy) (norm_nonneg _) hU

end SurfaceEnergies
