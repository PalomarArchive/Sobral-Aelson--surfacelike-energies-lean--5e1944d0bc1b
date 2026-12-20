module

public import SurfaceEnergies.Analysis.PoissonBoundCenter
import Mathlib.Tactic.Linarith

/-! # Smooth interior gradient bound -/

open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace ContDiff
namespace SurfaceEnergies

/-- A common bound for all smooth functions and all smaller-ball centers.
Only the function and Laplacian on the larger closed ball enter. -/
public theorem poisson_smooth_gradient_bound (n : ℕ+) {r R U M : ℝ}
    (hr : r < R) (hU : 0 ≤ U) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Point n → ℝ, ContDiff ℝ ∞ u →
      (∀ y ∈ closedBall (0 : Point n) R, |u y| ≤ U ∧
        |∑ i : Fin n, gradient (fun t => gradient u t i) y i| ≤ M) →
      ∀ x ∈ ball (0 : Point n) r, ‖fderiv ℝ u x‖ ≤ C := by
  obtain ⟨η, ψ, hη, hψ, hsη, hsψ, hn, _, hp, he⟩ := exists_radial_kernel_pair n
  let B := closedBall (0 : Point n) 1
  let K := closedBall (0 : Point n) R
  let V := closedBall (0 : Point n) r
  let s := R - r
  let I := Icc (0 : ℝ) s
  have hs : 0 < s := sub_pos.mpr hr
  have hsub (z : Point n) (hz : z ∈ V) : closedBall z s ⊆ K :=
    closedBall_subset_closedBall' ((add_le_add_right (mem_closedBall.mp hz) s).trans_eq
      (sub_add_cancel R r))
  have hB : IsCompact B := isCompact_closedBall _ _
  have hI : IsCompact I := isCompact_Icc
  let m := ∫ y in B, η y
  have hm : 0 < m := kernel_mass_pos hη.continuous hsη hn hp
  obtain ⟨A, hA⟩ := hB.exists_bound_of_continuousOn
    (hη.continuous_fderiv (by simp)).continuousOn
  obtain ⟨D, hD⟩ := hB.exists_bound_of_continuousOn
    (hψ.continuous_fderiv (by simp)).continuousOn
  let C := (U * A * volume.real B + s * (M * D * volume.real B * volume.real I)) / (s * m)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u hu hb x hx
  let g := fun y => -(∑ i : Fin n, gradient (fun t => gradient u t i) y i)
  have hcg : Continuous g := (poisson_smooth_source hu).1
  have hbg (y : Point n) (hy : y ∈ K) : |g y| ≤ M := by
    simpa only [g, abs_neg] using (hb y hy).2
  have hxV : x ∈ interior V := interior_maximal ball_subset_closedBall isOpen_ball hx
  have h₁ := poisson_center_norm (fun y hy => (hb y hy).1) hU hA
    (right_mem_Icc.mpr hs.le) (hsub x (ball_subset_closedBall hx))
  have h₂ : ‖∫ t in I, ∫ y in B, g (x + t • y) • (-fderiv ℝ ψ y)‖ ≤
      M * D * volume.real B * volume.real I :=
    norm_setIntegral_le_of_norm_le_const hI.measure_lt_top fun _ ht =>
      poisson_center_norm hbg hM hD ht (hsub x (ball_subset_closedBall hx))
  have hid := poisson_center_identity hη hψ hsη hsψ he hu hcg (poisson_smooth_source hu).2
    hs (isCompact_closedBall _ _) (isCompact_closedBall _ _) hsub hxV
  refine le_trans ?_ (le_max_right _ _)
  apply (le_div_iff₀ (mul_pos hs hm)).mpr
  rw [mul_comm _ (s * m), ← Real.norm_of_nonneg (mul_pos hs hm).le, ← norm_smul]
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
  rw [norm_smul, Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left h₂ hs.le

end SurfaceEnergies
