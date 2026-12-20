module

public import SurfaceEnergies.Analysis.PoissonBoundWeak
public import SurfaceEnergies.Analysis.PoissonBoundSmooth
public import SurfaceEnergies.Analysis.PoissonBoundSmoothing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Local gradient control for bounded distributional Laplacian -/

open MeasureTheory Set Metric Filter
open scoped NNReal ContDiff
namespace SurfaceEnergies

/-- Uniform approximation by smooth functions with a common gradient bound
on a convex ball implies a Lipschitz estimate with the same constant. -/
private theorem poisson_lipschitz_limit {n : ℕ+} {r : ℝ} {f : Point n → ℝ} {L : ℝ≥0}
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ u : Point n → ℝ, ContDiff ℝ ∞ u ∧
      ∀ x ∈ ball (0 : Point n) r, |u x - f x| ≤ ε ∧ ‖fderiv ℝ u x‖ ≤ L) :
    LipschitzOnWith L f (ball (0 : Point n) r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => le_of_forall_pos_le_add fun ε hε => ?_
  let δ := min (ε / 2) 1
  obtain ⟨u, hu, hb⟩ := h δ (lt_min (half_pos hε) zero_lt_one) (min_le_right _ _)
  have hl : LipschitzOnWith L u (ball (0 : Point n) r) :=
    (convex_ball (0 : Point n) r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hu.differentiable (by simp) z) (fun z hz => (hb z hz).2)
  have hd (z : Point n) (hz : z ∈ ball (0 : Point n) r) : dist (u z) (f z) ≤ ε / 2 := by
    rw [Real.dist_eq]
    exact (hb z hz).1.trans (min_le_left _ _)
  have hx' := hd x hx
  rw [dist_comm] at hx'
  linarith only [hx', hd y hy, hl.dist_le_mul x hx y hy,
    dist_triangle (f x) (u x) (f y), dist_triangle (u x) (u y) (f y)]

/-- A uniform interior gradient bound in the weak Sobolev convention.
The approximants are bounded by two on the closed ball of radius 3/16 and retain both Laplacian bounds. -/
public theorem poisson_gradient_bound (n : ℕ+) {M : ℝ} (hM : 0 ≤ M) :
    let D := ball (0 : Point n) (1 / 4)
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Point n → ℝ) (G : Point n → Point n),
      ContinuousOn f D → (∀ x ∈ D, 0 ≤ f x ∧ f x ≤ 1) → ASU.wp 2 D f G →
      (∀ φ, is_test D φ → (∀ z ∈ D, 0 ≤ φ z) →
        |∫ z in D, f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i)| ≤
          M * (∫ z in D, φ z)) →
      eLpNorm G ⊤ (volume.restrict (ball (0 : Point n) (1 / 8))) ≤ ENNReal.ofReal C := by
  intro D
  obtain ⟨C, hC, hgrad⟩ := poisson_smooth_gradient_bound n
    (by norm_num : (1 : ℝ) / 8 < 3 / 16) zero_le_two hM
  refine ⟨C, hC, ?_⟩
  intro f G hf hb hw h
  let V := ball (0 : Point n) (1 / 8)
  let K := closedBall (0 : Point n) (3 / 16)
  have hVD : V ⊆ D := ball_subset_ball (by norm_num)
  have hVK : V ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hKD : K ⊆ D := closedBall_subset_ball (by norm_num)
  let L : ℝ≥0 := ⟨C, hC.le⟩
  refine poisson_weak_gradient_bound (L := L) measure_ball_lt_top
    (hw.restrict isOpen_ball hVD) (poisson_lipschitz_limit ?_)
  intro ε hε hε'
  obtain ⟨u, hu, hu'⟩ := poisson_smooth_laplacian_abs
    (by norm_num : (3 : ℝ) / 16 < 7 / 32)
    (show closedBall (0 : Point n) (7 / 32) ⊆ D from closedBall_subset_ball (by norm_num))
    hf h hε
  have hbg := hgrad u hu (fun y hy => by
    refine ⟨?_, (hu' y hy).2⟩
    have hf' := hb y (hKD hy)
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hu' y hy).1
    exact abs_le.mpr ⟨by linarith [hf'.1], by linarith [hf'.2]⟩)
  exact ⟨u, hu, fun x hx => ⟨(hu' x (hVK hx)).1, hbg x hx⟩⟩

end SurfaceEnergies
