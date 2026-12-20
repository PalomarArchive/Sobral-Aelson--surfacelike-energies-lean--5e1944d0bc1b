module

public import SurfaceEnergies.Analysis.AnnularSmoothing

/-! # Two-sided local smoothing with bounded distributional Laplacian -/

open MeasureTheory Set Metric
open scoped ContDiff
namespace SurfaceEnergies

/-- Simultaneous upper and lower bounds, independent of the accuracy ε. -/
public theorem poisson_smooth_laplacian_abs {n : ℕ+} {P : Set (Point n)}
    {f : Point n → ℝ} {x : Point n} {r R ε M : ℝ}
    (hr : r < R) (hP : closedBall x R ⊆ P) (hf : ContinuousOn f P)
    (hweak : ∀ φ, is_test P φ → (∀ z ∈ P, 0 ≤ φ z) →
      |∫ z in P, f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i)| ≤
        M * (∫ z in P, φ z)) (hε : 0 < ε) :
    ∃ u : Point n → ℝ, ContDiff ℝ ∞ u ∧ ∀ z ∈ closedBall x r, |u z - f z| ≤ ε ∧
      |∑ i : Fin n, gradient (fun w => gradient u w i) z i| ≤ M := by
  refine annular_smooth_laplacian (L := fun t => |t| ≤ M) hr hP hf ?_ hε
  intro φ ht hn _ hm
  simpa only [hm, mul_one] using hweak φ ht hn

end SurfaceEnergies
