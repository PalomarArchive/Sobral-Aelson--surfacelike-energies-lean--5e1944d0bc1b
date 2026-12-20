module

public import SurfaceEnergies.Analysis.AnnularViscosity
import SurfaceEnergies.Analysis.AnnularRadial

/-! # Converting distributional equalities on a classical phase -/

open Set MeasureTheory Filter
open scoped Topology
namespace SurfaceEnergies

/-- Test both f and −f against themselves. This keeps the coordinate
convention for the Laplacian fixed throughout the comparison. -/
public theorem coordinate_laplacian_eq_of_distribution {n : ℕ+} {U : Set (Point n)}
    {f g : Point n → ℝ} (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hg : ContinuousOn g U)
    (h : ∀ φ, is_test U φ →
      (∫ y in U, f y * (∑ i : Fin n, gradient (fun w => gradient φ w i) y i)) =
        ∫ y in U, g y * φ y) (x : Point n) (hx : x ∈ U) :
    (∑ i : Fin n, gradient (fun w => gradient f w i) x i) = g x := by
  have hd := hf.contDiffAt (ho.mem_nhds hx)
  have hmin (q : Point n → ℝ) : IsLocalMin (fun w => q w - q w) x :=
    .of_forall fun _ => by simp
  refine le_antisymm (coordinate_laplacian_le_of_distribution ho hf.continuousOn hg
    (fun φ hφ _ => (h φ hφ).le) hx hd (hmin _)) ?_
  have hm : ∀ φ, is_test U φ → (∀ y ∈ U, 0 ≤ φ y) →
      (∫ y in U, (-f) y * (∑ i : Fin n, gradient (fun w => gradient φ w i) y i)) ≤
        ∫ y in U, (-g) y * φ y := by
    intro φ hφ _
    simp only [Pi.neg_apply, neg_mul, integral_neg, h φ hφ, le_refl]
  have hn := coordinate_laplacian_le_of_distribution ho hf.continuousOn.neg hg.neg hm hx
    hd.neg (hmin _)
  simpa only [annular_coord, fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib,
    Pi.neg_apply, neg_le_neg_iff] using hn

end SurfaceEnergies
