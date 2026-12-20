module

public import SurfaceEnergies.Supporting.EighthScaleEstimate
public import SurfaceEnergies.Analysis.EighthModulus

/-! # Theorem 5.2. The logarithmic modulus on the half-ball -/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies.Providers

public theorem log_lipschitz :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧
      let B := ball (0 : Point n) 1
      let I := ball (0 : Point n) (3/4)
      let D := ball (0 : Point n) (1/2)
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer logPotential B u G →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
          ∃ L : ℝ, 0 ≤ L ∧ eLpNorm u 2 (volume.restrict I) = ENNReal.ofReal L ∧
            ∀ x ∈ D, ∀ y ∈ D,
              |f x - f y| ≤ C * (1 + L) * (if x = y then 0 else
                dist x y * Real.log (Real.exp 1 / dist x y)) := by
  exact log_lipschitz_of_eighth_scale_estimate eighth_scale_estimate

end SurfaceEnergies.Providers
