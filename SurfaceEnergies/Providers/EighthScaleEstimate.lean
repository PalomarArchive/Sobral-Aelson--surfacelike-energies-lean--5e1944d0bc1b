module

public import SurfaceEnergies.Frozen.SmallOrBoundedGradient
public import SurfaceEnergies.Analysis.EighthEstimate
public import SurfaceEnergies.Analysis.LogSupremum

/-! # The normalized eighth-scale iteration -/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies.Providers

public theorem eighth_scale_estimate :
    ∀ n : ℕ+, ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      let B := fun s : ℝ => ball (0 : Point n) s
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict (B 1), 0 ≤ u x) → local_minimizer logPotential (B 1) u G →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict (B 1)] u) ∧ ASU.representative (B (3/4)) u f ∧
          ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
            eLpNorm u 2 (volume.restrict (B (3/4))) = ENNReal.ofReal L ∧
            eLpNorm u 2 (volume.restrict (B (7/8))) = ENNReal.ofReal M ∧
            let A := K * (1 + L)
            eLpNorm u ⊤ (volume.restrict (B (3/4))) ≤ ENNReal.ofReal (K * (1 + M) / 8) ∧
            eLpNorm u ⊤ (volume.restrict (B (5/8))) ≤ ENNReal.ofReal (A / 8) ∧
            ∀ z ∈ B (1/2), ∀ k : ℕ, 1 ≤ k →
              let r := (8 : ℝ)⁻¹ ^ k
              let a := A * k * r
              let v := fun x => f (z + r • x) / a
              let H := fun x => (r / a) • G (z + r • x)
              ASU.wp 2 (B 1) v H ∧
              local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) (B 1) v H ∧
              ∀ x ∈ ball z r, |f x - f z| ≤ C * A * k * r := by
  exact eighth_scale_estimate_of_interior_bound exists_log_interior_bound small_or_bounded_gradient

end SurfaceEnergies.Providers
