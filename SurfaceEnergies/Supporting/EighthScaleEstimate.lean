module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import ASU.Frozen.Representative
public import ASU.Frozen.Wp
public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.LogPotential
import SurfaceEnergies.Providers.EighthScaleEstimate

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Two interior bounds and one normalization for all centers and scales. -/
theorem eighth_scale_estimate :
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
              ∀ x ∈ ball z r, |f x - f z| ≤ C * A * k * r :=
by exact SurfaceEnergies.Providers.eighth_scale_estimate
end SurfaceEnergies
end
end
