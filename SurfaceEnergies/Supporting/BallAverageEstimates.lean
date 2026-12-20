module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.H1
import SurfaceEnergies.Providers.BallAverageEstimates

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- (3.9)–(3.10). Only the Sobolev data on the larger of the two balls are needed. -/
theorem ball_average_estimates :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧
      ∀ (x : Point n) (s : ℝ), 0 < s → ∀ u : H1 (ball x s),
        let B := fun r : ℝ => ball x r
        let V := fun r => (volume.real (B r))⁻¹
        let m := fun r => V r * (∫ y in B r, u.val.1 y)
        let G := V s * (∫ y in B s, ‖u.val.2 y‖)
        V s * (∫ y in B s, V s * (∫ z in B s, |u.val.1 z - u.val.1 y|)) ≤ C * s * G ∧
        |m s - m (s/2)| ≤ C * s * G :=
by exact SurfaceEnergies.Providers.ball_average_estimates
end SurfaceEnergies
end
end
