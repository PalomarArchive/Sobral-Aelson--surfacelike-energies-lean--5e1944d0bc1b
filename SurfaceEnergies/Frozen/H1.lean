module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.IsTest

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §2. The graph of the distributional gradient in two Lebesgue L² spaces. -/
@[expose, reducible] def H1 {n : ℕ+} (U : Set (Point n)) :=
  {z : Lp ℝ 2 (volume.restrict U) × Lp (Point n) 2 (volume.restrict U) //
    IsOpen U ∧ ∀ φ, is_test U φ → ∀ i : Fin n,
      (∫ x in U, z.1 x * gradient φ x i) = -(∫ x in U, z.2 x i * φ x)}
end SurfaceEnergies
end
end
