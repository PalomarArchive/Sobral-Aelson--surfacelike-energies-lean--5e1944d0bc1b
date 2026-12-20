module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §3, (3.3). The oscillation weight on the open unit interval. -/
@[expose] def has_weight (n : ℕ+) (σ : ℝ → ℝ) (p s w : ℝ) : Prop :=
  let α := min (1 / p) 1
  let f := fun t : ℝ => σ (s ^ α * t ^ α) * (1 - t) ^ ((n : ℕ) - 1)
  0 < p ∧ 0 < s ∧ s < 1 ∧ IntegrableOn f (Ioo 0 1) ∧
    w = (∫ t in Ioo 0 1, f t) + s ^ (2 * α - 2)
end SurfaceEnergies
end
end
