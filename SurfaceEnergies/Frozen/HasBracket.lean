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

/-- §3. The finite weighted moment, without taking a p-th root. -/
@[expose] def has_bracket (σ : ℝ → ℝ) (p r b : ℝ) : Prop :=
  let f := fun t : ℝ => σ t / t * t ^ p
  0 < r ∧ r ≤ 1 ∧ IntegrableOn f (Ioo 0 r) ∧ b = ∫ t in Ioo 0 r, f t
end SurfaceEnergies
end
end
