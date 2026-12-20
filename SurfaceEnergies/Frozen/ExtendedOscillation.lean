module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.Point

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- (3.5). Extended squared oscillation by best constant approximation. -/
@[expose] def extended_oscillation {n : ℕ+} (G : Point n → Point n)
    (x : Point n) (s : {r : ℝ // 0 < r}) : ℝ≥0∞ :=
  ⨅ a : Point n, (eLpNorm (fun y => G y - a) 2 (volume.restrict (ball x s.val))) ^ 2
end SurfaceEnergies
end
end
