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
public import SurfaceEnergies.Frozen.ExistsUniqueReplacement

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §2. The unique weak harmonic replacement on a ball. -/
@[expose] noncomputable def harmonicReplacement {n : ℕ+}
    (z : Point n) (R : ℝ) (hR : 0 < R) (u : H1 (ball z R)) : H1 (ball z R) :=
  Classical.choose (existsUnique_replacement n z R hR u).exists
end SurfaceEnergies
end
end
