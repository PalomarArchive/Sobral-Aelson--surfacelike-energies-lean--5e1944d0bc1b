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
public import SurfaceEnergies.Frozen.IsReplacement
import SurfaceEnergies.Providers.ExistsUniqueReplacement

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §2. Existence and uniqueness on every translated ball. -/
theorem existsUnique_replacement :
    ∀ (n : ℕ+) (z : Point n) (R : ℝ), 0 < R → ∀ u : H1 (ball z R),
      ∃! h : H1 (ball z R), is_replacement u h :=
by exact SurfaceEnergies.Providers.existsUnique_replacement
end SurfaceEnergies
end
end
