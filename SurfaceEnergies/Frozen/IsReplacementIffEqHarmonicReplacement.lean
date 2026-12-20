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
public import SurfaceEnergies.Frozen.HarmonicReplacement
import SurfaceEnergies.Providers.IsReplacementIffEqHarmonicReplacement

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §2. Full Dirichlet characterization, including uniqueness. -/
theorem is_replacement_iff_eq_harmonicReplacement :
    ∀ (n : ℕ+) (z : Point n) (R : ℝ) (hR : 0 < R) (u h : H1 (ball z R)),
      is_replacement u h ↔ h = harmonicReplacement z R hR u :=
by exact SurfaceEnergies.Providers.is_replacement_iff_eq_harmonicReplacement
end SurfaceEnergies
end
end
