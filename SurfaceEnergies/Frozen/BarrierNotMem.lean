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
import SurfaceEnergies.Providers.BarrierNotMem

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Remark 3.2, necessity for this barrier only. -/
theorem barrier_not_mem :
    ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ R : ℝ, 0 < R →
      let B := ball (0 : Point n) R
      ¬ ∃ w : H1 B, ∀ᵐ x ∂volume.restrict B, w.val.1 x = (R - ‖x‖) ^ min (1 / p) 1 :=
by exact SurfaceEnergies.Providers.barrier_not_mem
end SurfaceEnergies
end
end
