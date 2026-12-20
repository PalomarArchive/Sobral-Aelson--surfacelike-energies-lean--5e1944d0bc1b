module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.HasBracket

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §3, [A] with its exponent exhibited, so it can be shared. -/
@[expose] def admissible_at (σ : ℝ → ℝ) (p : ℝ) : Prop :=
  0 < p ∧ p < 2 ∧ (∀ t, 0 ≤ σ t) ∧ AntitoneOn σ (Ioi 0) ∧
    (∀ t, t ≤ 0 → σ t = 0) ∧ ∃ b, has_bracket σ p 1 b
end SurfaceEnergies
end
end
