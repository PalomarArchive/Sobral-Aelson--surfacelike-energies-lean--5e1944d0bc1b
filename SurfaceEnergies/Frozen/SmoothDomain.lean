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

/-- §2. A bounded smooth domain, locally given by a regular smooth sublevel set. -/
@[expose] def smooth_domain {n : ℕ+} (Ω : Set (Point n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ W : Set (Point n), IsOpen W ∧ x ∈ W ∧
      ∃ g : Point n → ℝ, ContDiffOn ℝ ∞ g W ∧ g x = 0 ∧ fderiv ℝ g x ≠ 0 ∧
        ∀ y ∈ W, y ∈ Ω ↔ g y < 0
end SurfaceEnergies
end
end
