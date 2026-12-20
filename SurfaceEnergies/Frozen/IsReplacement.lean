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
public import SurfaceEnergies.Frozen.H1
public import SurfaceEnergies.Frozen.ZeroTrace

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §2. Weak Laplace equation together with the full Dirichlet condition. -/
@[expose] def is_replacement {n : ℕ+} {U : Set (Point n)} (u h : H1 U) : Prop :=
  (∀ φ, is_test U φ → (∫ x in U, ⟪h.val.2 x, gradient φ x⟫) = 0) ∧
  zero_trace U (fun x => h.val.1 x - u.val.1 x)
end SurfaceEnergies
end
end
