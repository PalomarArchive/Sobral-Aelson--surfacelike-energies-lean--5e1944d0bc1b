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

/-- §2, (2.1). Graph of the signed Lebesgue integral, excluding infinity minus infinity. -/
@[expose] def has_energy {n : ℕ+} (σ : ℝ → ℝ) (U : Set (Point n))
    (f : Point n → ℝ) (g : Point n → Point n) (e : EReal) : Prop :=
  let F := fun x => ‖g x‖ ^ 2 / 2 + σ (f x)
  let pos := ∫⁻ x in U, ENNReal.ofReal (F x)
  let neg := ∫⁻ x in U, ENNReal.ofReal (-F x)
  AEMeasurable F (volume.restrict U) ∧ (pos ≠ ⊤ ∨ neg ≠ ⊤) ∧
    e = (pos : EReal) - (neg : EReal)
end SurfaceEnergies
end
end
