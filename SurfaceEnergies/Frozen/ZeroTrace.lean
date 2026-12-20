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

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §2. H¹₀ membership by approximation of a Sobolev class in both L² norms. -/
@[expose] def zero_trace {n : ℕ+} (U : Set (Point n)) (f : Point n → ℝ) : Prop :=
  ∃ w : H1 U, (f =ᵐ[volume.restrict U] w.val.1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ φ, is_test U φ ∧
      eLpNorm (fun x => w.val.1 x - φ x) 2 (volume.restrict U) +
      eLpNorm (fun x => w.val.2 x - gradient φ x) 2 (volume.restrict U) < ENNReal.ofReal ε
end SurfaceEnergies
end
end
