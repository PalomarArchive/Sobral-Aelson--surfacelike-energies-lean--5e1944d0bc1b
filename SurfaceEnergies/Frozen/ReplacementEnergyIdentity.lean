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
import SurfaceEnergies.Providers.ReplacementEnergyIdentity

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Lemma 2.1. Dirichlet energy difference for the unique replacement. -/
theorem replacement_energy_identity :
    ∀ (n : ℕ+) (R : ℝ), 0 < R → ∀ ψ : H1 (ball (0 : Point n) R),
      ∃ h : H1 (ball (0 : Point n) R), (∀ k, is_replacement ψ k ↔ k = h) ∧
        (∫ x in ball (0 : Point n) R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) =
          ∫ x in ball (0 : Point n) R, (‖ψ.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) :=
by exact SurfaceEnergies.Providers.replacement_energy_identity
end SurfaceEnergies
end
end
