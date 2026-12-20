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
public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.LogPotential
import SurfaceEnergies.Providers.SubharmonicExcess

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Distributional subharmonicity above the logarithmic cutoff. -/
theorem subharmonic_excess :
    ∀ n : ℕ+, let B := ball (0 : Point n) 1
               ∀ (u : Point n → ℝ) (G : Point n → Point n),
                 (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) →
                 local_minimizer logPotential B u G →
                 ∀ φ, is_test B φ → (∀ x ∈ B, 0 ≤ φ x) →
                   0 ≤ ∫ x in B, max (u x - 1) 0 *
                     (∑ i : Fin n, gradient (fun t => gradient φ t i) x i) :=
by exact SurfaceEnergies.Providers.subharmonic_excess
end SurfaceEnergies
end
end
