module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import ASU.Frozen.Representative
public import ASU.Frozen.FreeBoundary
public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.SmoothDomain
public import SurfaceEnergies.Frozen.LogPotential
import SurfaceEnergies.Providers.NoLinearGrowth

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Theorem 5.1. Failure of the distance bound at each interior free-boundary point. -/
theorem no_linear_growth :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      ¬ (u =ᵐ[volume.restrict Ω] 0) →
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) →
      local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let F := ASU.free_boundary Ω f
          ∀ x₀ ∈ F, ¬ ∃ L : ℝ, 0 < L ∧
            ∀ x ∈ ball x₀ (1/2) ∩ Ω, f x ≤ L * infDist x F :=
by exact SurfaceEnergies.Providers.no_linear_growth
end SurfaceEnergies
end
end
