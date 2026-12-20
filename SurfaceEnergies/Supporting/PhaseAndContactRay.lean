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
public import SurfaceEnergies.Frozen.IsTest
public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.SmoothDomain
public import SurfaceEnergies.Frozen.LogPotential
import SurfaceEnergies.Providers.PhaseAndContactRay

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- (5.2). Both equations in the active phase and one nearest ray per y. -/
theorem phase_and_contact_ray :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) → local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let P := {x | x ∈ Ω ∧ 0 < f x ∧ f x < 1}
          let F := ASU.free_boundary Ω f
          (∀ φ, is_test P φ →
            (∫ x in P, ⟪G x, gradient φ x⟫) = ∫ x in P, φ x / f x) ∧
          ContDiffOn ℝ 2 f P ∧
          (∀ x ∈ P, (∑ i : Fin n, gradient (fun t => gradient f t i) x i) = -(f x)⁻¹) ∧
          ∀ z ∈ F, ∃ r ∈ Ioo (0 : ℝ) (1/2), closedBall z r ⊆ Ω ∧
            (∀ x ∈ ball z r, f x < 1) ∧
            ∀ y ∈ ball z (r/4), 0 < f y →
              let τ := infDist y F
              0 < τ ∧ τ < r/4 ∧ ball y τ ⊆ P ∩ ball z (r/2) ∧
              ∃ b ∈ F, dist y b = τ ∧ ∃ a : ℝ, 0 < a ∧
                ∀ s ∈ Ioo (0 : ℝ) (τ / Real.exp 1),
                  let x := b + (s / τ) • (y - b)
                  x ∈ ball z (1/2) ∩ Ω ∧ infDist x F ≤ s ∧
                    a * s * Real.sqrt (Real.log (τ / s)) ≤ f x :=
by exact SurfaceEnergies.Providers.phase_and_contact_ray
end SurfaceEnergies
end
end
