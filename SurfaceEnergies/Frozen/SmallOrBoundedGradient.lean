module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import ASU.Frozen.Representative
public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.LogPotential
import SurfaceEnergies.Providers.SmallOrBoundedGradient

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Lemma 5.1. A single dimensional pair for the rescaled alternative. -/
theorem small_or_bounded_gradient :
    ∀ n : ℕ+, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a → r ^ 2 / a ^ 2 * Real.log (Real.exp 1 / r) ≤ ε →
        let B := ball (0 : Point n) 1
        let D := ball (0 : Point n) (1/8)
        ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) B v G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] v) ∧ ASU.representative D v f ∧
            ((∀ x ∈ D, f x ≤ 1/8) ∨ eLpNorm G ⊤ (volume.restrict D) ≤ ENNReal.ofReal C) :=
by exact SurfaceEnergies.Providers.small_or_bounded_gradient
end SurfaceEnergies
end
end
