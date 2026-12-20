module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.Point
import SurfaceEnergies.Providers.AnnularBarrier

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Annular barrier, its two traces and its dimensional differential bound. -/
theorem annular_barrier :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧ ∀ (y : Point n) (τ a : ℝ), 0 < τ → 0 < a →
      let R := τ * (1 - (Real.exp 1)⁻¹)
      let U := {x | R < dist x y ∧ dist x y < τ}
      let K := {x | R ≤ dist x y ∧ dist x y ≤ τ}
      ∃ q : Point n → ℝ, ContinuousOn q K ∧ ContDiffOn ℝ 2 q U ∧
        (∀ x ∈ sphere y R, q x = a * τ / Real.exp 1) ∧ (∀ x ∈ sphere y τ, q x = 0) ∧
        ∀ x ∈ U, let d := τ - dist x y
                 q x = a * d * Real.sqrt (Real.log (τ / d)) ∧ 0 < q x ∧
                   q x * (-(∑ i : Fin n, gradient (fun t => gradient q t i) x i)) ≤ C * a ^ 2 :=
by exact SurfaceEnergies.Providers.annular_barrier
end SurfaceEnergies
end
end
