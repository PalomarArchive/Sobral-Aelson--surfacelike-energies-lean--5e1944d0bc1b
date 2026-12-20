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
import SurfaceEnergies.Providers.LogLipschitz

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Theorem 5.2. Log-Lipschitz estimate with the L² norm of u on B₃⁄₄. -/
theorem log_lipschitz :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧
      let B := ball (0 : Point n) 1
      let I := ball (0 : Point n) (3/4)
      let D := ball (0 : Point n) (1/2)
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer logPotential B u G →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
          ∃ L : ℝ, 0 ≤ L ∧ eLpNorm u 2 (volume.restrict I) = ENNReal.ofReal L ∧
            ∀ x ∈ D, ∀ y ∈ D,
              |f x - f y| ≤ C * (1 + L) * (if x = y then 0 else
                dist x y * Real.log (Real.exp 1 / dist x y)) :=
by exact SurfaceEnergies.Providers.log_lipschitz
end SurfaceEnergies
end
end
