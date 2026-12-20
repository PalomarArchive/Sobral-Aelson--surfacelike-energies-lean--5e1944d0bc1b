module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.HasBracket
public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.LogPotential
import SurfaceEnergies.Providers.ScaledLogMoment

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Quantitative moment of the scaled potential. -/
theorem scaled_log_moment :
    ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a →
      let d := r ^ 2 / a ^ 2
      let q := d * Real.log (Real.exp 1 / r)
      let σ := fun t => d * logPotential (a * t)
      q ≤ 1 → r ≤ a ∧ admissible_at σ 1 ∧
        ∃ b, has_bracket σ 1 1 b ∧
          b ≤ d * (1 + max (Real.log a⁻¹) 0) ∧
          d * (1 + max (Real.log a⁻¹) 0) ≤ q :=
by exact SurfaceEnergies.Providers.scaled_log_moment
end SurfaceEnergies
end
end
