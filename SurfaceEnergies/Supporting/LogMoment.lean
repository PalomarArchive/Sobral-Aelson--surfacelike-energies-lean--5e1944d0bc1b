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
import SurfaceEnergies.Providers.LogMoment

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- The p = 1 instance supports Lemma 5.1. -/
theorem log_moment :
    ∀ p : ℝ, 0 < p →
      (∀ s ∈ Ioc (0 : ℝ) 1,
        has_bracket logPotential p s
          (s ^ p / p * (1 / p + Real.log s⁻¹))) ∧
      (p < 2 → admissible_at logPotential p) :=
by exact SurfaceEnergies.Providers.log_moment
end SurfaceEnergies
end
end
