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
public import SurfaceEnergies.Frozen.HasWeight
import SurfaceEnergies.Providers.WeightLeBracket

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- (3.4). Finite weight and its comparison with the weighted moment. -/
theorem weight_le_bracket :
    ∀ (n : ℕ+) (p : ℝ) (σ : ℝ → ℝ), admissible_at σ p →
      ∀ s ∈ Ioo (0 : ℝ) 1,
        let α := min (1 / p) 1
        ∃ w b : ℝ, has_weight n σ p s w ∧ has_bracket σ p (s ^ α) b ∧
          w ≤ (1 / α) * s⁻¹ * b + s ^ (2 * α - 2) :=
by exact SurfaceEnergies.Providers.weight_le_bracket
end SurfaceEnergies
end
end
