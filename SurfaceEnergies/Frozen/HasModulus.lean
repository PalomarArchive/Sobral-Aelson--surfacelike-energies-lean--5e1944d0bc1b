module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.HasBracket

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §3, (3.2). The four-term modulus at positive radii. -/
@[expose] def has_modulus (σ : ℝ → ℝ) (p r m : ℝ) : Prop :=
  let α := min (1 / p) 1
  0 < p ∧ 0 < r ∧ r ≤ 1 ∧
  ∃ S : ℝ → ℝ,
    (∀ t ∈ Ioo (0 : ℝ) 1, has_bracket σ p (t ^ α) (S t) ∧ 0 ≤ S t) ∧
    let f := fun t => Real.sqrt (S t) / Real.sqrt t
    let g := fun t => Real.sqrt (S t) / t ^ (3 / 2 : ℝ)
    IntegrableOn f (Ioo 0 r) ∧ IntegrableOn g (Ioo r 1) ∧
    m = (∫ t in Ioo 0 r, f t) + r * (∫ t in Ioo r 1, g t) +
      r ^ α + r * Real.log r⁻¹
end SurfaceEnergies
end
end
