module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.ExtendedOscillation
import SurfaceEnergies.Providers.ExtendedOscillationSpec

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Recover the printed mean formula and identify the infinite case. -/
theorem extended_oscillation_spec :
    ∀ (n : ℕ+) (x : Point n) (s : ℝ) (hs : 0 < s), ∀ G : Point n → Point n,
      let B := ball x s
      let μ := volume.restrict B
      (MemLp G 2 μ →
        let m := (volume.real B)⁻¹ • (∫ y in B, G y)
        IntegrableOn G B ∧ IntegrableOn (fun y => ‖G y - m‖ ^ 2) B ∧
          extended_oscillation G x ⟨s, hs⟩ = ENNReal.ofReal (∫ y in B, ‖G y - m‖ ^ 2)) ∧
      (¬ MemLp G 2 μ → extended_oscillation G x ⟨s, hs⟩ = ⊤) :=
by exact SurfaceEnergies.Providers.extended_oscillation_spec
end SurfaceEnergies
end
end
