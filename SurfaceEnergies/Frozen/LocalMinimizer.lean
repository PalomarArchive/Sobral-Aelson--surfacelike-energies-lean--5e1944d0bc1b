module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import ASU.Frozen.WpLoc
public import ASU.Frozen.WpZero
public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.HasEnergy

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §2. Local H¹ comparison on relatively compact open sets. -/
@[expose] def local_minimizer {n : ℕ+} (σ : ℝ → ℝ) (Ω : Set (Point n))
    (u : Point n → ℝ) (G : Point n → Point n) : Prop :=
  ASU.wp_loc 2 Ω u G ∧
  ∀ U, ASU.interior_region U Ω →
    ∃ J : ℝ, has_energy σ U u G (J : EReal) ∧
      ∀ (v : Point n → ℝ) (H : Point n → Point n),
        ASU.wp 2 U v H → ASU.wp_zero 2 U (v - u) (H - G) →
          ∃ K : EReal, has_energy σ U v H K ∧ (J : EReal) ≤ K
end SurfaceEnergies
end
end
