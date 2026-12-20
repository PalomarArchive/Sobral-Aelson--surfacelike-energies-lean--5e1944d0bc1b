module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.H1
public import SurfaceEnergies.Frozen.HarmonicReplacement
import SurfaceEnergies.Providers.HarmonicReplacementOscillationDecay

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Lemma 2.2, evaluated at the harmonic replacement operator. -/
theorem harmonicReplacement_oscillation_decay :
    ∀ (n : ℕ+) (β : ℝ), 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ) (hR : 0 < R) (ψ : H1 (ball (0 : Point n) R)),
        let h := harmonicReplacement 0 R hR ψ
        ∀ r : ℝ, 0 < r → r ≤ R →
          let B := fun s : ℝ => ball (0 : Point n) s
          let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, ψ.val.2 x)
          let osc := fun s => ∫ x in B s, ‖ψ.val.2 x - avg s‖ ^ 2
          osc r ≤ C * (r / R) ^ ((n : ℝ) + 2 * β) * osc R +
            C * (∫ x in B R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) :=
by exact SurfaceEnergies.Providers.harmonicReplacement_oscillation_decay
end SurfaceEnergies
end
end
