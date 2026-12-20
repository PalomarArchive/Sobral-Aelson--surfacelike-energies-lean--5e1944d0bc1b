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
public import SurfaceEnergies.Frozen.IsReplacement
import SurfaceEnergies.Providers.OscillationDecay

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Lemma 2.2. Decay of the unnormalized squared oscillation. -/
theorem oscillation_decay :
    ∀ (n : ℕ+) (β : ℝ), 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 0 < R → ∀ ψ : H1 (ball (0 : Point n) R),
        ∃ h : H1 (ball (0 : Point n) R), (∀ k, is_replacement ψ k ↔ k = h) ∧
          ∀ r : ℝ, 0 < r → r ≤ R →
            let B := fun s : ℝ => ball (0 : Point n) s
            let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, ψ.val.2 x)
            let osc := fun s => ∫ x in B s, ‖ψ.val.2 x - avg s‖ ^ 2
            osc r ≤ C * (r / R) ^ ((n : ℝ) + 2 * β) * osc R +
              C * (∫ x in B R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) :=
by exact SurfaceEnergies.Providers.oscillation_decay
end SurfaceEnergies
end
end
