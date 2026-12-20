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
public import SurfaceEnergies.Frozen.ZeroTrace
public import SurfaceEnergies.Frozen.IsReplacement
public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasWeight
import SurfaceEnergies.Providers.ExponentRange

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Remark 3.2. Weight, power integrability and admissibility of the barrier. -/
theorem exponent_range :
    ∀ (n : ℕ+) (p : ℝ), 0 < p →
      IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioo 0 1) ∧
      (p < 2 →
        (∀ σ : ℝ → ℝ, admissible_at σ p →
          ∃ w : ↥(Ioo (0 : ℝ) 1) → ℝ, (∀ s : ↥(Ioo (0 : ℝ) 1), has_weight n σ p s.val (w s)) ∧ Antitone w) ∧
        (∀ R : ℝ, 0 < R →
          let B := ball (0 : Point n) R
          let ψ := fun x : Point n => (R - ‖x‖) ^ min (1 / p) 1
          zero_trace B ψ ∧
          ∀ u : H1 B, ∃ h v : H1 B, (∀ k, is_replacement u k ↔ k = h) ∧
            (∀ᵐ x ∂volume.restrict B, v.val.1 x = h.val.1 x + ψ x) ∧
            zero_trace B (fun x => v.val.1 x - u.val.1 x))) :=
by exact SurfaceEnergies.Providers.exponent_range
end SurfaceEnergies
end
end
