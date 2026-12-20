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
public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasWeight
import SurfaceEnergies.Providers.WeightModulus

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Integral estimate with the gradient norm on B₃⁄₄. -/
theorem weight_modulus :
    ∀ (n : ℕ+) (p : ℝ), 0 < p → p < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ → ℝ, admissible_at σ p →
        let B := ball (0 : Point n) 1
        let I := ball (0 : Point n) (3/4)
        let D := ball (0 : Point n) (1/4)
        ∃ w : ℝ → ℝ, (∀ t ∈ Ioo (0 : ℝ) 1, has_weight n σ p t (w t) ∧ 1 ≤ w t) ∧
          ∀ (u : Point n → ℝ) (G : Point n → Point n),
            (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
            ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
              ∃ L : ℝ, 0 ≤ L ∧ eLpNorm G 2 (volume.restrict I) = ENNReal.ofReal L ∧
                ∀ x ∈ D, ∀ y ∈ D,
                  let r := dist x y
                  let g := fun t => Real.sqrt (w t)
                  let W := (∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t)
                  (x = y ∧ |f x - f y| ≤ 0) ∨
                  (x ≠ y ∧ IntegrableOn g (Ioo 0 r) ∧ IntegrableOn (fun t => g t / t) (Ioo r 1) ∧
                    |f x - f y| ≤ C * (1 + L) * W) :=
by exact SurfaceEnergies.Providers.weight_modulus
end SurfaceEnergies
end
end
