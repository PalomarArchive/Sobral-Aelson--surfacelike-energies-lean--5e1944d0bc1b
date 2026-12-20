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
public import SurfaceEnergies.Frozen.IsTest
public import SurfaceEnergies.Frozen.H1
public import SurfaceEnergies.Frozen.ZeroTrace
public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.HasBracket
public import SurfaceEnergies.Frozen.LogPotential
import SurfaceEnergies.Providers.ScaledComparison

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Harmonic comparison, weak equation and a.e. trace in the positive branch. -/
theorem scaled_comparison :
    ∀ n : ℕ+, ∃ ε C c : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ 0 < c ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a →
        let d := r ^ 2 / a ^ 2
        let q := d * Real.log (Real.exp 1 / r)
        let σ := fun t => d * logPotential (a * t)
        let B := fun s : ℝ => ball (0 : Point n) s
        let D := B (1/4)
        q ≤ ε → ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict (B 1), 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer σ (B 1) v G →
          r ≤ a ∧ (∃ b, has_bracket σ 1 1 b ∧ b ≤ ε) ∧
          ∃ h : H1 (B (1/2)),
            (∀ φ, is_test (B (1/2)) φ → (∫ x in B (1/2), ⟪h.val.2 x, gradient φ x⟫) = 0) ∧
            zero_trace (B (1/2)) (fun x => h.val.1 x - v x) ∧
            (∫ x in B (1/2), ‖G x - h.val.2 x‖ ^ 2) ≤ C * q ∧
            eLpNorm G 2 (volume.restrict (B (3/8))) ≤ ENNReal.ofReal C ∧
            ∃ f g : Point n → ℝ, (f =ᵐ[volume.restrict (B 1)] v) ∧
              ASU.representative (B (1/3)) v f ∧ ASU.representative (B (1/2)) h.val.1 g ∧
              (∀ x ∈ B (1/2), 0 ≤ g x ∧ g x ≤ 1) ∧
              (∀ x ∈ B (1/3), ∀ y ∈ B (1/3), |f x - f y| ≤ C * Real.sqrt (dist x y)) ∧
              (∀ x ∈ D, |f x - g x| ≤ C * ε ^ (1 / (2 * (n : ℝ) + 2))) ∧
              ((∃ x ∈ B (1/8), 1/8 < f x) →
                (∀ b : ℝ, (∀ x ∈ B (1/8), g x ≤ b) → 1/16 ≤ b) ∧
                (∀ x ∈ D, c ≤ f x) ∧
                let rhs := fun x => if a * f x < 1 then d / f x else 0
                (∀ φ, is_test D φ →
                  (∫ x in D, ⟪G x, gradient φ x⟫) = ∫ x in D, rhs x * φ x) ∧
                (∃ H : Fin n → Point n → ℝ,
                  (∀ i, LocallyIntegrableOn (H i) D ∧ ∀ φ, is_test D φ →
                    (∫ x in D, H i x * φ x) = -(∫ x in D, G x i * gradient φ x i)) ∧
                  ∀ᵐ x ∂volume.restrict D, (∑ i, H i x) = -(rhs x)) ∧
                eLpNorm rhs ⊤ (volume.restrict D) ≤ ENNReal.ofReal (C * d) ∧
                C * d ≤ C ∧
                eLpNorm G ⊤ (volume.restrict (B (1/8))) ≤ ENNReal.ofReal C) :=
by exact SurfaceEnergies.Providers.scaled_comparison
end SurfaceEnergies
end
end
