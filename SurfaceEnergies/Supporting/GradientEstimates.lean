module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasWeight
public import SurfaceEnergies.Frozen.ExtendedOscillation
import SurfaceEnergies.Providers.GradientEstimates

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- (3.5)–(3.8). All contained balls at the stated centers, with local gradient norm bounds. -/
theorem gradient_estimates :
    ∀ n : ℕ+, ∃ A : ℝ, 0 < A ∧ ∀ p : ℝ, 0 < p → p < 2 →
      ∃ C K : ℝ, 1 ≤ C ∧ 0 < K ∧
        ∀ σ : ℝ → ℝ, admissible_at σ p →
          let B := fun (x : Point n) (s : ℝ) => ball x s
          let D := B 0 1
          let α := min (1 / p) 1
          ∃ wt : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (wt s)) ∧
            (let g := fun t : ℝ => σ (t ^ α) * (1 - t) ^ ((n : ℕ) - 1)
             IntegrableOn g (Ioo 0 1) ∧ wt 1 = (∫ t in Ioo 0 1, g t) + 1) ∧
            ∀ (u : Point n → ℝ) (G : Point n → Point n),
              (∀ᵐ y ∂volume.restrict D, 0 ≤ u y) → local_minimizer σ D u G →
              let m := fun x s => (volume.real (B x s))⁻¹ • (∫ y in B x s, G y)
              let Φ := fun x s => ∫ y in B x s, ‖G y - m x s‖ ^ 2
              (∀ x ∈ B 0 (1/2), ∀ (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R),
                R ≤ 1 → B x R ⊆ D →
                extended_oscillation G x ⟨r, hr⟩ ≤ ENNReal.ofReal C *
                  (ENNReal.ofReal ((r / R) ^ ((n : ℕ) + 1)) * extended_oscillation G x ⟨R, lt_of_lt_of_le hr hrR⟩ +
                   ENNReal.ofReal (R ^ (n : ℕ) * wt R))) ∧
              (∀ x ∈ B 0 (1/2), ∀ M : ℝ, 0 ≤ M →
                eLpNorm G 2 (volume.restrict (B x (1/2))) ≤ ENNReal.ofReal M →
                let H := Real.sqrt ((volume.real D)⁻¹ * K * (M ^ 2 + 1))
                (∀ r ∈ Ioc (0 : ℝ) (1/2),
                  Φ x r ≤ K * (M ^ 2 + 1) * r ^ (n : ℕ) * wt r) ∧
                (x ∈ B 0 (1/4) → ∀ s ∈ Ioc (0 : ℝ) (1/2),
                  Real.sqrt ((volume.real (B x s))⁻¹ * Φ x s) ≤ H * Real.sqrt (wt s) ∧
                  (∃ N : ℕ, 2 ^ N * s ∈ Icc (1/4 : ℝ) (1/2)) ∧
                  ∀ N : ℕ, 2 ^ N * s ∈ Icc (1/4 : ℝ) (1/2) →
                    ‖m x s‖ ≤ A * (M +
                      H * ∑ j ∈ Finset.range N, Real.sqrt (wt (2 ^ j * s))))) :=
by exact SurfaceEnergies.Providers.gradient_estimates
end SurfaceEnergies
end
end
