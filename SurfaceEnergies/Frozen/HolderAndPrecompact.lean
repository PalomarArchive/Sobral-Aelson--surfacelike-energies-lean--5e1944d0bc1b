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
public import SurfaceEnergies.Frozen.H1
public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.HasBracket
public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasModulus
import SurfaceEnergies.Providers.HolderAndPrecompact

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- Remark 3.1. Rough modulus, half-Hölder estimate and locally uniform precompactness. -/
theorem holder_and_precompact :
    ∀ (n : ℕ+) (p : ℝ), 0 < p → p < 2 →
      let B := ball (0 : Point n) 1
      let D := ball (0 : Point n) (1/4)
      ∃ C : ℝ, 0 < C ∧
        (∀ σ : ℝ → ℝ, admissible_at σ p → ∃ b, has_bracket σ p 1 b ∧
          (∀ r ∈ Ioc (0 : ℝ) 1, ∃ m, has_modulus σ p r m ∧
            m ≤ C * (1 + Real.sqrt b) * Real.sqrt r) ∧
          ∀ (u : Point n → ℝ) (G : Point n → Point n),
            (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
            ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
              ∃ A : ℝ, 0 ≤ A ∧
                (∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ A * Real.sqrt (dist x y)) ∧
                (∀ M : ℝ, 0 ≤ M → eLpNorm G 2 (volume.restrict B) = ENNReal.ofReal M →
                  A ≤ C * (1 + M) * (1 + Real.sqrt b))) ∧
        (∀ (σ : ℕ → ℝ → ℝ) (u : ℕ → H1 B),
          (∀ k, admissible_at (σ k) p ∧ (∀ᵐ x ∂volume.restrict B, 0 ≤ (u k).val.1 x) ∧
            local_minimizer (σ k) B (u k).val.1 (u k).val.2) →
          (∃ M : ℝ, ∀ k, ∃ b, has_bracket (σ k) p 1 b ∧
            Real.sqrt (‖(u k).val.1‖ ^ 2 + ‖(u k).val.2‖ ^ 2) + b ≤ M) →
          ∃ f : ℕ → Point n → ℝ, ∃ hf : ∀ k, ASU.representative B (u k).val.1 (f k),
            IsCompact (closure (Set.range (fun k =>
              (⟨B.domRestrict (f k), continuousOn_iff_continuous_domRestrict.mp (hf k).2⟩ :
                C(↥B, ℝ)))))) :=
by exact SurfaceEnergies.Providers.holder_and_precompact
end SurfaceEnergies
end
end
