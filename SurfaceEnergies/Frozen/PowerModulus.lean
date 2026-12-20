module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
public import SurfaceEnergies.Frozen.HasBracket
public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasModulus
public import SurfaceEnergies.Frozen.PowerPotential
import SurfaceEnergies.Providers.PowerModulus

/-! # Singular minimal surface-like energies -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

/-- §4 application. Optimize the displayed exponent. -/
theorem power_modulus :
    ∀ γ : Ioo (0 : ℝ) 2,
      let σ := powerPotential γ
      let J := Ioo (max 1 γ.val) 2
      let E := fun p : ℝ => min (1 - γ.val / (2 * p)) (1 / p)
      let p₀ := 1 + γ.val / 2
      p₀ ∈ J ∧ E p₀ = 2 / (2 + γ.val) ∧
      ∀ p ∈ J, E p ≤ E p₀ ∧ (E p = E p₀ ↔ p = p₀) ∧
        admissible_at σ p ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioc (0 : ℝ) 1,
          has_bracket σ p s (s ^ (p - γ.val) / (p - γ.val)) ∧
          ∃ m, has_modulus σ p s m ∧
            m ≤ C * (s ^ (1 - γ.val / (2 * p)) + s ^ (1 / p)) ∧
            C * (s ^ (1 - γ.val / (2 * p)) + s ^ (1 / p)) ≤ 2 * C * s ^ (E p) :=
by exact SurfaceEnergies.Providers.power_modulus
end SurfaceEnergies
end
end
