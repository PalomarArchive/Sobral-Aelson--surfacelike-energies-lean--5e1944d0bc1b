module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ASU.Frozen.E
public import ASU.Frozen.Test

/-! # ASU. Variational and regularity conventions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology ENNReal
namespace ASU

/-- W¹ᵖ on U with weak gradient G, tested in every direction. -/
def wp {n : ℕ} (p : ℝ) (U : Set (E n)) (u : E n → ℝ) (G : E n → E n) : Prop :=
  2 ≤ p ∧ IsOpen U ∧
  MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
  MemLp G (ENNReal.ofReal p) (volume.restrict U) ∧
  ∀ φ : E n → ℝ, test U φ → ∀ d : E n,
    (∫ x in U, u x * (fderiv ℝ φ x) d) = -(∫ x in U, ⟪G x, d⟫ * φ x)

end ASU
end
end
