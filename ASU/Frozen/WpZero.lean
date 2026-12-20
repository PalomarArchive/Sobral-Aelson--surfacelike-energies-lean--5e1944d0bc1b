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
public import ASU.Frozen.Wp

/-! # ASU. Variational and regularity conventions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology ENNReal
namespace ASU

/-- Closure of smooth compactly supported functions in W¹ᵖ. -/
def wp_zero {n : ℕ} (p : ℝ) (U : Set (E n)) (u : E n → ℝ) (G : E n → E n) : Prop :=
  wp p U u G ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : E n → ℝ, test U φ ∧
    eLpNorm (u - φ) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε ∧
    eLpNorm (G - gradient φ) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε

end ASU
end
end
