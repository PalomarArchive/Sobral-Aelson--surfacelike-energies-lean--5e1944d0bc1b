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
public import ASU.Frozen.WpZero

/-! # ASU. Variational and regularity conventions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology ENNReal
namespace ASU

/-- Weak equation and Sobolev boundary data, without a selector. -/
def replacement {n : ℕ} (p : ℝ) (q : E n) (U : Set (E n))
    (ψ : E n → ℝ) (P : E n → E n) (h : E n → ℝ) (H : E n → E n) : Prop :=
  wp p U h H ∧ wp_zero p U (h - ψ) (H - P) ∧
  ∀ φ : E n → ℝ, test U φ →
    (∫ x in U, ‖H x + q‖ ^ (p - 2) * ⟪H x + q, gradient φ x⟫) = 0

end ASU
end
end
