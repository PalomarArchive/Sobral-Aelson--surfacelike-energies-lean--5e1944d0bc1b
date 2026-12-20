module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ASU.Frozen.E

/-! # ASU. Variational and regularity conventions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology ENNReal
namespace ASU

/-- The same continuous representative supplies every pointwise datum. -/
def representative {n : ℕ} (Ω : Set (E n)) (u v : E n → ℝ) : Prop :=
  v =ᵐ[volume.restrict Ω] u ∧ ContinuousOn v Ω

end ASU
end
end
