module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ASU.Frozen.E
public import ASU.Frozen.InteriorRegion
public import ASU.Frozen.Wp

/-! # ASU. Variational and regularity conventions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology ENNReal
namespace ASU

/-- Local Sobolev membership with the same weak gradient on all inner regions. -/
def wp_loc {n : ℕ} (p : ℝ) (Ω : Set (E n)) (u : E n → ℝ) (G : E n → E n) : Prop :=
  2 ≤ p ∧ IsOpen Ω ∧ ∀ U, interior_region U Ω → wp p U u G

end ASU
end
end
