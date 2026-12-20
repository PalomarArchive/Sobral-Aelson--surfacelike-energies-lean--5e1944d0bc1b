/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import Mathlib.Topology.Sets.Opens
public import ASU.Background.STU.Definitions.E

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace STU

def openBall {n : ℕ} (z : E n) (r : ℝ) : TopologicalSpace.Opens (E n) :=
  ⟨Metric.ball z r, Metric.isOpen_ball⟩

end STU
end
