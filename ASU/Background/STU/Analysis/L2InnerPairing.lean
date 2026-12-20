/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.MeasureTheory.Function.L2Space

/-! Integrability of the pointwise inner product of two L² fields. -/

public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology
namespace STU

/-- Two actual raw L² fields have an integrable inner product. -/
theorem integrable_inner_of_memLp_two {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure X}
    {F G : X → V} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => inner ℝ (F x) (G x)) μ := by
  apply memLp_one_iff_integrable.mp
  exact MemLp.of_bilin (inner ℝ) 1 hF hG continuous_inner
    (Eventually.of_forall fun x => by
      simpa only [one_mul] using nnnorm_inner_le_nnnorm (𝕜 := ℝ) (F x) (G x))

end STU
