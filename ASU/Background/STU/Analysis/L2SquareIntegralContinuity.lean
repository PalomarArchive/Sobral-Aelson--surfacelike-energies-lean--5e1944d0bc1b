/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity of the squared norm integral under strong L² convergence. -/

public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace STU

/-- Strong L² convergence gives convergence of actual norm-square integrals
on an arbitrary measure space. -/
theorem tendsto_integral_norm_sq_of_memLp_two
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure X} {f : X → F} {fSeq : ℕ → X → F}
    (hf : MemLp f 2 μ) (hSeq : ∀ j, MemLp (fSeq j) 2 μ)
    (hlim : Tendsto (fun j => eLpNorm (fun x => fSeq j x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖fSeq j x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  have hclasses := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fSeq hSeq f hf).mpr hlim
  have heq (g : X → F) (hg : MemLp g 2 μ) :
      ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hg] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  simpa only [heq] using hclasses.norm.pow 2

end STU
