/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.IsTestFunctionOn

/-! Square-integrability of gradients of test functions. -/

public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace STU

/-- Smooth compact tests have genuine square-integrable gradients. -/
theorem memLp_test_gradient_two {n : ℕ} {Ω : Set (E n)}
    {ψ : E n → ℝ} (hψ : is_test_function_on ψ Ω) :
    MemLp (gradient ψ) 2 (volume.restrict Ω) := by
  have hd := hψ.1.continuous_fderiv (by simp)
  have hg : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hd
  have hf : MemLp (fderiv ℝ ψ) 2 volume :=
    hd.memLp_of_hasCompactSupport (hψ.2.1.fderiv (𝕜 := ℝ))
  apply (hf.of_le hg.aestronglyMeasurable _).restrict
  exact Eventually.of_forall fun x => by
    change ‖(InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ ψ x)‖ ≤ ‖fderiv ℝ ψ x‖
    rw [LinearIsometryEquiv.norm_map]

end STU
