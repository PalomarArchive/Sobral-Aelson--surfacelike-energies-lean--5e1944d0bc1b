module

public import ASU.Frozen.Wp
import ASU.Analysis.ScaleRegion
import ASU.Analysis.ScaleMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Test functions and distributional differentiation under a similarity (ASU) -/

public section
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace ASU

variable {n : ℕ} {a p : ℝ} {z : E n} {U : Set (E n)}
  {φ u : E n → ℝ} {G : E n → E n}

theorem test.scale_pull (ha : 0 < a) (h : test ((fun x => z + a • x) '' U) φ) :
    test U (fun x => φ (z + a • x)) := by
  let e := scale_homeomorph z ha
  refine ⟨h.1.comp (show ContDiff ℝ ∞ (fun x : E n => z + a • x) by fun_prop),
    h.2.1.comp_homeomorph e, ?_⟩
  change tsupport (φ ∘ e) ⊆ U
  rw [tsupport_comp_eq_preimage]
  exact (preimage_mono h.2.2).trans (e.injective.preimage_image U).subset

theorem test.scale_push (ha : 0 < a) (z : E n) (h : test U φ) :
    test ((fun x => z + a • x) '' U) (fun y => φ (a⁻¹ • (y - z))) := by
  let e := scale_homeomorph z ha
  refine ⟨h.1.comp (show ContDiff ℝ ∞ (fun y : E n => a⁻¹ • (y - z)) by fun_prop),
    h.2.1.comp_homeomorph e.symm, ?_⟩
  change tsupport (φ ∘ e.symm) ⊆ e '' U
  rw [tsupport_comp_eq_preimage]
  exact fun y hy => ⟨e.symm y, h.2.2 hy, e.apply_symm_apply y⟩

theorem fderiv_scale_pull (a : ℝ) (z : E n) (h : ContDiff ℝ ∞ φ) (x d : E n) :
    fderiv ℝ (fun y => φ (z + a • y)) x d = fderiv ℝ φ (z + a • x) (a • d) := by
  have hT : HasFDerivAt (fun y => z + a • y) (a • ContinuousLinearMap.id ℝ (E n)) x :=
    ((hasFDerivAt_id x).const_smul a).const_add z
  have hφ := (h.differentiable (by simp) (z + a • x)).hasFDerivAt
  exact DFunLike.congr_fun (hφ.comp x hT).fderiv d

theorem gradient_scale_pull (_ha : 0 < a) (h : test ((fun x => z + a • x) '' U) φ)
    (x : E n) :
    gradient (fun y => φ (z + a • y)) x = a • gradient φ (z + a • x) := by
  apply ext_inner_right ℝ
  intro d
  rw [inner_gradient_left, fderiv_scale_pull a z h.1, real_inner_smul_left,
    inner_gradient_left, map_smul, smul_eq_mul]

/-- Pull back a weak pair. The test direction on the image is scaled by the same factor. -/
theorem wp.scale_pull (ha : 0 < a) (h : wp p ((fun x => z + a • x) '' U) u G) :
    wp p U (fun x => u (z + a • x)) (fun x => a • G (z + a • x)) := by
  refine ⟨h.1, (scale_homeomorph z ha).isOpen_image.mp h.2.1,
    (memLp_image_scale_iff ha z U u _).mp h.2.2.1,
    ((memLp_image_scale_iff ha z U G _).mp h.2.2.2.1).const_smul a, ?_⟩
  intro ψ hψ d
  let χ := fun y => ψ (a⁻¹ • (y - z))
  have hc : test ((fun x => z + a • x) '' U) χ := hψ.scale_push ha z
  have hy : (fun x => χ (z + a • x)) = ψ :=
    funext fun x => congrArg ψ (unscale_scale z ha x)
  have hD (x : E n) : fderiv ℝ χ (z + a • x) (a • d) = fderiv ℝ ψ x d := by
    rw [← fderiv_scale_pull a z hc.1, hy]
  have he := h.2.2.2.2 χ hc (a • d)
  rw [integral_image_scale ha, integral_image_scale ha, ← mul_neg] at he
  simpa only [hD, show ∀ x, χ (z + a • x) = ψ x from congrFun hy,
    real_inner_smul_left, real_inner_smul_right] using mul_left_cancel₀ (pow_pos ha n).ne' he

end ASU
