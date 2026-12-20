/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.HasWeakGradientOn
public import ASU.Background.STU.Analysis.NaturalDirectionalTrace
import ASU.Background.STU.Analysis.WeakGradientConvolution

/-! Differentiate the convolution of an actual weak gradient. Applying the
continuous trace functional under the integral gives precisely the kernel
gradient paired with the normalized natural coefficient. -/

public noncomputable section
set_option autoImplicit false
open MeasureTheory Set InnerProductSpace
open scoped Convolution
namespace STU

private theorem complete_endomorphisms (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] : CompleteSpace (V →L[ℝ] V) := inferInstance

/-- The integral is an actual Bochner integral, and equals the trace of
the derivative of the smoothed gradient. -/
theorem natural_directional_trace_convolution {n : ℕ} (p : ℝ)
    (a : E n) (ha : a ≠ 0)
    {u : E n → ℝ} {g : E n → E n} (hu : has_weak_gradient_on u g ⊤)
    {η : E n → ℝ} (hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hc : HasCompactSupport η) (x : E n) :
    let m : E n → ℝ := fun z => ∫ y, u y * η (z - y)
    Integrable (fun y => inner ℝ (naturalEnergyCoefficient p a (g y)) (gradient η (x - y))) ∧
    naturalDirectionalTrace p (‖a‖⁻¹ • a) (fderiv ℝ (gradient m) x) =
      ∫ y, inner ℝ (naturalEnergyCoefficient p a (g y)) (gradient η (x - y)) := by
  intro m
  let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E n →L[ℝ] E n).flip
  let Q := naturalDirectionalTrace p (‖a‖⁻¹ • a)
  let H := fun y => L.precompR (E n) (g y) (fderiv ℝ η (x - y))
  have hg : LocallyIntegrable g := locallyIntegrableOn_univ.mp hu.2.1
  have hI : Integrable H :=
    (hc.fderiv ℝ).convolutionExists_right (L.precompR (E n)) hg
      (hη.continuous_fderiv (by simp)) x
  have hG : gradient m = g ⋆[L, volume] η := by
    funext z
    exact (hasGradientAt_weak_gradient_convolution hu hη hc z).gradient
  have hF : fderiv ℝ (gradient m) x = ∫ y, H y := by
    rw [hG]
    exact (hc.hasFDerivAt_convolution_right L hg (hη.of_le (by simp)) x).fderiv
  have hQ (y : E n) :
      Q (H y) = inner ℝ (naturalEnergyCoefficient p a (g y)) (gradient η (x - y)) := by
    have he : H y = (innerSL ℝ (gradient η (x - y))).smulRight (g y) := by
      ext d : 1
      change (fderiv ℝ η (x - y) d) • g y = (inner ℝ (gradient η (x - y)) d) • g y
      rw [(hη.differentiable (by simp) (x - y)).hasGradientAt.fderiv_apply]
    rw [he]
    exact naturalDirectionalTrace_rankOne p a ha _ _
  refine ⟨?_, ?_⟩
  · have hQI : Integrable (fun y => Q (H y)) := Q.integrable_comp hI
    simpa only [hQ] using hQI
  · let : CompleteSpace (E n →L[ℝ] E n) := complete_endomorphisms (E n)
    rw [hF]
    exact (Q.integral_comp_comm hI).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall hQ))

end STU
