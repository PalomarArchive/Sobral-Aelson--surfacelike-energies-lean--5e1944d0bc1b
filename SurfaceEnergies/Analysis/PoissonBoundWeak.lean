module

public import SurfaceEnergies.Frozen.Point
public import ASU.Analysis.WeakGradientUniqueness
import Mathlib.Analysis.Calculus.Rademacher

/-! # Identification of the weak derivative of Lipschitz data

Adapt the Rademacher integration by parts argument from
ASU.Background.STU.Analysis.LipschitzWeakGradient to the directional
formulation of ASU.wp. The Lipschitz extension is used only for testing.
-/

open MeasureTheory Set Metric Filter
open scoped ContDiff RealInnerProductSpace NNReal
namespace SurfaceEnergies

variable {n : ℕ+} {U : Set (Point n)} {u : Point n → ℝ}
  {G : Point n → Point n} {L : ℝ≥0}

private theorem poisson_lipschitz_test (hu : LipschitzWith L u)
    {φ : Point n → ℝ} (hφ : ASU.test U φ) (d : Point n) :
    (∫ x in U, u x * (fderiv ℝ φ x) d) = -(∫ x in U, ⟪gradient u x, d⟫ * φ x) := by
  have hl (x : Point n) (hx : x ∉ U) : u x * fderiv ℝ φ x d = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hφ.2.2 ht)), zero_apply, mul_zero]
  have hr (x : Point n) (hx : x ∉ U) : ⟪gradient u x, d⟫ * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφ.2.2 ht)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ.2.1 hφ.1 (by simp)
  have he := hu.integral_lineDeriv_mul_eq (μ := volume) hD hφ.2.1 d
  have he' : (∫ x, ⟪gradient u x, d⟫ * φ x) = ∫ x, lineDeriv ℝ u x d * φ x := by
    refine integral_congr_ae ((hu.ae_differentiableAt (μ := volume)).mono fun x hx => ?_)
    dsimp only
    rw [inner_gradient_left, hx.lineDeriv_eq_fderiv]
  rw [he', he, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [((hφ.1.differentiable (by simp)) x).lineDeriv_eq_fderiv, map_neg, neg_mul, neg_neg,
    mul_comm]

/-- Essential supremum of any weak gradient of a Lipschitz representative. -/
public theorem poisson_weak_gradient_bound (hU : volume U < ⊤)
    (hw : ASU.wp 2 U u G) (hu : LipschitzOnWith L u U) :
    eLpNorm G ⊤ (volume.restrict U) ≤ ENNReal.ofReal L := by
  obtain ⟨v, hv, he⟩ := hu.extend_real
  have he' : u =ᵐ[volume.restrict U] v :=
    ae_restrict_of_forall_mem hw.2.1.measurableSet fun x hx => he hx
  have hm : Measurable (gradient v) :=
    (InnerProductSpace.toDual ℝ (Point n)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ v)
  have hb (x : Point n) : ‖gradient v x‖ ≤ (L : ℝ) := by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using
      norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hv
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.ne
  have hv' : ASU.wp 2 U v (gradient v) :=
    ⟨le_rfl, hw.2.1, (hw.congr he' EventuallyEq.rfl).2.2.1,
      MemLp.of_bound hm.aestronglyMeasurable L (.of_forall hb),
      fun _ hφ d => poisson_lipschitz_test hv hφ d⟩
  rw [eLpNorm_exponent_top hw.2.2.2.1.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound ((hw.unique_ae hv' he').mono fun x hx =>
    hx.symm ▸ hb x)

end SurfaceEnergies
