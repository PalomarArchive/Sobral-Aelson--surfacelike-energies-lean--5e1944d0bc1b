/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

public import ASU.Frozen.Wp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Weak gradients of affine functions on bounded open sets -/

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)}

/-- On any bounded open set, the weak gradient of an affine function is its slope. -/
public theorem wp_affine (hp : 2 ≤ p) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (c : ℝ) (d : E n) : wp p U (fun x => c + ⟪d, x⟫) (fun _ => d) := by
  let ℓ : E n → ℝ := fun x => c + ⟪d, x⟫
  have hℓ : Continuous ℓ := continuous_const.add (innerSL ℝ d).continuous
  have hD (x : E n) : HasFDerivAt ℓ (innerSL ℝ d) x := (innerSL ℝ d).hasFDerivAt.const_add c
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  refine ⟨hp, hU, ?_, memLp_const d, ?_⟩
  · obtain ⟨C, hC⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hℓ.continuousOn
    exact MemLp.of_bound hℓ.aestronglyMeasurable C
      ((ae_restrict_mem hU.measurableSet).mono fun x hx => hC x (subset_closure hx))
  intro φ hφ e
  have hzero (x : E n) (hx : x ∉ U) : x ∉ tsupport φ := fun hx' => hx (hφ.2.2 hx')
  have hleft (x : E n) (hx : x ∉ U) : ℓ x * fderiv ℝ φ x e = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (hzero x hx), zero_apply, mul_zero]
  have hright (x : E n) (hx : x ∉ U) : ⟪d, e⟫ * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (hzero x hx), mul_zero]
  change (∫ x in U, ℓ x * fderiv ℝ φ x e) = -(∫ x in U, ⟪d, e⟫ * φ x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright]
  exact integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (f := ℓ) (f' := fun _ => innerSL ℝ d) (g := φ) (g' := fderiv ℝ φ)
    (v := e) (B := ContinuousLinearMap.mul ℝ ℝ)
    ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).const_mul ⟪d, e⟫)
    (hℓ.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφ.2.1.fderiv_apply ℝ e))
    (hℓ.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1)
    (fun x _ => hD x) (fun x _ => (hφ.1.differentiable (by simp) x).hasFDerivAt)

end ASU
