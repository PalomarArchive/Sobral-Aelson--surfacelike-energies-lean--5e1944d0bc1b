/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Analysis.NaturalEnergyCoefficient
import ASU.Background.STU.Analysis.LocalHessian

/-! The fixed-direction trace acts on the derivative of a vector field.
Its rank-one evaluation pairs the normalized coefficient with the kernel
gradient, and its evaluation on a gradient gives the directional Hessian sum. -/

public noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace STU

/-- Trace plus the weighted diagonal entry in direction e. -/
@[expose] def naturalDirectionalTrace {n : ℕ} (p : ℝ) (e : E n) :
    (E n →L[ℝ] E n) →L[ℝ] ℝ :=
  let ev (d : E n) : (E n →L[ℝ] E n) →L[ℝ] ℝ :=
    (innerSL ℝ d).comp (ContinuousLinearMap.apply ℝ (E n) d)
  (∑ i : Fin n, ev (EuclideanSpace.single i 1)) + (p - 2) • ev e

/-- The trace is computed in the standard Euclidean basis. -/
theorem naturalDirectionalTrace_apply {n : ℕ} (p : ℝ) (e : E n) (U : E n →L[ℝ] E n) :
    naturalDirectionalTrace p e U =
      (∑ i : Fin n, inner ℝ (U (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)) +
        (p - 2) * inner ℝ (U e) e := by
  have h (d : E n) : inner ℝ d (U d) = inner ℝ (U d) d := real_inner_comm _ _
  simp only [naturalDirectionalTrace, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, smul_eq_mul, h]

/-- On a rank-one map the trace gives the actual coefficient pairing. -/
theorem naturalDirectionalTrace_rankOne {n : ℕ} (p : ℝ) (a : E n) (ha : a ≠ 0)
    (v w : E n) :
    naturalDirectionalTrace p (‖a‖⁻¹ • a) ((innerSL ℝ w).smulRight v) =
      inner ℝ (naturalEnergyCoefficient p a v) w := by
  classical
  have hs : (∑ i : Fin n, inner ℝ w (EuclideanSpace.single i 1) *
      inner ℝ v (EuclideanSpace.single i 1)) = inner ℝ v w := by
    simpa only [EuclideanSpace.basisFun_apply, real_inner_comm v] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner w v
  simp only [naturalDirectionalTrace_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right, hs,
    naturalEnergyCoefficient, ite_eq_right ha, inner_add_left]
  rw [real_inner_comm a v, real_inner_comm a w, div_eq_mul_inv, ← inv_pow]
  ring

/-- Applying the trace to the derivative of a smooth gradient yields the
operator in the constant-direction Bernstein estimate. -/
theorem naturalDirectionalTrace_fderiv_gradient {n : ℕ} (p : ℝ) (e : E n)
    {m : E n → ℝ} (hm : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) m) (x : E n) :
    naturalDirectionalTrace p e (fderiv ℝ (gradient m) x) =
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ m) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (p - 2) * fderiv ℝ (fderiv ℝ m) x e e := by
  have h2 : ContDiffAt ℝ 2 m x := hm.contDiffAt.of_le (by simp)
  simp only [naturalDirectionalTrace_apply, inner_fderiv_gradient_at h2]

end STU
