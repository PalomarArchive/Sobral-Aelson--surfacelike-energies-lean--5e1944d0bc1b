/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import ASU.Background.STU.Analysis.DirectionalDerivativeCalculus

/-! Exact classical algebra for the Bernstein auxiliary function. These are
calculus identities for genuinely smooth functions, not a regularity theorem
for viscosity solutions. The fixed-direction operator has the opposite sign
to `directionTestValue`. -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter InnerProductSpace
open scoped Topology BigOperators
namespace STU

/-- The diagonal Hessian square rule, before taking an elliptic trace. -/
theorem hessian_sq_apply_same {n : ℕ} {f : E n → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (x d : E n) :
    fderiv ℝ (fderiv ℝ (fun y => f y ^ 2)) x d d =
      2 * f x * fderiv ℝ (fderiv ℝ f) x d d + 2 * (fderiv ℝ f x d) ^ 2 := by
  simp only [pow_two]
  rw [hessian_mul_apply_same hf hf]
  ring

/-- Completing the square in the Hessian of a weighted scalar square. This
identity includes the equation term, so harmonicity is not an assumption. -/
theorem hessian_weighted_sq_apply_same {n : ℕ} {η v : E n → ℝ}
    (hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v) (x d : E n) :
    fderiv ℝ (fderiv ℝ (fun y => η y ^ 2 * v y ^ 2)) x d d =
      (2 * η x * fderiv ℝ (fderiv ℝ η) x d d - 6 * (fderiv ℝ η x d) ^ 2) *
        v x ^ 2 +
      2 * (η x * fderiv ℝ v x d + 2 * v x * fderiv ℝ η x d) ^ 2 +
      2 * η x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x d d := by
  rw [hessian_mul_apply_same (hη.pow 2) (hv.pow 2),
    hessian_sq_apply_same hη, hessian_sq_apply_same hv,
    fderiv_sq_apply hη, fderiv_sq_apply hv]
  ring

/-- The exact fixed-direction Bernstein identity. The quadratic form and the
operator are literal local abbreviations, and no equation is postulated. -/
theorem constant_direction_operator_weighted_sq {n : ℕ} {η v : E n → ℝ}
    (hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v) (p : ℝ) (e x : E n) :
    let L : (E n → ℝ) → E n → ℝ := fun f y =>
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
      (p - 2) * fderiv ℝ (fderiv ℝ f) y e e
    let Q : (E n →L[ℝ] ℝ) → ℝ := fun q =>
      (∑ i : Fin n, (q (EuclideanSpace.single i 1)) ^ 2) + (p - 2) * (q e) ^ 2
    L (fun y => η y ^ 2 * v y ^ 2) x =
      (2 * η x * L η x - 6 * Q (fderiv ℝ η x)) * v x ^ 2 +
      2 * Q (η x • fderiv ℝ v x + (2 * v x) • fderiv ℝ η x) +
      2 * η x ^ 2 * v x * L v x := by
  intro L Q
  dsimp only [L, Q]
  simp_rw [hessian_weighted_sq_apply_same hη hv]
  simp only [add_apply, smul_apply, smul_eq_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The actual first derivative of the quadratic cutoff. -/
theorem quadratic_cutoff_hasFDerivAt {n : ℕ} (a x : E n) (r : ℝ) :
    HasFDerivAt (fun y : E n => r ^ 2 - ‖y - a‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ (x - a)) x := by
  have hshift : HasFDerivAt (fun y : E n => y - a)
      (ContinuousLinearMap.id ℝ (E n)) x := (hasFDerivAt_id x).sub_const a
  have hh := (hasFDerivAt_const (r ^ 2) x).sub hshift.norm_sq
  apply hh.congr_fderiv
  ext d
  simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  ring

/-- The exact Hessian of the quadratic cutoff. -/
theorem quadratic_cutoff_hessian {n : ℕ} (a x d z : E n) (r : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : E n => r ^ 2 - ‖y - a‖ ^ 2)) x d z =
      -2 * inner ℝ d z := by
  have hD : fderiv ℝ (fun y : E n => r ^ 2 - ‖y - a‖ ^ 2) =
      fun y => (-2 : ℝ) • innerSL ℝ (y - a) :=
    funext fun y => (quadratic_cutoff_hasFDerivAt a y r).fderiv
  rw [hD]
  have hh := (((innerSL ℝ : E n →L[ℝ] E n →L[ℝ] ℝ).hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const a)).const_smul (-2 : ℝ)
  have hh' : HasFDerivAt (fun y : E n => (-2 : ℝ) • innerSL ℝ (y - a))
      ((-2 : ℝ) • (innerSL ℝ : E n →L[ℝ] E n →L[ℝ] ℝ)) x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, Pi.smul_def, id_eq] using hh
  rw [hh'.fderiv]
  rfl

/-- The cutoff trace equals minus twice the actual elliptic trace `n+p-2`. -/
theorem constant_direction_operator_quadratic_cutoff {n : ℕ} (a x : E n) (r p : ℝ)
    (e : {e : E n // ‖e‖ = 1}) :
    let L : (E n → ℝ) → E n → ℝ := fun f y =>
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
      (p - 2) * fderiv ℝ (fderiv ℝ f) y e.val e.val
    L (fun y => r ^ 2 - ‖y - a‖ ^ 2) x = -2 * ((n : ℝ) + p - 2) := by
  intro L
  have heinner : inner ℝ e.val e.val = 1 := by
    rw [real_inner_self_eq_norm_sq, e.property, one_pow]
  dsimp only [L]
  simp_rw [quadratic_cutoff_hessian]
  simp only [heinner]
  simp
  ring

end STU
