/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import ASU.Background.STU.Definitions.E

/-! Classical derivative commutation and products for the literal fixed-direction
operator. The inputs here are genuinely smooth functions, as supplied later by
compact mollification; no derivative equation is assumed. This supports, but
does not close, the linear regularity obligation in STU Lemma 2.3. -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter InnerProductSpace
open scoped Topology BigOperators
namespace STU

private theorem fderiv_apply_const_at {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → E n →L[ℝ] F} {x : E n} (hf : DifferentiableAt ℝ f x)
    (v d : E n) :
    fderiv ℝ (fun y => f y v) x d = fderiv ℝ f x d v := by
  rw [fderiv_clm_apply hf (differentiableAt_const v), fderiv_const_apply]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

private theorem fderiv_bilinear_apply_const_at {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → E n →L[ℝ] E n →L[ℝ] F} {x : E n}
    (hf : DifferentiableAt ℝ f x) (v z d : E n) :
    fderiv ℝ (fun y => f y v z) x d = fderiv ℝ f x d v z := by
  rw [fderiv_apply_const_at (hf.clm_apply (differentiableAt_const v)) z d,
    fderiv_apply_const_at hf v d]

private theorem hessian_fderiv_apply_const {n : ℕ} {w : E n → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w) (x v z d : E n) :
    fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ w y d)) x v z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x v z d := by
  have hDw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ w) :=
    hw.fderiv_right (by simp)
  have hh := iteratedFDeriv_clm_apply_const_apply hDw (i := 2) (by simp)
    (x := x) (u := d) (m := ![v, z])
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hh

private theorem third_fderiv_swap_last {n : ℕ} {w : E n → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w) (x a b c : E n) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x a b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x a c b := by
  have hDw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ w) :=
    hw.fderiv_right (by simp)
  have hDDw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (fderiv ℝ w)) :=
    hDw.fderiv_right (by simp)
  have heq : (fun y => fderiv ℝ (fderiv ℝ w) y b c) =
      (fun y => fderiv ℝ (fderiv ℝ w) y c b) :=
    funext fun y => (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq b c
  have hh := congrArg (fun f : E n → ℝ => fderiv ℝ f x a) heq
  simpa only [fderiv_bilinear_apply_const_at (hDDw.differentiable (by simp) x)] using hh

/-- A fixed first derivative commutes with every fixed second directional
 derivative. The proof uses C³ Schwarz symmetry, never analytic regularity. -/
theorem second_directional_derivative_commutes {n : ℕ} {w : E n → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w) (x v d : E n) :
    fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ w y d)) x v v =
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ w) y v v) x d := by
  have hDw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ w) :=
    hw.fderiv_right (by simp)
  have hDDw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (fderiv ℝ w)) :=
    hDw.fderiv_right (by simp)
  rw [hessian_fderiv_apply_const hw,
    fderiv_bilinear_apply_const_at (hDDw.differentiable (by simp) x)]
  rw [third_fderiv_swap_last hw x v v d]
  exact congrArg (fun T : E n →L[ℝ] ℝ => T v)
    ((hDw.contDiffAt.isSymmSndFDerivAt (by simp)).eq v d)

/-- The literal fixed-direction operator commutes with a genuine first
 derivative of a smooth function. No equation for that derivative is an input. -/
theorem constant_direction_operator_fderiv {n : ℕ} {w : E n → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w) (p : ℝ) (e x d : E n) :
    let L : (E n → ℝ) → E n → ℝ := fun f y =>
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
      (p - 2) * fderiv ℝ (fderiv ℝ f) y e e
    L (fun y => fderiv ℝ w y d) x = fderiv ℝ (L w) x d := by
  intro L
  have hDw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ w) :=
    hw.fderiv_right (by simp)
  have hDDw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (fderiv ℝ w)) :=
    hDw.fderiv_right (by simp)
  have hd (v : E n) : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fderiv ℝ w) y v v) x :=
    ((hDDw.differentiable (by simp) x).clm_apply (differentiableAt_const v)).clm_apply
      (differentiableAt_const v)
  dsimp only [L]
  rw [fderiv_fun_add (DifferentiableAt.fun_sum fun i _ => hd (EuclideanSpace.single i 1))
      ((hd e).const_mul (p - 2)),
    fderiv_fun_sum (fun i _ => hd (EuclideanSpace.single i 1)),
    fderiv_const_mul (hd e)]
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul]
  simp_rw [second_directional_derivative_commutes hw]

/-- Smooth solutions of the literal fixed-direction equation have genuine
 directional derivatives satisfying the same equation on the original open set. -/
theorem constant_direction_operator_fderiv_eq_zero {n : ℕ} {w : E n → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w) (p : ℝ) (e d : E n)
    {Ω : TopologicalSpace.Opens (E n)} :
    let L : (E n → ℝ) → E n → ℝ := fun f y =>
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
      (p - 2) * fderiv ℝ (fderiv ℝ f) y e e
    (∀ x ∈ Ω, L w x = 0) → ∀ x ∈ Ω, L (fun y => fderiv ℝ w y d) x = 0 := by
  intro L hL x hx
  have hc : L (fun y => fderiv ℝ w y d) x = fderiv ℝ (L w) x d :=
    constant_direction_operator_fderiv hw p e x d
  rw [hc]
  have hzero : L w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    exact hL y hy
  rw [hzero.fderiv_eq, fderiv_const_apply, zero_apply]

/-- The exact diagonal Hessian product identity. -/
theorem hessian_mul_apply_same {n : ℕ} {f g : E n → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g) (x v : E n) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x v v =
      f x * fderiv ℝ (fderiv ℝ g) x v v +
      g x * fderiv ℝ (fderiv ℝ f) x v v +
      2 * (fderiv ℝ f x v) * (fderiv ℝ g x v) := by
  have hDf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) :=
    hf.fderiv_right (by simp)
  have hDg : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) :=
    hg.fderiv_right (by simp)
  have hDfg : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fderiv ℝ (fun y => f y * g y)) := (hf.mul hg).fderiv_right (by simp)
  have hfirst : (fun y => fderiv ℝ (fun z => f z * g z) y v) =
      (fun y => f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) := by
    funext y
    rw [fderiv_fun_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
    rfl
  have hF := ((hDf.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x))
  have hG := ((hDg.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x))
  have hh := (((hf.differentiable (by simp) x).hasFDerivAt.fun_mul hG).fun_add
    ((hg.differentiable (by simp) x).hasFDerivAt.fun_mul hF))
  rw [← fderiv_apply_const_at (hDfg.differentiable (by simp) x) v v, hfirst, hh.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply]
  ring

/-- The fixed-direction product rule with its exact bilinear gradient term. -/
theorem constant_direction_operator_mul {n : ℕ} {f g : E n → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g) (p : ℝ) (e x : E n) :
    let L : (E n → ℝ) → E n → ℝ := fun f y =>
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
      (p - 2) * fderiv ℝ (fderiv ℝ f) y e e
    L (fun y => f y * g y) x = f x * L g x + g x * L f x +
      2 * ((∑ i : Fin n, (fderiv ℝ f x (EuclideanSpace.single i 1)) *
          (fderiv ℝ g x (EuclideanSpace.single i 1))) +
        (p - 2) * (fderiv ℝ f x e) * (fderiv ℝ g x e)) := by
  intro L
  dsimp only [L]
  simp_rw [hessian_mul_apply_same hf hg]
  simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The exact first derivative of the square of a smooth scalar function. -/
theorem fderiv_sq_apply {n : ℕ} {f : E n → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (x v : E n) :
    fderiv ℝ (fun y => f y ^ 2) x v = 2 * f x * fderiv ℝ f x v := by
  simp only [pow_two]
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The fixed-direction square rule with the nonnegative quadratic term
 left explicit, for later ellipticity estimates. -/
theorem constant_direction_operator_sq {n : ℕ} {f : E n → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (p : ℝ) (e x : E n) :
    let L : (E n → ℝ) → E n → ℝ := fun f y =>
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
      (p - 2) * fderiv ℝ (fderiv ℝ f) y e e
    L (fun y => f y ^ 2) x = 2 * f x * L f x +
      2 * ((∑ i : Fin n, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) +
        (p - 2) * (fderiv ℝ f x e) ^ 2) := by
  intro L
  have hh := constant_direction_operator_mul hf hf p e x
  change L (fun y => f y * f y) x = f x * L f x + f x * L f x +
    2 * ((∑ i : Fin n, (fderiv ℝ f x (EuclideanSpace.single i 1)) *
      (fderiv ℝ f x (EuclideanSpace.single i 1))) +
      (p - 2) * (fderiv ℝ f x e) * (fderiv ℝ f x e)) at hh
  simp only [pow_two]
  rw [hh]
  ring

end STU
