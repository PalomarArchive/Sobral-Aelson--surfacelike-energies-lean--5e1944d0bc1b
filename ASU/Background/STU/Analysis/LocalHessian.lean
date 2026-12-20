/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team

Modified for Sobral–Teixeira–Urbano: selected Riesz and line-restriction arguments
from PDEAtlas revision 5300436219a68f880bcf0f57e45d7e4ad179e660,
PDE/Analysis/Calculus/{Gradient,SecondDirectionalDerivative,Contact/Hessian}.lean.
Specialized to E n; second derivative minimum test reconstructed directly from
pinned Mathlib; no extra upstream dependency or directional-derivative definition.
-/
module
import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
public import ASU.Background.STU.Definitions.E

public noncomputable section
open Filter
open scoped Topology
namespace STU

/-- Even the totalized second derivative is nonnegative at a continuous local minimum. -/
theorem deriv_deriv_nonneg_of_isLocalMin
    {f : ℝ → ℝ} {x : ℝ} (hmin : IsLocalMin f x)
    (hf : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra hn
  have hneg : deriv (deriv f) x < 0 := lt_of_not_ge hn
  have hmax : IsLocalMax f x :=
    isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hf
  have hconst : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmin, hmax] with y hymin hymax
    exact le_antisymm hymax hymin
  have hzero : deriv (deriv f) x = 0 := by
    simpa using hconst.deriv.deriv_eq
  exact hneg.ne hzero

/-- The derivative of the true gradient represents the true Hessian bilinear form. -/
theorem inner_fderiv_gradient_at
    {n : ℕ} {u : E n → ℝ} {x : E n}
    (hu : ContDiffAt ℝ 2 u x) (v w : E n) :
    inner ℝ (fderiv ℝ (gradient u) x v) w = fderiv ℝ (fderiv ℝ u) x v w := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  let R := (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : HasFDerivAt (gradient u) (R.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    R.hasFDerivAt.comp x hdu.hasFDerivAt
  rw [h.fderiv]
  exact InnerProductSpace.toDual_symm_apply

/-- Local C2 regularity identifies the affine-line second derivative with the Hessian. -/
theorem deriv_deriv_line_eq_hessian
    {n : ℕ} {u : E n → ℝ} {x : E n}
    (hu : ContDiffAt ℝ 2 u x) (v : E n) :
    deriv (deriv (fun t : ℝ => u (x + t • v))) 0 =
      fderiv ℝ (fderiv ℝ u) x v v := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 u (x + t • v) := by
    have hcont : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    exact hcont.eventually (show ∀ᶠ y in 𝓝 (x + (0 : ℝ) • v),
      ContDiffAt ℝ 2 u y by simpa using hu.eventually (by simp))
  have hfirst :
      deriv (fun s : ℝ => u (x + s • v)) =ᶠ[𝓝 0]
        fun s => fderiv ℝ u (x + s • v) v := by
    filter_upwards [hnear] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t (hline t)).deriv
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hg : DifferentiableAt ℝ (fun y => fderiv ℝ u y v) x :=
    hd.clm_apply (differentiableAt_const v)
  rw [hfirst.deriv_eq]
  change lineDeriv ℝ (fun y => fderiv ℝ u y v) x v = _
  rw [hg.lineDeriv_eq_fderiv, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- At a local C2 minimum the gradient derivative is symmetric and positive. -/
theorem isPositive_fderiv_gradient_of_isLocalMin
    {n : ℕ} {u : E n → ℝ} {x : E n}
    (hu : ContDiffAt ℝ 2 u x) (hmin : IsLocalMin u x) :
    (fderiv ℝ (gradient u) x).toLinearMap.IsPositive := by
  refine ⟨?_, ?_⟩
  · intro v w
    change inner ℝ (fderiv ℝ (gradient u) x v) w =
      inner ℝ v (fderiv ℝ (gradient u) x w)
    rw [show inner ℝ v (fderiv ℝ (gradient u) x w) =
      inner ℝ (fderiv ℝ (gradient u) x w) v from real_inner_comm _ _,
      inner_fderiv_gradient_at hu, inner_fderiv_gradient_at hu]
    exact (hu.isSymmSndFDerivAt (by norm_num)).eq v w
  · intro v
    change 0 ≤ inner ℝ (fderiv ℝ (gradient u) x v) v
    rw [inner_fderiv_gradient_at hu, ← deriv_deriv_line_eq_hessian hu v]
    have hline : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    have hm : IsLocalMin u (x + (0 : ℝ) • v) := by simpa using hmin
    have hc : ContinuousAt u (x + (0 : ℝ) • v) := by simpa using hu.continuousAt
    exact deriv_deriv_nonneg_of_isLocalMin (hm.comp_continuous (g := fun t : ℝ => x + t • v) hline)
      (hc.comp (f := fun t : ℝ => x + t • v) hline)

end STU
end
