/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team

Adapted from lean-dojo/PDEAtlas, commit
69b65dd04186182aa355898ce14a82f2ba3a8834,
PDE/Spaces/Sobolev/Calculus/Translation/Energy.lean.
Upstream license: https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/LICENSE
The STU adaptation changes the module and namespace and adds a gradient Lp bound.
This selection retains only the segment estimates.
-/
module

public import ASU.Background.STU.Definitions.E
import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Segment estimates for translations from the fundamental theorem of calculus and Jensen. -/

public noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace STU
namespace SmoothTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The fundamental theorem of calculus on the segment from `x` to `x + h`. -/
theorem sub_eq_intervalIntegral_fderiv {f : E → F} (hf : ContDiff ℝ 1 f) (x h : E) :
    f (x + h) - f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h := by
  have hpath (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hcomp (t : ℝ) :
      HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (fderiv ℝ f (x + t • h) h) t :=
    (hf.differentiable (by simp) (x + t • h)).hasFDerivAt.comp_hasDerivAt t (hpath t)
  have hc : Continuous fun t : ℝ ↦ fderiv ℝ f (x + t • h) h :=
    ((hf.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hcomp t) (hc.intervalIntegrable 0 1)).symm

omit [CompleteSpace F] in
/-- Jensen's inequality on a Lebesgue interval of length one. -/
theorem norm_intervalIntegral_rpow_le {g : ℝ → F} (hg : Continuous g)
    {p : ℝ} (hp : 1 ≤ p) :
    ‖∫ t in (0 : ℝ)..1, g t‖ ^ p ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ ^ p := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hc : Continuous fun t ↦ ‖g t‖ ^ p := hg.norm.rpow_const (fun _ ↦ Or.inr hp0)
  have hj := (convexOn_rpow hp).map_set_average_le
    (μ := (volume : Measure ℝ)) (t := Ioc (0 : ℝ) 1) (f := fun t ↦ ‖g t‖)
    (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hp0)) isClosed_Ici
    (by simp) (by simp) (Filter.Eventually.of_forall fun t ↦ norm_nonneg (g t))
    (hg.norm.intervalIntegrable 0 1).1 (hc.intervalIntegrable 0 1).1
  rw [setAverage_eq, setAverage_eq,
    Real.volume_real_Ioc_of_le zero_le_one] at hj
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) zero_le_one
  calc
    ‖∫ t in (0 : ℝ)..1, g t‖ ^ p ≤ (∫ t in (0 : ℝ)..1, ‖g t‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hn hp0
    _ ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ ^ p := by
      simpa [intervalIntegral.integral_of_le zero_le_one, Function.comp_def] using hj

/-- The p-th power of an increment is controlled by the derivative energy along its segment. -/
theorem norm_sub_rpow_le_intervalIntegral_fderiv {f : E → F} (hf : ContDiff ℝ 1 f)
    {p : ℝ} (hp : 1 ≤ p) (x h : E) :
    ‖f (x + h) - f x‖ ^ p ≤
      ‖h‖ ^ p * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + t • h)‖ ^ p := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hc : Continuous fun t : ℝ ↦ fderiv ℝ f (x + t • h) :=
    (hf.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hdir : Continuous fun t : ℝ ↦ ‖fderiv ℝ f (x + t • h) h‖ ^ p :=
    (hc.clm_apply continuous_const).norm.rpow_const (fun _ ↦ Or.inr hp0)
  have hen : Continuous fun t : ℝ ↦ ‖fderiv ℝ f (x + t • h)‖ ^ p :=
    hc.norm.rpow_const (fun _ ↦ Or.inr hp0)
  calc
    ‖f (x + h) - f x‖ ^ p ≤
        ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + t • h) h‖ ^ p := by
      rw [sub_eq_intervalIntegral_fderiv hf x h]
      exact norm_intervalIntegral_rpow_le (hc.clm_apply continuous_const) hp
    _ ≤ ∫ t in (0 : ℝ)..1, ‖h‖ ^ p * ‖fderiv ℝ f (x + t • h)‖ ^ p := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (hdir.intervalIntegrable 0 1) ((hen.const_mul _).intervalIntegrable 0 1)
      intro t _
      calc
        ‖fderiv ℝ f (x + t • h) h‖ ^ p ≤ (‖fderiv ℝ f (x + t • h)‖ * ‖h‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) ((fderiv ℝ f (x + t • h)).le_opNorm h) hp0
        _ = ‖h‖ ^ p * ‖fderiv ℝ f (x + t • h)‖ ^ p := by
          rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm]
    _ = ‖h‖ ^ p * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + t • h)‖ ^ p :=
      intervalIntegral.integral_const_mul _ _

end SmoothTranslation
end STU
