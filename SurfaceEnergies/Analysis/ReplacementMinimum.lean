module

public import SurfaceEnergies.Frozen.IsReplacementIffEqHarmonicReplacement
import SurfaceEnergies.Analysis.PoincareBall
import SurfaceEnergies.Analysis.ReplacementEnergy
import SurfaceEnergies.Analysis.Energy
import ASU.Analysis.SmoothTrace
import ASU.Analysis.SobolevLocality
import ASU.Analysis.WeakTestExtension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Weak minimum principle on balls

Adapted from ASU.Analysis.SmoothBarriers and WeightedZero at 93fbea6d.
At exponent two the flux is just the gradient. The ball estimate works also on intervals.
-/

open MeasureTheory Filter Set Real Metric
open scoped ContDiff ENNReal RealInnerProductSpace
namespace SurfaceEnergies

private theorem transition_deriv_zero {t : ℝ} (ht : t ≤ 0) :
    deriv smoothTransition t = 0 := by
  have hm : IsLocalMin smoothTransition t := Eventually.of_forall fun s =>
    (smoothTransition.zero_of_nonpos ht).trans_le (smoothTransition.nonneg s)
  exact hm.deriv_eq_zero

/-- The transition derivative vanishes off [0,1] and is bounded on that interval. -/
private theorem transition_deriv_bound : ∃ C : ℝ, ∀ t, |deriv smoothTransition t| ≤ C := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 0, fun t => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [transition_deriv_zero ht, abs_zero]
    exact le_max_right _ _
  rcases le_total t 1 with ht' | ht'
  · rw [← Real.norm_eq_abs]
    exact (hC t ⟨ht, ht'⟩).trans (le_max_left _ _)
  · have hm : IsLocalMax smoothTransition t := Eventually.of_forall fun s =>
      (smoothTransition.le_one s).trans_eq (smoothTransition.one_of_one_le ht').symm
    rw [hm.deriv_eq_zero, abs_zero]
    exact le_max_right _ _

private theorem lower_transition_deriv (a t : ℝ) :
    deriv (fun y => -smoothTransition (a - y)) t = deriv smoothTransition (a - t) := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hd := (hs.differentiable (by simp) (a - t)).hasDerivAt
  simpa only [Function.comp_def, Pi.neg_def, mul_neg_one, neg_neg] using
    (hd.comp t ((hasDerivAt_id' t).const_sub a)).neg.deriv

variable {n : ℕ+} {z : Point n} {R : ℝ} {u h : H1 (ball z R)}

private theorem weighted_test_zero (hr : is_replacement u h) (hR : 0 < R)
    {w a : Point n → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hw : ASU.wp_zero 2 (ball z R) w (fun x => a x • h.val.2 x)) :
    w =ᵐ[volume.restrict (ball z R)] 0 := by
  have ht := ((is_replacement_iff_asu u h).mp hr).test_zero measure_ball_lt_top.ne hw
  simp only [add_zero, sub_self, Real.rpow_zero, one_mul,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at ht
  have he := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (ha x) (sq_nonneg _)) ht.1).mp ht.2
  have hz : (fun x => a x • h.val.2 x) =ᵐ[volume.restrict (ball z R)] 0 := by
    filter_upwards [he] with x hx
    rcases mul_eq_zero.mp hx with h₀ | h₀
    · rw [h₀, zero_smul]
      rfl
    · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h₀), smul_zero]
      rfl
  have hle := wp_zero_poincare_ball hR hw
  rw [(eLpNorm_eq_zero_iff two_ne_zero).mpr hz, mul_zero] at hle
  exact (eLpNorm_eq_zero_iff two_ne_zero).mp (le_antisymm hle bot_le)

private theorem smooth_lower_test (hr : is_replacement u h) (hR : 0 < R)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) (hd : ∀ t, 0 ≤ deriv Φ t)
    {C : ℝ} (hb : ∀ t, |deriv Φ t| ≤ C)
    (hz : ∀ᵐ x ∂volume.restrict (ball z R), Φ (u.val.1 x) = 0 ∧ deriv Φ (u.val.1 x) = 0) :
    (Φ ∘ h.val.1) =ᵐ[volume.restrict (ball z R)] 0 := by
  have hw := ASU.wp_zero.smooth_comp_sub h.wp u.wp
    ((is_replacement_iff_wp_zero u h).mp hr).2 measure_ball_lt_top hΦ hb
  have hf : Φ ∘ h.val.1 - Φ ∘ u.val.1 =ᵐ[volume.restrict (ball z R)] Φ ∘ h.val.1 := by
    filter_upwards [hz] with x hx
    simp only [Pi.sub_apply, Function.comp_apply, hx.1, sub_zero]
  have hg : ((fun x => deriv Φ (h.val.1 x) • h.val.2 x) -
      (fun x => deriv Φ (u.val.1 x) • u.val.2 x)) =ᵐ[volume.restrict (ball z R)]
        fun x => deriv Φ (h.val.1 x) • h.val.2 x := by
    filter_upwards [hz] with x hx
    simp only [Pi.sub_apply, hx.2, zero_smul, sub_zero]
  have ht := ((zero_trace_iff_wp_zero hw.1).mpr hw).congr hf
  exact weighted_test_zero hr hR (fun x => hd (h.val.1 x))
    ((zero_trace_iff_wp_zero (hw.1.congr hf hg)).mp ht)

/-- Any a.e. lower bound on the datum passes to its harmonic replacement. -/
public theorem is_replacement.lower_bound (hr : is_replacement u h) (hR : 0 < R)
    {a : ℝ} (ha : ∀ᵐ x ∂volume.restrict (ball z R), a ≤ u.val.1 x) :
    ∀ᵐ x ∂volume.restrict (ball z R), a ≤ h.val.1 x := by
  obtain ⟨C, hC⟩ := transition_deriv_bound
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hl := smooth_lower_test hr hR (fun t => -smoothTransition (a - t))
    (hs.comp (contDiff_const.sub contDiff_id)).neg
    (fun t => by rw [lower_transition_deriv]; exact smoothTransition.monotone.deriv_nonneg)
    (C := C) (fun t => by rw [lower_transition_deriv]; exact hC _)
    (ha.mono fun x hx => by
      rw [lower_transition_deriv, smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), neg_zero]
      exact ⟨rfl, transition_deriv_zero (sub_nonpos.mpr hx)⟩)
  exact hl.mono fun x hx => sub_nonpos.mp (smoothTransition.zero_iff_nonpos.mp (neg_eq_zero.mp hx))

/-- In particular the named replacement of a nonnegative datum is nonnegative. -/
public theorem harmonicReplacement_nonneg (hR : 0 < R)
    (hu : ∀ᵐ x ∂volume.restrict (ball z R), 0 ≤ u.val.1 x) :
    ∀ᵐ x ∂volume.restrict (ball z R), 0 ≤ (harmonicReplacement z R hR u).val.1 x := by
  have hr := (is_replacement_iff_eq_harmonicReplacement n z R hR u _).mpr rfl
  exact hr.lower_bound hR hu

end SurfaceEnergies
