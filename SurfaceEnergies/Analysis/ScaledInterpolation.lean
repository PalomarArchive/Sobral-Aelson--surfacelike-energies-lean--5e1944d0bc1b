module

public import SurfaceEnergies.Analysis.KernelHarnack
public import SurfaceEnergies.Analysis.SubsolutionMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local interpolation against a harmonic comparison

Averaging on a ball of radius ε^(1/(n+1))/16 balances the half-Hölder
variation of the data and the scaled L² error. The harmonic part is
reproduced exactly by the kernel.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {f g η : Point n → ℝ} {A C ε t : ℝ}

private theorem interpolation_scale (n : ℕ+) (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let s := ε ^ (1 / (2 * (n : ℝ) + 2))
    let t := (s / 4) ^ 2
    0 < t ∧ t ≤ 1/16 ∧ Real.sqrt t = s / 4 ∧
      ((t ^ n.val)⁻¹) ^ (1/2 : ℝ) * Real.sqrt (C * ε) =
        4 ^ n.val * Real.sqrt C * s := by
  intro s t
  have hs : 0 < s := Real.rpow_pos_of_pos hε _
  have hs' : s ≤ 1 := Real.rpow_le_one hε.le hε' (by positivity)
  have he : (s ^ (n.val + 1)) ^ 2 = ε := by
    rw [← pow_mul]
    unfold s
    rw [← Real.rpow_mul_natCast hε.le]
    have hp : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    rw [show (1 / (2 * (n : ℝ) + 2)) * (((n.val + 1) * 2 : ℕ) : ℝ) = 1 by
          push_cast
          field_simp,
        Real.rpow_one]
  refine ⟨by unfold t; positivity, ?_, Real.sqrt_sq (by positivity), ?_⟩
  · unfold t
    nlinarith only [hs, hs', mul_nonneg hs.le (sub_nonneg.mpr hs')]
  have hsqrt : Real.sqrt ε = s ^ (n.val + 1) :=
    (congrArg Real.sqrt he.symm).trans (Real.sqrt_sq (by positivity))
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_mul hC.le, hsqrt,
    show t ^ n.val = ((s / 4) ^ n.val) ^ 2 by rw [← pow_mul, mul_comm (2 : ℕ), pow_mul],
    Real.sqrt_sq (by positivity), div_pow, pow_succ]
  field_simp

private theorem interpolation_scaled_error (hη : Continuous η)
    (hsη : tsupport η ⊆ closedBall 0 1) (hn : ∀ y, 0 ≤ η y)
    (ht : 0 < t) (hsub : closedBall x t ⊆ ball 0 (1/2))
    (hL : eLpNorm (fun y => f y - g y) 2 (volume.restrict (ball 0 (1/2))) ≤
      ENNReal.ofReal (Real.sqrt (C * ε))) :
    let B := closedBall (0 : Point n) 1
    let D := (∫ y in B, η y ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    (∫ y in B, η y * |f (x + t • y) - g (x + t • y)|) ≤
      D * (((t ^ n.val)⁻¹) ^ (1 / 2 : ℝ) * Real.sqrt (C * ε)) := by
  intro B D
  have hD : 0 ≤ D := Real.rpow_nonneg
    (integral_nonneg (fun y => Real.rpow_nonneg (hn y) _)) _
  let w := fun y => f y - g y
  have hw : eLpNorm w 2 (volume.restrict (closedBall x t)) ≤ ENNReal.ofReal (Real.sqrt (C * ε)) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsub)).trans hL
  have hw' : MemLp w 2 (volume.restrict (closedBall x t)) :=
    memLp_iff.mpr (hw.trans_lt ENNReal.ofReal_lt_top)
  have hnw : eLpNorm (fun y => |f y - g y|) 2 (volume.restrict (closedBall x t)) ≤
      ENNReal.ofReal (Real.sqrt (C * ε)) := by
    simpa only [Real.norm_eq_abs, w] using
      (eLpNorm_norm w hw'.aestronglyMeasurable).trans_le hw
  have hi : MemLp η (ENNReal.ofReal 2) (volume.restrict B) :=
    hη.memLp_of_hasCompactSupport
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsη)
  obtain ⟨hiw, hwc⟩ := scaled_L2_le ht (Real.sqrt_nonneg _) hnw
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (show 0 ≤ᵐ[volume.restrict B] η from .of_forall hn) (.of_forall fun y => abs_nonneg _) hi hiw
  exact hcs.trans (mul_le_mul_of_nonneg_left hwc hD)

private theorem interpolation_local_error (hη : Continuous η) (hn : ∀ y, 0 ≤ η y)
    (hf : ContinuousOn f (ball 0 (1/3))) (hg : ContinuousOn g (ball 0 (1/2)))
    (hA : 0 < A)
    (hmod : ∀ z ∈ ball 0 (1/3), ∀ w ∈ ball 0 (1/3),
      |f z - f w| ≤ A * Real.sqrt (dist z w))
    (ht : 0 < t) (hsub : closedBall x t ⊆ ball 0 (1/3))
    (heq : (∫ y in closedBall (0 : Point n) 1, η y) * g x =
      ∫ y in closedBall (0 : Point n) 1, η y * g (x + t • y)) :
    let B := closedBall (0 : Point n) 1
    let m := ∫ y in B, η y
    m * |f x - g x| ≤ m * (A * Real.sqrt t) +
      ∫ y in B, η y * |f (x + t • y) - g (x + t • y)| := by
  intro B m
  let F := fun y => x + t • y
  have hB : IsCompact B := isCompact_closedBall _ _
  have hm : 0 ≤ m := integral_nonneg hn
  have hc : Continuous F := by unfold F; fun_prop
  have hF : MapsTo F B (closedBall x t) := by
    intro y hy
    rw [← image_closedBall_scale x ht]
    exact ⟨y, hy, rfl⟩
  have hFf : ContinuousOn (fun y => f (F y)) B :=
    hf.comp hc.continuousOn (fun _ hy => hsub (hF hy))
  have hFg : ContinuousOn (fun y => g (F y)) B :=
    (hg.mono (ball_subset_ball (by norm_num : (1 : ℝ)/3 ≤ 1/2))).comp hc.continuousOn
      (fun _ hy => hsub (hF hy))
  have hi (v : ℝ) : IntegrableOn (fun y => η y * v) B :=
    (hη.mul continuous_const).continuousOn.integrableOn_compact hB
  have hig : IntegrableOn (fun y => η y * g (F y)) B :=
    (hη.continuousOn.mul hFg).integrableOn_compact hB
  have hie : IntegrableOn (fun y => η y * |f (F y) - g (F y)|) B :=
    (hη.continuousOn.mul (hFf.sub hFg).abs).integrableOn_compact hB
  change m * g x = ∫ y in B, η y * g (F y) at heq
  change m * |f x - g x| ≤ m * (A * Real.sqrt t) + ∫ y in B, η y * |f (F y) - g (F y)|
  rw [← abs_of_nonneg hm, ← abs_mul, mul_sub, heq, abs_of_nonneg hm]
  unfold m
  rw [← integral_mul_const, ← integral_mul_const, ← integral_sub (hi _) hig,
    ← integral_add (hi _) hie]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
    ((hi _).sub hig).abs ((hi _).add hie) measurableSet_closedBall ?_)
  intro y hy
  rw [← mul_sub, abs_mul, abs_of_nonneg (hn y), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hn y)
  have hd : dist x (F y) ≤ t := by rw [dist_comm]; exact mem_closedBall.mp (hF hy)
  have hv := hmod x (hsub (mem_closedBall_self ht.le)) _ (hsub (hF hy))
  exact (abs_sub_le _ (f (F y)) _).trans (add_le_add_left
    (hv.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) hA.le)) _)

/-- A half-Hölder function close in L² to a harmonic function is uniformly
close on the inner ball. The constant is independent of ε and both inputs. -/
public theorem exists_scaled_interpolation (n : ℕ+) {C A : ℝ} (hC : 0 < C) (hA : 0 < A) :
    ∃ L : ℝ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (f g : Point n → ℝ),
      ContinuousOn f (ball 0 (1/3)) →
      (∀ x ∈ ball 0 (1/3), ∀ y ∈ ball 0 (1/3),
        |f x - f y| ≤ A * Real.sqrt (dist x y)) →
      ContinuousOn g (ball 0 (1/2)) →
      (∀ φ, is_test (ball 0 (1/2)) φ → (∫ y in ball (0 : Point n) (1/2),
        g y * ∑ i : Fin n, gradient (fun t => gradient φ t i) y i) = 0) →
      eLpNorm (fun x => f x - g x) 2 (volume.restrict (ball 0 (1/2))) ≤
        ENNReal.ofReal (Real.sqrt (C * ε)) →
      ∀ x ∈ ball 0 (1/4), |f x - g x| ≤ L * ε ^ (1 / (2 * (n : ℝ) + 2)) := by
  obtain ⟨η, ψ, hη, hψ, hsη, hsψ, hn, _, hp, he⟩ := exists_radial_kernel_pair n
  let B := closedBall (0 : Point n) 1
  let m := ∫ y in B, η y
  let D := (∫ y in B, η y ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hm : 0 < m := kernel_mass_pos hη.continuous hsη hn hp
  have hD : 0 ≤ D := Real.rpow_nonneg
    (integral_nonneg (fun y => Real.rpow_nonneg (hn y) _)) _
  let L := (m * (A / 4) + D * (4 ^ n.val * Real.sqrt C)) / m
  refine ⟨L, by unfold L; positivity, ?_⟩
  intro ε hε hε' f g hf hmod hg hhar hL x hx
  let s := ε ^ (1 / (2 * (n : ℝ) + 2))
  let t := (s / 4) ^ 2
  obtain ⟨ht, hsmall, hs, htC⟩ := interpolation_scale n hC hε hε'
  have hsub : closedBall x t ⊆ ball 0 (1/3) := by
    intro z hz
    apply mem_ball.mpr
    have ht' : t ≤ 1/16 := hsmall
    linarith only [mem_closedBall.mp hz, ht', mem_ball.mp hx, dist_triangle z x 0]
  have hsub' : closedBall x t ⊆ ball 0 (1/2) :=
    hsub.trans (ball_subset_ball (by norm_num))
  have heq := harmonic_kernel_average hη hψ hsη hsψ he hg hhar ht hsub'
  have herr := interpolation_local_error hη.continuous hn hf hg hA hmod ht hsub heq
  have hw := interpolation_scaled_error hη.continuous hsη hn ht hsub' hL
  apply le_of_mul_le_mul_left _ hm
  refine herr.trans ((add_le_add le_rfl hw).trans_eq ?_)
  change m * (A * Real.sqrt t) + D *
    (((t ^ n.val)⁻¹) ^ (1/2 : ℝ) * Real.sqrt (C * ε)) = m * (L * s)
  change Real.sqrt t = s / 4 at hs
  change ((t ^ n.val)⁻¹) ^ (1/2 : ℝ) * Real.sqrt (C * ε) = 4 ^ n.val * Real.sqrt C * s at htC
  rw [hs, htC]
  unfold L
  field_simp

end SurfaceEnergies
