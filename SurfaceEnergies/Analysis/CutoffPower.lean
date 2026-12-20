module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth cutoffs for powers of the distance

The cutoff is zero below ε and agrees with the power above 2ε. The derivative
bound uses the true distance d, allowing the input t to underestimate d by ε.
-/

open Real Set Filter
open scoped ContDiff Topology
namespace SurfaceEnergies

variable {α ε t d : ℝ}

/-- On the transition interval the denominators t and ε control d by fixed factors. -/
private theorem rpow_div_le_mul_rpow_sub_one {c z : ℝ} (hα : 0 < α) (ht : 0 < t)
    (htd : t ≤ d) (hz : 0 < z) (hdz : d ≤ c * z) :
    t ^ α / z ≤ c * d ^ (α - 1) := by
  have hd := ht.trans_le htd
  rw [Real.rpow_sub_one hd.ne', ← mul_div_assoc, div_le_div_iff₀ hz hd]
  calc
    _ ≤ d ^ α * (c * z) :=
      mul_le_mul (Real.rpow_le_rpow ht.le htd hα.le) hdz hd.le (Real.rpow_nonneg hd.le _)
    _ = _ := by ring

private theorem cutoff_power_deriv (ht : 0 < t) (ε α : ℝ) :
    deriv (fun x : ℝ => smoothTransition ((x - ε) / ε) * x ^ α) t =
      deriv smoothTransition ((t - ε) / ε) * (1 / ε) * t ^ α +
        smoothTransition ((t - ε) / ε) * (α * t ^ (α - 1)) := by
  have hθ : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have hin := ((hasDerivAt_id' t).sub_const ε).div_const ε
  have hout := (hθ.differentiable one_ne_zero ((t - ε) / ε)).hasDerivAt
  have hpow := Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')
  exact ((hout.comp t hin).mul hpow).deriv

/-- A common constant controls all cutoff scales and all distances d with t ≤ d ≤ t + ε. -/
public theorem exists_cutoff_power {α : ℝ} (hα : 0 < α) (ha : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ t, t ≤ ε → f t = 0) ∧
      (∀ t, 2 * ε < t → f t = t ^ α ∧ deriv f t = α * t ^ (α - 1)) ∧
      (∀ t : ℝ, ∀ d : ℝ, 0 < d → t ≤ d → d ≤ t + ε →
        |f t| ≤ d ^ α ∧ |deriv f t| ≤ C * d ^ (α - 1)) := by
  have hθ : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hθ.continuous_deriv_one.continuousOn
  have hM0 := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hC : 0 < M * 3 + 2 := by linarith only [hM0]
  refine ⟨M * 3 + 2, hC, ?_⟩
  intro ε hε
  let f := fun x : ℝ => smoothTransition ((x - ε) / ε) * x ^ α
  have hzero : ∀ x, x ≤ ε → f x = 0 := by
    intro x hx
    dsimp only [f]
    rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le), zero_mul]
  have hleft : ∀ x, x < ε → f =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact hzero y (mem_Iio.mp hy).le
  have hright : ∀ x, 2 * ε < x → f =ᶠ[𝓝 x] fun y => y ^ α := by
    intro x hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have h := mem_Ioi.mp hy
    dsimp only [f]
    rw [smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith only [h])), one_mul]
  refine ⟨f, ?_, hzero, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x ε with hx | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (hleft x hx)
    · have hcut : ContDiff ℝ ∞ (fun y : ℝ => smoothTransition ((y - ε) / ε)) :=
        smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)
      exact hcut.contDiffAt.mul (Real.contDiffAt_rpow_const_of_ne (hε.trans_le hx).ne')
  · intro t ht
    exact ⟨(hright t ht).eq_of_nhds,
      (hright t ht).deriv_eq.trans (Real.deriv_rpow_const t α)⟩
  intro t d hd htd hd'
  rcases lt_or_ge t ε with ht | ht
  · rw [hzero t ht.le, (hleft t ht).deriv_eq, deriv_const, abs_zero]
    exact ⟨Real.rpow_nonneg hd.le _, mul_nonneg hC.le (Real.rpow_nonneg hd.le _)⟩
  have ht0 := hε.trans_le ht
  have htα := Real.rpow_nonneg ht0.le α
  have hbase : 0 ≤ α * t ^ (α - 1) := mul_nonneg hα.le (Real.rpow_nonneg ht0.le _)
  have hbase' : α * t ^ (α - 1) ≤ 2 * d ^ (α - 1) := by
    refine (mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) ha).trans ?_
    rw [Real.rpow_sub_one ht0.ne']
    exact rpow_div_le_mul_rpow_sub_one hα ht0 htd ht0 (by linarith only [ht, hd'])
  constructor
  · dsimp only [f]
    rw [abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) htα)]
    exact (mul_le_of_le_one_left htα (smoothTransition.le_one _)).trans
      (Real.rpow_le_rpow ht0.le htd hα.le)
  rcases lt_or_ge (2 * ε) t with hlarge | hsmall
  · rw [(hright t hlarge).deriv_eq, Real.deriv_rpow_const, abs_of_nonneg hbase]
    exact hbase'.trans (mul_le_mul_of_nonneg_right (by linarith only [hM0])
      (Real.rpow_nonneg hd.le _))
  have hu : (t - ε) / ε ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht) hε.le, (div_le_one hε).mpr (by linarith only [hsmall])⟩
  have hder : |deriv smoothTransition ((t - ε) / ε)| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM _ hu
  have heps := rpow_div_le_mul_rpow_sub_one hα ht0 htd hε
    (c := 3) (by linarith only [hsmall, hd'])
  dsimp only [f]
  rw [cutoff_power_deriv ht0, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hε), abs_of_nonneg htα,
      mul_assoc, one_div, ← div_eq_inv_mul, mul_assoc]
    exact mul_le_mul hder heps (div_nonneg htα hε.le) hM0
  · rw [abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) hbase)]
    exact (mul_le_of_le_one_left hbase (smoothTransition.le_one _)).trans hbase'

end SurfaceEnergies
