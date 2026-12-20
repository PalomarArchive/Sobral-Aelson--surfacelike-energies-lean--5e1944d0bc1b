module

public import ASU.Frozen.E
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.Convex

/-! # Uniform convexity of the gradient power -/

public section
open Set
open scoped RealInnerProductSpace

namespace ASU

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℝ}

/-- The midpoint form of Clarkson's inequality for powers at least two. -/
theorem power_midpoint (hp : 2 ≤ p) (x y : V) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ^ p + ‖(1 / 2 : ℝ) • (x - y)‖ ^ p ≤
      (‖x‖ ^ p + ‖y‖ ^ p) / 2 := by
  have hp' : 1 ≤ p / 2 := (le_div_iff₀ zero_lt_two).2 (by rwa [one_mul])
  have hpow (z : V) : (‖z‖ ^ 2) ^ (p / 2) = ‖z‖ ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ two_ne_zero]
  have hpar : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 + ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    rw [norm_smul_of_nonneg one_half_pos.le, norm_smul_of_nonneg one_half_pos.le,
      mul_pow, mul_pow, ← mul_add, parallelogram_law_with_norm ℝ x y]
    ring
  rw [← hpow, ← hpow]
  refine (Real.add_rpow_le_rpow_add (sq_nonneg _) (sq_nonneg _) hp').trans ?_
  rw [hpar]
  have hc := (convexOn_rpow hp').2 (mem_Ici.mpr (sq_nonneg ‖x‖))
    (mem_Ici.mpr (sq_nonneg ‖y‖)) one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [smul_eq_mul, hpow] at hc
  exact hc.trans_eq (by ring)

/-- The supporting plane at y, obtained by differentiating along the segment to x. -/
theorem power_tangent (hp : 2 ≤ p) (x y : V) :
    p * (‖y‖ ^ (p - 2) * ⟪y, x - y⟫) ≤ ‖x‖ ^ p - ‖y‖ ^ p := by
  have hp' := one_lt_two.trans_le hp
  have hc : ConvexOn ℝ univ (fun z : V => ‖z‖ ^ p) := by
    refine ⟨convex_univ, ?_⟩
    intro a ha b hb t s ht hs hts
    exact (Real.rpow_le_rpow (norm_nonneg _) (convexOn_univ_norm.2 ha hb ht hs hts)
      (zero_le_one.trans hp'.le)).trans
        ((convexOn_rpow hp'.le).2 (norm_nonneg a) (norm_nonneg b) ht hs hts)
  have hl : HasDerivAt (AffineMap.lineMap y x) (x - y) (0 : ℝ) := AffineMap.hasDerivAt_lineMap
  have hd := (hasFDerivAt_norm_rpow y hp').comp_hasDerivAt_of_eq 0 hl
    (AffineMap.lineMap_apply_zero y x).symm
  have hs := (hc.comp_affineMap (AffineMap.lineMap y x : ℝ →ᵃ[ℝ] V)).le_slope_of_hasDerivAt
    (mem_univ _) (mem_univ _) zero_lt_one hd
  simpa only [smul_apply, smul_eq_mul, innerSL_apply_apply, mul_assoc,
    slope_def_field, Function.comp_apply, AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero, sub_zero, div_one] using hs

/-- A quantitative supporting-plane inequality with a coefficient uniform in the shift. -/
theorem power_gap (hp : 2 ≤ p) (x y : V) :
    (2 : ℝ) ^ (1 - p) * ‖x - y‖ ^ p ≤
      ‖x‖ ^ p - ‖y‖ ^ p - p * (‖y‖ ^ (p - 2) * ⟪y, x - y⟫) := by
  have hm : (1 / 2 : ℝ) • (x + y) - y = (1 / 2 : ℝ) • (x - y) := by
    simpa only [midpoint_eq_smul_add, invOf_eq_inv, one_div] using midpoint_sub_right (R := ℝ) x y
  have ht := power_tangent hp ((1 / 2 : ℝ) • (x + y)) y
  rw [hm, real_inner_smul_right] at ht
  have hcoef : (2 : ℝ) ^ (1 - p) * ‖x - y‖ ^ p = 2 * ‖(1 / 2 : ℝ) • (x - y)‖ ^ p := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one, norm_smul_of_nonneg one_half_pos.le,
      Real.mul_rpow one_half_pos.le (norm_nonneg _), Real.div_rpow zero_le_one zero_le_two,
      Real.one_rpow]
    ring
  rw [hcoef]
  linarith only [power_midpoint hp x y, ht]

end ASU
