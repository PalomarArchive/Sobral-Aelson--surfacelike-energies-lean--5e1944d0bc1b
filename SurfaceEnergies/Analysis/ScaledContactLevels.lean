module

public import SurfaceEnergies.Analysis.ExcessCutoff
import ASU.Analysis.WeakGradientUniqueness
import ASU.Analysis.SobolevAffine
import ASU.Analysis.SobolevLinear

/-! # Contact sets for weakly differentiable functions

On a fixed level set, the weak gradient vanishes almost everywhere.
Applying this twice gives vanishing of weak second derivatives on that set.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {D : Set (Point n)} {f : Point n → ℝ} {G : Point n → Point n}
  {H : Fin n → Point n → Point n}

private theorem wp_zero_level (hw : ASU.wp 2 D f G) :
    ∀ᵐ x ∂volume.restrict D, f x = 0 → G x = 0 := by
  have hp := wp_loc_positive_part hw.to_wp_loc (k := 0) le_rfl
  have hm := wp_loc_positive_part (hw.const_smul (-1)).to_wp_loc (k := 0) le_rfl
  apply ASU.ae_of_forall_interior_region hw.2.1
  intro U hU
  have ht := (hp.2.2 U hU).sub (hm.2.2 U hU)
  have he := (hw.restrict hU.1 hU.subset).unique_ae ht (by
    refine .of_forall fun x => ?_
    simp only [sub_zero, neg_one_mul]
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg])
  filter_upwards [he] with x hx h0
  simpa only [h0, mul_zero, lt_self_iff_false, ite_false, sub_self] using hx

/-- Weak gradients vanish almost everywhere on each fixed level set. -/
public theorem wp_level_gradient (hw : ASU.wp 2 D f G) (k : ℝ) :
    ∀ᵐ x ∂volume.restrict D, f x = k → G x = 0 := by
  apply ASU.ae_of_forall_interior_region hw.2.1
  intro U hU
  have hc := ASU.wp_affine hw.1 hU.1 (hU.2.1.isBounded.subset subset_closure) k 0
  have ht : ASU.wp 2 U (fun x => f x - k) G := by
    simpa only [inner_zero_left, add_zero, sub_zero] using
      (hw.restrict hU.1 hU.subset).sub hc
  filter_upwards [wp_zero_level ht] with x hx hk
  exact hx (sub_eq_zero.mpr hk)

/-- The weak second derivatives also vanish almost everywhere on the same level. -/
public theorem wp_level_second_derivatives (hw : ASU.wp 2 D f G)
    (hH : ∀ i, ASU.wp 2 D (fun x => G x i) (H i)) (k : ℝ) :
    ∀ᵐ x ∂volume.restrict D, f x = k → ∀ i, H i x = 0 := by
  filter_upwards [wp_level_gradient hw k, ae_all_iff.mpr (fun i => wp_zero_level (hH i))]
    with x hg h2 hk i
  exact h2 i (by rw [hg hk]; rfl)

end SurfaceEnergies
