module

public import ASU.Frozen.Test
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! # ASU. First variation for the replacement equation -/

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)} {φ : E n → ℝ}

/-- A compactly supported smooth test belongs to every Lᵖ space on the region. -/
public theorem test.memLp (hφ : test U φ) (r : ℝ≥0∞) :
    MemLp φ r (volume.restrict U) :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1

/-- The same integrability holds for the gradient of a smooth test. -/
public theorem test.memLp_gradient (hφ : test U φ) (r : ℝ≥0∞) :
    MemLp (gradient φ) r (volume.restrict U) := by
  let L := (toDual ℝ (E n)).symm
  have hc : Continuous (L ∘ fderiv ℝ φ) := L.continuous.comp (hφ.1.continuous_fderiv (by simp))
  exact hc.memLp_of_hasCompactSupport ((hφ.2.1.fderiv ℝ).comp_left (map_zero L))

/-- The derivative formula for a line variation also applies at a zero of the field. -/
private theorem euler_line_deriv (hp : 1 < p) (u v : E n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖u + s • v‖ ^ p)
      (p * (‖u + t • v‖ ^ (p - 2) * ⟪u + t • v, v⟫)) t := by
  have hd : HasDerivAt (fun s : ℝ => u + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add u
  rw [← mul_assoc]
  exact (hasFDerivAt_norm_rpow _ hp).comp_hasDerivAt t hd

/-- An integrable majorant after substituting Lᵖ fields for the two vectors. -/
private theorem euler_line_bound (hp : 1 < p) (u v : E n) {t : ℝ} (ht : |t| ≤ 1) :
    ‖p * (‖u + t • v‖ ^ (p - 2) * ⟪u + t • v, v⟫)‖ ≤ p * (‖u‖ + ‖v‖) ^ p := by
  have hp₀ := zero_lt_one.trans hp
  have hsum := add_nonneg (norm_nonneg u) (norm_nonneg v)
  have hnorm : ‖u + t • v‖ ≤ ‖u‖ + ‖v‖ := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg v) ht
  calc
    _ = ‖fderiv ℝ (fun z : E n => ‖z‖ ^ p) (u + t • v) v‖ := by
      rw [fderiv_norm_rpow _ hp, ← mul_assoc]
      rfl
    _ ≤ ‖fderiv ℝ (fun z : E n => ‖z‖ ^ p) (u + t • v)‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ p * (‖u‖ + ‖v‖) ^ (p - 1) * (‖u‖ + ‖v‖) := by
      rw [norm_fderiv_norm_id_rpow _ hp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hnorm (sub_nonneg.mpr hp.le)) hp₀.le)
        (le_add_of_nonneg_left (norm_nonneg u)) (norm_nonneg v)
        (mul_nonneg hp₀.le (Real.rpow_nonneg hsum _))
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add_one' hsum (by rw [sub_add_cancel]; exact hp₀.ne'),
        sub_add_cancel]

/-- Differentiate the integral in an Lᵖ direction at the origin of the variation. -/
private theorem euler_integral_deriv {μ : Measure (E n)} {F V : E n → E n}
    (hp : 1 < p) (hF : MemLp F (ENNReal.ofReal p) μ) (hV : MemLp V (ENNReal.ofReal p) μ) :
    HasDerivAt (fun t : ℝ => ∫ x, ‖F x + t • V x‖ ^ p ∂μ)
      (p * ∫ x, ‖F x‖ ^ (p - 2) * ⟪F x, V x⟫ ∂μ) 0 := by
  let f := fun (t : ℝ) x => ‖F x + t • V x‖ ^ p
  let g := fun (t : ℝ) x => p * (‖F x + t • V x‖ ^ (p - 2) * ⟪F x + t • V x, V x⟫)
  let B := fun x => p * (‖F x‖ + ‖V x‖) ^ p
  have hp₀ := zero_lt_one.trans hp
  have he := ENNReal.ofReal_ne_zero_iff.mpr hp₀
  have hm (t) : AEStronglyMeasurable (f t) μ :=
    ((hF.aestronglyMeasurable.add (hV.aestronglyMeasurable.const_smul t)).norm.aemeasurable
      |>.pow_const p).aestronglyMeasurable
  have hi : Integrable (f 0) μ := by
    simpa only [f, zero_smul, add_zero, ENNReal.toReal_ofReal hp₀.le] using
      hF.integrable_norm_rpow he ENNReal.ofReal_ne_top
  have hg : AEStronglyMeasurable (g 0) μ := by
    simp only [g, zero_smul, add_zero]
    exact ((hF.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable.mul
      (hF.aestronglyMeasurable.inner hV.aestronglyMeasurable)).const_mul p
  have hB : Integrable B μ := by
    have hi' := (hF.norm.add hV.norm).integrable_norm_rpow he ENNReal.ofReal_ne_top
    simpa only [B, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg
      (norm_nonneg _) (norm_nonneg _)), ENNReal.toReal_ofReal hp₀.le] using hi'.const_mul p
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) (.of_forall hm) hi hg
    (.of_forall fun x t ht => euler_line_bound hp (F x) (V x) (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact ht.le))
    hB (.of_forall fun x t _ => euler_line_deriv hp (F x) (V x) t)).2
  simpa only [f, g, zero_smul, add_zero, integral_const_mul] using hderiv

/-- An energy minimum along smooth variations yields the weak
equation, with any constant shift already included in the field `F`. -/
public theorem euler_variation {F : E n → E n} (hp : 2 ≤ p)
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict U)) (hφ : test U φ)
    (hmin : ∀ t : ℝ, (∫ x in U, ‖F x‖ ^ p) ≤ ∫ x in U, ‖F x + t • gradient φ x‖ ^ p) :
    (∫ x in U, ‖F x‖ ^ (p - 2) * ⟪F x, gradient φ x⟫) = 0 := by
  have hlocal : IsLocalMin (fun t : ℝ => ∫ x in U, ‖F x + t • gradient φ x‖ ^ p) 0 := by
    apply Eventually.of_forall
    intro t
    simpa only [zero_smul, add_zero] using hmin t
  have hzero := hlocal.hasDerivAt_eq_zero
    (euler_integral_deriv (one_lt_two.trans_le hp) hF (hφ.memLp_gradient _))
  exact (mul_eq_zero.mp hzero).resolve_left (zero_lt_two.trans_le hp).ne'

end ASU
