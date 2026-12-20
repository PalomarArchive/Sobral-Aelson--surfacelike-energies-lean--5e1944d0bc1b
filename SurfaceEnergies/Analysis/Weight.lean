module

public import SurfaceEnergies.Analysis.WeightMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-! # Radial weight integrals

Change variables by the increasing map u ↦ u^(1/α)/s. The formula includes
the endpoint s = 1, needed for the comparison on a full ball.
-/

open MeasureTheory Set
namespace SurfaceEnergies

variable {σ : ℝ → ℝ} {p s α b : ℝ}

/-- The exact unweighted integral obtained by power substitution. -/
public theorem has_bracket.integral_comp_rpow (hb : has_bracket σ (1 / α) (s ^ α) b)
    (hα : 0 < α) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => σ (s ^ α * t ^ α)) (Ioo 0 1) ∧
    (∫ t in Ioo (0 : ℝ) 1, σ (s ^ α * t ^ α)) = 1 / α * s⁻¹ * b := by
  let q := 1 / α
  let F := fun t : ℝ => t ^ q / s
  let D := fun t : ℝ => q * t ^ (q - 1) / s
  let G := fun t : ℝ => σ (s ^ α * t ^ α)
  have hq : 0 < q := one_div_pos.mpr hα
  have h0 : F 0 = 0 := by
    dsimp only [F]
    rw [Real.zero_rpow hq.ne', zero_div]
  have h1 : F (s ^ α) = 1 := by
    dsimp only [F, q]
    rw [one_div, Real.rpow_rpow_inv hs.le hα.ne', div_self hs.ne']
  have hc : ContinuousOn F (uIcc 0 (s ^ α)) :=
    ((Real.continuous_rpow_const hq.le).div_const s).continuousOn
  have hd : ∀ t ∈ Ioo (min 0 (s ^ α)) (max 0 (s ^ α)), HasDerivAt F (D t) t := by
    rw [min_eq_left hb.1.le, max_eq_right hb.1.le]
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).div_const s
  have hn : ∀ t ∈ Ioo (min 0 (s ^ α)) (max 0 (s ^ α)), 0 ≤ D t := by
    rw [min_eq_left hb.1.le, max_eq_right hb.1.le]
    intro t ht
    exact div_nonneg (mul_nonneg hq.le (Real.rpow_nonneg ht.1.le _)) hs.le
  have he : EqOn (fun t => (G ∘ F) t * D t)
      (fun t => (q * s⁻¹) * (σ t / t * t ^ q)) (Ioo 0 (s ^ α)) := by
    intro t ht
    have hFt : 0 ≤ F t := div_nonneg (Real.rpow_nonneg ht.1.le q) hs.le
    have he' : (G ∘ F) t = σ t := by
      dsimp only [Function.comp_apply, G]
      rw [← Real.mul_rpow hs.le hFt]
      dsimp only [F, q]
      rw [mul_div_cancel₀ _ hs.ne', one_div, Real.rpow_inv_rpow ht.1.le hα.ne']
    dsimp only [D]
    rw [he', Real.rpow_sub_one ht.1.ne']
    ring
  have hi := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := G) hc hd hn
  have hv := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := G) hc hd hn
  rw [h0, h1, intervalIntegrable_iff_integrableOn_Ioo_of_le hb.1.le,
    intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
  rw [h0, h1, intervalIntegral.integral_of_le hb.1.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul] at hv
  refine ⟨hi.mp ?_, ?_⟩
  · exact IntegrableOn.congr_fun (Integrable.const_mul hb.2.2.1 (q * s⁻¹))
      he.symm measurableSet_Ioo
  · rw [hb.2.2.2]
    exact hv.symm

/-- The defining integral for the weight is finite and satisfies (3.4) up to radius one. -/
public theorem admissible_at.weight_integral_le (h : admissible_at σ p) (n : ℕ+)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    let α := min (1 / p) 1
    let f := fun t : ℝ => σ (s ^ α * t ^ α) * (1 - t) ^ ((n : ℕ) - 1)
    ∃ b, SurfaceEnergies.has_bracket σ p (s ^ α) b ∧ IntegrableOn f (Ioo 0 1) ∧
      (∫ t in Ioo 0 1, f t) ≤ 1 / α * s⁻¹ * b := by
  intro α f
  have hα : 0 < α := lt_min (one_div_pos.mpr h.1) zero_lt_one
  have hp : p ≤ 1 / α := by
    have hle := one_div_le_one_div_of_le hα (min_le_left (1 / p) 1)
    rwa [one_div_one_div] at hle
  have hr : s ^ α ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hs.1 α, Real.rpow_le_one hs.1.le hs.2 hα.le⟩
  have hb := h.has_bracket hr
  obtain ⟨a, ha, hab⟩ := hb.of_le_exponent h hp
  obtain ⟨hi, hv⟩ := ha.integral_comp_rpow hα hs.1
  have hm : Measurable f :=
    (h.measurable.comp (measurable_const.mul (measurable_id.pow_const α))).mul
      ((measurable_const.sub measurable_id).pow_const _)
  obtain ⟨hfi, hle⟩ := integrableOn_Ioo_of_le hi hm (by
    intro t ht
    have hσ := h.2.2.1 (s ^ α * t ^ α)
    have ht0 := sub_nonneg.mpr ht.2.le
    exact ⟨mul_nonneg hσ (pow_nonneg ht0 _),
      mul_le_of_le_one_right hσ (pow_le_one₀ ht0 (sub_le_self _ ht.1.le))⟩)
  exact ⟨_, hb, hfi, hle.trans (hv.trans_le
    (mul_le_mul_of_nonneg_left hab (mul_nonneg (one_div_pos.mpr hα).le (inv_pos.mpr hs.1).le)))⟩

end SurfaceEnergies
