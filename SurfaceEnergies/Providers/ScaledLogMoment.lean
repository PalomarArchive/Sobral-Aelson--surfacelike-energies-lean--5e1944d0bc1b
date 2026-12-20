module

public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.LogPotential
import SurfaceEnergies.Supporting.LogMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Unit moment of a rescaled logarithmic potential

The substitution u = at reduces the moment to the integral of the logarithm up to
a when a ≤ 1. Above the cutoff the entire mass is already attained at one.
-/

open MeasureTheory Set
namespace SurfaceEnergies.Providers

private theorem has_bracket_one_iff {σ : ℝ → ℝ} (hσ : σ 0 = 0) {s b : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    has_bracket σ 1 s b ↔ IntervalIntegrable σ volume 0 s ∧ b = ∫ t in 0..s, σ t := by
  have he : (fun t : ℝ => σ t / t * t ^ (1 : ℝ)) = σ := by
    funext t
    rw [Real.rpow_one]
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hσ, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ ht
  simp only [has_bracket, he, hs.1, hs.2, true_and,
    intervalIntegrable_iff_integrableOn_Ioo_of_le (f := σ) hs.1.le,
    intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]

private theorem logPotential_zero : logPotential 0 = 0 :=
  ite_eq_right (fun h => (lt_irrefl _) h.1)

private theorem integral_logPotential {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable logPotential volume 0 s ∧
    (∫ t in 0..s, logPotential t) = s * (1 + Real.log s⁻¹) := by
  obtain ⟨hi, he⟩ := (has_bracket_one_iff logPotential_zero hs).mp
    ((SurfaceEnergies.log_moment 1 zero_lt_one).1 s hs)
  exact ⟨hi, by simpa only [Real.rpow_one, div_one] using he.symm⟩

/-- Exact mass on the two sides of the cutoff. -/
private theorem scaled_log_bracket {a : ℝ} (ha : 0 < a) (d : ℝ) :
    has_bracket (fun t => d * logPotential (a * t)) 1 1
      (d * (if a ≤ 1 then 1 + Real.log a⁻¹ else a⁻¹)) := by
  have hsupp : Function.support logPotential ⊆ Ioc 0 1 := by
    intro t ht
    by_cases h : 0 < t ∧ t < 1
    · exact ⟨h.1, h.2.le⟩
    · exact (ht (ite_eq_right h)).elim
  obtain ⟨hi, he⟩ := integral_logPotential ⟨zero_lt_one, le_rfl⟩
  have hint : Integrable logPotential :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi)
  apply (has_bracket_one_iff (by rw [mul_zero, logPotential_zero, mul_zero])
    ⟨zero_lt_one, le_rfl⟩).mpr
  constructor
  · have hi' : IntervalIntegrable logPotential volume 0 a := hint.intervalIntegrable
    simpa only [zero_div, div_self ha.ne'] using (hi'.comp_mul_left (c := a)).const_mul d
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left logPotential ha.ne', mul_zero, mul_one, smul_eq_mul]
    by_cases ha' : a ≤ 1
    · rw [ite_eq_left ha', (integral_logPotential ⟨ha, ha'⟩).2, inv_mul_cancel_left₀ ha.ne']
    · have hsupp' := hsupp.trans (Ioc_subset_Ioc_right (le_of_not_ge ha'))
      rw [ite_eq_right ha', intervalIntegral.integral_eq_integral_of_support_subset hsupp',
        ← intervalIntegral.integral_eq_integral_of_support_subset hsupp, he,
        inv_one, Real.log_one, add_zero, mul_one, mul_one]

/-- The scaled moment obeys the same threshold. -/
public theorem scaled_log_moment :
    ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a →
      let d := r ^ 2 / a ^ 2
      let q := d * Real.log (Real.exp 1 / r)
      let σ := fun t => d * logPotential (a * t)
      q ≤ 1 → r ≤ a ∧ admissible_at σ 1 ∧
        ∃ b, has_bracket σ 1 1 b ∧
          b ≤ d * (1 + max (Real.log a⁻¹) 0) ∧
          d * (1 + max (Real.log a⁻¹) 0) ≤ q := by
  intro r a hr hr' ha d q σ hq
  have hd : 0 ≤ d := div_nonneg (sq_nonneg r) (sq_nonneg a)
  have hlog : Real.log (Real.exp 1 / r) = 1 + -Real.log r := by
    rw [Real.log_div (Real.exp_pos _).ne' hr.ne', Real.log_exp, sub_eq_add_neg]
  have hsign := neg_nonneg.mpr (Real.log_nonpos hr.le (hr'.trans (half_le_self zero_le_one)))
  have hdq : d ≤ q := le_mul_of_one_le_right hd (hlog.symm ▸ le_add_of_nonneg_right hsign)
  have hra : r ≤ a := (sq_le_sq₀ hr.le ha.le).mp
    ((div_le_one (sq_pos_of_pos ha)).mp (hdq.trans hq))
  have hb := scaled_log_bracket ha d
  obtain ⟨_, _, hn, hm, hz, _⟩ := (SurfaceEnergies.log_moment 1 zero_lt_one).2 one_lt_two
  refine ⟨hra, ⟨zero_lt_one, one_lt_two, ?_, ?_, ?_, ⟨_, hb⟩⟩, _, hb, ?_, ?_⟩
  · exact fun t => mul_nonneg hd (hn (a * t))
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left
      (hm (mul_pos ha hx) (mul_pos ha hy) (mul_le_mul_of_nonneg_left hxy ha.le)) hd
  · intro t ht
    dsimp only [σ]
    rw [hz _ (mul_nonpos_of_nonneg_of_nonpos ha.le ht), mul_zero]
  · apply mul_le_mul_of_nonneg_left _ hd
    split
    · exact add_le_add_right (le_max_left _ _) _
    · next h =>
        exact (inv_le_one_of_one_le₀ (le_of_not_ge h)).trans
          (le_add_of_nonneg_right (le_max_right _ _))
  · dsimp only [q]
    rw [hlog, Real.log_inv]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (max_le (neg_le_neg (Real.log_le_log hr hra)) hsign) _) hd

end SurfaceEnergies.Providers
