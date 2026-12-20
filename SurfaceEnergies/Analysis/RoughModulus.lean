module

public import SurfaceEnergies.Analysis.Modulus
public import SurfaceEnergies.Analysis.WeightMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The rough square-root bound in Remark 3.1 -/

open MeasureTheory Set
namespace SurfaceEnergies

private theorem truncated_integral_le {a b q k : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hq : -1 < q ∨ q ≠ -1 ∧ (0 : ℝ) ∉ uIcc a b)
    (hi : IntegrableOn f (Ioo a b)) (he : ∀ t ∈ Ioo a b, f t ≤ k * t ^ q) :
    (∫ t in Ioo a b, f t) ≤ k * ((b ^ (q+1) - a ^ (q+1)) / (q+1)) := by
  have ht : IntervalIntegrable (fun t : ℝ => t ^ q) volume a b := by
    rcases hq with h | h
    · exact intervalIntegral.intervalIntegrable_rpow' h
    · exact intervalIntegral.intervalIntegrable_rpow (Or.inr h.2)
  refine (setIntegral_mono_on hi ((ht.const_mul k).1.mono_set Ioo_subset_Ioc_self)
    measurableSet_Ioo he).trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_rpow hq]

/-- The constant is uniform over all p in the allowed interval. -/
public theorem has_modulus.le_sqrt {σ : ℝ → ℝ} {p b r m : ℝ}
    (hm : has_modulus σ p r m) (hσ : admissible_at σ p) (hb : has_bracket σ p 1 b) :
    m ≤ 4 * (1 + Real.sqrt b) * Real.sqrt r := by
  obtain ⟨hp, hr, hr', S, hS, hf, hg, rfl⟩ := hm
  have hle (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Real.sqrt (S t) ≤ Real.sqrt b :=
    Real.sqrt_le_sqrt ((hS t ht).1.mono hb hσ (hS t ht).1.2.1)
  have h₁ := truncated_integral_le (q := -(1/2)) (k := Real.sqrt b) hr.le
    (Or.inl (by norm_num)) hf (by
      intro t ht
      rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv, ← Real.sqrt_eq_rpow]
      exact div_le_div_of_nonneg_right (hle t ⟨ht.1, ht.2.trans_le hr'⟩) (Real.sqrt_nonneg _))
  have h₂ := truncated_integral_le (q := -(3/2)) (k := Real.sqrt b) hr'
    (Or.inr ⟨by norm_num, by rw [uIcc_of_le hr']; exact fun h => hr.not_ge h.1⟩) hg (by
      intro t ht
      have ht₀ := hr.trans ht.1
      rw [Real.rpow_neg ht₀.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hle t ⟨ht₀, ht.2⟩) (Real.rpow_nonneg ht₀.le _))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow] at h₁
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.one_rpow] at h₂
  have ha : 1 / 2 ≤ min (1 / p) 1 :=
    le_min (one_div_le_one_div_of_le hp hσ.2.1.le) (by norm_num)
  have h₃ := Real.rpow_le_rpow_of_exponent_ge hr hr' ha
  rw [← Real.sqrt_eq_rpow] at h₃
  have h₄ := Real.log_le_rpow_div (inv_nonneg.mpr hr.le) (by norm_num : (0 : ℝ) < 1/2)
  rw [← Real.rpow_neg_eq_inv_rpow] at h₄
  have he : r * r ^ (-(1/2) : ℝ) = Real.sqrt r := by
    rw [Real.sqrt_eq_rpow]
    have h := Real.rpow_add hr 1 (-(1/2))
    rw [Real.rpow_one, show 1 + (-(1/2) : ℝ) = 1/2 by norm_num] at h
    exact h.symm
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hr.le, h₃, mul_le_mul_of_nonneg_left h₄ hr.le,
    he, congrArg (fun x => Real.sqrt b * x) he, Real.sqrt_nonneg r,
    mul_nonneg hr.le (Real.sqrt_nonneg b)]

end SurfaceEnergies
