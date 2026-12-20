module

public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasModulus
public import SurfaceEnergies.Frozen.PowerPotential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moments of the negative-power potential

The bracket and the two modulus integrals are monomial integrals. A negative
primitive exponent is allowed on an interval whose left endpoint is positive.
-/

open MeasureTheory Set
namespace SurfaceEnergies

private theorem integral_monomial_Ioo {f : ℝ → ℝ} {a b d k : ℝ} (hab : a ≤ b)
    (hd : 0 < d ∨ d ≠ 0 ∧ 0 < a)
    (he : ∀ t ∈ Ioo a b, f t = k * t ^ (d - 1)) :
    IntegrableOn f (Ioo a b) ∧ (∫ t in Ioo a b, f t) = k * ((b ^ d - a ^ d) / d) := by
  have h : -1 < d - 1 ∨ d - 1 ≠ -1 ∧ (0 : ℝ) ∉ uIcc a b := by
    rcases hd with hd | ⟨hd, ha⟩
    · exact Or.inl (by linarith only [hd])
    · rw [uIcc_of_le hab]
      exact Or.inr ⟨fun h => hd (by linarith only [h]), fun h => ha.not_ge h.1⟩
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (d - 1)) volume a b := by
    rcases h with h | h
    · exact intervalIntegral.intervalIntegrable_rpow' h
    · exact intervalIntegral.intervalIntegrable_rpow (Or.inr h.2)
  have heq : EqOn f (fun t : ℝ => k * t ^ (d - 1)) (Ioo a b) := fun _ ht => he _ ht
  constructor
  · exact ((hi.const_mul k).1.mono_set Ioo_subset_Ioc_self).congr_fun heq.symm measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
      integral_rpow h, sub_add_cancel]

variable {γ : Ioo (0 : ℝ) 2} {p s : ℝ}

/-- The moment is finite at every exponent strictly larger than the singularity. -/
public theorem has_bracket_powerPotential (hp : γ.val < p) (hs : s ∈ Ioc (0 : ℝ) 1) :
    has_bracket (powerPotential γ) p s (s ^ (p - γ.val) / (p - γ.val)) := by
  have hd := sub_pos.mpr hp
  let f := fun t : ℝ => powerPotential γ t / t * t ^ p
  have he : ∀ t ∈ Ioo 0 s, f t = 1 * t ^ (p - γ.val - 1) := by
    intro t ht
    dsimp only [f]
    rw [powerPotential, ite_eq_left ht.1, one_mul, Real.rpow_sub_one ht.1.ne',
      sub_eq_add_neg p, Real.rpow_add ht.1]
    ring
  obtain ⟨hi, hv⟩ := integral_monomial_Ioo hs.1.le (Or.inl hd) he
  rw [Real.zero_rpow hd.ne', sub_zero, one_mul] at hv
  exact ⟨hs.1, hs.2, hi, hv.symm⟩

/-- The negative-power potential satisfies [A] with any witness between γ and two. -/
public theorem admissible_at_powerPotential (hp : γ.val < p) (hp' : p < 2) :
    admissible_at (powerPotential γ) p := by
  refine ⟨γ.property.1.trans hp, hp', ?_, ?_, ?_,
    ⟨_, has_bracket_powerPotential hp ⟨zero_lt_one, le_rfl⟩⟩⟩
  · intro t
    unfold powerPotential
    split
    · next ht => exact Real.rpow_nonneg ht.le _
    · exact le_rfl
  · intro x hx y hy hxy
    rw [powerPotential, powerPotential, ite_eq_left (mem_Ioi.mp hy), ite_eq_left (mem_Ioi.mp hx)]
    exact Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr γ.property.1.le)
  · exact fun _ ht => ite_eq_right ht.not_gt

/-- Both modulus integrals evaluated at radius s, including the case s = 1. -/
public theorem has_modulus_powerPotential (hp : γ.val < p) (h1 : 1 < p)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    let β := γ.val / (2 * p)
    let k := (Real.sqrt (p - γ.val))⁻¹
    has_modulus (powerPotential γ) p s
      (k * (s ^ (1 - β) / (1 - β)) + s * (k * ((s ^ (-β) - 1) / β)) +
        s ^ (1 / p) + s * Real.log s⁻¹) := by
  intro β k
  have hp0 : 0 < p := zero_lt_one.trans h1
  have hd := sub_pos.mpr hp
  have hβ : 0 < β := div_pos γ.property.1 (mul_pos zero_lt_two hp0)
  have hβ' : 0 < 1 - β := sub_pos.mpr
    ((div_lt_one (mul_pos zero_lt_two hp0)).mpr (by linarith only [hp, hp0]))
  let S := fun t : ℝ => t ^ (1 / p * (p - γ.val)) / (p - γ.val)
  let f := fun t : ℝ => Real.sqrt (S t) / Real.sqrt t
  let g := fun t : ℝ => Real.sqrt (S t) / t ^ (3 / 2 : ℝ)
  have hroot : ∀ t : ℝ, 0 < t → Real.sqrt (S t) = k * t ^ (1 / 2 - β) := by
    intro t ht
    have he : 1 / p * (p - γ.val) * (1 / 2) = 1 / 2 - β := by
      dsimp only [β]
      field_simp
    dsimp only [S, k]
    rw [Real.sqrt_div (Real.rpow_nonneg ht.le _), Real.sqrt_eq_rpow (t ^ _),
      ← Real.rpow_mul ht.le, he, div_eq_inv_mul]
  have hf : ∀ t ∈ Ioo 0 s, f t = k * t ^ (1 - β - 1) := by
    intro t ht
    dsimp only [f]
    rw [hroot t ht.1, Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub ht.1,
      show 1 / 2 - β - 1 / 2 = 1 - β - 1 by ring]
  have hg : ∀ t ∈ Ioo s 1, g t = k * t ^ (-β - 1) := by
    intro t ht
    have ht0 := hs.1.trans ht.1
    dsimp only [g]
    rw [hroot t ht0, mul_div_assoc, ← Real.rpow_sub ht0,
      show 1 / 2 - β - 3 / 2 = -β - 1 by ring]
  obtain ⟨hfi, hfv⟩ := integral_monomial_Ioo hs.1.le (Or.inl hβ') hf
  obtain ⟨hgi, hgv⟩ := integral_monomial_Ioo hs.2 (Or.inr ⟨(neg_lt_zero.mpr hβ).ne, hs.1⟩) hg
  rw [Real.zero_rpow hβ'.ne', sub_zero] at hfv
  rw [Real.one_rpow, div_neg, ← neg_div, neg_sub] at hgv
  unfold has_modulus
  rw [min_eq_left ((div_le_one hp0).mpr h1.le)]
  refine ⟨hp0, hs.1, hs.2, S, ?_, hfi, hgi, ?_⟩
  · intro t ht
    have ha := one_div_pos.mpr hp0
    have ht' : t ^ (1 / p) ∈ Ioc (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos ht.1 _, Real.rpow_le_one ht.1.le ht.2.le ha.le⟩
    dsimp only [S]
    rw [Real.rpow_mul ht.1.le]
    exact ⟨has_bracket_powerPotential hp ht',
      div_nonneg (Real.rpow_nonneg ht'.1.le _) hd.le⟩
  · rw [← hfv, ← hgv]

end SurfaceEnergies
