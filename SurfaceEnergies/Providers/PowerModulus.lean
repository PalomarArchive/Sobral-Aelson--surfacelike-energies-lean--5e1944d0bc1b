module

public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasModulus
public import SurfaceEnergies.Frozen.PowerPotential
import SurfaceEnergies.Analysis.PowerMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Optimal modulus for the negative-power potential

The exponent β = γ/(2p) controls both singular integrals and the logarithmic
remainder. The resulting power 1 − β increases with p, whereas 1/p decreases.
-/

open Set
namespace SurfaceEnergies.Providers

/-- Absorb the logarithmic remainder with the same power as the two integrals. -/
private theorem power_modulus_le {s β k : ℝ} (α : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (hk : 0 ≤ k) :
    k * (s ^ (1 - β) / (1 - β)) + s * (k * ((s ^ (-β) - 1) / β)) +
      s ^ α + s * Real.log s⁻¹ ≤
    max (k / (1 - β) + k / β + 1 / β) 1 * (s ^ (1 - β) + s ^ α) := by
  have hlog := Real.log_le_rpow_div (inv_nonneg.mpr hs.le) hβ
  rw [← Real.rpow_neg_eq_inv_rpow] at hlog
  have htail := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_self (s ^ (-β)) zero_le_one) hβ.le) hk) hs.le
  calc
    _ ≤ k * (s ^ (1 - β) / (1 - β)) + s * (k * (s ^ (-β) / β)) +
        s ^ α + s * (s ^ (-β) / β) :=
      add_le_add (add_le_add_left (add_le_add_right htail _) _)
        (mul_le_mul_of_nonneg_left hlog hs.le)
    _ = (k / (1 - β) + k / β + 1 / β) * s ^ (1 - β) + 1 * s ^ α := by
      rw [sub_eq_add_neg (1 : ℝ) β, Real.rpow_add hs, Real.rpow_one]
      ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs.le _))

private theorem sum_rpow_le_min {s C : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hC : 0 ≤ C) (a b : ℝ) :
    C * (s ^ a + s ^ b) ≤ 2 * C * s ^ min a b := by
  rw [two_mul, add_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (min_le_left a b))
      (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (min_le_right a b))) hC

/-- §4. The two powers meet only at the optimal exponent. -/
public theorem power_modulus :
    ∀ γ : Ioo (0 : ℝ) 2,
      let σ := powerPotential γ
      let J := Ioo (max 1 γ.val) 2
      let E := fun p : ℝ => min (1 - γ.val / (2 * p)) (1 / p)
      let p₀ := 1 + γ.val / 2
      p₀ ∈ J ∧ E p₀ = 2 / (2 + γ.val) ∧
      ∀ p ∈ J, E p ≤ E p₀ ∧ (E p = E p₀ ↔ p = p₀) ∧
        admissible_at σ p ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioc (0 : ℝ) 1,
          has_bracket σ p s (s ^ (p - γ.val) / (p - γ.val)) ∧
          ∃ m, has_modulus σ p s m ∧
            m ≤ C * (s ^ (1 - γ.val / (2 * p)) + s ^ (1 / p)) ∧
            C * (s ^ (1 - γ.val / (2 * p)) + s ^ (1 / p)) ≤ 2 * C * s ^ (E p) := by
  intro γ σ J E p₀
  obtain ⟨hγ, hγ'⟩ := γ.property
  have hJ : p₀ ∈ J := by
    dsimp only [J, p₀]
    exact ⟨max_lt_iff.mpr ⟨by linarith only [hγ], by linarith only [hγ']⟩,
      by linarith only [hγ']⟩
  have hp₀ : 0 < p₀ := hγ.trans (max_lt_iff.mp hJ.1).2
  have hmeet : 1 - γ.val / (2 * p₀) = 1 / p₀ := by
    field_simp
    dsimp only [p₀]
    ring
  have hE : E p₀ = 1 / p₀ := by
    dsimp only [E]
    rw [hmeet, min_self]
  refine ⟨hJ, hE.trans ?_, ?_⟩
  · rw [div_eq_div_iff hp₀.ne' (add_pos zero_lt_two hγ).ne']
    dsimp only [p₀]
    ring
  intro p hp
  obtain ⟨h1, hγp⟩ := max_lt_iff.mp hp.1
  have hpos := zero_lt_one.trans h1
  have hstrict : p ≠ p₀ → E p < E p₀ := by
    intro h
    rw [hE]
    rcases lt_or_gt_of_ne h with h | h
    · rw [← hmeet]
      exact min_lt_of_left_lt (sub_lt_sub_left
        (div_lt_div_of_pos_left hγ (mul_pos zero_lt_two hpos)
          (mul_lt_mul_of_pos_left h zero_lt_two)) _)
    · exact min_lt_of_right_lt (div_lt_div_of_pos_left zero_lt_one hp₀ h)
  have hmax : E p ≤ E p₀ ∧ (E p = E p₀ ↔ p = p₀) := by
    rcases eq_or_ne p p₀ with rfl | h
    · exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · exact ⟨(hstrict h).le, iff_of_false (hstrict h).ne h⟩
  let β := γ.val / (2 * p)
  let k := (Real.sqrt (p - γ.val))⁻¹
  let C := max (k / (1 - β) + k / β + 1 / β) 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hβ : 0 < β := div_pos hγ (mul_pos zero_lt_two hpos)
  have hk : 0 ≤ k := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨hmax.1, hmax.2, admissible_at_powerPotential hγp hp.2, C, hC, ?_⟩
  intro s hs
  exact ⟨has_bracket_powerPotential hγp hs, _, has_modulus_powerPotential hγp h1 hs,
    power_modulus_le (1 / p) hs.1 hβ hk, sum_rpow_le_min hs hC.le (1 - β) (1 / p)⟩

end SurfaceEnergies.Providers
