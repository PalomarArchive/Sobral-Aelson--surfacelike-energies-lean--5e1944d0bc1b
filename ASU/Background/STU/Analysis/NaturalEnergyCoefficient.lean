/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.E

/-! The natural-energy coefficient and its operator bound at every vector. -/

public noncomputable section
set_option autoImplicit false

namespace STU

/-- The action `I + (p-2) e ⊗ e`, where `e = v/‖v‖` away from zero.
At the critical vector the action is exactly the identity. -/
@[expose] def naturalEnergyCoefficient {n : ℕ} (p : ℝ) (v d : E n) : E n := by
  classical
  exact d + (p - 2) • (if v = 0 then (0 : E n) else (inner ℝ v d / ‖v‖ ^ 2) • v)

@[simp] theorem naturalEnergyCoefficient_zero {n : ℕ} (p : ℝ) (d : E n) :
    naturalEnergyCoefficient p 0 d = d := by
  simp only [naturalEnergyCoefficient, ite_true, smul_zero, add_zero]

/-- The actual action has the same uniform operator bound p-1, established
pointwise without assuming an operator norm estimate. -/
theorem norm_naturalEnergyCoefficient_le {n : ℕ} {p : ℝ} (hp : 2 < p) (v d : E n) :
    ‖naturalEnergyCoefficient p v d‖ ≤ (p - 1) * ‖d‖ := by
  classical
  have hp2 : 0 ≤ p - 2 := (sub_pos.mpr hp).le
  have hprojection :
      ‖if v = 0 then (0 : E n) else (inner ℝ v d / ‖v‖ ^ 2) • v‖ ≤ ‖d‖ := by
    by_cases hv : v = 0
    · simp only [ite_eq_left hv, norm_zero]
      exact norm_nonneg d
    · have hvnorm : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
      rw [ite_eq_right hv, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖v‖)]
      calc
        |inner ℝ v d| / ‖v‖ ^ 2 * ‖v‖ ≤ (‖v‖ * ‖d‖) / ‖v‖ ^ 2 * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (abs_real_inner_le_norm v d) (sq_nonneg _)) (norm_nonneg _)
        _ = ‖d‖ := by field_simp [hvnorm]
  calc
    ‖naturalEnergyCoefficient p v d‖ ≤ ‖d‖ +
        ‖(p - 2) • (if v = 0 then (0 : E n) else (inner ℝ v d / ‖v‖ ^ 2) • v)‖ :=
      norm_add_le _ _
    _ = ‖d‖ + (p - 2) *
        ‖if v = 0 then (0 : E n) else (inner ℝ v d / ‖v‖ ^ 2) • v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hp2]
    _ ≤ ‖d‖ + (p - 2) * ‖d‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hprojection hp2)
    _ = (p - 1) * ‖d‖ := by ring

end STU
