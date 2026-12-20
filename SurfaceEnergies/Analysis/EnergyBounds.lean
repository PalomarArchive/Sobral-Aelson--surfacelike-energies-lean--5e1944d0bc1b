module

public import SurfaceEnergies.Analysis.Energy
public import SurfaceEnergies.Frozen.AdmissibleAt

/-! # Bounds for the signed energy of an admissible potential

Nonnegativity eliminates the negative part even when the potential integral is
infinite. An integrable majorant then gives a finite upper bound.
-/

open MeasureTheory Set Filter
namespace SurfaceEnergies

variable {n : ℕ+} {U : Set (Point n)} {σ : ℝ → ℝ} {p : ℝ} {u : H1 U} {J : EReal}

private theorem has_energy.eq_of_admissible (h : has_energy σ U u.val.1 u.val.2 J)
    (hσ : admissible_at σ p) :
    J = ((∫⁻ x in U, ENNReal.ofReal (‖u.val.2 x‖ ^ 2 / 2 + σ (u.val.1 x))) : EReal) := by
  have hz (x : Point n) : ENNReal.ofReal (-(‖u.val.2 x‖ ^ 2 / 2 + σ (u.val.1 x))) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr
      (add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (hσ.2.2.1 _)))
  rw [h.2.2]
  simp only [hz, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]

private theorem coe_integral_eq_lintegral {g : Point n → ℝ} (hi : IntegrableOn g U)
    (hg : ∀ x, 0 ≤ g x) :
    ((∫ x in U, g x : ℝ) : EReal) = ((∫⁻ x in U, ENNReal.ofReal (g x)) : EReal) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hg)]

/-- The Dirichlet contribution bounds the full energy from below. -/
public theorem has_energy.dirichlet_le (h : has_energy σ U u.val.1 u.val.2 J)
    (hσ : admissible_at σ p) :
    (((∫ x in U, ‖u.val.2 x‖ ^ 2) / 2 : ℝ) : EReal) ≤ J := by
  have hi := (Lp.memLp u.val.2).norm.integrable_sq.div_const (2 : ℝ)
  rw [h.eq_of_admissible hσ, ← integral_div,
    coe_integral_eq_lintegral hi (fun _ => div_nonneg (sq_nonneg _) zero_le_two),
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (hσ.2.2.1 (u.val.1 x)))

/-- An almost-everywhere upper bound for the potential suffices for comparison. -/
public theorem has_energy.le_of_majorant (h : has_energy σ U u.val.1 u.val.2 J)
    (hσ : admissible_at σ p) {g : Point n → ℝ} (hi : IntegrableOn g U) (hg : ∀ x, 0 ≤ g x)
    (hle : ∀ᵐ x ∂volume.restrict U, σ (u.val.1 x) ≤ g x) :
    J ≤ (((∫ x in U, ‖u.val.2 x‖ ^ 2) / 2 + ∫ x in U, g x : ℝ) : EReal) := by
  have hd := (Lp.memLp u.val.2).norm.integrable_sq.div_const (2 : ℝ)
  have hsum : IntegrableOn (fun x => ‖u.val.2 x‖ ^ 2 / 2 + g x) U := hd.add hi
  rw [h.eq_of_admissible hσ, ← integral_div, ← integral_add hd hi,
    coe_integral_eq_lintegral hsum (fun x =>
      add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (hg x)),
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact lintegral_mono_ae (hle.mono fun _ hx =>
    ENNReal.ofReal_le_ofReal (add_le_add_right hx _))

end SurfaceEnergies
