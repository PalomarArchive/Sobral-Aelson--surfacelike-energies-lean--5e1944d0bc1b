module

public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.Point
public import ASU.Frozen.WpZero
import SurfaceEnergies.Analysis.BarrierTrace
import SurfaceEnergies.Analysis.RadialPower
import SurfaceEnergies.Analysis.Weight

/-! # Cost of the power barrier

The potential integral has the exact polar-coordinate form of the weight.
The gradient integral is controlled by the same radial scale when α > 1/2.
-/

open MeasureTheory Set Metric
namespace SurfaceEnergies

/-- Integrate the square of the explicit weak gradient away from the null center. -/
private theorem barrier_gradient_cost_le (n : ℕ+) {R α : ℝ} (hR : 0 < R)
    (hα : 1 / 2 < α) :
    (∫ x in ball (0 : Point n) R,
      ‖(-(α * (R - ‖x‖) ^ (α - 1)) / ‖x‖) • x‖ ^ 2) ≤
      α ^ 2 * ((n : ℝ) * volume.real (ball (0 : Point n) 1) / (2 * α - 1)) *
        R ^ n.val * R ^ (2 * α - 2) := by
  have he : (fun x : Point n => ‖(-(α * (R - ‖x‖) ^ (α - 1)) / ‖x‖) • x‖ ^ 2)
      =ᵐ[volume.restrict (ball (0 : Point n) R)]
        fun x => α ^ 2 * (R - ‖x‖) ^ (2 * α - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ 0] with x hx hx₀
    have hd := (sub_pos.mpr (mem_ball_zero_iff.mp hx)).le
    have hc := mul_nonneg (one_half_pos.trans hα).le (Real.rpow_nonneg hd (α - 1))
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hc,
      abs_of_nonneg (norm_nonneg _), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx₀),
      mul_pow, ← Real.rpow_mul_natCast hd (α - 1) 2,
      show (α - 1) * (↑(2 : ℕ) : ℝ) = 2 * α - 2 by push_cast; ring]
  rw [integral_congr_ae he, integral_const_mul]
  have ha : -1 < 2 * α - 2 := by linarith only [hα]
  refine (mul_le_mul_of_nonneg_left (integral_ball_sub_norm_rpow_le n hR ha)
    (sq_nonneg α)).trans_eq ?_
  rw [Real.rpow_add hR (n : ℝ) (2 * α - 2), Real.rpow_natCast,
    show 2 * α - 2 + 1 = 2 * α - 1 by ring]
  ring

/-- One cost constant works for every admissible potential and radius,
including the unit radius. The weak gradient belongs to the same zero-trace pair. -/
public theorem exists_barrier_cost (n : ℕ+) (p : ℝ) (hp : 0 < p) (hp₂ : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ → ℝ, admissible_at σ p → ∀ R ∈ Ioc (0 : ℝ) 1,
      let α := min (1 / p) 1
      let V := fun t : ℝ => σ (R ^ α * t ^ α) * (1 - t) ^ (n.val - 1)
      let ψ := fun x : Point n => (R - ‖x‖) ^ α
      let B := ball (0 : Point n) R
      ∃ G : Point n → Point n, ASU.wp_zero 2 B ψ G ∧ IntegrableOn (fun x => σ (ψ x)) B ∧
        (∫ x in B, σ (ψ x)) + (∫ x in B, ‖G x‖ ^ 2) ≤
          C * R ^ n.val * ((∫ t in Ioo 0 1, V t) + R ^ (2 * α - 2)) := by
  let α := min (1 / p) 1
  have hα : 1 / 2 < α :=
    lt_min (one_div_lt_one_div_of_lt hp hp₂) (by norm_num)
  let S := (n : ℝ) * volume.real (ball (0 : Point n) 1)
  let D := α ^ 2 * (S / (2 * α - 1))
  have hS : 0 < S := mul_pos (Nat.cast_pos.mpr n.pos)
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
  refine ⟨max S D, hS.trans_le (le_max_left _ _), ?_⟩
  intro σ hσ R hR a V ψ B
  have ht : 0 < R := hR.1
  have hv : 0 ≤ ∫ t in Ioo 0 1, V t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht =>
      mul_nonneg (hσ.2.2.1 _) (pow_nonneg (sub_nonneg.mpr ht.2.le) _)
  have he : EqOn (fun t => σ ((R * t) ^ α) * (1 - t) ^ (n.val - 1)) V (Ioo 0 1) := by
    intro t h
    dsimp only [V]
    rw [Real.mul_rpow ht.le h.1.le]
  have hi : IntegrableOn (fun x => σ (ψ x)) B := by
    obtain ⟨_, _, hV, _⟩ := hσ.weight_integral_le n hR
    exact (integrableOn_ball_sub_norm_unit_iff n ht (fun t => σ (t ^ α))).mpr
      (hV.congr_fun he.symm measurableSet_Ioo)
  have hpot : (∫ x in B, σ (ψ x)) = S * R ^ n.val * ∫ t in Ioo 0 1, V t := by
    refine (integral_ball_sub_norm_unit_eq n ht (fun t => σ (t ^ α))).trans ?_
    rw [setIntegral_congr_fun measurableSet_Ioo he]
  refine ⟨_, wp_zero_barrier (n := n) ht hα (min_le_right _ _), hi, ?_⟩
  rw [hpot, mul_add]
  have hRpow := (pow_pos ht n.val).le
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left S D) hRpow) hv)
    ((barrier_gradient_cost_le n ht hα).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right S D) hRpow)
        (Real.rpow_nonneg ht.le _)))

end SurfaceEnergies
