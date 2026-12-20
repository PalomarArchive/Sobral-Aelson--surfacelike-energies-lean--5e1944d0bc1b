module

public import SurfaceEnergies.Frozen.ExponentRange
public import SurfaceEnergies.Frozen.BarrierNotMem
public import SurfaceEnergies.Frozen.HarmonicReplacementEnergyIdentity
public import SurfaceEnergies.Frozen.HarmonicReplacementOscillationDecay
import SurfaceEnergies.Frozen.IsReplacementIffEqHarmonicReplacement
import SurfaceEnergies.Analysis.BarrierDerivative
import SurfaceEnergies.Analysis.Energy
import ASU.Analysis.ZeroLinear

/-! # The tent on the unit ball has strictly positive replacement error -/

open MeasureTheory Metric
open scoped RealInnerProductSpace
namespace SurfaceEnergies.Examples

/-- The replacement of zero boundary data has vanishing value and gradient. -/
private theorem zero_solution {n : ℕ+} {R : ℝ} (hR : 0 < R)
    (u : H1 (ball (0 : Point n) R)) (hu : zero_trace (ball 0 R) u.val.1) :
    let h := harmonicReplacement 0 R hR u
    ∀ᵐ x ∂volume.restrict (ball (0 : Point n) R), h.val.1 x = 0 ∧ h.val.2 x = 0 := by
  let B := ball (0 : Point n) R
  have ht := (zero_trace_iff_wp_zero u.wp).mp hu
  have hzero := ht.sub ht
  rw [sub_self, sub_self] at hzero
  obtain ⟨v, hv, hg⟩ := exists_h1_of_wp hzero.1
  have hr : is_replacement u v := by
    constructor
    · intro φ _
      have he : (fun x => ⟪v.val.2 x, gradient φ x⟫) =ᵐ[volume.restrict B] fun _ => (0 : ℝ) := by
        filter_upwards [hg] with x hx
        rw [← hx, Pi.zero_apply, inner_zero_left]
      exact (integral_congr_ae he).trans (integral_zero _ _)
    · have hw := hzero.sub ht
      exact ((zero_trace_iff_wp_zero hw.1).mpr hw).congr (hv.sub ae_eq_rfl)
  have he := (is_replacement_iff_eq_harmonicReplacement n 0 R hR u v).mp hr
  rw [← he]
  exact hv.symm.and hg.symm

/-- The energy identity has positive left side here. The same operator in
Lemma 2.2 controls every inner radius, also in the interval case. -/
public theorem tent_replacement (n : ℕ+) :
    let B := fun r : ℝ => ball (0 : Point n) r
    ∃ C : ℝ, 0 < C ∧ ∃ u : H1 (B 1),
      let h := harmonicReplacement 0 1 zero_lt_one u
      (∀ᵐ x ∂volume.restrict (B 1), u.val.1 x = 1 - ‖x‖ ∧ h.val.1 x = 0) ∧
      (∫ x in B 1, ‖u.val.2 x - h.val.2 x‖ ^ 2) = volume.real (B 1) ∧
      0 < volume.real (B 1) ∧
      let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, u.val.2 x)
      let osc := fun s => ∫ x in B s, ‖u.val.2 x - avg s‖ ^ 2
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        osc r ≤ C * r ^ ((n : ℝ) + 1) * osc 1 + C * volume.real (B 1) := by
  intro B
  obtain ⟨C, hC, hd⟩ := harmonicReplacement_oscillation_decay n (1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨ht, _⟩ := ((exponent_range n 1 zero_lt_one).2 one_lt_two).2 1 zero_lt_one
  norm_num at ht
  obtain ⟨u, hu, ha⟩ := ht
  let h := harmonicReplacement 0 1 zero_lt_one u
  have hz := zero_solution zero_lt_one u ⟨u, ae_eq_rfl, ha⟩
  have hg := ae_norm_gradient_barrier zero_lt_one (α := 1) zero_lt_one u
    (by simp only [Real.rpow_one]; exact hu.symm)
  have he : (∫ x in B 1, ‖u.val.2 x - h.val.2 x‖ ^ 2) = volume.real (B 1) := by
    refine (harmonicReplacement_energy_identity n 1 zero_lt_one u).trans ?_
    have eq : (fun x => ‖u.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) =ᵐ[volume.restrict (B 1)]
        fun _ => (1 : ℝ) := by
      filter_upwards [hg, hz] with x hx hx₀
      simp [hx, h, hx₀.2]
    rw [integral_congr_ae eq, setIntegral_const, smul_eq_mul, mul_one]
  refine ⟨C, hC, u, hu.symm.and (hz.mono fun _ hx => hx.1), he,
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne, ?_⟩
  intro avg osc r hr hr₁
  rw [← he]
  simpa only [div_one, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
    hd 1 zero_lt_one u r hr hr₁

/-- At the endpoint the square root of this tent is no longer in H¹. -/
public theorem sqrt_tent_not_mem (n : ℕ+) :
    ¬ ∃ w : H1 (ball (0 : Point n) 1), ∀ᵐ x ∂volume.restrict (ball (0 : Point n) 1),
        w.val.1 x = Real.sqrt (1 - ‖x‖) := by
  simpa only [min_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1), Real.sqrt_eq_rpow] using
    barrier_not_mem n 2 le_rfl 1 zero_lt_one

end SurfaceEnergies.Examples
