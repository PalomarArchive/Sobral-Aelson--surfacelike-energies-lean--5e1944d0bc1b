/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.E
import ASU.Background.STU.Analysis.L2SquareIntegralContinuity
import ASU.Background.STU.Analysis.InnerBallMeanComparison

/-! A single approximating index yields both the energy bound on the
half ball and the prescribed error on a smaller ball. -/

public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace STU

/-- The index may depend on θ. Both estimates hold at this same index. -/
theorem exists_ball_mean_sq_approximation {n : ℕ} {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1/2) {k : E n → E n} {V : ℕ → E n → E n}
    (hk : MemLp k 2 (volume.restrict (Metric.ball (0 : E n) R)))
    (hV : ∀ j, MemLp (V j) 2 (volume.restrict (Metric.ball (0 : E n) (R/2))))
    (hlim : Tendsto (fun j => eLpNorm (fun x => V j x - k x) 2
      (volume.restrict (Metric.ball (0 : E n) (R/2)))) atTop (𝓝 0)) :
    let I := (volume.real (Metric.ball (0 : E n) R))⁻¹ *
      ∫ x in Metric.ball (0 : E n) R, ‖k x‖ ^ 2
    0 < I → ∃ j,
      (volume.real (Metric.ball (0 : E n) (R/2)))⁻¹ *
        (∫ x in Metric.ball (0 : E n) (R/2), ‖V j x‖ ^ 2) ≤ 2 ^ (n + 1) * I ∧
      (volume.real (Metric.ball (0 : E n) (θ*R)))⁻¹ *
        (∫ x in Metric.ball (0 : E n) (θ*R), ‖k x - V j x‖ ^ 2) ≤ θ ^ 2 * I := by
  intro I hI
  let B := Metric.ball (0 : E n) (R/2)
  let S := Metric.ball (0 : E n) (θ*R)
  have h₂ : R/2 ≤ R := by linarith only [hR]
  have hSB : volume.restrict S ≤ volume.restrict B :=
    Measure.restrict_mono (ball_subset_ball
      (by linarith only [mul_le_mul_of_nonneg_right hθ2 hR.le] : θ*R ≤ R/2)) le_rfl
  have hkB : MemLp k 2 (volume.restrict B) :=
    hk.mono_measure (Measure.restrict_mono (ball_subset_ball h₂) le_rfl)
  have hle : (volume.real B)⁻¹ * (∫ x in B, ‖k x‖ ^ 2) ≤ 2 ^ n * I := by
    have hb := inner_ball_mean_le_of_integral_le (half_pos hR) h₂
      (show (0 : ℝ) < 2 by norm_num) (by ring) (show (0 : ℝ) ≤ 1 by norm_num)
      (f := fun x => ‖k x‖ ^ 2) (g := fun x => ‖k x‖ ^ 2)
      hk.norm.integrable_sq (fun _ => sq_nonneg _) (by rw [one_mul])
    rw [mul_one] at hb
    exact hb
  have hlt : 2 ^ n * I < 2 ^ (n+1) * I := by
    rw [pow_succ]
    linarith only [show 0 < 2 ^ n * I by positivity]
  have he := (tendsto_integral_norm_sq_of_memLp_two hkB hV hlim).const_mul
    (volume.real B)⁻¹
  have he' := he.eventually (gt_mem_nhds (hle.trans_lt hlt))
  let D := fun j x => V j x - k x
  have hDS (j : ℕ) : MemLp (D j) 2 (volume.restrict S) :=
    ((hV j).sub hkB).mono_measure hSB
  have h0 : MemLp (fun _ : E n => (0 : E n)) 2 (volume.restrict S) := MemLp.zero
  have hD : Tendsto (fun j => eLpNorm (fun x => D j x - (0 : E n)) 2 (volume.restrict S))
      atTop (𝓝 0) := by
    simp only [sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hSB)
  have hd : Tendsto (fun j => (volume.real S)⁻¹ *
      ∫ x in S, ‖k x - V j x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [D, norm_sub_rev (V _ _) (k _), norm_zero, zero_pow (by decide : 2 ≠ 0),
      integral_zero, mul_zero] using
      (tendsto_integral_norm_sq_of_memLp_two h0 hDS hD).const_mul (volume.real S)⁻¹
  obtain ⟨j, hj, hj'⟩ :=
    (he'.and (hd.eventually (gt_mem_nhds (show 0 < θ ^ 2 * I by positivity)))).exists
  exact ⟨j, le_of_lt hj, le_of_lt hj'⟩

end STU
