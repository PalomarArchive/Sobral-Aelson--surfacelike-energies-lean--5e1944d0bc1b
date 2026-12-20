module

public import SurfaceEnergies.Analysis.ScaleEnergy
import ASU.Analysis.ScalePull
import ASU.Analysis.ScalePush
import ASU.Analysis.ScaleRegion
import ASU.Analysis.SobolevLinear
import ASU.Analysis.SobolevLocality
import Mathlib.Data.EReal.Operations

/-! # Local minimality under spatial and amplitude scaling

Pull the weak pair back and push competitors and their zero-trace
differences forward. Multiplication by the same positive finite factor
preserves the signed energy ordering on every interior region.
-/

open MeasureTheory Set Metric
namespace SurfaceEnergies

variable {n : ℕ+} {σ : ℝ → ℝ} {u : Point n → ℝ} {G : Point n → Point n}
  {r a : ℝ} {z : Point n} {Ω U : Set (Point n)}

private theorem scaled_difference {v : Point n → ℝ} {H : Point n → Point n}
    (hr : 0 < r) (ha : 0 < a)
    (h : ASU.wp_zero 2 U
      (v - (fun x => a⁻¹ * u (z + r • x)))
      (H - (fun x => (r / a) • G (z + r • x)))) :
    ASU.wp_zero 2 (Set.image (fun x => z + r • x) U)
      ((fun y => a * v (r⁻¹ • (y - z))) - u)
      ((fun y => (a / r) • H (r⁻¹ • (y - z))) - G) := by
  have hcancel : a / r * (r / a) = 1 := by
    rw [div_mul_div_cancel₀ hr.ne', div_self ha.ne']
  have ht := h.scale_push hr z a
  simp only [Pi.sub_def, ASU.scale_unscale z hr] at ht
  simpa only [Pi.sub_def, mul_sub, mul_inv_cancel_left₀ ha.ne',
    smul_sub, smul_smul, hcancel, one_smul] using ht

/-- Rescale a minimizer on any contained ball, including a tangent ball.
The amplitude is arbitrary and positive. -/
public theorem local_minimizer.rescale (h : local_minimizer σ Ω u G) {z : Point n}
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (hsub : ball z r ⊆ Ω) :
    local_minimizer (fun t => r ^ 2 / a ^ 2 * σ (a * t)) (ball (0 : Point n) 1)
      (fun x => a⁻¹ * u (z + r • x)) (fun x => (r / a) • G (z + r • x)) := by
  refine ⟨⟨h.1.1, isOpen_ball, ?_⟩, ?_⟩
  · intro V hV
    have hW := h.1.2.2 _ ((hV.scale_image z hr).mono hsub)
    have hmul : a⁻¹ * r = r / a := (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    simpa only [smul_smul, hmul] using (hW.scale_pull hr).const_smul a⁻¹
  intro V hV
  obtain ⟨J, hJ, hcmp⟩ := h.2 _ ((hV.scale_image z hr).mono hsub)
  let c := r ^ 2 / a ^ 2 * (r ^ n.val)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c * J, by rw [EReal.coe_mul]; exact hJ.rescale hr ha, ?_⟩
  intro v H hv ht
  obtain ⟨K, hK, hle⟩ := hcmp _ _ (hv.scale_push hr z a) (scaled_difference hr ha ht)
  refine ⟨(c : EReal) * K, ?_, ?_⟩
  · have hcancel : r / a * (a / r) = 1 := by
      rw [div_mul_div_cancel₀ ha.ne', div_self hr.ne']
    simpa only [ASU.unscale_scale z hr, inv_mul_cancel_left₀ ha.ne', smul_smul,
      hcancel, one_smul] using hK.rescale hr ha
  · rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hc)

end SurfaceEnergies
