module

public import SurfaceEnergies.Analysis.HalfHolder
public import SurfaceEnergies.Analysis.Rescale
public import SurfaceEnergies.Analysis.LocalRepresentatives
import ASU.Analysis.ScaleMeasure
import ASU.Analysis.ScaleRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Interior balls and their rescaled data -/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {r b p M : ℝ} {σ : ℝ → ℝ} {z : Point n}

/-- With the amplitude unchanged the moment scales by the square of the radius. -/
public theorem admissible_at.space_scale (h : admissible_at σ p) (hb : SurfaceEnergies.has_bracket σ p 1 b)
    (r : ℝ) :
    admissible_at (fun t => r ^ 2 * σ t) p ∧ SurfaceEnergies.has_bracket (fun t => r ^ 2 * σ t) p 1 (r ^ 2 * b) := by
  have he : SurfaceEnergies.has_bracket (fun t => r ^ 2 * σ t) p 1 (r ^ 2 * b) := by
    have hall (t : ℝ) : r ^ 2 * σ t / t * t ^ p = r ^ 2 * (σ t / t * t ^ p) := by ring
    refine ⟨hb.1, hb.2.1, ?_, ?_⟩
    · simp only [hall]
      exact hb.2.2.1.const_mul _
    · simp only [hall, integral_const_mul, hb.2.2.2]
  exact ⟨⟨h.1, h.2.1, fun t => mul_nonneg (sq_nonneg _) (h.2.2.1 t),
    fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (h.2.2.2.1 hx hy hxy) (sq_nonneg _),
    fun t ht => by simp only [h.2.2.2.2.1 t ht, mul_zero], _, he⟩, he⟩

public theorem ae_unit_scale (hr : 0 < r) (z : Point n) (P : Point n → Prop) :
    (∀ᵐ x ∂volume.restrict (ball z r), P x) ↔
    ∀ᵐ y ∂volume.restrict (ball (0 : Point n) 1), P (z + r • y) := by
  have h := ASU.ae_image_scale_iff hr z (ASU.B 1) P
  rwa [ASU.scale_image_ball_one z hr] at h

/-- The pullback of the gradient has a uniform bound whenever the original gradients do. -/
public theorem gradient_norm_rescale (hr : 0 < r) {G : Point n → Point n}
    (hG : eLpNorm G 2 (volume.restrict (ball z r)) ≤ ENNReal.ofReal M) :
    eLpNorm (fun x => r • G (z + r • x)) 2 (volume.restrict (ball (0 : Point n) 1)) ≤
      ENNReal.ofReal (r * (((r ^ n.val)⁻¹) ^ (1/2 : ℝ) * M)) := by
  change eLpNorm (r • (fun x => G (z + r • x))) 2 (volume.restrict (ASU.B 1)) ≤ _
  rw [eLpNorm_const_smul, ASU.eLpNorm_comp_scale hr, ASU.scale_image_ball_one z hr,
    Real.enorm_of_nonneg hr.le, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_mul hr.le,
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (mul_le_mul_right hG _) _

/-- Inverse coordinates on an arbitrary image ball. -/
public theorem unscale_mem_ball_iff (hr : 0 < r) (z x : Point n) (s : ℝ) :
    r⁻¹ • (x - z) ∈ ball (0 : Point n) s ↔ x ∈ ball z (r * s) := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
    inv_mul_lt_iff₀ hr, mem_ball, dist_eq_norm]

end SurfaceEnergies
