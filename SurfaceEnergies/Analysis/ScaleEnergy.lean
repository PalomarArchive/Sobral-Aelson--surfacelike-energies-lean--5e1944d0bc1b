module

public import SurfaceEnergies.Frozen.LocalMinimizer
import ASU.Analysis.ScaleMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Ring

/-! # Scaling both masses of the signed energy

The affine change of variables is the one used in ASU.Analysis.ScaleEnergy.
Here the energy of a competitor can be infinite. We transport the two
nonnegative integrals separately before forming their difference.
-/

open MeasureTheory Set
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {σ : ℝ → ℝ} {u : Point n → ℝ} {G : Point n → Point n}
  {r a : ℝ} {z : Point n} {U : Set (Point n)}

private theorem rescale_mass (z : Point n) (hr : 0 < r) (U : Set (Point n))
    (F : Point n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x in U, ENNReal.ofReal (c * F (z + r • x))) =
      ENNReal.ofReal (c * (r ^ n.val)⁻¹) *
        (∫⁻ y in Set.image (fun x => z + r • x) U, ENNReal.ofReal (F y)) := by
  have hi : (∫⁻ x in U, ENNReal.ofReal (F (z + r • x))) =
      ENNReal.ofReal (r ^ n.val)⁻¹ *
        (∫⁻ y in Set.image (fun x => z + r • x) U, ENNReal.ofReal (F y)) := by
    have ht := (ASU.measurableEmbedding_scale hr z).lintegral_map
      (μ := volume.restrict U) (fun y => ENNReal.ofReal (F y))
    rw [ASU.map_volume_restrict_scale hr, lintegral_smul_measure, smul_eq_mul] at ht
    exact ht.symm
  simp only [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hi, mul_assoc]

/-- Spatial scale r and amplitude a rescale the signed energy by
(r²/a²)/rⁿ. This includes infinite values whenever the difference is defined. -/
public theorem has_energy.rescale {J : EReal} (hr : 0 < r) (ha : 0 < a)
    (h : has_energy σ (Set.image (fun x => z + r • x) U) u G J) :
    has_energy (fun t => r ^ 2 / a ^ 2 * σ (a * t)) U
      (fun x => a⁻¹ * u (z + r • x)) (fun x => (r / a) • G (z + r • x))
      (((r ^ 2 / a ^ 2 * (r ^ n.val)⁻¹ : ℝ) : EReal) * J) := by
  let c := r ^ 2 / a ^ 2
  let F := fun x => ‖G x‖ ^ 2 / 2 + σ (u x)
  have hc : 0 ≤ c := by unfold c; positivity
  have hq : 0 ≤ c * (r ^ n.val)⁻¹ := mul_nonneg hc (by positivity)
  have hd (x : Point n) : ‖(r / a) • G (z + r • x)‖ ^ 2 / 2 +
      r ^ 2 / a ^ 2 * σ (a * (a⁻¹ * u (z + r • x))) = c * F (z + r • x) := by
    dsimp only [F, c]
    rw [mul_inv_cancel_left₀ ha.ne', norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr ha),
      mul_pow, div_pow]
    ring
  obtain ⟨hF, hfin, hJ⟩ := h
  unfold has_energy
  dsimp only
  refine ⟨?_, ?_⟩
  · convert ((ASU.aemeasurable_image_scale_iff hr z U F).mp hF).const_mul c using 1
    exact funext hd
  simp only [hd]
  have hneg := rescale_mass z hr U (fun x => -F x) hc
  simp only [mul_neg] at hneg
  rw [rescale_mass z hr U F hc, hneg]
  refine ⟨hfin.imp (ENNReal.mul_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top), ?_⟩
  rw [hJ, EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hq) (EReal.coe_ne_top _),
    EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hq]

end SurfaceEnergies
