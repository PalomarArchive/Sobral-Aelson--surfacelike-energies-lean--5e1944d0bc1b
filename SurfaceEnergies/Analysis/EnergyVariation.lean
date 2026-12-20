module

public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.IsTest
import ASU.Analysis.EulerVariation
import ASU.Analysis.ZeroVariation
import ASU.Analysis.SobolevLinear
import ASU.Analysis.ScaleTrace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Two-sided variations by scalar tests

The variational comparison uses the actual signed energy graph, with
integrability at each parameter justified separately. The differentiated
quadratic term follows ASU.Analysis.EulerVariation at 93fbea6d. -/

open MeasureTheory Set Filter Metric
open scoped Topology RealInnerProductSpace ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {Ω U : Set (Point n)} {u φ : Point n → ℝ}
  {G V : Point n → Point n} {σ : ℝ → ℝ}

/-- An integrable density identifies the signed energy with its Bochner integral. -/
public theorem has_energy.eq_integral {J : EReal} (h : has_energy σ U u G J)
    (hi : IntegrableOn (fun x => ‖G x‖ ^ 2 / 2 + σ (u x)) U) :
    J = ((∫ x in U, ‖G x‖ ^ 2 / 2 + σ (u x) : ℝ) : EReal) := by
  rw [h.2.2, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, EReal.coe_sub,
    EReal.coe_ennreal_toReal hi.lintegral_lt_top.ne]
  exact congrArg (_ - ·) (EReal.coe_ennreal_toReal hi.neg.lintegral_lt_top.ne).symm

/-- A smooth variation preserves the trace pair for either sign of the parameter. -/
public theorem local_minimizer.energy_add_test (h : local_minimizer σ Ω u G)
    (hU : ASU.interior_region U Ω) (hφ : is_test U φ) (t : ℝ)
    (hi : IntegrableOn (fun x => σ (u x)) U)
    (hv : IntegrableOn (fun x => σ (u x + t * φ x)) U) :
    (∫ x in U, ‖G x‖ ^ 2 / 2) + (∫ x in U, σ (u x)) ≤
      (∫ x in U, ‖G x + t • gradient φ x‖ ^ 2 / 2) + (∫ x in U, σ (u x + t * φ x)) := by
  have ht : ASU.test U φ := hφ
  have hz := (ht.const_mul t).to_wp_zero le_rfl hU.1
  rw [funext (ht.gradient_const_mul t)] at hz
  have hu := h.1.2.2 _ hU
  obtain ⟨J, hJ, hcomp⟩ := h.2 _ hU
  obtain ⟨K, hK, hle⟩ := hcomp _ _ (hu.add hz.1) (by
    change ASU.wp_zero 2 U ((u + (fun x => t * φ x)) - u) ((G + t • gradient φ) - G)
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact hz)
  have hG := hu.2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hG
  have hG' := hG.add ((ht.memLp_gradient 2).const_smul t)
  have h1 := hG.norm.integrable_sq.div_const (2 : ℝ)
  have h2 : IntegrableOn (fun x => ‖G x + t • gradient φ x‖ ^ 2 / 2) U :=
    hG'.norm.integrable_sq.div_const (2 : ℝ)
  rw [hJ.eq_integral (h1.add hi), hK.eq_integral (h2.add hv), EReal.coe_le_coe_iff,
    integral_add h1 hi, integral_add h2 hv] at hle
  exact hle

/-- The directional derivative in a square-integrable direction. -/
public theorem hasDerivAt_quadratic_integral (hG : MemLp G 2 (volume.restrict U))
    (hV : MemLp V 2 (volume.restrict U)) :
    HasDerivAt (fun t : ℝ => ∫ x in U, ‖G x + t • V x‖ ^ 2 / 2)
      (∫ x in U, ⟪G x, V x⟫) 0 := by
  let F := fun (t : ℝ) x => ‖G x + t • V x‖ ^ 2 / 2
  let H := fun (t : ℝ) x => ⟪G x + t • V x, V x⟫
  let B := fun x => (‖G x‖ + ‖V x‖) * ‖V x‖
  have hi (t : ℝ) : IntegrableOn (F t) U :=
    (hG.add (hV.const_smul t)).norm.integrable_sq.div_const (2 : ℝ)
  have hg : AEStronglyMeasurable (H 0) (volume.restrict U) := by
    simp only [H, zero_smul, add_zero]
    exact hG.aestronglyMeasurable.inner hV.aestronglyMeasurable
  have hB : IntegrableOn B U := (hG.norm.add hV.norm).integrable_mul hV.norm
  have hbound (x : Point n) (t : ℝ) (ht : t ∈ ball (0 : ℝ) 1) : ‖H t x‖ ≤ B x := by
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) (norm_nonneg _))
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp ht).le
  have hd (x : Point n) (t : ℝ) : HasDerivAt (fun s => F s x) (H t x) t := by
    have he : HasDerivAt (fun s : ℝ => G x + s • V x) (V x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (V x)).const_add (G x)
    simpa only [F, H, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      he.norm_sq.div_const 2
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := H)
    (ball_mem_nhds (0 : ℝ) zero_lt_one) (.of_forall fun t => (hi t).aestronglyMeasurable)
    (hi 0) hg (.of_forall hbound) hB (.of_forall fun x t _ => hd x t)).2
  simpa only [H, zero_smul, add_zero] using he

end SurfaceEnergies
