module

public import SurfaceEnergies.Frozen.SmallOrBoundedGradient
public import SurfaceEnergies.Supporting.ScaledComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.OpenPos
import ASU.Analysis.SobolevLocality
import ASU.Analysis.SobolevAffine
import SurfaceEnergies.Analysis.EighthData

/-! # The upper cutoff on the entire ball

For the constant minimizer one the small branch is impossible. The
gradient estimate follows from Lemma 5.1, and scaled comparison supplies
the vanishing trace at equality. -/

open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace SurfaceEnergies.Examples

private theorem log_one : local_minimizer logPotential (ball (0 : Point 1) 1) (fun _ => 1) (fun _ => 0) := by
  have hu : ASU.wp 2 (ball (0 : Point 1) 1) (fun _ => 1) (fun _ => 0) := by
    simpa only [inner_zero_left,add_zero] using (ASU.wp_affine (p := 2) le_rfl isOpen_ball isBounded_ball 1 (0 : Point 1))
  refine ⟨hu.to_wp_loc, ?_⟩
  intro U hU
  refine ⟨0, ?_, ?_⟩
  · simp [has_energy, logPotential, aemeasurable_const]
  intro v G hv _ht
  let F := fun x => ‖G x‖ ^ 2 / 2 + logPotential (v x)
  have hm : Measurable logPotential := by
    unfold logPotential
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id |>.inter
      (measurableSet_lt measurable_id measurable_const))
      measurable_id.inv.log measurable_const
  have hf : AEMeasurable F (volume.restrict U) :=
    ((hv.2.2.2.1.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ)).div_const 2).add
      (hm.comp_aemeasurable hv.2.2.1.aestronglyMeasurable.aemeasurable)
  have hn : ∀ x, 0 ≤ F x := by
    intro x
    apply add_nonneg (by positivity : 0 ≤ ‖G x‖ ^ 2 / 2)
    unfold logPotential
    split
    · rename_i h
      exact Real.log_nonneg ((one_lt_inv₀ h.1).mpr h.2).le
    · exact le_rfl
  have hz : (∫⁻ x in U, ENNReal.ofReal (-F x)) = 0 := by
    have hzero (x : Point 1) : ENNReal.ofReal (-F x) = 0 :=
      ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hn x))
    simp only [hzero, lintegral_zero]
  refine ⟨((∫⁻ x in U, ENNReal.ofReal (F x)) : ℝ≥0∞), ⟨hf, Or.inr ?_, ?_⟩,
    EReal.coe_ennreal_nonneg _⟩
  · exact ne_top_of_le_ne_top ENNReal.zero_ne_top hz.le
  · change (_ : EReal) = (_ : EReal) - (((∫⁻ x in U, ENNReal.ofReal (-F x)) : ℝ≥0∞) : EReal)
    rw [hz, EReal.coe_ennreal_zero, sub_zero]

private theorem small_r {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧ r ^ 2 / 1 ^ 2 * Real.log (Real.exp 1 / r) ≤ ε := by
  let r := min (1/8) (ε / Real.exp 1)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  calc
    _ ≤ r ^ 2 / 1 ^ 2 * (Real.exp 1 / r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.log_le_sub_one_of_pos (show 0 < Real.exp 1 / r by positivity)]
    _ = r * Real.exp 1 := by field_simp
    _ ≤ ε := (le_div_iff₀ (Real.exp_pos _)).mp (min_le_right _ _)

private theorem contact_data {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/8) :
    local_minimizer (fun t => r^2/1^2 * logPotential (1*t))
      (ball (0 : Point 1) 1) (fun _ => 1) (fun _ => 0) := by
  simpa only [div_one,smul_zero] using
    (log_eighth_rescale log_one (mem_ball_self (by norm_num)) hr hr' zero_lt_one).2

public theorem cutoff_positive_branch :
    ∃ H : Fin (1 : ℕ+) → Point 1 → ℝ, ∀ᵐ x ∂volume.restrict (ball 0 (1/4)), (∑ i, H i x) = 0 := by
  obtain ⟨ε,C,c,hε,_,_,_,h⟩ := scaled_comparison 1
  obtain ⟨r,hr,hr',hq⟩ := small_r hε
  obtain ⟨_,_,h',_,_,_,_,f,_,_,hf,_,_,_,_,hbig⟩ := h r 1 hr (by linarith) zero_lt_one hq _ _
    (.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) (contact_data hr hr')
  have he : EqOn f (fun _ => 1) (ball (0 : Point 1) (1/3)) :=
    Measure.eqOn_open_of_ae_eq hf.1 isOpen_ball hf.2 continuousOn_const
  obtain ⟨_,_,_,⟨H,_,htrace⟩,_⟩ := hbig ⟨0,mem_ball_self (by norm_num), by
      rw [he (mem_ball_self (by norm_num))]; norm_num⟩
  refine ⟨H, ?_⟩
  filter_upwards [htrace, ae_restrict_mem measurableSet_ball] with x hx hx'
  rw [hx, he (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/3) hx')]
  norm_num

public theorem lemma_contact :
    ∃ C : ℝ, 0 < C ∧ eLpNorm (fun _ : Point 1 => (0 : Point 1)) ⊤
      (volume.restrict (ball 0 (1/8))) ≤ ENNReal.ofReal C := by
  obtain ⟨ε,C,hε,hC,h⟩ := small_or_bounded_gradient 1
  obtain ⟨r,hr,hr',hq⟩ := small_r hε
  obtain ⟨f,_,hf,hb⟩ := h r 1 hr (by linarith) zero_lt_one hq _ _
    (.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) (contact_data hr hr')
  refine ⟨C,hC,hb.resolve_left ?_⟩
  intro hsmall
  have he : EqOn f (fun _ => 1) (ball (0 : Point 1) (1/8)) :=
    Measure.eqOn_open_of_ae_eq hf.1 isOpen_ball hf.2 continuousOn_const
  have hh := hsmall 0 (mem_ball_self (by norm_num))
  rw [he (mem_ball_self (by norm_num))] at hh
  norm_num at hh

end SurfaceEnergies.Examples
