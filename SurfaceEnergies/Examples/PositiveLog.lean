module

public import SurfaceEnergies.Frozen.NoLinearGrowth
public import SurfaceEnergies.Frozen.LogLipschitz
import SurfaceEnergies.Supporting.LogMoment
import SurfaceEnergies.Analysis.WeightMoments
import SurfaceEnergies.Analysis.HarmonicMinimizer
import ASU.Analysis.ConstantFlux
import ASU.Analysis.SobolevAffine
import ASU.Analysis.SobolevLocality
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A positive affine minimizer of the logarithmic energy

The potential vanishes on the affine profile but may have infinite
integral for a competitor. Its nonnegativity suffices for comparison.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies.Examples

private theorem add_log_potential {U : Set (Point 1)} {u : Point 1 → ℝ}
    {G : Point 1 → Point 1} {J : EReal}
    (hw : ASU.wp 2 U u G) (he : has_energy (fun _ => 0) U u G J) :
    ∃ K : EReal, has_energy logPotential U u G K ∧ J ≤ K ∧
      ((∀ x ∈ U, 1 < u x) → J = K) := by
  have hσ := (log_moment 1 zero_lt_one).2 one_lt_two
  let F := fun x => ‖G x‖ ^ 2 / 2 + logPotential (u x)
  have hf : AEMeasurable F (volume.restrict U) :=
    ((hw.2.2.2.1.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ)).div_const 2).add
      (hσ.measurable.comp_aemeasurable hw.2.2.1.aestronglyMeasurable.aemeasurable)
  have hz (x : Point 1) : ENNReal.ofReal (-(‖G x‖ ^ 2 / 2)) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) zero_le_two))
  have hz' (x : Point 1) : ENNReal.ofReal (-F x) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (add_nonneg
      (div_nonneg (sq_nonneg _) zero_le_two) (hσ.2.2.1 _)))
  have hJ : J = ((∫⁻ x in U, ENNReal.ofReal (‖G x‖ ^ 2 / 2)) : EReal) := by
    simpa only [add_zero, hz, lintegral_zero, EReal.coe_ennreal_zero, sub_zero] using he.2.2
  have hn : (∫⁻ x in U, ENNReal.ofReal (-F x)) = 0 := by simp only [hz', lintegral_zero]
  refine ⟨((∫⁻ x in U, ENNReal.ofReal (F x)) : ℝ≥0∞),
    ⟨hf, Or.inr (ne_top_of_le_ne_top ENNReal.zero_ne_top hn.le), ?_⟩, ?_, ?_⟩
  · change (_ : EReal) = (_ : EReal) - (((∫⁻ x in U, ENNReal.ofReal (-F x)) : ℝ≥0∞) : EReal)
    rw [hn, EReal.coe_ennreal_zero, sub_zero]
  · rw [hJ, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (hσ.2.2.1 _))
  intro hp
  rw [hJ]
  apply congrArg (fun r : ℝ≥0∞ => (r : EReal))
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hw.2.1.measurableSet] with x hx
  unfold F logPotential
  rw [ite_eq_right (fun h => (hp x hx).not_gt h.2), add_zero]

/-- The affine function lies entirely above the cutoff and has a unit weak gradient. -/
public theorem positive_log_minimizer :
    let d : Point 1 := EuclideanSpace.single 0 1
    let u := fun y => 2 + ⟪d, y⟫
    let B := ball (0 : Point 1) 1
    ‖d‖ = 1 ∧ (∀ x ∈ B, 1 < u x) ∧
      local_minimizer logPotential B u (fun _ => d) := by
  intro d u B
  have hd : ‖d‖ = 1 := by
    unfold d EuclideanSpace.single
    rw [PiLp.norm_single, norm_one]
  have hp (x) (hx : x ∈ B) : 1 < u x := by
    have h : |⟪d, x⟫| < 1 := (abs_real_inner_le_norm d x).trans_lt (by
      rw [hd, one_mul]
      exact mem_ball_zero_iff.mp hx)
    unfold u
    linarith only [(abs_lt.mp h).1]
  have hw : ASU.wp 2 B u (fun _ => d) := ASU.wp_affine le_rfl isOpen_ball isBounded_ball 2 d
  have hm := local_minimizer_of_harmonic hw.to_wp_loc
    (fun _ ht => ASU.test.integral_gradient_eq_zero ht d)
  refine ⟨hd, hp, hw.to_wp_loc, ?_⟩
  intro U hU
  obtain ⟨J, hJ, hcmp⟩ := hm.2 U hU
  obtain ⟨K, hK, -, he⟩ := add_log_potential (hm.1.2.2 U hU) hJ
  refine ⟨J, (he fun x hx => hp x (hU.subset hx)).symm ▸ hK, ?_⟩
  intro v H hv hz
  obtain ⟨L, hL, hle⟩ := hcmp v H hv hz
  obtain ⟨M, hM, hl, -⟩ := add_log_potential hv hL
  exact ⟨M, hM, hle.trans hl⟩

private theorem ball_smooth : smooth_domain (ball (0 : Point 1) 1) := by
  refine ⟨isOpen_ball, ⟨⟨0, mem_ball_self zero_lt_one⟩, isPreconnected_ball⟩, isBounded_ball, ?_⟩
  intro x hx
  have hn : ‖x‖ = 1 := by
    simpa only [frontier_ball (0 : Point 1) (one_ne_zero : (1 : ℝ) ≠ 0), mem_sphere,
      dist_zero_right] using hx
  refine ⟨univ, isOpen_univ, mem_univ _, fun y => ‖y‖ ^ 2 - 1,
    (contDiffOn_id.norm_sq ℝ).sub contDiffOn_const, by simp [hn], ?_, ?_⟩
  · rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1:ℝ)).fderiv]
    intro he
    have h := DFunLike.congr_fun he x
    norm_num [innerSL_apply_apply, real_inner_self_eq_norm_sq, hn] at h
  intro y _
  rw [mem_ball_zero_iff]
  constructor <;> intro hy <;> nlinarith [norm_nonneg y]

/-- Theorem 5.1 supplies a representative. The free boundary is empty in
this example, so its quantified conclusion has no contact point to test. -/
public theorem positive_log_no_linear_growth :
    let d : Point 1 := EuclideanSpace.single 0 1
    let u := fun y => 2 + ⟪d, y⟫
    let B := ball (0 : Point 1) 1
    ∃ f : Point 1 → ℝ, ASU.representative B u f ∧
      let F := ASU.free_boundary B f
      F = ∅ ∧ ∀ z ∈ F, ¬ ∃ L : ℝ, 0 < L ∧
        ∀ x ∈ ball z (1/2) ∩ B, f x ≤ L * infDist x F := by
  intro d u B
  obtain ⟨-, hp, hm⟩ := positive_log_minimizer
  have hc : Continuous u := continuous_const.add (continuous_const.inner continuous_id)
  have hne : ¬ (u =ᵐ[volume.restrict B] 0) := by
    intro he
    have heq := Measure.eqOn_open_of_ae_eq he isOpen_ball hc.continuousOn
      (continuousOn_const (c := 0))
    have h := heq (mem_ball_self zero_lt_one)
    norm_num [u] at h
  have hpos : ∀ᵐ x ∂volume.restrict B, 0 ≤ u x :=
    (ae_restrict_mem hm.1.2.1.measurableSet).mono fun x hx => zero_le_one.trans (hp x hx).le
  obtain ⟨f, hf, h⟩ := no_linear_growth 1 B ball_smooth _ _ hne hpos hm
  refine ⟨f, hf, ?_, h⟩
  have he := Measure.eqOn_open_of_ae_eq hf.1 isOpen_ball hf.2 hc.continuousOn
  have hs : {x | x ∈ B ∧ 0 < f x} = B := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, by rw [he hx]; exact zero_lt_one.trans (hp x hx)⟩⟩
  rw [ASU.free_boundary, hs]
  exact Set.eq_empty_of_forall_notMem fun _ hx => hx.1.2 (hm.1.2.1.interior_eq.symm ▸ hx.2)

/-- Theorem 5.2 at two distinct interior points. The increment equals 1/4
and the norm in the bound is exactly the scalar L² norm on the larger ball. -/
public theorem positive_log_lipschitz :
    let d : Point 1 := EuclideanSpace.single 0 1
    let u := fun y => 2 + ⟪d, y⟫
    let q := (1/4 : ℝ) • d
    let B := fun s => ball (0 : Point 1) s
    q ∈ B (1/2) ∧ dist q 0 = 1/4 ∧
      ∃ C L : ℝ, 0 < C ∧ 0 ≤ L ∧ eLpNorm u 2 (volume.restrict (B (3/4))) = ENNReal.ofReal L ∧
        ∃ f : Point 1 → ℝ, (f =ᵐ[volume.restrict (B 1)] u) ∧ ASU.representative (B (1/2)) u f ∧
          f q - f 0 = 1/4 ∧
          1/4 ≤ C * (1 + L) * (1/4 * Real.log (Real.exp 1 / (1/4))) := by
  intro d u q B
  obtain ⟨hd, hp, hm⟩ := positive_log_minimizer
  have hpos : ∀ᵐ x ∂volume.restrict (B 1), 0 ≤ u x :=
    (ae_restrict_mem hm.1.2.1.measurableSet).mono fun x hx => zero_le_one.trans (hp x hx).le
  obtain ⟨C, hC, h⟩ := log_lipschitz 1
  obtain ⟨f, he, hf, L, hL, hnorm, hbound⟩ := h u _ hpos hm
  change ‖d‖ = 1 at hd
  have hdist : dist q 0 = 1/4 := by norm_num [q, norm_smul, hd]
  have hq : q ∈ B (1/2) := by rw [mem_ball, hdist]; norm_num
  have hz : (0 : Point 1) ∈ B (1/2) := mem_ball_self (by norm_num)
  have hc : Continuous u := continuous_const.add (continuous_const.inner continuous_id)
  have heq := Measure.eqOn_open_of_ae_eq hf.1 isOpen_ball hf.2 hc.continuousOn
  have hinc : f q - f 0 = 1/4 := by
    rw [heq hq, heq hz]
    norm_num [u, q, real_inner_smul_right, real_inner_self_eq_norm_sq, hd]
  refine ⟨hq, hdist, C, L, hC, hL, hnorm, f, he, hf, hinc, ?_⟩
  have hn : q ≠ 0 := dist_pos.mp (by rw [hdist]; norm_num)
  have hb := hbound q hq 0 hz
  rw [ite_eq_right hn, hdist, hinc, abs_of_pos (by norm_num : (0 : ℝ) < 1/4)] at hb
  exact hb

end SurfaceEnergies.Examples
