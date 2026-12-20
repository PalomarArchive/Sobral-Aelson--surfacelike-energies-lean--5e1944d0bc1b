module

public import SurfaceEnergies.Frozen.HolderAndPrecompact
import SurfaceEnergies.Examples.AffineBalls
import ASU.Analysis.SobolevAffine
import SurfaceEnergies.Analysis.Energy
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # An alternating sequence of affine minimizers in Remark 3.1 -/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies.Examples

/-- Both the nonzero increment and the separation of the first two terms
hold for the representatives supplied by the theorem. -/
public theorem alternating_affine :
    let d : Point 1 := EuclideanSpace.single 0 1
    let B := ball (0 : Point 1) 1
    let q := (1 / 8 : ℝ) • d
    let u := fun x => 1 + ⟪d, x⟫
    let v := fun x => 1 + ⟪-d, x⟫
    ∃ f : Point 1 → ℝ, ASU.representative (ball 0 (1/4)) u f ∧
      ∃ A : ℝ, 0 ≤ A ∧ 1/8 ≤ A * Real.sqrt (dist q 0) ∧
        ∃ h : ℕ → Point 1 → ℝ, ∃ hh : ∀ k, ASU.representative B (if k % 2 = 0 then u else v) (h k),
           h 1 q < h 0 q ∧ IsCompact (closure (Set.range (fun k =>
             (⟨B.domRestrict (h k), continuousOn_iff_continuous_domRestrict.mp (hh k).2⟩ : C(↥B, ℝ))))) := by
  intro d B q u v
  have hd : ‖d‖ = 1 := by
    unfold d EuclideanSpace.single
    rw [PiLp.norm_single, norm_one]
  obtain ⟨hpos, hmin, _⟩ := affine_unit_data d hd
  obtain ⟨C, hC, hbound, hseq⟩ := holder_and_precompact 1 1 zero_lt_one one_lt_two
  obtain ⟨b, hb, -, hu⟩ := hbound _ zero_admissible_one
  obtain ⟨f, -, hf, A, hA, hmod, -⟩ := hu u _ hpos hmin
  let I := ball (0 : Point 1) (1/4)
  have hq : q ∈ I := by norm_num [I,q,mem_ball_zero_iff, norm_smul,hd]
  have hz : (0 : Point 1) ∈ I := mem_ball_self (by norm_num)
  have hc : Continuous u := continuous_const.add (continuous_const.inner continuous_id)
  have he : EqOn f u I := Measure.eqOn_open_of_ae_eq hf.1 isOpen_ball hf.2 hc.continuousOn
  refine ⟨f,hf,A,hA,?_,?_⟩
  · have h := hmod q hq 0 hz
    rw [he hq,he hz] at h
    norm_num [u,q,real_inner_smul_right,real_inner_self_eq_norm_sq,hd] at h ⊢
    exact h
  obtain ⟨hpos', hmin', _⟩ := affine_unit_data (-d) (by rw [norm_neg,hd])
  obtain ⟨w, hw, hg⟩ := exists_h1_of_wp (U := B) (ASU.wp_affine le_rfl isOpen_ball isBounded_ball 1 d)
  obtain ⟨w', hw', hg'⟩ := exists_h1_of_wp (U := B) (ASU.wp_affine le_rfl isOpen_ball isBounded_ball 1 (-d))
  have hwpos : ∀ᵐ x ∂volume.restrict B, 0 ≤ w.val.1 x := by
    filter_upwards [hw,hpos] with x hx hx'
    exact hx ▸ hx'
  have hwpos' : ∀ᵐ x ∂volume.restrict B, 0 ≤ w'.val.1 x := by
    filter_upwards [hw',hpos'] with x hx hx'
    exact hx ▸ hx'
  let seq := fun k : ℕ => if k % 2 = 0 then w else w'
  let H := fun p : H1 B => Real.sqrt (‖p.val.1‖ ^ 2 + ‖p.val.2‖ ^ 2) + b
  obtain ⟨z, hz, hcomp⟩ := hseq (fun _ => fun _ => 0) seq (by
    intro k
    unfold seq
    split
    · exact ⟨zero_admissible_one,hwpos,hmin.congr hw hg⟩
    · exact ⟨zero_admissible_one,hwpos',hmin'.congr hw' hg'⟩)
    ⟨max (H w) (H w'),by
      intro k
      refine ⟨b,hb,?_⟩
      change H (seq k) ≤ _
      unfold seq
      split
      · exact le_max_left _ _
      · exact le_max_right _ _⟩
  have hr (k : ℕ) : ASU.representative B (if k % 2 = 0 then u else v) (z k) := by
    refine ⟨(hz k).1.trans ?_, (hz k).2⟩
    unfold seq
    split
    · exact hw.symm
    · exact hw'.symm
  refine ⟨z, hr, ?_, hcomp⟩
  have hqB : q ∈ B := (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1)) hq
  have hc' : Continuous v := continuous_const.add (continuous_const.inner continuous_id)
  have ha : ASU.representative B u (z 0) := by simpa using hr 0
  have hb' : ASU.representative B v (z 1) := by simpa using hr 1
  rw [Measure.eqOn_open_of_ae_eq ha.1 isOpen_ball ha.2 hc.continuousOn hqB,
    Measure.eqOn_open_of_ae_eq hb'.1 isOpen_ball hb'.2 hc'.continuousOn hqB]
  norm_num [u,v,q,inner_neg_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hd]

end SurfaceEnergies.Examples
