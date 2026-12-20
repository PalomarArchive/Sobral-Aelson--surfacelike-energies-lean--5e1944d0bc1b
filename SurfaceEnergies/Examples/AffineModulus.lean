module

public import SurfaceEnergies.Frozen.UniversalRegularity
import SurfaceEnergies.Examples.AffineBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum

/-! # A nonconstant application on a translated interval -/

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies.Examples

/-- The representative retains the exact increment at a distance above 1/8. -/
public theorem affine_modulus :
    let d : Point 1 := EuclideanSpace.single 0 1
    let r : ℝ := 3 / 16
    let q := r • d
    let u := fun x => 1 + ⟪d, x⟫
    let G := fun _ : Point 1 => d
    let D := ball (0 : Point 1) (1/4)
    ∃ c : ℝ, 0 < c ∧ ∃ v : Point 1 → ℝ, (v =ᵐ[volume.restrict (ball 0 1)] u) ∧
      ASU.representative D u v ∧ ∃ L : ℝ, 0 ≤ L ∧
      eLpNorm G 2 (volume.restrict (ball 0 (3/4))) = ENNReal.ofReal L ∧
      q ∈ D ∧ 1 / 8 < dist q 0 ∧ |v q - v 0| = r ∧
      ∃ m, has_modulus (fun _ => 0) 1 r m ∧ r ≤ c * (1 + L) * m := by
  intro d r q u G D
  have hd : ‖d‖ = 1 := by
    unfold d EuclideanSpace.single
    rw [PiLp.norm_single, norm_one]
  have hqd : dist q 0 = r := by norm_num [q, r, norm_smul, hd]
  have hq : q ∈ D := by rw [mem_ball, hqd]; norm_num [r]
  have hz : (0 : Point 1) ∈ D := mem_ball_self (by norm_num)
  have hne : q ≠ 0 := dist_pos.mp (by rw [hqd]; norm_num [r])
  obtain ⟨hu, hm, _⟩ := Examples.affine_unit_data d hd
  obtain ⟨c, hc, reg⟩ := SurfaceEnergies.universal_regularity 1 1 zero_lt_one one_lt_two
  obtain ⟨v, hv, rep, L, hL, normL, est⟩ := reg (fun _ => 0) Examples.zero_admissible_one u G hu hm
  have hucont : Continuous u := continuous_const.add (continuous_const.inner continuous_id)
  have heq : EqOn v u D := Measure.eqOn_open_of_ae_eq rep.1 isOpen_ball rep.2 hucont.continuousOn
  have hdiff : |v q - v 0| = r := by
    rw [heq hq, heq hz]
    norm_num [u, q, r, real_inner_smul_right, real_inner_self_eq_norm_sq, hd]
  refine ⟨c, hc, v, hv, rep, L, hL, normL, hq, by rw [hqd]; norm_num [r], hdiff, ?_⟩
  rcases est q hq 0 hz with h | ⟨_, m, hmod, hest⟩
  · exact (hne h.1).elim
  rw [hqd] at hmod
  rw [hdiff] at hest
  exact ⟨m, hmod, hest⟩

end SurfaceEnergies.Examples
