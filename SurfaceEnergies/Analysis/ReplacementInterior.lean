module

public import SurfaceEnergies.Analysis.ReplacementEnergy
import ASU.Analysis.WeakTestExtension
import ASU.Analysis.ZeroCutoff
import ASU.Analysis.EulerVariation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-! # Interior energy of a bounded harmonic replacement

The weak equation can be tested with η²h by applying the compact multiplier
lemma twice. A square completion controls the inner Dirichlet integral in
terms of the cutoff alone, in every positive dimension.
-/

open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+}

private theorem cutoff_gradient_sq_le (H K : Point n) (η t : ℝ)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    η ^ 2 * ‖H‖ ^ 2 ≤
      2 * ⟪H, η • (η • H + t • K) + (η * t) • K⟫ + 4 * ‖K‖ ^ 2 := by
  have hs := sq_nonneg ‖η • H + (2 * t) • K‖
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow ‖2 * t‖,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right] at hs
  have hm : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [hs, mul_le_mul_of_nonneg_right hm (sq_nonneg ‖K‖)]

/-- Uniform local energy bound for any replacement taking values in [0,1].
No dependence on its exterior trace or exterior gradient norm is needed. -/
public theorem exists_replacement_interior_energy (z : Point n)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u h : H1 (ball z R), is_replacement u h →
      (∀ᵐ x ∂volume.restrict (ball z R), 0 ≤ h.val.1 x ∧ h.val.1 x ≤ 1) →
      (∫ x in ball z r, ‖h.val.2 x‖ ^ 2) ≤ C := by
  obtain ⟨s, hs, hsR⟩ := exists_between hrR
  let η : ContDiffBump z := ⟨r, s, hr, hs⟩
  have hη : ASU.test (ball z R) η :=
    ⟨η.contDiff, η.hasCompactSupport, η.tsupport_eq.subset.trans (closedBall_subset_ball hsR)⟩
  have hi := (hη.memLp_gradient 2).norm.integrable_sq
  refine ⟨4 * ∫ x in ball z R, ‖gradient η x‖ ^ 2,
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _), ?_⟩
  intro u h hh hb
  have ht := (h.wp.mul_test_zero measure_ball_lt_top hη).1.mul_test_zero
    measure_ball_lt_top hη
  obtain ⟨hI, he⟩ := ((is_replacement_iff_asu u h).mp hh).test_zero
    measure_ball_lt_top.ne ht
  simp only [add_zero, sub_self, Real.rpow_zero, one_mul, Pi.add_apply] at hI he
  let A := fun x => ⟪h.val.2 x, η x • (η x • h.val.2 x + h.val.1 x • gradient η x) +
    (η x * h.val.1 x) • gradient η x⟫
  let W := fun x => 2 * A x + 4 * ‖gradient η x‖ ^ 2
  have hA : Integrable A (volume.restrict (ball z R)) := hI
  have hW : IntegrableOn W (ball z R) := (hA.const_mul 2).add (hi.const_mul 4)
  have hmaj : ∀ᵐ x ∂volume.restrict (ball z R),
      η x ^ 2 * ‖h.val.2 x‖ ^ 2 ≤ W x :=
    hb.mono fun x hx => cutoff_gradient_sq_le _ _ _ _ hx
  have hnn : 0 ≤ᵐ[volume.restrict (ball z R)] W :=
    hmaj.mono fun x hx => (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hx
  have hsub : ball z r ⊆ ball z R := ball_subset_ball hrR.le
  have hsmall : IntegrableOn (fun x => ‖h.val.2 x‖ ^ 2) (ball z r) :=
    ((Lp.memLp h.val.2).norm.integrable_sq).mono_measure (Measure.restrict_mono_set _ hsub)
  refine le_trans (integral_mono_ae hsmall (hW.mono_set hsub) ?_) ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hmaj,
      ae_restrict_mem measurableSet_ball] with x hx hy
    simpa only [η.one_of_mem_closedBall (ball_subset_closedBall hy), one_pow, one_mul]
      using hx
  refine (setIntegral_mono_set hW hnn (Eventually.of_forall hsub)).trans_eq ?_
  change (∫ x in ball z R, A x) = 0 at he
  unfold W
  rw [integral_add (hA.const_mul 2) (hi.const_mul 4), integral_const_mul,
    integral_const_mul, he, mul_zero, zero_add]

end SurfaceEnergies
