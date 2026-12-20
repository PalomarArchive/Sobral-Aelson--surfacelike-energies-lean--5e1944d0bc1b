module

public import SurfaceEnergies.Frozen.IsTest
import SurfaceEnergies.Analysis.AnnularSmoothing
import SurfaceEnergies.Analysis.AnnularStrict
import SurfaceEnergies.Analysis.AnnularContact
import Mathlib.Tactic.Linarith

/-! # From a distributional Laplacian inequality to lower touching tests

A strict quadratic perturbation gives a gap at the boundary. Uniform convergence
keeps the minimum in the interior, where the second derivative test applies.
-/

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {f g q : Point n → ℝ} {P : Set (Point n)} {x : Point n}

private theorem annular_local_bound {c : ℝ} {K : Set (Point n)}
    (hg : ContinuousOn g P) (hc : ∀ z ∈ K, g z ≤ c)
    (hweak : ∀ φ, is_test P φ → (∀ z ∈ P, 0 ≤ φ z) →
      (∫ z in P, f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i)) ≤
        ∫ z in P, g z * φ z)
    (ho : IsOpen P) (φ : Point n → ℝ) (hφ : is_test P φ)
    (hn : ∀ z ∈ P, 0 ≤ φ z) (hs : tsupport φ ⊆ K) :
    (∫ z in P, f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i)) ≤
      c * (∫ z in P, φ z) := by
  refine (hweak φ hφ hn).trans ?_
  rw [← integral_const_mul]
  have hi : Integrable (fun w => g w * φ w) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right g φ).trans (subset_tsupport φ))).mp
    exact ((hg.mono hφ.2.2).mul hφ.1.continuous.continuousOn).integrableOn_compact hφ.2.1
  have hj : Integrable (fun w => c * φ w) :=
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).const_mul c
  refine setIntegral_mono_on hi.integrableOn hj.integrableOn ho.measurableSet ?_
  intro w hw
  by_cases h : w ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right (hc w (hs h)) (hn w hw)
  rw [image_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero]

private theorem annular_interior_contact {u : Point n → ℝ} {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hm : ∀ w ∈ closedBall x r, f x - q x ≤ f w - q w)
    (hc : ContinuousOn u (closedBall x r)) (hq : ContinuousOn q (closedBall x r))
    (hu : ∀ w ∈ closedBall x r, |u w - f w| ≤ a * r ^ 2 / 4) :
    ∃ z ∈ ball x r, IsLocalMin (fun w => u w - (q w - a * ‖w - x‖ ^ 2)) z := by
  have hx := mem_closedBall_self (x := x) hr.le
  have h : ContinuousOn (fun w => u w - (q w - a * ‖w - x‖ ^ 2)) (closedBall x r) :=
    hc.sub (hq.sub (continuousOn_const.mul
      (((continuous_id.sub continuous_const).norm.pow 2).continuousOn)))
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x, hx⟩ h
  have hz' : z ∈ ball x r := by
    refine mem_ball.mpr ((mem_closedBall.mp hz).lt_of_ne ?_)
    intro he
    have hzx : u z - (q z - a * ‖z - x‖ ^ 2) ≤ u x - (q x - a * ‖x - x‖ ^ 2) := hmin hx
    rw [← dist_eq_norm, he, sub_self, norm_zero] at hzx
    linarith only [(abs_le.mp (hu z hz)).1, (abs_le.mp (hu x hx)).2, hzx, hm z hz,
      mul_pos ha (sq_pos_of_pos hr)]
  exact ⟨z, hz', hmin.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hz')
    ball_subset_closedBall)⟩

/-- A continuous distributional supersolution satisfies the pointwise test
inequality at every lower contact. Only continuous source terms are used. -/
public theorem coordinate_laplacian_le_of_distribution (ho : IsOpen P)
    (hf : ContinuousOn f P) (hg : ContinuousOn g P)
    (hweak : ∀ φ, is_test P φ → (∀ z ∈ P, 0 ≤ φ z) →
      (∫ z in P, f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i)) ≤
        ∫ z in P, g z * φ z)
    (hx : x ∈ P) (hq : ContDiffAt ℝ 2 q x) (hm : IsLocalMin (fun w => f w - q w) x) :
    (∑ i : Fin n, gradient (fun w => gradient q w i) x i) ≤ g x := by
  by_contra! hbad
  obtain ⟨c, hc, hc'⟩ := exists_between hbad
  obtain ⟨a, ha, hQ⟩ := exists_strict_lower_test hq hc'
  let Q := fun w => q w - a * ‖w - x‖ ^ 2
  have hN : ∀ᶠ z in 𝓝 x,
      z ∈ P ∧ g z < c ∧ f x - q x ≤ f z - q z ∧ ContinuousAt q z ∧
      ContDiffAt ℝ 2 Q z ∧ c < ∑ i : Fin n, gradient (fun w => gradient Q w i) z i := by
    filter_upwards [ho.mem_nhds hx, (hg.continuousAt (ho.mem_nhds hx)).eventually
      (gt_mem_nhds hc), hm, hq.eventually (by simp), hQ] with w hw hw' hmw hqw hQw
    exact ⟨hw, hw', hmw, hqw.continuousAt, hQw⟩
  obtain ⟨R, hR, hK⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hN
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hsub : closedBall x r ⊆ closedBall x R := closedBall_subset_closedBall hrR.le
  obtain ⟨u, hu, hub⟩ := annular_smooth_laplacian_le (x := x) (c := c) hrR
    (fun z hz => (@hK z hz).1) hf
    (annular_local_bound hg (fun z hz => (@hK z hz).2.1.le) hweak ho)
    (show 0 < a * r ^ 2 / 4 by positivity)
  obtain ⟨z, hz, hmin⟩ := annular_interior_contact (x := x) ha hr
    (fun z hz => (@hK z (hsub hz)).2.2.1) hu.continuous.continuousOn
    (fun z hz => (@hK z (hsub hz)).2.2.2.1.continuousWithinAt)
    (fun z hz => (hub z hz).1)
  obtain ⟨hreg, hlt⟩ := (@hK z (hsub (ball_subset_closedBall hz))).2.2.2.2
  exact hlt.not_ge ((laplacian_le_of_lower_contact (hu.of_le (by simp)).contDiffAt
    hreg hmin).trans (hub z (ball_subset_closedBall hz)).2)

end SurfaceEnergies
