/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
import Mathlib.Analysis.InnerProductSpace.Calculus
public import ASU.Background.STU.Definitions.IsTestFunctionOn
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Smooth cutoffs between concentric balls with a uniform quantitative gradient
bound. The transition ends strictly before the outer radius, so the topological
support lies inside the outer open ball. -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped NNReal Topology
namespace STU

/-- One positive universal constant bounds the gradients of smooth test cutoffs
between arbitrary concentric balls in every finite dimension. The cutoff is one
on the inner closed ball and has compact support inside the outer open ball. -/
theorem exists_uniform_test_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : E n) (r R : ℝ),
      0 < r → r < R → ∃ χ : E n → ℝ,
        is_test_function_on χ (Metric.ball a R) ∧
        (∀ x, χ x ∈ Set.Icc 0 1) ∧
        (∀ x ∈ Metric.closedBall a r, χ x = 1) ∧
        (∀ x, ‖gradient χ x‖ ≤ C / (R - r)) := by
  have hprofile : ∃ M : ℝ≥0, LipschitzWith M Real.smoothTransition := by
    have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    have hOn : ContDiffOn ℝ 1 Real.smoothTransition (Set.Icc (0 : ℝ) 1) :=
      h.contDiffOn
    obtain ⟨M, hM⟩ := hOn.exists_lipschitzOnWith (by norm_num)
      (convex_Icc (0 : ℝ) 1) isCompact_Icc
    refine ⟨M, ?_⟩
    simpa only [Function.comp_def, Set.domRestrict_apply,
      Real.smoothTransition.projIcc, mul_one] using
      hM.to_restrict.comp (LipschitzWith.projIcc (a := 0) (b := 1) zero_le_one)
  obtain ⟨M, hM⟩ := hprofile
  refine ⟨2 * ((M : ℝ) + 1), by positivity, ?_⟩
  intro n a r R hr hrR
  let b : ℝ := (r + R) / 2
  have hrb : r < b := by dsimp only [b]; linarith only [hrR]
  have hbR : b < R := by dsimp only [b]; linarith only [hrR]
  have hd : 0 < b - r := sub_pos.mpr hrb
  let χ : E n → ℝ := fun x => Real.smoothTransition ((b - ‖x - a‖) / (b - r))
  have hone (x : E n) (hx : x ∈ Metric.closedBall a r) : χ x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (one_le_div hd).mpr
    have hxnorm : ‖x - a‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    exact sub_le_sub_left hxnorm b
  have hzero (x : E n) (hx : b ≤ ‖x - a‖) : χ x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxa : x = a
    · subst x
      have heq : χ =ᶠ[𝓝 a] (fun _ => (1 : ℝ)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with y hy
        exact hone y (Metric.ball_subset_closedBall hy)
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hnorm : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y : E n => ‖y - a‖) x :=
        (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxa)
      exact Real.smoothTransition.contDiffAt.comp x
        ((contDiffAt_const.sub hnorm).div contDiffAt_const hd.ne')
  have hsupport : tsupport χ ⊆ Metric.closedBall a b := by
    apply closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    by_contra hxball
    have hxnorm : b < ‖x - a‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hxball
    exact (Function.mem_support.mp hx) (hzero x hxnorm.le)
  have hc : HasCompactSupport χ := by
    exact (isCompact_closedBall a b).of_isClosed_subset isClosed_closure hsupport
  let k : ℝ≥0 := ⟨(b - r)⁻¹, inv_nonneg.mpr hd.le⟩
  have hradial : LipschitzWith k (fun x : E n => (b - ‖x - a‖) / (b - r)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((b - ‖x - a‖) / (b - r)) ((b - ‖y - a‖) / (b - r)) ≤
      (b - r)⁻¹ * dist x y
    rw [Real.dist_eq, dist_eq_norm]
    have habs : |‖y - a‖ - ‖x - a‖| ≤ ‖x - y‖ := by
      calc
        |‖y - a‖ - ‖x - a‖| ≤ ‖(y - a) - (x - a)‖ :=
          abs_norm_sub_norm_le (y - a) (x - a)
        _ = ‖y - x‖ := by congr 1; abel
        _ = ‖x - y‖ := norm_sub_rev y x
    have heq : (b - ‖x - a‖) / (b - r) - (b - ‖y - a‖) / (b - r) =
        (‖y - a‖ - ‖x - a‖) / (b - r) := by ring
    rw [heq, abs_div, abs_of_pos hd, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right habs hd.le
  have hχlip : LipschitzWith (M * k) χ := by
    simpa only [Function.comp_def, χ] using hM.comp hradial
  have hgradient (x : E n) : ‖gradient χ x‖ ≤ (M : ℝ) * (b - r)⁻¹ := by
    have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hχlip
    have heq : ‖gradient χ x‖ = ‖fderiv ℝ χ x‖ := by
      rw [← toDual_gradient]
      exact ((InnerProductSpace.toDual ℝ (E n)).norm_map _).symm
    rw [heq]
    change ‖fderiv ℝ χ x‖ ≤ (M : ℝ) * (b - r)⁻¹ at h
    exact h
  refine ⟨χ, ⟨hsmooth, hc, hsupport.trans (Metric.closedBall_subset_ball hbR)⟩,
    ?_, hone, ?_⟩
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x
    calc
      ‖gradient χ x‖ ≤ (M : ℝ) * (b - r)⁻¹ := hgradient x
      _ = (2 * (M : ℝ)) / (R - r) := by
        have heq : b - r = (R - r) / 2 := by dsimp only [b]; ring
        rw [heq, inv_div]
        ring
      _ ≤ (2 * ((M : ℝ) + 1)) / (R - r) :=
        div_le_div_of_nonneg_right (by linarith only) (sub_pos.mpr hrR).le

end STU
