/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.HasWeakGradientOn
public import ASU.Background.STU.Definitions.OpenBall
import ASU.Background.STU.Analysis.WeakCutoffGlobal
import ASU.Background.STU.Analysis.QuantitativeCutoff

/-! Global L² localization of a weak pair for interior convolution.
The pointwise cutoff argument follows the one in `WeakBallPoincare`. -/

public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace STU

/-- A single global weak L² pair agrees with both original fields at every
point of the open ball of three quarters the radius. -/
theorem exists_buffered_global_weak_pair_two {n : ℕ} {R : ℝ} (hR : 0 < R)
    {h : E n → ℝ} {k : E n → E n}
    (hweak : has_weak_gradient_on h k (openBall (0 : E n) R))
    (hh : MemLp h 2 (volume.restrict (openBall (0 : E n) R)))
    (hk : MemLp k 2 (volume.restrict (openBall (0 : E n) R))) :
    ∃ (W : E n → ℝ) (F : E n → E n),
      has_weak_gradient_on W F ⊤ ∧ MemLp W 2 volume ∧ MemLp F 2 volume ∧
      EqOn W h (openBall (0 : E n) (3 * R / 4)) ∧
      EqOn F k (openBall (0 : E n) (3 * R / 4)) := by
  have hhloc : locally_mem_lp 2 h (openBall (0 : E n) R) := by
    intro K _ hKR
    simpa only [ENNReal.ofReal_ofNat] using hh.mono_measure (Measure.restrict_mono hKR le_rfl)
  have hkloc : locally_mem_lp 2 k (openBall (0 : E n) R) := by
    intro K _ hKR
    simpa only [ENNReal.ofReal_ofNat] using hk.mono_measure (Measure.restrict_mono hKR le_rfl)
  let r : ℝ := 3 * R / 4
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrR : r < R := by dsimp only [r]; linarith only [hR]
  obtain ⟨_C, _hC, hcut⟩ := exists_uniform_test_cutoff
  obtain ⟨χ, hχ, _hχrange, hχone, _hχgrad⟩ := hcut n (0 : E n) r R hr hrR
  let W : E n → ℝ := fun x => h x * χ x
  let F : E n → E n := fun x => χ x • k x + h x • gradient χ x
  have hWF : has_weak_gradient_on W F ⊤ := hweak.mul_test_global hχ
  obtain ⟨hWLp, hFLp⟩ := memLp_cutoff_fields hhloc hkloc hχ
  simp only [ENNReal.ofReal_ofNat] at hWLp hFLp
  refine ⟨W, F, hWF, hWLp, hFLp, ?_, ?_⟩
  · intro x hx
    change h x * χ x = h x
    rw [hχone x (Metric.ball_subset_closedBall hx), mul_one]
  · intro x hx
    change x ∈ Metric.ball (0 : E n) r at hx
    have hevent : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hχone y (Metric.ball_subset_closedBall hy)
    have hgrad : gradient χ x = 0 :=
      hevent.gradient_eq.trans (gradient_fun_const x (1 : ℝ))
    change χ x • k x + h x • gradient χ x = k x
    rw [hχone x (Metric.ball_subset_closedBall hx), hgrad, one_smul, smul_zero, add_zero]

end STU
