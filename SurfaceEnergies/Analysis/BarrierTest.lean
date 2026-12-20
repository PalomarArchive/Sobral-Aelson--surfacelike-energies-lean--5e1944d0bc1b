module

public import SurfaceEnergies.Frozen.Point
public import ASU.Frozen.Test
import SurfaceEnergies.Analysis.CutoffPower
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth tests for a power of the distance to a sphere

Regularizing the radius removes the singularity at the center. The cutoff removes
a collar of the sphere. The true distance controls both the function and its
gradient with bounds independent of the regularization scale.
-/

open Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {ε : ℝ}

private noncomputable def barrierRadius (ε : ℝ) (x : Point n) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

private theorem barrierRadius_pos (hε : 0 < ε) (x : Point n) : 0 < barrierRadius ε x :=
  Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))

private theorem norm_le_barrierRadius (ε : ℝ) (x : Point n) : ‖x‖ ≤ barrierRadius ε x := by
  exact (Real.sqrt_sq (norm_nonneg x)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))

private theorem barrierRadius_le (hε : 0 < ε) (x : Point n) :
    barrierRadius ε x ≤ ‖x‖ + ε := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg x) hε.le, ?_⟩
  nlinarith only [mul_nonneg (norm_nonneg x) hε.le]

private theorem gradient_barrier_test (hε : 0 < ε) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (R : ℝ) (x : Point n) :
    gradient (fun y : Point n => f (R - barrierRadius ε y)) x =
      (-deriv f (R - barrierRadius ε x) / barrierRadius ε x) • x := by
  have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hr := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)).sqrt hpos.ne').const_sub R
  have hd := (hf.differentiable (by simp) (R - barrierRadius ε x)).hasDerivAt
  have hc := hd.comp_hasFDerivAt x hr
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left, real_inner_smul_left]
  change fderiv ℝ (f ∘ (fun z : Point n => R - Real.sqrt (‖z‖ ^ 2 + ε ^ 2))) x y = _
  rw [hc.fderiv]
  simp only [smul_apply, neg_apply,
    smul_eq_mul, two_smul, add_apply, innerSL_apply_apply]
  have hs := barrierRadius_pos hε x
  unfold barrierRadius at hs ⊢
  field_simp
  ring

private theorem barrier_test (hε : 0 < ε) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ t, t ≤ ε → f t = 0) (R : ℝ) :
    ASU.test (ball (0 : Point n) R) (fun x => f (R - barrierRadius ε x)) := by
  have hr : ContDiff ℝ ∞ (barrierRadius ε : Point n → ℝ) :=
    ((contDiff_id.norm_sq ℝ).add contDiff_const).sqrt (fun x =>
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (sq_pos_of_pos hε)).ne')
  have hs : Function.support (fun x : Point n => f (R - barrierRadius ε x)) ⊆
      closedBall (0 : Point n) (R - ε) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! h
    exact hx (hz _ (by linarith only [h, norm_le_barrierRadius ε x]))
  exact ⟨hf.comp (contDiff_const.sub hr),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs,
    (closure_minimal hs isClosed_closedBall).trans (closedBall_subset_ball (sub_lt_self _ hε))⟩

/-- Smooth compactly supported tests with a uniform gradient estimate and pointwise
convergence of both components away from the center of the ball. -/
public theorem exists_barrier_tests {n : ℕ+} {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    ∃ (C : ℝ) (φ : ℕ → Point n → ℝ), 0 < C ∧
      (∀ i, ASU.test (ball (0 : Point n) R) (φ i)) ∧
      (∀ i x, x ∈ ball (0 : Point n) R →
        ‖φ i x‖ ≤ (R - ‖x‖) ^ α ∧ ‖gradient (φ i) x‖ ≤ C * (R - ‖x‖) ^ (α - 1)) ∧
      (∀ x ∈ ball (0 : Point n) R, x ≠ 0 →
        Tendsto (fun i => φ i x) atTop (𝓝 ((R - ‖x‖) ^ α)) ∧
        Tendsto (fun i => gradient (φ i) x) atTop
          (𝓝 ((-(α * (R - ‖x‖) ^ (α - 1)) / ‖x‖) • x))) := by
  obtain ⟨C, hC, H⟩ := exists_cutoff_power hα ha
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let ε := fun i : ℕ => R * u i
  have hε (i : ℕ) : 0 < ε i := mul_pos hR (hu i)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul R
  choose f hf hz hp hb using fun i => H (ε i) (hε i)
  let φ := fun (i : ℕ) (x : Point n) => f i (R - barrierRadius (ε i) x)
  have hg (i : ℕ) (x : Point n) :
      gradient (φ i) x = (-deriv (f i) (R - barrierRadius (ε i) x) / barrierRadius (ε i) x) • x :=
    gradient_barrier_test (hε i) (hf i) R x
  refine ⟨C, φ, hC, fun i => barrier_test (hε i) (hf i) (hz i) R, ?_, ?_⟩
  · intro i x hx
    have hd := sub_pos.mpr (mem_ball_zero_iff.mp hx)
    have hlow := norm_le_barrierRadius (ε i) x
    have hupp := barrierRadius_le (hε i) x
    obtain ⟨hval, hder⟩ := hb i (R - barrierRadius (ε i) x) (R - ‖x‖) hd
      (sub_le_sub_left hlow R) (by linarith only [hupp])
    refine ⟨by rw [Real.norm_eq_abs]; exact hval, ?_⟩
    have hpos := barrierRadius_pos (hε i) x
    rw [hg, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos,
      div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hpos).mpr hlow)).trans hder
  · intro x hx hx0
    have hd := sub_pos.mpr (mem_ball_zero_iff.mp hx)
    have hr : Tendsto (fun i => barrierRadius (ε i) x) atTop (𝓝 ‖x‖) := by
      have h := ((hεlim.pow 2).const_add (‖x‖ ^ 2)).sqrt
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq (norm_nonneg x)] at h
      exact h
    have ht := tendsto_const_nhds (x := R) |>.sub hr
    have h2 : Tendsto (fun i => 2 * ε i) atTop (𝓝 0) := by
      simpa only [mul_zero] using hεlim.const_mul 2
    have hev := h2.eventually_lt ht hd
    constructor
    · apply (ht.rpow_const (p := α) (Or.inl hd.ne')).congr'
      filter_upwards [hev] with i hi
      exact (hp i _ hi).1.symm
    · have hl := ((ht.rpow_const (p := α - 1) (Or.inl hd.ne')).const_mul α).neg
      apply ((hl.div hr (norm_ne_zero_iff.mpr hx0)).smul (tendsto_const_nhds (x := x))).congr'
      filter_upwards [hev] with i hi
      rw [hg, (hp i _ hi).2]
      rfl

end SurfaceEnergies
