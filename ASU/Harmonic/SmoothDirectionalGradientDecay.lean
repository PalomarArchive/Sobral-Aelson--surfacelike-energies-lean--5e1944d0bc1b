/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/-
Adapted for ASU from the Sobral–Teixeira–Urbano project, STU/Analysis/SmoothDirectionalGradientDecay.lean.

The ASU version includes p = 2 and uses the standing dimension condition where needed.
-/
module
import Mathlib.Analysis.Calculus.ContDiff.Operations

/- Adapted from ASU at 93fbea6d to include every positive dimension. -/
public import ASU.Background.STU.Definitions.E
import ASU.Background.STU.Analysis.DirectionalDerivativeCalculus
import ASU.Harmonic.DirectionalMeanSquare
import ASU.Harmonic.DirectionalPeakFraction

/-! For a smooth solution of the constant-direction equation, the mean
square of the gradient controls its value at the center and its variation
on a smaller ball. The same constant works for all unit directions. -/

public noncomputable section
open MeasureTheory Set Metric
open STU
namespace ASU.Harmonic

private theorem norm_le_of_unit_inner_abs {n : ℕ} {v : E n} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ d : E n, ‖d‖ = 1 → |inner ℝ v d| ≤ B) : ‖v‖ ≤ B := by
  by_cases hv : v = 0
  · simpa only [hv, norm_zero] using hB
  have hh := h (‖v‖⁻¹ • v) (norm_smul_inv_norm (𝕜 := ℝ) hv)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul, abs_of_nonneg (norm_nonneg _)] at hh
  exact hh

private theorem directional_derivative_integral_sq_le {n : ℕ} {m : E n → ℝ}
    (hm : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) m) {d : E n} (hd : ‖d‖ = 1) (r : ℝ) :
    (∫ y in ball (0 : E n) r, |fderiv ℝ m y d| ^ 2) ≤
      ∫ y in ball (0 : E n) r, ‖gradient m y‖ ^ 2 := by
  have hD := hm.continuous_fderiv (by simp)
  have hg : Continuous (gradient m) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hD
  have hf : Continuous (fun y => fderiv ℝ m y d) := hD.clm_apply continuous_const
  have hfI : IntegrableOn (fun y => |fderiv ℝ m y d| ^ 2) (ball (0 : E n) r) :=
    ((hf.abs.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E n) r)).mono_set ball_subset_closedBall
  have hgI : IntegrableOn (fun y => ‖gradient m y‖ ^ 2) (ball (0 : E n) r) :=
    ((hg.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E n) r)).mono_set ball_subset_closedBall
  apply integral_mono hfI hgI
  intro y
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [← inner_gradient_left]
  simpa only [hd, mul_one] using abs_real_inner_le_norm (gradient m y) d

/-- The gradient at the center and its increments satisfy uniform pointwise
bounds in terms of the mean gradient energy on the half ball. -/
theorem exists_smooth_directional_gradient_decay {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R →
    ∀ (e : {e : E n // ‖e‖ = 1}) (m : E n → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) m →
      (∀ y ∈ ball (0 : E n) (R/2),
        (∑ i : Fin n, fderiv ℝ (fderiv ℝ m) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
          (p - 2) * fderiv ℝ (fderiv ℝ m) y e.val e.val = 0) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1/12 →
        let J := (volume.real (ball (0 : E n) (R/2)))⁻¹ *
          ∫ y in ball (0 : E n) (R/2), ‖gradient m y‖ ^ 2
        ‖gradient m 0‖ ^ 2 ≤ C * J ∧
          ∀ x ∈ ball (0 : E n) (θ * R),
            ‖gradient m x - gradient m 0‖ ^ 2 ≤ C * θ ^ 2 * J := by
  obtain ⟨A, hA, hmean⟩ := exists_directional_mean_sq_bound hn hp
  let K := 2 * (2 * ((n : ℝ) + p - 2) + 12 * (p - 1) + 1)
  have hK : 0 < K := by
    dsimp only [K]
    linarith only [Nat.cast_nonneg (α := ℝ) n, hp]
  refine ⟨A + (12 * K) ^ 2 * A, by positivity, ?_⟩
  intro R hR e m hm hL θ hθ hθ12 J
  have hvol : 0 < volume.real (ball (0 : E n) (R/2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E n) (half_pos hR)).ne'
      isBounded_ball.measure_lt_top.ne
  have hJ : 0 ≤ J :=
    mul_nonneg (inv_nonneg.mpr hvol.le) (integral_nonneg fun _ => sq_nonneg _)
  let M := Real.sqrt (A * J)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = A * J := Real.sq_sqrt (mul_nonneg hA.le hJ)
  have hdir (d : E n) (hd : ‖d‖ = 1) :
      |inner ℝ (gradient m 0) d| ≤ M ∧
      ∀ x ∈ ball (0 : E n) (θ * R),
        |inner ℝ (gradient m x - gradient m 0) d| ≤ 12 * K * θ * M := by
    let f : E n → ℝ := fun y => fderiv ℝ m y d
    have hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f :=
      (hm.fderiv_right (by simp)).clm_apply contDiff_const
    have hfL : ∀ y ∈ ball (0 : E n) (R/2),
        (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
          (p - 2) * fderiv ℝ (fderiv ℝ f) y e.val e.val = 0 :=
      constant_direction_operator_fderiv_eq_zero hm p e.val d
        (Ω := ⟨ball (0 : E n) (R/2), isOpen_ball⟩) hL
    have hI := directional_derivative_integral_sq_le hm hd (R/2)
    have hbound (y : E n) (hy : y ∈ ball (0 : E n) (R/6)) : |f y| ≤ M :=
      Real.le_sqrt_of_sq_le ((hmean R hR e f hf hfL y hy).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hvol.le)) hA.le))
    constructor
    · rw [inner_gradient_left]
      exact hbound 0 (mem_ball_self (by positivity))
    · intro x hx
      rw [inner_sub_left, inner_gradient_left, inner_gradient_left]
      have hx' : x ∈ ball (0 : E n) (R/12) := by
        apply ball_subset_ball _ hx
        linarith only [mul_le_mul_of_nonneg_right hθ12 hR.le]
      have hdist : ‖x - (0 : E n)‖ ≤ θ * R := by
        rw [← dist_eq_norm]
        exact (mem_ball.mp hx).le
      have hsub : ball (0 : E n) (2 * (R/12)) ⊆ ball (0 : E n) (R/2) :=
        ball_subset_ball (by linarith only [hR])
      have hb : ∀ y ∈ ball (0 : E n) (2 * (R/12)), |f y| ≤ M := by
        rw [show 2 * (R/12) = R/6 by ring]
        exact hbound
      have hinc := abs_sub_le_of_directional_harmonic hn hp e hf
        (show 0 < R/12 by positivity) hM (fun y hy => hfL y (hsub hy)) hb hx'
      calc
        _ ≤ K * M / (R/12) * (θ * R) := hinc.trans
          (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = _ := by field_simp
  constructor
  · have hc : ‖gradient m 0‖ ≤ M :=
      norm_le_of_unit_inner_abs hM (fun d hd => (hdir d hd).1)
    calc
      _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = A * J := hMsq
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hJ
  · intro x hx
    have hc : ‖gradient m x - gradient m 0‖ ≤ 12 * K * θ * M :=
      norm_le_of_unit_inner_abs (by positivity) (fun d hd => (hdir d hd).2 x hx)
    calc
      _ ≤ (12 * K * θ * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = (12 * K) ^ 2 * A * θ ^ 2 * J := by rw [mul_pow, mul_pow, hMsq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hA.le) (sq_nonneg _)) hJ

end ASU.Harmonic
