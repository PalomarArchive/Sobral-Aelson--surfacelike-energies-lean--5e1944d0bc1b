/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/-
Adapted for ASU from the Sobral–Teixeira–Urbano project, STU/Analysis/NaturalReplacementGradientDecay.lean.

The ASU version includes p = 2 and uses the standing dimension condition where needed.
-/
module

/- Adapted from ASU at 93fbea6d to include every positive dimension. -/
public import ASU.Background.STU.Definitions.HasWeakGradientOn
public import ASU.Background.STU.Definitions.OpenBall
public import ASU.Background.STU.Analysis.NaturalEnergyCoefficient
import ASU.Harmonic.NaturalDirectionalApproximation
import ASU.Harmonic.SmoothDirectionalGradientDecay
import ASU.Background.STU.Analysis.BallMeanSquareApproximation
import ASU.Background.STU.Analysis.BallMeanSquareComparison

/-! Mean-square decay for the actual weak gradient of the replacement.
Only strong L² convergence is used to pass from the smooth estimates.
The correction may depend on the radius ratio. -/

public noncomputable section
open MeasureTheory Set
open STU
namespace ASU.Harmonic

/-- A structural bound for the correction and quadratic decay of the
mean-square error, for every admissible scale. -/
theorem exists_natural_replacement_gradient_decay {n : ℕ} {p : ℝ}
    (hn : 1 ≤ n) (hp : 2 ≤ p) :
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (a : E n), a ≠ 0 →
    ∀ (h : E n → ℝ) (k : E n → E n),
    has_weak_gradient_on h k (openBall (0 : E n) R) →
    MemLp h 2 (volume.restrict (openBall (0 : E n) R)) →
    MemLp k 2 (volume.restrict (openBall (0 : E n) R)) →
    (∀ ψ : E n → ℝ, is_test_function_on ψ (openBall (0 : E n) R) →
      (∫ x in openBall (0 : E n) R,
        inner ℝ (naturalEnergyCoefficient p a (k x)) (gradient ψ x)) = 0) →
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 12 →
      let I := (volume.real (openBall (0 : E n) R : Set (E n)))⁻¹ *
        ∫ x in openBall (0 : E n) R, ‖k x‖ ^ 2
      ∃ b : E n, ‖b‖ ^ 2 ≤ C * I ∧
        (volume.real (openBall (0 : E n) (θ * R) : Set (E n)))⁻¹ *
          (∫ x in openBall (0 : E n) (θ * R), ‖k x - b‖ ^ 2) ≤ C * θ ^ 2 * I := by
  obtain ⟨C, hC, hsmooth⟩ := exists_smooth_directional_gradient_decay hn hp
  let D := C * 2 ^ (n + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨2 + 2 * D, by positivity, ?_⟩
  intro R hR a ha h k hw hh hk hsol θ hθ hθ12 I
  have hI : 0 ≤ I := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ => sq_nonneg _)
  have hθ1 : θ ≤ 1 := hθ12.trans (by norm_num)
  rcases hI.eq_or_lt with hz | hpos
  · refine ⟨0, by rw [← hz, norm_zero, mul_zero]; norm_num, ?_⟩
    have hle := ball_mean_sq_le_scaled hR hθ hθ1 hk
    simp only [sub_zero]
    refine hle.trans_eq ?_
    change θ⁻¹ ^ n * I = _
    rw [← hz, mul_zero, mul_zero]
  obtain ⟨m, hm, hlim⟩ := exists_natural_directional_approximation hp hR a ha hw hh hk hsol
  have hθ2 : θ ≤ 1/2 := hθ12.trans (by norm_num)
  obtain ⟨j, hJ, herr⟩ := exists_ball_mean_sq_approximation (V := fun j => gradient (m j))
    hR hθ hθ2 hk (fun j => (hm j).2.1) hlim hpos
  let e : {e : E n // ‖e‖ = 1} := ⟨‖a‖⁻¹ • a, norm_smul_inv_norm (𝕜 := ℝ) ha⟩
  obtain ⟨hb, hinc⟩ := hsmooth R hR e (m j) (hm j).1 (hm j).2.2 θ hθ hθ12
  let b := gradient (m j) 0
  let V := gradient (m j)
  let S := Metric.ball (0 : E n) (θ * R)
  have hkS : MemLp k 2 (volume.restrict S) :=
    hk.mono_measure (Measure.restrict_mono
      (Metric.ball_subset_ball (mul_le_of_le_one_left hR.le hθ1)) le_rfl)
  have hVS : MemLp V 2 (volume.restrict S) :=
    (hm j).2.1.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball
      (by linarith only [mul_le_mul_of_nonneg_right hθ2 hR.le] : θ * R ≤ R/2)) le_rfl)
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hVb : MemLp (fun x => V x - b) 2 (volume.restrict S) :=
    hVS.sub (memLp_const b)
  have hosc := ball_mean_sq_le_of_pointwise (mul_pos hθ hR) hVb hinc
  refine ⟨b, ?_, ?_⟩
  · refine hb.trans ((mul_le_mul_of_nonneg_left hJ hC.le).trans ?_)
    change C * (2 ^ (n + 1) * I) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show D ≤ 2 + 2 * D by linarith only [hD]) hI
  · refine (ball_mean_sq_sub_le hkS hVS b).trans ?_
    have hinc' := hosc.trans (mul_le_mul_of_nonneg_left hJ
      (mul_nonneg hC.le (sq_nonneg θ)))
    refine (add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hinc' (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
    change 2 * (θ ^ 2 * I) + 2 * (C * θ ^ 2 * (2 ^ (n + 1) * I)) = _
    dsimp only [D]
    ring

end ASU.Harmonic
