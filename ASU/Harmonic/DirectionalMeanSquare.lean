/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/-
Adapted for ASU from the Sobral–Teixeira–Urbano project, STU/Analysis/DirectionalMeanSquare.lean.

The ASU version includes p = 2 and uses the standing dimension condition where needed.
-/
module

/- Adapted from ASU at 93fbea6d to include every positive dimension. -/
public import ASU.Background.STU.Definitions.E
import ASU.Harmonic.DirectionalPeakFraction
import ASU.Background.STU.Analysis.WeightedInteriorPeak
import ASU.Background.STU.Analysis.WeightedPeakMean

/-! The square of a smooth constant-direction harmonic function is
controlled on the sixth ball by the mean of its square on the half
ball. The constant is uniform in the chosen direction and radius. -/

public noncomputable section
open MeasureTheory Set Metric
open STU
namespace ASU.Harmonic

/-- A structural local L²-to-pointwise bound on smooth directional solutions. -/
theorem exists_directional_mean_sq_bound {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R →
    ∀ (e : {e : E n // ‖e‖ = 1}) (f : E n → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ y ∈ ball (0 : E n) (R/2),
        (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
          (p - 2) * fderiv ℝ (fderiv ℝ f) y e.val e.val = 0) →
      ∀ x ∈ ball (0 : E n) (R/6),
        |f x| ^ 2 ≤ C * ((volume.real (ball (0 : E n) (R/2)))⁻¹ *
          ∫ z in ball (0 : E n) (R/2), |f z| ^ 2) := by
  obtain ⟨l, hl, hl4, hpersist⟩ := exists_directional_peak_fraction hn hp
  refine ⟨4 * (3 : ℝ) ^ n / l ^ n, by positivity, ?_⟩
  intro R hR e f hf hL x hx
  have hx' : x ∈ ball (0 : E n) (R/3/2) := by rwa [show R/3/2 = R/6 by ring]
  rcases exists_weighted_interior_peak hn (show 0 < R/3 by positivity) hf.continuous with
    hzero | ⟨y, hδ, _, hsub, hbound, hpeak⟩
  · rw [hzero x hx', abs_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun _ => sq_nonneg _))
  let δ := R/3 - ‖y‖
  have hsub' : ball y (δ/2) ⊆ ball (0 : E n) (R/2) :=
    hsub.trans (ball_subset_ball (by linarith only [hR]))
  have hsub'' : ball y (l*δ) ⊆ ball (0 : E n) (R/2) := by
    apply Subset.trans _ hsub'
    apply ball_subset_ball
    change 0 < δ at hδ
    linarith only [mul_lt_mul_of_pos_right hl4 hδ, hδ]
  have hmin := hpersist e f hf y δ hδ (fun z hz => hL z (hsub' hz)) hbound
  apply weighted_peak_le_mean_sq hR hδ hl hf.continuous hsub'' hmin
  rw [← show R/3/2 = R/6 by ring]
  exact hpeak x hx'

end ASU.Harmonic
