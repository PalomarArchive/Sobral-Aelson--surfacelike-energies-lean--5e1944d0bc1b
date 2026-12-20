/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.E

/-! Convert persistence near a weighted maximum into a bound by the
mean square. The displaced ball and the original ball use the same
Haar normalization. -/

public noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
namespace STU

/-- Volume of an arbitrary ball in the fixed Euclidean carrier. -/
theorem volume_real_euclidean_ball {n : ℕ} (x : E n) {s : ℝ} (hs : 0 < s) :
    volume.real (ball x s) = s ^ n * volume.real (ball (0 : E n) 1) := by
  simpa only [E, finrank_euclideanSpace, Fintype.card_fin, measureReal_def,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le n)] using
    congrArg ENNReal.toReal (Measure.addHaar_ball_of_pos (volume : Measure (E n)) x hs)

/-- The radius of the displaced ball cancels the power of the boundary
distance in the weighted maximum. -/
theorem weighted_peak_le_mean_sq {n : ℕ} {R δ l : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hl : 0 < l)
    {f : E n → ℝ} (hf : Continuous f) {x y : E n}
    (hsub : ball y (l*δ) ⊆ ball (0 : E n) (R/2))
    (hmin : ∀ z ∈ ball y (l*δ), |f y| / 2 ≤ |f z|)
    (hpeak : (R/6) ^ n * |f x| ^ 2 ≤ δ ^ n * |f y| ^ 2) :
    |f x| ^ 2 ≤ 4 * (3 : ℝ) ^ n / l ^ n *
      ((volume.real (ball (0 : E n) (R/2)))⁻¹ *
        ∫ z in ball (0 : E n) (R/2), |f z| ^ 2) := by
  let B := ball (0 : E n) (R/2)
  let S := ball y (l*δ)
  let V := volume.real (ball (0 : E n) 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hvol : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E n) (show 0 < R/2 by positivity)).ne'
      isBounded_ball.measure_lt_top.ne
  have hI : IntegrableOn (fun z => |f z| ^ 2) B :=
    ((hf.abs.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E n) (R/2))).mono_set ball_subset_closedBall
  have hmass : volume.real S * |f y| ^ 2 ≤ 4 * ∫ z in B, |f z| ^ 2 := by
    have hSI := hI.mono_set hsub
    have hfin : volume S ≠ ⊤ := isBounded_ball.measure_lt_top.ne
    have hc : IntegrableOn (fun _ : E n => |f y| ^ 2) S := integrableOn_const hfin
    calc
      _ = ∫ _z in S, |f y| ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in S, 4 * |f z| ^ 2 := by
        apply integral_mono_ae hc (hSI.const_mul 4)
        filter_upwards [ae_restrict_mem (measurableSet_ball (x := y) (ε := l*δ))] with z hz
        have hh := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by norm_num)) (hmin z hz) 2
        linarith only [hh]
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hI
          (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hz => hsub hz))
          (by norm_num)
  have hB : volume.real B = (3 : ℝ) ^ n * (R/6) ^ n * V := by
    rw [show volume.real B = (R/2) ^ n * V from
      volume_real_euclidean_ball _ (by positivity : 0 < R/2), ← mul_pow,
      show (3 : ℝ) * (R/6) = R/2 by ring]
  have hS : volume.real S = (l*δ) ^ n * V := volume_real_euclidean_ball _ (by positivity)
  change |f x| ^ 2 ≤ _ * ((volume.real B)⁻¹ * _)
  rw [mul_left_comm, le_inv_mul_iff₀ hvol]
  calc
    volume.real B * |f x| ^ 2 =
        (3 : ℝ) ^ n * V * ((R/6) ^ n * |f x| ^ 2) := by rw [hB]; ring
    _ ≤ (3 : ℝ) ^ n * V * (δ ^ n * |f y| ^ 2) :=
      mul_le_mul_of_nonneg_left hpeak (by positivity)
    _ = (3 : ℝ) ^ n / l ^ n * (volume.real S * |f y| ^ 2) := by
      rw [hS, mul_pow]
      field_simp
    _ ≤ (3 : ℝ) ^ n / l ^ n * (4 * ∫ z in B, |f z| ^ 2) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by rw [← mul_assoc, mul_comm _ (4 : ℝ), ← mul_div_assoc]

end STU
