/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

/- Adapted from ASU at 93fbea6d. Smooth on any strictly smaller concentric
ball in a weak pair's domain. The estimate needs no dimension restriction. -/

public import ASU.Frozen.Wp
import ASU.Analysis.ScaleMeasure
import ASU.Analysis.SmoothApproxOn
import ASU.Background.STU.Analysis.SmoothTranslationEstimate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Module

/-! # Mean Poincaré inequality for a weak pair on a ball

Split each segment at the midpoint. On each
half the dilation has ratio at least one half, so the gradient integral
remains on the original ball. The larger ball is used only for smoothing.

The segment estimate is the PDEAtlas result in the local STU port
`SmoothTranslationEstimate` (PDEAtlas commit
69b65dd04186182aa355898ce14a82f2ba3a8834). The compact product argument
follows STU `SmoothBallTranslationEnergy` and `SmoothBallPoincare`.
-/

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace ASU

variable {n : ℕ} {z : E n} {R : ℝ} {f : E n → ℝ}

private theorem mean_ball_integrable (hf : Continuous f) :
    IntegrableOn f (ball z R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall z R)).mono_set
    ball_subset_closedBall

private theorem half_segment_integral {F : E n → ℝ} (hF : Continuous F) (h0 : ∀ x, 0 ≤ F x)
    {y : E n} (hy : y ∈ ball z R) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x in ball z R, F (x + t • ((1/2 : ℝ) • (y - x)))) ≤
      (2 : ℝ)^n * ∫ x in ball z R, F x := by
  have ht2 : 1/2 ≤ 1 - t/2 := by linarith only [ht.2]
  have hpos := one_half_pos.trans_le ht2
  have hsub : Set.image (fun x => (t/2) • y + (1 - t/2) • x) (ball z R) ⊆ ball z R := by
    rintro _ ⟨x, hx, rfl⟩
    exact (convex_ball z R) hy hx (half_pos ht.1).le hpos.le (by ring)
  have he (x : E n) : x + t • ((1/2 : ℝ) • (y - x)) = (t/2) • y + (1 - t/2) • x := by
    module
  simp_rw [he]
  have hi := setIntegral_mono_set (mean_ball_integrable hF)
    (Eventually.of_forall h0) hsub.eventuallySubset
  rw [integral_image_scale hpos] at hi
  refine (le_div_iff₀' (pow_pos hpos n)).mpr hi |>.trans ?_
  rw [div_eq_inv_mul, ← inv_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le)
    (by simpa only [one_div, inv_inv] using inv_anti₀ one_half_pos ht2) n) (integral_nonneg h0)

private theorem half_segment_bound (hf : ContDiff ℝ 1 f) (hR : 0 < R) {y : E n}
    (hy : y ∈ ball z R) :
    (∫ x in ball z R, |f x - f (x + (1/2 : ℝ) • (y - x))|) ≤
      R * ((2 : ℝ)^n * ∫ x in ball z R, ‖gradient f x‖) := by
  let F := fun x => ‖fderiv ℝ f x‖
  have hF : Continuous F := (hf.continuous_fderiv (by simp)).norm
  have hF0 (x) : 0 ≤ F x := norm_nonneg _
  let g := fun (x : E n) (t : ℝ) => F (x + t • ((1/2 : ℝ) • (y - x)))
  have hc : Continuous (Function.uncurry g) :=
    hF.comp (continuous_fst.add
      (continuous_snd.smul ((continuous_const (y := (1/2 : ℝ))).smul (continuous_const.sub continuous_fst))))
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (ball z R)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall z R).prod isCompact_Icc)).mono_set
        (Set.prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have hgrad (x : E n) : ‖gradient f x‖ = F x := by
    unfold F
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  simp_rw [hgrad]
  calc
    _ ≤ ∫ x in ball z R, R * ∫ t in Ioc (0 : ℝ) 1, g x t := by
      refine setIntegral_mono_on (mean_ball_integrable ?_) (hint.integral_prod_left.const_mul R)
        measurableSet_ball ?_
      · exact (hf.continuous.sub (hf.continuous.comp (continuous_id.add
          ((continuous_const (y := (1/2 : ℝ))).smul (continuous_const.sub continuous_id))))).abs
      intro x hx
      have hd : ‖(1/2 : ℝ) • (y - x)‖ ≤ R := by
        rw [norm_smul, Real.norm_of_nonneg one_half_pos.le, ← dist_eq_norm]
        linarith only [dist_triangle_right y x z, mem_ball.mp hy, mem_ball.mp hx]
      have h := STU.SmoothTranslation.norm_sub_rpow_le_intervalIntegral_fderiv hf
        (p := 1) le_rfl x ((1/2 : ℝ) • (y - x))
      simp only [Real.rpow_one, Real.norm_eq_abs, intervalIntegral.integral_of_le zero_le_one] at h
      rw [abs_sub_comm]
      exact h.trans (mul_le_mul_of_nonneg_right hd (integral_nonneg fun _ => norm_nonneg _))
    _ = R * ∫ t in Ioc (0 : ℝ) 1, ∫ x in ball z R, g x t := by
      rw [integral_const_mul, integral_integral_swap hint]
    _ ≤ R * ∫ _t in Ioc (0 : ℝ) 1, (2 : ℝ)^n * ∫ x in ball z R, F x := by
      refine mul_le_mul_of_nonneg_left ?_ hR.le
      exact setIntegral_mono_on hint.integral_prod_right (integrableOn_const (by simp))
        measurableSet_Ioc fun _ ht => half_segment_integral hF hF0 hy ht
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]

private theorem smooth_mean_integral (hf : ContDiff ℝ 1 f) (hR : 0 < R) :
    (∫ x in ball z R, |f x - (⨍ y in ball z R, f y)|) ≤
      2 * (2 : ℝ)^n * R * ∫ x in ball z R, ‖gradient f x‖ := by
  let U := ball z R
  let H := R * ((2 : ℝ)^n * ∫ x in U, ‖gradient f x‖)
  let F := fun x y => |f x - f (x + (1/2 : ℝ) • (y - x))|
  have hfin : volume U ≠ ⊤ := isBounded_ball.measure_lt_top.ne
  have hpos : volume U ≠ 0 := (measure_ball_pos volume z hR).ne'
  have hvol : 0 < volume.real U := ENNReal.toReal_pos hpos hfin
  have hcont : Continuous (Function.uncurry F) :=
    ((hf.continuous.comp continuous_fst).sub
      (hf.continuous.comp (continuous_fst.add
        ((continuous_const (y := (1/2 : ℝ))).smul (continuous_snd.sub continuous_fst))))).abs
  have hF : Integrable (Function.uncurry F) ((volume.restrict U).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact
      ((isCompact_closedBall z R).prod (isCompact_closedBall z R))).mono_set
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hpair (x : E n) :
      |f x - (⨍ y in U, f y)| ≤ (volume.real U)⁻¹ *
      ((∫ y in U, F x y) + (∫ y in U, F y x)) := by
    have he : f x - (⨍ y in U, f y) = ⨍ y in U, f x - f y := by
      have hc : IntegrableOn (fun _ => f x) U := integrableOn_const hfin
      exact ((setAverage_sub hc (mean_ball_integrable hf.continuous)).trans
        (congrArg (fun r => r - (⨍ y in U, f y)) (setAverage_const hpos hfin (f x)))).symm
    have h₁ : IntegrableOn (fun y => F x y) U := mean_ball_integrable
      (hcont.comp (continuous_const.prodMk continuous_id))
    have h₂ : IntegrableOn (fun y => F y x) U := mean_ball_integrable
      (hcont.comp (continuous_id.prodMk continuous_const))
    rw [he, setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hvol)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hvol).le
    rw [← integral_add h₁ h₂]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (mean_ball_integrable (continuous_const.sub hf.continuous).norm)
        (h₁.add h₂) ?_)
    intro y
    change |f x - f y| ≤ F x y + F y x
    unfold F
    rw [show y + (1/2 : ℝ) • (x - y) = x + (1/2 : ℝ) • (y - x) by module,
      abs_sub_comm (f y)]
    exact abs_sub_le _ _ _
  have hside : (∫ x in U, ∫ y in U, F y x) ≤ volume.real U * H := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hF.integral_prod_right (integrableOn_const hfin)
      measurableSet_ball fun _ hx => half_segment_bound hf hR hx
  calc
    _ ≤ ∫ x in U, (volume.real U)⁻¹ *
        ((∫ y in U, F x y) + (∫ y in U, F y x)) :=
      integral_mono (mean_ball_integrable (hf.continuous.sub continuous_const).abs)
        ((hF.integral_prod_left.add hF.integral_prod_right).const_mul _) hpair
    _ = (volume.real U)⁻¹ * ((∫ x in U, ∫ y in U, F y x) +
        (∫ x in U, ∫ y in U, F y x)) := by
      rw [integral_const_mul, integral_add (f := fun x => ∫ y in U, F x y)
        (g := fun x => ∫ y in U, F y x) hF.integral_prod_left hF.integral_prod_right,
        integral_integral_swap hF]
    _ ≤ (volume.real U)⁻¹ * (volume.real U * H + volume.real U * H) :=
      mul_le_mul_of_nonneg_left (add_le_add hside hside) (inv_pos.mpr hvol).le
    _ = _ := by rw [← mul_add, inv_mul_cancel_left₀ hvol.ne']; unfold H U; ring

private theorem mean_L1_limit {X : Type*} [NormedAddCommGroup X] {μ ν : Measure (E n)}
    [IsFiniteMeasure ν] {v : ℕ → E n → X} {u : E n → X} {p : ℝ}
    (hp : 2 ≤ p) (hν : ν ≤ μ)
    (hlim : Tendsto (fun i => eLpNorm (v i - u) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (v i - u) 1 ν) atTop (𝓝 0) := by
  let P := ENNReal.ofReal p
  let K := ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / P.toReal)
  have h1p := one_le_two.trans hp
  have hP : 1 ≤ P := ENNReal.one_le_ofReal.mpr h1p
  have hK : K ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top ν univ)
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (zero_le_two.trans hp)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h1p)
  have hb : Tendsto (fun i => eLpNorm (v i - u) P μ * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le) ?_
  intro i
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hP zero_lt_one).trans
    (mul_le_mul_left (eLpNorm_mono_measure _ hν) K)

private theorem mean_integral_norm_limit {X : Type*} [NormedAddCommGroup X]
    {μ : Measure (E n)} {v : ℕ → E n → X} {u : E n → X}
    (hv : ∀ i, Integrable (v i) μ) (hu : Integrable u μ)
    (hlim : Tendsto (fun i => eLpNorm (v i - u) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖v i x‖ ∂μ) atTop (𝓝 (∫ x, ‖u x‖ ∂μ)) := by
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun i => (hv i).norm) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro i
  exact eLpNorm_mono (((hv i).norm.sub hu.norm).aestronglyMeasurable)
    (fun x => abs_norm_sub_norm_le (v i x) (u x))

private theorem mean_centered_limit {μ : Measure (E n)} [IsFiniteMeasure μ]
    {v : ℕ → E n → ℝ} {u : E n → ℝ}
    (hv : ∀ i, Integrable (v i) μ) (hu : Integrable u μ)
    (hlim : Tendsto (fun i => eLpNorm (v i - u) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, |v i x - (⨍ y, v i y ∂μ)| ∂μ) atTop
      (𝓝 (∫ x, |u x - (⨍ y, u y ∂μ)| ∂μ)) := by
  let m := ⨍ y, u y ∂μ
  let M := fun i => ⨍ y, v i y ∂μ
  have hm : Tendsto M atTop (𝓝 m) := by
    simpa only [M, m, average_eq, smul_eq_mul] using
      (tendsto_integral_of_L1' u (Eventually.of_forall hv) hlim).const_mul (μ.real univ)⁻¹
  have he : Tendsto (fun i => eLpNorm (fun _ : E n => M i - m) 1 μ) atTop (𝓝 0) := by
    simp only [eLpNorm_const' _ one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one,
      div_one, ENNReal.rpow_one]
    simpa only [sub_self, enorm_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (hm.sub_const m).enorm (Or.inr (measure_ne_top μ univ))
  have ht := hlim.add he
  rw [add_zero] at ht
  refine mean_integral_norm_limit (v := fun i x => v i x - M i) (u := fun x => u x - m)
    (fun i => (hv i).sub (integrable_const _)) (hu.sub (integrable_const _)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro i
  have heq : (fun x => v i x - M i) - (fun x => u x - m) =
      (v i - u) - (fun _ => M i - m) := by
    ext x
    exact sub_sub_sub_comm _ _ _ _
  dsimp only
  rw [heq]
  exact eLpNorm_sub_le le_rfl

/-- An integral Poincaré estimate for every inner radius, uniformly up to
the boundary of the weak pair's domain. -/
public theorem wp.mean_poincare_integral_lt {p S : ℝ} {u : E n → ℝ} {G : E n → E n}
    (hu : wp p (ball z S) u G) (hR : 0 < R) (hlt : R < S) :
    (∫ x in ball z R, |u x - (⨍ y in ball z R, u y)|) ≤
      2 * (2 : ℝ)^n * R * (∫ x in ball z R, ‖G x‖) := by
  let U := ball z R
  let μ : Measure (E n) := volume.restrict U
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  have hμ : μ ≤ volume.restrict (ball z S) :=
    Measure.restrict_mono_set _ (ball_subset_ball hlt.le)
  obtain ⟨v, V, hc, he, hv, hV, hvlim, hVlim⟩ := hu.smooth_approx_on
    isBounded_ball.measure_lt_top (isCompact_closedBall z R) (closedBall_subset_ball hlt)
  have hp := ENNReal.one_le_ofReal.mpr (one_le_two.trans hu.1)
  have hleft := mean_centered_limit
    (fun i => ((hv i).mono_measure hμ).integrable hp) ((hu.2.2.1.mono_measure hμ).integrable hp)
    (mean_L1_limit hu.1 hμ hvlim)
  have hright := mean_integral_norm_limit
    (fun i => ((hV i).mono_measure hμ).integrable hp) ((hu.2.2.2.1.mono_measure hμ).integrable hp)
    (mean_L1_limit hu.1 hμ hVlim)
  have hi (i : ℕ) : (∫ x, |v i x - (⨍ y, v i y ∂μ)| ∂μ) ≤
      2 * (2 : ℝ)^n * R * (∫ x, ‖V i x‖ ∂μ) := by
    have heq : (∫ x in U, ‖V i x‖) = ∫ x in U, ‖gradient (v i) x‖ :=
      setIntegral_congr_fun measurableSet_ball fun x hx =>
        congrArg norm (he i x (ball_subset_closedBall hx)).symm
    unfold μ
    rw [heq]
    exact smooth_mean_integral ((hc i).of_le (by simp)) hR
  exact le_of_tendsto_of_tendsto hleft (hright.const_mul (2 * (2 : ℝ)^n * R))
    (Eventually.of_forall hi)

end ASU
