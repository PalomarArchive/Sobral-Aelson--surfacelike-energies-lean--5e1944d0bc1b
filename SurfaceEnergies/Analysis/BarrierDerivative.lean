module

public import SurfaceEnergies.Frozen.H1
import SurfaceEnergies.Analysis.Sobolev
import ASU.Analysis.WeakGradientUniqueness
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Identification of the weak derivative of the power barrier

On the punctured ball we compare the weak pair to the classical gradient locally.
This uses no integrability of the classical gradient up to the boundary.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {R α : ℝ} {Ω U : Set (Point n)}

/-- Continuity on the larger region gives square integrability on inner regions. -/
private theorem memLp_inner_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    {f : Point n → F} (hf : ContinuousOn f Ω) (hU : ASU.interior_region U Ω) :
    MemLp f (ENNReal.ofReal 2) (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hU.2.1.measure_lt_top).ne
  obtain ⟨M, hM⟩ := hU.2.1.exists_bound_of_continuousOn (hf.mono hU.2.2)
  exact MemLp.of_bound ((hf.mono hU.subset).aestronglyMeasurable hU.1.measurableSet) M
    ((ae_restrict_mem hU.1.measurableSet).mono fun x hx => hM x (subset_closure hx))

/-- Integration by parts only probes the region of classical differentiability. -/
private theorem wp_loc_of_contDiffOn {f : Point n → ℝ}
    (ho : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    ASU.wp_loc 2 Ω f (gradient f) := by
  have hd := hf.continuousOn_fderiv_of_isOpen ho le_rfl
  have hg : ContinuousOn (gradient f) Ω :=
    (InnerProductSpace.toDual ℝ (Point n)).symm.continuous.comp_continuousOn hd
  refine ⟨le_rfl, ho, ?_⟩
  intro U hU
  refine ⟨le_rfl, hU.1, memLp_inner_of_continuousOn hf.continuousOn hU,
    memLp_inner_of_continuousOn hg hU, ?_⟩
  intro φ hφ d
  have hs := hφ.2.2.trans hU.subset
  have hint {a b : Point n → ℝ} (ha : ContinuousOn a Ω) (hb : Continuous b)
      (hsb : tsupport b ⊆ tsupport φ) : Integrable (fun x => a x * b x) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right a b).trans ((subset_tsupport b).trans hsb))).mp
    exact ContinuousOn.integrableOn_compact hφ.2.1 ((ha.mono hs).mul hb.continuousOn)
  have hoff (x : Point n) (hx : x ∉ U) : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
  have hleft (x : Point n) (hx : x ∉ U) : f x * fderiv ℝ φ x d = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (hoff x hx), zero_apply, mul_zero]
  have hright (x : Point n) (hx : x ∉ U) : fderiv ℝ f x d * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (hoff x hx), mul_zero]
  simp only [inner_gradient_left]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hint (hd.clm_apply continuousOn_const) hφ.1.continuous Subset.rfl)
    (hint hf.continuousOn ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (tsupport_fderiv_apply_subset ℝ d))
    (hint hf.continuousOn hφ.1.continuous Subset.rfl)
    (fun x hx => (hf.differentiableOn one_ne_zero x (hs hx)).differentiableAt
      (ho.mem_nhds (hs hx)))
    (fun x _ => hφ.1.differentiable (by simp) x)

/-- The radial derivative has this norm everywhere away from the center and boundary. -/
private theorem norm_gradient_barrier {x : Point n} (hx : x ≠ 0) (hxr : ‖x‖ < R)
    (hα : 0 < α) :
    ‖gradient (fun y : Point n => (R - ‖y‖) ^ α) x‖ = α * (R - ‖x‖) ^ (α - 1) := by
  have hn : DifferentiableAt ℝ (fun y : Point n => ‖y‖) x :=
    differentiableAt_id.norm ℝ hx
  have hpos := sub_pos.mpr hxr
  have hd := (hn.hasFDerivAt.const_sub R).rpow_const (p := α) (Or.inl hpos.ne')
  rw [gradient, LinearIsometryEquiv.norm_map, hd.fderiv, norm_smul, norm_neg,
    norm_fderiv_norm hn, mul_one, Real.norm_of_nonneg
      (mul_nonneg hα.le (Real.rpow_nonneg hpos.le _))]

/-- Remark 3.2. Any H¹ representative of the radial power has the prescribed
gradient norm almost everywhere on the ball, including in dimension one. -/
public theorem ae_norm_gradient_barrier (hR : 0 < R) (hα : 0 < α)
    (u : H1 (ball (0 : Point n) R))
    (hu : ∀ᵐ x ∂volume.restrict (ball (0 : Point n) R), u.val.1 x = (R - ‖x‖) ^ α) :
    ∀ᵐ x ∂volume.restrict (ball (0 : Point n) R),
      ‖u.val.2 x‖ = α * (R - ‖x‖) ^ (α - 1) := by
  let V := ball (0 : Point n) R \ {0}
  let f := fun x : Point n => (R - ‖x‖) ^ α
  have ho : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hs : V ⊆ ball (0 : Point n) R := sdiff_subset
  have hnorm (x : Point n) (hx : x ∈ V) : ‖x‖ < R := by
    simpa only [mem_ball, dist_zero_right] using hx.1
  have hf : ContDiffOn ℝ 1 f V := by
    have hn : ContDiffOn ℝ 1 (fun x : Point n => ‖x‖) V :=
      contDiffOn_id.norm ℝ (fun x hx => hx.2)
    exact (contDiffOn_const.sub hn).rpow_const_of_ne
      (fun x hx => (sub_pos.mpr (hnorm x hx)).ne')
  have he := (u.wp.restrict ho hs).to_wp_loc.unique_ae (wp_loc_of_contDiffOn ho hf)
    (ae_restrict_of_ae_restrict_of_subset hs hu)
  have hnull : ball (0 : Point n) R =ᵐ[volume] V := by
    simpa only [V, insert_sdiff_singleton, insert_eq_of_mem (mem_ball_self hR)] using
      (insert_ae_eq_self (μ := volume) 0 V)
  apply ae_mono (Measure.restrict_congr_set hnull).le
  filter_upwards [he, ae_restrict_mem ho.measurableSet] with x hx hxV
  rw [hx]
  exact norm_gradient_barrier hxV.2 (hnorm x hxV) hα

end SurfaceEnergies
