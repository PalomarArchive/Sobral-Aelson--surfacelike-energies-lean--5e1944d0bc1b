module

public import ASU.Frozen.Wp
import ASU.Analysis.LpMollificationOneLe
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.MetricSpace.Thickening

/- Adapted from Sobral-Teixeira-Urbano.
STU/Analysis/WeakGradientConvolution.lean
STU/Analysis/WeakTestApproximationOneLe.lean
The latter extends STU/Analysis/WeakTestApproximation.lean to p ≥ 1.
Here reflected tests use arbitrary directions on U. Both fields are extended
by zero only as Lp functions, and gradient identification is local to K. -/

/-! # Simultaneous smoothing of a Sobolev pair on a compact interior set -/

open Filter MeasureTheory Set Metric
open scoped ContDiff RealInnerProductSpace Topology Convolution

namespace ASU

variable {n : ℕ} {p : ℝ} {U K : Set (E n)} {u : E n → ℝ} {G : E n → E n}

private theorem reflected_kernel_identity (hu : wp p U u G)
    {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (x : E n) (hs : tsupport (fun y => η (x - y)) ⊆ U) (d : E n) :
    (∫ y, U.indicator u y * fderiv ℝ η (x - y) d) =
      ∫ y, ⟪U.indicator G y, d⟫ * η (x - y) := by
  have ht : test U (fun y => η (x - y)) :=
    ⟨hη.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft x), hs⟩
  have hd (y : E n) : fderiv ℝ (fun z => η (x - z)) y = -(fderiv ℝ η (x - y)) := by
    have h := ((hη.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    convert! h.fderiv using 1
    ext a
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      zero_sub, map_neg, neg_apply, Pi.sub_apply, id_eq]
  have hw := hu.2.2.2.2 _ ht d
  simp only [hd, neg_apply, mul_neg, integral_neg, neg_inj] at hw
  rw [← integral_indicator hu.2.1.measurableSet, ← integral_indicator hu.2.1.measurableSet] at hw
  refine (integral_congr_ae ?_).trans (hw.trans (integral_congr_ae ?_))
  · exact Eventually.of_forall fun y =>
      (Set.indicator_mul_left (i := y) U u (fun z => fderiv ℝ η (x - z) d)).symm
  · refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ U <;> simp [hy]

private theorem gradient_smooth_indicator (hu : wp p U u G)
    (huI : LocallyIntegrable (U.indicator u))
    (φ : ContDiffBump (0 : E n)) (x : E n)
    (hs : tsupport (fun y => φ.normed volume (x - y)) ⊆ U) :
    gradient (fun z => ∫ y, U.indicator u y * φ.normed volume (z - y)) x =
      ∫ y, φ.normed volume (x - y) • U.indicator G y := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hG := (memLp_indicator_iff_restrict hu.2.1.measurableSet.nullMeasurableSet).mpr
    hu.2.2.2.1
  have hi := integrable_normed_convolution_of_one_le (one_le_two.trans hu.1) hG φ x
  have hη : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hc := φ.hasCompactSupport_normed (μ := volume)
  have hF := hc.hasFDerivAt_convolution_right L huI hη x
  apply ext_inner_right ℝ
  intro d
  rw [inner_gradient_left, real_inner_comm, ← integral_inner hi]
  change fderiv ℝ (U.indicator u ⋆[L, volume] φ.normed volume) x d = _
  rw [hF.fderiv, convolution_precompR_apply L huI (hc.fderiv ℝ)
    (hη.continuous_fderiv (by norm_num))]
  refine (reflected_kernel_identity hu φ.contDiff_normed hc x hs d).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_comm, mul_comm]

private theorem tendsto_restrict_of_indicator {W : Type*} [NormedAddCommGroup W]
    {f : E n → W} {v : ℕ → E n → W} (hU : IsOpen U)
    (ht : Tendsto (fun i => eLpNorm (v i - U.indicator f) (ENNReal.ofReal p) volume)
      atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (v i - f) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro i
  have heq : (v i - f) =ᵐ[volume.restrict U] v i - U.indicator f :=
    EventuallyEq.rfl.sub (indicator_ae_eq_restrict hU.measurableSet.nullMeasurableSet).symm
  dsimp only
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- Both smoothings converge on all of U. They form a classical gradient pair
on the chosen compact set K, without any trace assumption on the original pair. -/
public theorem wp.smooth_approx_on (hu : wp p U u G) (hμ : volume U < ⊤)
    (hK : IsCompact K) (hs : K ⊆ U) :
    ∃ v : ℕ → E n → ℝ, ∃ V : ℕ → E n → E n,
      (∀ i, ContDiff ℝ ∞ (v i)) ∧
      (∀ i, ∀ x ∈ K, gradient (v i) x = V i x) ∧
      (∀ i, MemLp (v i) (ENNReal.ofReal p) (volume.restrict U)) ∧
      (∀ i, MemLp (V i) (ENNReal.ofReal p) (volume.restrict U)) ∧
      Tendsto (fun i => eLpNorm (v i - u) (ENNReal.ofReal p) (volume.restrict U))
        atTop (𝓝 0) ∧
      Tendsto (fun i => eLpNorm (V i - G) (ENNReal.ofReal p) (volume.restrict U))
        atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hu.2.1 hs
  let φ : ℕ → ContDiffBump (0 : E n) := fun i =>
    { rIn := (δ / ((i : ℝ) + 1)) / 2
      rOut := δ / ((i : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0) := by
    simpa only [φ, mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hU := hu.2.1.measurableSet
  have hp := one_le_two.trans hu.1
  have hu' := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hu.2.2.1
  have hG' := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hu.2.2.2.1
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hμ.ne
  have hi : Integrable (U.indicator u) :=
    (integrable_indicator_iff hU).mpr (hu.2.2.1.integrable (ENNReal.one_le_ofReal.mpr hp))
  let v : ℕ → E n → ℝ := fun i x => ∫ y, U.indicator u y * (φ i).normed volume (x - y)
  let V : ℕ → E n → E n := fun i x => ∫ y, (φ i).normed volume (x - y) • U.indicator G y
  refine ⟨v, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (φ i).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hi.locallyIntegrable (φ i).contDiff_normed
  · intro i x hx
    apply gradient_smooth_indicator hu hi.locallyIntegrable (φ i) x
    intro y hy
    have hm : x - y ∈ tsupport ((φ i).normed volume) :=
      tsupport_comp_subset_preimage (f := fun z => x - z) ((φ i).normed volume)
        (continuous_const.sub continuous_id) hy
    rw [(φ i).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hm
    apply hδU
    apply mem_cthickening_of_dist_le y x δ K hx
    rw [dist_comm, dist_eq_norm]
    exact hm.trans (div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg i)))
  · intro i
    simpa only [v, smul_eq_mul, mul_comm] using
      (memLp_normed_convolution_of_one_le hp hu' (φ i)).restrict U
  · exact fun i => (memLp_normed_convolution_of_one_le hp hG' (φ i)).restrict U
  · apply tendsto_restrict_of_indicator hu.2.1
    simpa only [v, Pi.sub_def, smul_eq_mul, mul_comm] using
      tendsto_eLpNorm_normed_convolution_sub_of_one_le hφ hp hu'
  · apply tendsto_restrict_of_indicator hu.2.1
    exact tendsto_eLpNorm_normed_convolution_sub_of_one_le hφ hp hG'

end ASU
