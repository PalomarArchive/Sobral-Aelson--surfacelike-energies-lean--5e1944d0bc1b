module

public import ASU.Frozen.E
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import ASU.Analysis.LpTranslationOneLe
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/- Adapted from Sobral-Teixeira-Urbano, STU/Analysis/LpMollificationOneLe.lean
The STU file extends STU/Analysis/LpMollification.lean to p ≥ 1.
ASU uses its own Euclidean space alias, namespace and focused imports.
The theorem statements and proofs are unchanged. -/

/-! Actual normalized-kernel Lp approximation on the original raw carrier. -/
public section
set_option autoImplicit false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace ASU

private theorem integral_enorm_rpow_le {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p)
    {v : X → V} (hv : AEStronglyMeasurable v μ) :
    ‖∫ x, v x ∂μ‖ₑ ^ p ≤ ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hle : ‖∫ x, v x ∂μ‖ₑ ≤ eLpNorm v (ENNReal.ofReal p) μ :=
    (enorm_integral_le_lintegral_enorm v).trans
      (lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp1))
  calc
    ‖∫ x, v x ∂μ‖ₑ ^ p ≤ (eLpNorm v (ENNReal.ofReal p) μ) ^ p :=
      ENNReal.rpow_le_rpow hle hp0.le
    _ = ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hp0))
        ENNReal.ofReal_ne_top hv, ENNReal.toReal_ofReal hp0.le]
      simpa only [one_div] using ENNReal.rpow_inv_rpow hp0.ne' _

private theorem integral_normed_density {n : ℕ} (φ : ContDiffBump (0 : E n)) :
    ∫⁻ z, ENNReal.ofReal (φ.normed volume z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

private theorem normed_density_probability {n : ℕ} (φ : ContDiffBump (0 : E n)) :
    IsProbabilityMeasure
      ((volume : Measure (E n)).withDensity (fun z => ENNReal.ofReal (φ.normed volume z))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact integral_normed_density φ

private theorem eLpNorm_rpow_eq {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {v : X → V} (hv : AEStronglyMeasurable v μ) :
    (eLpNorm v (ENNReal.ofReal p) μ) ^ p = ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hv,
    ENNReal.toReal_ofReal hp.le]
  simpa only [one_div] using ENNReal.rpow_inv_rpow hp.ne' _

/-- Every raw normalized-kernel convolution integral exists, even when the original
field is merely in `Lp`. The convolution is written in the weak-gradient orientation. -/
theorem integrable_normed_convolution_of_one_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ} (hp : 1 ≤ p)
    {f : E n → V} (hf : MemLp f (ENNReal.ofReal p) volume)
    (φ : ContDiffBump (0 : E n)) (x : E n) :
    Integrable (fun y => φ.normed volume (x - y) • f y) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith only [hp])
  exact (convolutionExistsAt_iff_integrable_swap (L := lsmul ℝ ℝ)).mp
    (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed (hf.locallyIntegrable hp1) x)

/-- The true raw convolution error is controlled by the average of the errors of
translations with the very same normalized kernel. -/
theorem eLpNorm_normed_convolution_sub_rpow_le_of_one_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : ℝ} (hp : 1 ≤ p) {f : E n → V}
    (hf : MemLp f (ENNReal.ofReal p) volume) (φ : ContDiffBump (0 : E n)) :
    (eLpNorm (fun x => (∫ y, φ.normed volume (x - y) • f y) - f x)
      (ENNReal.ofReal p) volume) ^ p ≤
      ∫⁻ z, ENNReal.ofReal (φ.normed volume z) *
        (eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume) ^ p := by
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith only [hp])
  let η : E n → ℝ := φ.normed volume
  let ν : Measure (E n) := volume.withDensity (fun z => ENNReal.ofReal (η z))
  let : IsProbabilityMeasure ν := normed_density_probability φ
  have hη : Measurable (fun z => ENNReal.ofReal (η z)) :=
    φ.continuous_normed.measurable.ennreal_ofReal
  have hηfin : ∀ᵐ z ∂volume, ENNReal.ofReal (η z) < ⊤ :=
    Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hηreal (z : E n) : (ENNReal.ofReal (η z)).toReal = η z :=
    ENNReal.toReal_ofReal (φ.nonneg_normed z)
  have hconv : ConvolutionExists η f (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed (hf.locallyIntegrable hp1)
  have hint (x : E n) : Integrable (fun z => f (x - z)) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hη hηfin).mpr
    simpa only [hηreal, lsmul_apply] using (hconv x).integrable
  have heq (x : E n) :
      (∫ y, η (x - y) • f y) - f x = ∫ z, f (x - z) - f x ∂ν := by
    rw [integral_sub (hint x) (integrable_const (f x)), integral_const]
    simp only [probReal_univ, one_smul]
    rw [integral_withDensity_eq_integral_toReal_smul hη hηfin]
    simp only [hηreal]
    exact congrArg (fun v => v - f x) (convolution_lsmul_swap (f := η) (g := f) (x := x)).symm
  have herr : AEStronglyMeasurable
      (fun x => (∫ y, η (x - y) • f y) - f x) volume := by
    have hc : Continuous (η ⋆[lsmul ℝ ℝ, volume] f) :=
      φ.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
        φ.continuous_normed (hf.locallyIntegrable hp1)
    have ha := hc.aestronglyMeasurable.sub hf.aestronglyMeasurable
    change AEStronglyMeasurable (fun x => (η ⋆[lsmul ℝ ℝ, volume] f) x - f x) volume at ha
    simpa only [convolution_lsmul_swap] using ha
  have hjoint : AEStronglyMeasurable
      (fun w : E n × E n => f (w.1 - w.2) - f w.1) (volume.prod ν) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume ν)).sub
        hf.aestronglyMeasurable.comp_fst
  have hdiff (z : E n) : AEStronglyMeasurable (fun x => f (x - z) - f x) volume := by
    have hpres : MeasurePreserving (fun x : E n => x - z) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-z)
    exact ((hf.comp_measurePreserving hpres).sub hf).aestronglyMeasurable
  calc
    (eLpNorm (fun x => (∫ y, η (x - y) • f y) - f x)
      (ENNReal.ofReal p) volume) ^ p
        = ∫⁻ x, ‖(∫ y, η (x - y) • f y) - f x‖ₑ ^ p := eLpNorm_rpow_eq hp0 herr
    _ ≤ ∫⁻ x, ∫⁻ z, ‖f (x - z) - f x‖ₑ ^ p ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [heq x]
      exact integral_enorm_rpow_le (show 1 ≤ p by linarith only [hp])
        ((hint x).sub (integrable_const (f x))).aestronglyMeasurable
    _ = ∫⁻ z, ∫⁻ x, ‖f (x - z) - f x‖ₑ ^ p ∂volume ∂ν :=
      lintegral_lintegral_swap (hjoint.enorm.pow_const p)
    _ = ∫⁻ z, ENNReal.ofReal (η z) *
        (∫⁻ x, ‖f (x - z) - f x‖ₑ ^ p) := by
      exact lintegral_withDensity_eq_lintegral_mul₀' hη.aemeasurable
        (hjoint.enorm.pow_const p).lintegral_prod_left'
    _ = ∫⁻ z, ENNReal.ofReal (η z) *
        (eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume) ^ p := by
      apply lintegral_congr
      intro z
      rw [eLpNorm_rpow_eq hp0 (hdiff z)]

private theorem eLpNorm_normed_convolution_sub_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : ℝ} (hp : 1 ≤ p) {f : E n → V}
    (hf : MemLp f (ENNReal.ofReal p) volume) (φ : ContDiffBump (0 : E n))
    {ε : ℝ≥0∞} (hε : ∀ z ∈ Function.support (φ.normed volume),
      eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume ≤ ε) :
    eLpNorm (fun x => (∫ y, φ.normed volume (x - y) • f y) - f x)
      (ENNReal.ofReal p) volume ≤ ε := by
  apply (ENNReal.rpow_le_rpow_iff (show 0 < p by linarith only [hp])).mp
  refine (eLpNorm_normed_convolution_sub_rpow_le_of_one_le hp hf φ).trans ?_
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (φ.normed volume z) * ε ^ p := by
      apply lintegral_mono
      intro z
      by_cases hz : φ.normed volume z = 0
      · simp only [hz, ENNReal.ofReal_zero, zero_mul, le_refl]
      · exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
          (hε z hz) (show 0 ≤ p by linarith only [hp]))
    _ = ε ^ p := by
      rw [lintegral_mul_const _ φ.continuous_normed.measurable.ennreal_ofReal,
        integral_normed_density φ, one_mul]

/-- Each actual smoothed field remains in the same global `Lp` space. -/
theorem memLp_normed_convolution_of_one_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : ℝ} (hp : 1 ≤ p) {f : E n → V}
    (hf : MemLp f (ENNReal.ofReal p) volume) (φ : ContDiffBump (0 : E n)) :
    MemLp (fun x => ∫ y, φ.normed volume (x - y) • f y)
      (ENNReal.ofReal p) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith only [hp])
  have hbound (z : E n) :
      eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume + eLpNorm f (ENNReal.ofReal p) volume := by
    have hpres : MeasurePreserving (fun x : E n => x - z) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-z)
    exact (eLpNorm_sub_le (f := fun x => f (x - z)) (g := f) hp1).trans_eq (congrArg
      (fun t => t + eLpNorm f (ENNReal.ofReal p) volume)
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hpres))
  have herr : MemLp
      (fun x => (∫ y, φ.normed volume (x - y) • f y) - f x)
      (ENNReal.ofReal p) volume := by
    exact lt_of_le_of_lt
      (eLpNorm_normed_convolution_sub_le hp hf φ (fun z _ => hbound z))
      (ENNReal.add_lt_top.mpr ⟨hf.eLpNorm_lt_top, hf.eLpNorm_lt_top⟩)
  convert herr.add hf using 1
  ext x
  exact (sub_add_cancel _ _).symm

/-- Any one shrinking family of normalized smooth kernels converges in the actual
raw `Lp` norm. The same family may therefore be used for a scalar function and its
Euclidean weak-gradient field. -/
theorem tendsto_eLpNorm_normed_convolution_sub_of_one_le {n : ℕ} {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {l : Filter ι} {φ : ι → ContDiffBump (0 : E n)}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {p : ℝ} (hp : 1 ≤ p) {f : E n → V}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun i => eLpNorm
      (fun x => (∫ y, (φ i).normed volume (x - y) • f y) - f x)
      (ENNReal.ofReal p) volume) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hsmall : ∀ᶠ z : E n in 𝓝 0,
      eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume ≤ ε :=
    ENNReal.tendsto_nhds_zero.mp (tendsto_eLpNorm_sub_translation_of_one_le hp hf) ε hε
  have hsupport := (ContDiffBump.tendsto_support_normed_smallSets
    (μ := (volume : Measure (E n))) hφ).eventually hsmall.smallSets
  exact hsupport.mono fun i hi => eLpNorm_normed_convolution_sub_le hp hf (φ i) hi

end ASU
