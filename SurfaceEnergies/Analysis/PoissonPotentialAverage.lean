module

public import SurfaceEnergies.Analysis.PoissonPotentialIntegral
public import SurfaceEnergies.Analysis.PoissonPotentialKernel

/-! # Center regularity of averages with a continuous vector weight -/

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {U K : Set (Point n)} {I : Set ℝ} {g : Point n → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Point n → E}

private theorem poisson_sample_continuous {Y : Type} [TopologicalSpace Y]
    {f : Point n → Y} (hf : ContinuousOn f K)
    (hmap : ∀ x ∈ U, ∀ s ∈ I, ∀ y ∈ closedBall (0 : Point n) 1, x + s • y ∈ K) :
    ContinuousOn (fun p : (Point n × ℝ) × Point n => f (p.1.1 + p.1.2 • p.2))
      ((U ×ˢ I) ×ˢ closedBall (0 : Point n) 1) := by
  have hc : Continuous (fun p : (Point n × ℝ) × Point n => p.1.1 + p.1.2 • p.2) :=
    continuous_fst.fst.add (continuous_fst.snd.smul continuous_snd)
  exact hf.comp hc.continuousOn fun p hp => hmap _ hp.1.1 _ hp.1.2 _ hp.2

/-- Joint continuity of an average, including at vanishing radius. -/
public theorem poisson_average_continuous (hU : IsCompact U) (hI : IsCompact I)
    (hg : ContinuousOn g K) (ha : Continuous a)
    (hmap : ∀ x ∈ U, ∀ s ∈ I, ∀ y ∈ closedBall (0 : Point n) 1, x + s • y ∈ K) :
    ContinuousOn (fun p : Point n × ℝ =>
      ∫ y in closedBall (0 : Point n) 1, g (p.1 + p.2 • y) • a y) (U ×ˢ I) := by
  have hc := poisson_sample_continuous hg hmap
  exact poisson_continuous_integral (hU.prod hI) (isCompact_closedBall _ _)
    (F := fun p y => g (p.1 + p.2 • y) • a y)
    (hc.smul (ha.comp continuous_snd).continuousOn)

private theorem poisson_fixed_parameter {Y : Type} [TopologicalSpace Y]
    {B : Set (Point n)} {F : Point n × ℝ → Point n → Y}
    (hf : ContinuousOn (Function.uncurry F) ((U ×ˢ I) ×ˢ B))
    {s : ℝ} (hs : s ∈ I) :
    ContinuousOn (Function.uncurry (fun z y => F (z, s) y)) (U ×ˢ B) := by
  have hc : Continuous (fun p : Point n × Point n => ((p.1, s), p.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  exact hf.comp hc.continuousOn fun p hp => ⟨⟨hp.1, hs⟩, hp.2⟩

private theorem poisson_shift_derivative {z y : Point n} {L : Point n →L[ℝ] ℝ} {s : ℝ}
    (h : HasFDerivAt g L (z + s • y)) (a : Point n → E) :
    HasFDerivAt (fun w => g (w + s • y) • a y) (L.smulRight (a y)) z := by
  have hc := h.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (s • y))
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hc.smul_const (a y)

/-- A second center derivative needs only the first derivative of the data
after one derivative has been taken on the smooth kernel. -/
public theorem poisson_average_contDiff (hU : IsCompact U) (hI : IsCompact I)
    (hg : ContinuousOn g K) (ha : Continuous a)
    (hmap : ∀ x ∈ U, ∀ s ∈ I, ∀ y ∈ closedBall (0 : Point n) 1, x + s • y ∈ K)
    {dg : Point n → Point n →L[ℝ] ℝ} (hcg : ContinuousOn dg K)
    (hdg : ∀ z ∈ K, HasFDerivAt g (dg z) z) (hx : x ∈ interior U) :
    ContDiffAt ℝ 1 (fun z => ∫ s in I, ∫ y in closedBall (0 : Point n) 1,
      g (z + s • y) • a y) x := by
  let B := closedBall (0 : Point n) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  let F := fun (p : Point n × ℝ) (y : Point n) => g (p.1 + p.2 • y) • a y
  let D := fun (p : Point n × ℝ) (y : Point n) => (dg (p.1 + p.2 • y)).smulRight (a y)
  have hcF : ContinuousOn (Function.uncurry F) ((U ×ˢ I) ×ˢ B) :=
    (poisson_sample_continuous hg hmap).smul (ha.comp continuous_snd).continuousOn
  have hcD : ContinuousOn (Function.uncurry D) ((U ×ˢ I) ×ˢ B) := by
    have hc : Continuous (fun p : (Point n →L[ℝ] ℝ) × E => p.1.smulRight p.2) :=
      (ContinuousLinearMap.smulRightL ℝ (Point n) E).continuous₂
    exact hc.comp_continuousOn ((poisson_sample_continuous hcg hmap).prodMk
      (ha.comp continuous_snd).continuousOn)
  let F' := fun z s => ∫ y in B, F (z, s) y
  let D' := fun z s => ∫ y in B, D (z, s) y
  have hcF' : ContinuousOn (Function.uncurry F') (U ×ˢ I) :=
    poisson_continuous_integral (hU.prod hI) hB hcF
  have hcD' : ContinuousOn (Function.uncurry D') (U ×ˢ I) :=
    poisson_continuous_integral (hU.prod hI) hB hcD
  refine contDiffAt_one_iff.mpr ⟨fun z => ∫ s in I, D' z s, interior U, isOpen_interior.mem_nhds hx,
    (poisson_continuous_integral hU hI hcD').mono interior_subset, fun z hz => ?_⟩
  refine poisson_integral_derivative_interior hI hcF' hcD' ?_ hz
  refine (ae_restrict_mem hI.measurableSet).mono fun s hs w hw => ?_
  refine poisson_integral_derivative hU hB (poisson_fixed_parameter hcF hs)
    (poisson_fixed_parameter hcD hs) ?_ (mem_interior_iff_mem_nhds.mp hw)
  refine (ae_restrict_mem hB.measurableSet).mono fun y hy t ht => ?_
  exact poisson_shift_derivative (hdg _ (hmap t ht s hs y hy)) a

end SurfaceEnergies
