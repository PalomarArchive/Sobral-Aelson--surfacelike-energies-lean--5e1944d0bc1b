module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Differentiating parameter integrals on compact products

The derivative formula may fail on a null set of parameters. In the Poisson
potential the exceptional parameter is radius zero.
-/

open MeasureTheory Filter Set Metric
open scoped Topology
namespace SurfaceEnergies

variable {X A H E : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [TopologicalSpace A] [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [OpensMeasurableSpace A]
  {μ : Measure A} [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint continuity suffices on a compact product. -/
public theorem poisson_continuous_integral
    {U : Set X} {K : Set A} (hU : IsCompact U) (hK : IsCompact K)
    {F : X → A → E} (hf : ContinuousOn (Function.uncurry F) (U ×ˢ K)) :
    ContinuousOn (fun x => ∫ y in K, F x y ∂μ) U := by
  obtain ⟨M, hM⟩ := (hU.prod hK).exists_bound_of_continuousOn hf
  refine continuousOn_of_dominated ?_ ?_
    (integrableOn_const (μ := μ) (C := M) hK.measure_lt_top.ne) ?_
  · intro x hx
    have hc : ContinuousOn (F x) K :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)
    exact hc.aestronglyMeasurable hK.measurableSet
  · exact fun x hx => (ae_restrict_mem hK.measurableSet).mono fun y hy => hM (x,y) ⟨hx, hy⟩
  exact (ae_restrict_mem hK.measurableSet).mono fun y hy =>
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, hy⟩)

/-- Uniform derivative domination follows by compactness, with no estimate
depending on the small integration parameter. -/
public theorem poisson_integral_derivative
    {U : Set H} {K : Set A} (hU : IsCompact U) (hK : IsCompact K)
    {F : H → A → E} {D : H → A → H →L[ℝ] E}
    (hf : ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hd : ContinuousOn (Function.uncurry D) (U ×ˢ K))
    (h : ∀ᵐ y ∂μ.restrict K, ∀ x ∈ U, HasFDerivAt (fun z => F z y) (D x y) x)
    {x : H} (hx : U ∈ 𝓝 x) :
    HasFDerivAt (fun z => ∫ y in K, F z y ∂μ) (∫ y in K, D x y ∂μ) x := by
  obtain ⟨M, hM⟩ := (hU.prod hK).exists_bound_of_continuousOn hd
  have hc (z : H) (hz : z ∈ U) : ContinuousOn (F z) K :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hz, hy⟩)
  have he : ContinuousOn (D x) K :=
    hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨mem_of_mem_nhds hx, hy⟩)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le hx ?_
    ((hc x (mem_of_mem_nhds hx)).integrableOn_compact hK)
    (he.aestronglyMeasurable hK.measurableSet) ?_
    (integrableOn_const (μ := μ) (C := M) hK.measure_lt_top.ne) h
  · exact Filter.eventually_of_mem hx fun z hz => (hc z hz).aestronglyMeasurable hK.measurableSet
  exact (ae_restrict_mem hK.measurableSet).mono fun y hy x' hx' => hM (x',y) ⟨hx', hy⟩


/-- Restrict the center variable to a closed ball inside the parameter domain. -/
public theorem poisson_integral_derivative_interior [ProperSpace H]
    {U : Set H} {K : Set A} (hK : IsCompact K)
    {F : H → A → E} {D : H → A → H →L[ℝ] E}
    (hf : ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hd : ContinuousOn (Function.uncurry D) (U ×ˢ K))
    (h : ∀ᵐ y ∂μ.restrict K, ∀ x ∈ interior U, HasFDerivAt (fun z => F z y) (D x y) x)
    {x : H} (hx : x ∈ interior U) :
    HasFDerivAt (fun z => ∫ y in K, F z y ∂μ) (∫ y in K, D x y ∂μ) x := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  have he := Set.prod_mono (hsub.trans interior_subset) (Subset.rfl (s := K))
  exact poisson_integral_derivative (isCompact_closedBall x r) hK
    (hf.mono he) (hd.mono he) (h.mono fun y hy z hz => hy z (hsub hz)) (closedBall_mem_nhds x hr)

end SurfaceEnergies
