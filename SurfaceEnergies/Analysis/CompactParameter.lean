module

public import SurfaceEnergies.Frozen.Point
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrating continuous families on compact sets -/

open MeasureTheory Metric Filter Set
open scoped Topology
namespace SurfaceEnergies

variable {n : ℕ+} {K : Set (Point n)} {I : Set ℝ}

private theorem slice_cont {F : ℝ → Point n → ℝ}
    (h : ContinuousOn (Function.uncurry F) (I ×ˢ K)) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (F t) K :=
  h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)

/-- Continuity including endpoints, on a fixed compact spatial set. -/
public theorem continuousOn_kernel_integral {F : ℝ → Point n → ℝ}
    (hi : IsCompact I) (hk : IsCompact K)
    (h : ContinuousOn (Function.uncurry F) (I ×ˢ K)) :
    ContinuousOn (fun t => ∫ y in K, F t y) I := by
  obtain ⟨C, hC⟩ := (hi.prod hk).exists_bound_of_continuousOn h
  refine continuousOn_of_dominated (bound := fun _ => C)
    (fun _ ht => ((slice_cont h ht).integrableOn_compact (μ := volume) hk).aestronglyMeasurable) ?_
    (show IntegrableOn (fun _ => C) K volume from integrableOn_const hk.measure_lt_top.ne) ?_
  · intro t ht
    exact (ae_restrict_mem hk.measurableSet).mono fun y hy => hC (t,y) ⟨ht, hy⟩
  · filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
    exact h.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, hy⟩)

/-- A compact interval about a positive radius controls differentiation. -/
public theorem hasDerivAt_kernel_integral {F G : ℝ → Point n → ℝ}
    (hi : IsCompact I) (hk : IsCompact K)
    (h : ContinuousOn (Function.uncurry F) (I ×ˢ K))
    (hg : ContinuousOn (Function.uncurry G) (I ×ˢ K))
    (hd : ∀ t ∈ I, ∀ y ∈ K, HasDerivAt (fun s => F s y) (G t y) t)
    {r : ℝ} (hr : I ∈ 𝓝 r) :
    HasDerivAt (fun t => ∫ y in K, F t y) (∫ y in K, G r y) r := by
  obtain ⟨C, hC⟩ := (hi.prod hk).exists_bound_of_continuousOn hg
  have he (t : ℝ) (ht : t ∈ I) := (slice_cont h ht).integrableOn_compact (μ := volume) hk
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := G) (F := F) (bound := fun _ => C) hr
    ((eventually_mem_set.mpr hr).mono fun t ht => (he t ht).aestronglyMeasurable) (he r (mem_of_mem_nhds hr))
    ((slice_cont hg (mem_of_mem_nhds hr)).integrableOn_compact (μ := volume) hk).aestronglyMeasurable ?_
    (show IntegrableOn (fun _ => C) K volume from integrableOn_const hk.measure_lt_top.ne) ?_).2
  · exact (ae_restrict_mem hk.measurableSet).mono fun y hy t ht => hC (t,y) ⟨ht, hy⟩
  · exact (ae_restrict_mem hk.measurableSet).mono fun y hy t ht => hd t ht y hy

end SurfaceEnergies
