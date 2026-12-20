/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

public import ASU.Frozen.WpLoc
import ASU.Analysis.SobolevLocality
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Almost everywhere identification by ball averages

Adapted here to n ≥ 1. Adapt the indicator localization and open-ball
comparison from Sobral–Teixeira–Urbano, `VectorBallAverageDifferentiation`
(see also DeGiorgi, `Oscillation/Campanato.lean`). Apply Mathlib's
differentiation theorem to all positive radii tending to zero. -/

open Filter MeasureTheory Set Metric
open scoped Topology

namespace ASU

/-- The averages converge almost everywhere to the original Sobolev function. -/
public theorem wp_loc.ae_tendsto_mean {n : ℕ} {p : ℝ} {Ω : Set (E n)}
    {u : E n → ℝ} {G : E n → E n} (hu : wp_loc p Ω u G) (hn : 1 ≤ n) :
    ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun r : ℝ => ⨍ y in ball x r, u y) (𝓝[>] 0) (𝓝 (u x)) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply ae_of_forall_interior_region hu.2.1
  intro U hU
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hU.2.1.measure_lt_top).ne
  have hi : IntegrableOn u U :=
    (hu.2.2 U hU).2.2.1.integrable (ENNReal.one_le_ofReal.mpr (one_le_two.trans hu.1))
  have hf := hi.integrable_indicator hU.1.measurableSet
  rw [ae_restrict_iff' hU.1.measurableSet]
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hf.locallyIntegrable 0]
    with x hx hxU
  have hav : Tendsto (fun r : ℝ => ⨍ y in closedBall x r, U.indicator u y)
      (𝓝[>] 0) (𝓝 (U.indicator u x)) :=
    hx (fun _ : ℝ => x) id tendsto_id
      (.of_forall fun r => mem_closedBall_self (zero_mul r).ge)
  rw [indicator_of_mem hxU u] at hav
  refine hav.congr' ?_
  filter_upwards [(eventually_ball_subset (hU.1.mem_nhds hxU)).filter_mono
    nhdsWithin_le_nhds] with r hr
  have heq : ball x r =ᵐ[volume] closedBall x r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  exact (setAverage_congr heq.symm).trans (setAverage_congr_fun measurableSet_ball
    (.of_forall fun _ hy => indicator_of_mem (hr hy) u))

end ASU
