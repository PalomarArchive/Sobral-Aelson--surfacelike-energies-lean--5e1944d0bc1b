module

public import SurfaceEnergies.Frozen.IsTest
import SurfaceEnergies.Analysis.AnnularConvolution
import SurfaceEnergies.Analysis.AnnularRadial
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Linarith

/-! # Smoothing a distributional Laplacian bound on smaller balls

The local approximation adapts the compact uniform continuity argument of
ASU.Harmonic.WeakViscosityTwo at 93fbea6d. We truncate by an indicator on the
larger closed ball. No extension of the equation past this ball is needed.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Convolution
namespace SurfaceEnergies

variable {n : ℕ+} {f : Point n → ℝ} {P K : Set (Point n)}

private theorem annular_restrict_laplacian {φ : Point n → ℝ}
    (f : Point n → ℝ) (hs : tsupport φ ⊆ K) (hK : K ⊆ P) :
    (∫ z, K.indicator f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i)) =
    ∫ z in P, f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i) := by
  have hz (z : Point n) (hz : z ∉ K) :
      (∑ i : Fin n, gradient (fun w => gradient φ w i) z i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [annular_coord]
    have h := (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))
      (f := φ)).trans hs
    rw [fderiv_of_notMem_tsupport ℝ (fun hm => hz (h hm)), zero_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z h => mul_eq_zero_of_right _ (hz z (fun h' => h (hK h'))))]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ K
  · rw [indicator_of_mem h]
  · rw [hz z h, mul_zero, mul_zero]

/-- A mollified Laplacian inherits every property verified against all
nonnegative tests of unit mass in the larger ball. -/
public theorem annular_smooth_laplacian {x : Point n} {r R ε : ℝ} {L : ℝ → Prop}
    (hr : r < R) (hP : closedBall x R ⊆ P) (hf : ContinuousOn f P)
    (hweak : ∀ φ, is_test P φ → (∀ z ∈ P, 0 ≤ φ z) → tsupport φ ⊆ closedBall x R →
      (∫ z in P, φ z) = 1 →
      L (∫ z in P, f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i)))
    (hε : 0 < ε) :
    ∃ u : Point n → ℝ, ContDiff ℝ ∞ u ∧ ∀ z ∈ closedBall x r, |u z - f z| ≤ ε ∧
      L (∑ i : Fin n, gradient (fun w => gradient u w i) z i) := by
  let K := closedBall x R
  let F := K.indicator f
  have hK := isCompact_closedBall x R
  have hF : Integrable F :=
    ((hf.mono hP).integrableOn_compact hK).integrable_indicator measurableSet_closedBall
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hf.mono hP)) ε hε
  let φ : ContDiffBump (0 : Point n) :=
    { rIn := min δ (R - r) / 2
      rOut := min δ (R - r)
      rIn_pos := half_pos (lt_min hδ (sub_pos.mpr hr))
      rIn_lt_rOut := half_lt_self (lt_min hδ (sub_pos.mpr hr)) }
  let k := φ.normed volume
  have hk : ContDiff ℝ ∞ k := φ.contDiff_normed
  have hc : HasCompactSupport k := φ.hasCompactSupport_normed
  let u := fun w => ∫ z, F z * k (w - z)
  refine ⟨u, hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hF.locallyIntegrable hk, ?_⟩
  intro z hz
  have hnear (w : Point n) (hw : dist w z ≤ φ.rOut) : w ∈ K := by
    apply mem_closedBall.mpr
    linarith only [dist_triangle w z x, mem_closedBall.mp hz,
      hw.trans (min_le_right δ (R - r))]
  constructor
  · have hz' : z ∈ K := closedBall_subset_closedBall hr.le hz
    have hδ' (w : Point n) (hw : w ∈ ball z φ.rOut) : dist (F w) (F z) ≤ ε := by
      have h := mem_ball.mp hw
      have hw' := hnear w h.le
      rw [show F w = f w from indicator_of_mem hw' _, show F z = f z from indicator_of_mem hz' _]
      exact (huc _ hw' _ hz' (h.trans_le (min_le_left _ _))).le
    have h := φ.dist_normed_convolution_le hF.aestronglyMeasurable hδ'
    rw [convolution_lsmul_swap, show F z = f z from indicator_of_mem hz' _, Real.dist_eq] at h
    simpa only [smul_eq_mul, mul_comm, u, k] using h
  · let q := fun w => k (z - w)
    have hs : tsupport q ⊆ K := by
      intro w hw
      have h : z - w ∈ tsupport (φ.normed volume) :=
        tsupport_comp_subset_preimage (f := fun v => z - v) k
          (continuous_const.sub continuous_id) hw
      rw [φ.tsupport_normed_eq, mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] at h
      exact hnear w h
    have ht : is_test P q := ⟨hk.comp (contDiff_const.sub contDiff_id),
      hc.comp_homeomorph (Homeomorph.subLeft z), hs.trans hP⟩
    have hm := hweak q ht (fun _ _ => φ.nonneg_normed _) hs
    have hone : (∫ w in P, q w) = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun w hw => image_eq_zero_of_notMem_tsupport (fun h => hw (ht.2.2 h)))]
      exact (integral_sub_left_eq_self k volume z).trans φ.integral_normed
    have he := (annular_laplacian_convolution hF.locallyIntegrable hk hc z).trans
      (annular_restrict_laplacian f hs hP)
    exact he.symm ▸ hm hone

/-- The pointwise Laplacian estimate is preserved without loss, even for a
nonpositive bound. Only the function approximation depends on ε. -/
public theorem annular_smooth_laplacian_le {x : Point n} {r R ε c : ℝ}
    (hr : r < R) (hP : closedBall x R ⊆ P) (hf : ContinuousOn f P)
    (hweak : ∀ φ, is_test P φ → (∀ z ∈ P, 0 ≤ φ z) → tsupport φ ⊆ closedBall x R →
      (∫ z in P, f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i)) ≤
        c * (∫ z in P, φ z)) (hε : 0 < ε) :
    ∃ u : Point n → ℝ, ContDiff ℝ ∞ u ∧ ∀ z ∈ closedBall x r, |u z - f z| ≤ ε ∧
      (∑ i : Fin n, gradient (fun w => gradient u w i) z i) ≤ c := by
  refine annular_smooth_laplacian (L := fun t => t ≤ c) hr hP hf ?_ hε
  intro φ ht hn hs hm
  simpa only [hm, mul_one] using hweak φ ht hn hs

end SurfaceEnergies
