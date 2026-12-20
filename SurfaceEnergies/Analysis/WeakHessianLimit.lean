module

public import SurfaceEnergies.Frozen.IsTest
public import ASU.Frozen.Wp
import SurfaceEnergies.Analysis.WeakHessianCompactness
import SurfaceEnergies.Analysis.WeakHessianIdentity
import SurfaceEnergies.Analysis.AnnularRadial
import SurfaceEnergies.Analysis.LogLaplacian
import ASU.Analysis.EulerVariation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Identification of weak Hessian limits

Only the smooth scalar approximants need converge pointwise. Pairing each
row against an arbitrary direction times a test transfers both derivatives
to the test, after which the weak gradient of the limiting function identifies
the row of the weak Hessian.
-/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology ContDiff
namespace SurfaceEnergies.WeakHessian

variable {n : ℕ+} {D : Set (Point n)} {f φ : Point n → ℝ}
  {G : Point n → Point n} {v : ℕ → Point n → ℝ} {U A : ℝ}

private theorem row_identity {u : Point n → ℝ} (hu : ContDiff ℝ ∞ u)
    (i : Fin n) (hφ : ASU.test D φ) (d : Point n) :
    (∫ x in D, ⟪gradient (fun y => gradient u y i) x, d⟫ * φ x) =
      ∫ x in D, u x * fderiv ℝ (fun y => fderiv ℝ φ y d) x
        (EuclideanSpace.single i 1) := by
  rw [directional_integral hu (directional_test hφ d)]
  simp_rw [← annular_coord u _ i, inner_gradient_left]
  rw [directional_integral (coordinate_smooth hu i) hφ d, neg_neg]

private theorem test_limit (ho : IsOpen D) (hv : ∀ j, is_test univ (v j))
    (hb : ∀ j, ∀ x ∈ D, |v j x| ≤ U)
    (ht : ∀ x ∈ D, Tendsto (fun j => v j x) atTop (𝓝 (f x)))
    (hφ : ASU.test D φ) :
    Tendsto (fun j => ∫ x in D, v j x * φ x) atTop (𝓝 (∫ x in D, f x * φ x)) := by
  have hi := (memLp_one_iff_integrable.mp (hφ.memLp 1)).norm.const_mul U
  refine tendsto_integral_of_dominated_convergence _
    (fun j => ((hv j).1.continuous.mul hφ.1.continuous).aestronglyMeasurable)
    hi ?_ ?_
  · intro j
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb j x hx) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact (ht x hx).mul tendsto_const_nhds

/-- A bounded sequence of smooth approximants with bounded row energies
identifies an actual L² weak gradient of every first coordinate derivative. -/
public theorem exists_row (hw : ASU.wp 2 D f G) (hv : ∀ j, is_test univ (v j))
    (hb : ∀ j, ∀ x ∈ D, |v j x| ≤ U)
    (ht : ∀ x ∈ D, Tendsto (fun j => v j x) atTop (𝓝 (f x)))
    (i : Fin n)
    (ha : ∀ j, (∫ x, ‖gradient (fun y => gradient (v j) y i) x‖ ^ 2) ≤ A) :
    ∃ H : Point n → Point n, ASU.wp 2 D (fun x => G x i) H := by
  let V := fun j => gradient (fun y => gradient (v j) y i)
  have hV (j : ℕ) : MemLp (V j) 2 volume := by
    have hs : ASU.test univ (fun y => gradient (v j) y i) := (hv j).gradient_coord i
    simpa only [Measure.restrict_univ] using hs.memLp_gradient 2
  have hVD (j : ℕ) : (∫ x in D, ‖V j x‖ ^ 2) ≤ A :=
    (setIntegral_le_integral (hV j).norm.integrable_sq
      (.of_forall fun _ => sq_nonneg _)).trans (ha j)
  obtain ⟨H, l, hH, hl, hlim⟩ := exists_weak_limit (fun j => (hV j).restrict D) hVD
  let e := EuclideanSpace.single i (1 : ℝ)
  refine ⟨H, le_rfl, hw.2.1, ?_, ?_, ?_⟩
  · simpa only [e, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] using
      hw.2.2.2.1.inner_const (𝕜 := ℝ) e
  · simpa only [ENNReal.ofReal_ofNat] using hH
  intro φ hφ d
  have hφd := directional_test hφ d
  have hpair := (test_limit hw.2.1 hv hb ht (directional_test hφd e)).mono_left hl
  have hident := tendsto_nhds_unique (hlim φ hφ d)
    (hpair.congr fun j => (row_identity (hv j).1 i hφ d).symm)
  rw [hident, hw.2.2.2.2 _ hφd e, neg_neg]
  simp only [e, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]

end SurfaceEnergies.WeakHessian
