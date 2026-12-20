module

public import SurfaceEnergies.Frozen.IsTest
public import ASU.Frozen.Wp
import SurfaceEnergies.Analysis.PoissonBoundSmoothing
import SurfaceEnergies.Analysis.WeakHessianCutoff
import SurfaceEnergies.Analysis.WeakHessianLimit
import ASU.Analysis.SobolevLocality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Interior weak second derivatives under a distributional Laplacian bound

The smooth approximants are cut off strictly between the two radii.
Each Hessian row has a weak L² limit on the inner ball. The limit is
identified by distributional testing against the given first derivatives.
-/

open MeasureTheory Metric Set Filter
open scoped Topology
namespace SurfaceEnergies

/-- An actual L² weak gradient of each component of the original field G,
without any extra differentiability hypothesis on f or on the source. -/
public theorem exists_weak_hessian {n : ℕ+} {P : Set (Point n)}
    {f : Point n → ℝ} {G : Point n → Point n} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hP : closedBall (0 : Point n) R ⊆ P)
    (hf : ContinuousOn f P) (hw : ASU.wp 2 P f G) (hM : 0 ≤ M)
    (hdist : ∀ φ, is_test P φ → (∀ z ∈ P, 0 ≤ φ z) →
      |∫ z in P, f z * (∑ i : Fin n, gradient (fun w => gradient φ w i) z i)| ≤
        M * (∫ z in P, φ z)) :
    ∃ H : Fin n → Point n → Point n,
      ∀ i, ASU.wp 2 (ball 0 r) (fun y => G y i) (H i) := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hsub := (closedBall_subset_closedBall hsR.le).trans hP
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Point n) s).exists_bound_of_continuousOn
    (hf.mono hsub)
  let U := |K| + 1
  have hU : 0 ≤ U := add_nonneg (abs_nonneg _) zero_le_one
  obtain ⟨A, hA⟩ := WeakHessian.exists_cutoff_bound n hr hrs hU hM
  let δ := fun j : ℕ => 1 / (j + 1 : ℝ)
  have hd (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hd₁ (j : ℕ) : δ j ≤ 1 :=
    div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hD : ball (0 : Point n) r ⊆ closedBall 0 s :=
    (ball_subset_ball hrs.le).trans ball_subset_closedBall
  have approx (j : ℕ) :
      ∃ w : Point n → ℝ, is_test univ w ∧
        (∀ y ∈ ball 0 r, |w y| ≤ U ∧ |w y - f y| ≤ δ j) ∧
        ∀ i : Fin n, (∫ x, ‖gradient (fun y => gradient w y i) x‖ ^ 2) ≤ A := by
    obtain ⟨u, hu, hb⟩ := poisson_smooth_laplacian_abs hsR hP hf hdist (hd j)
    have hn (y : Point n) (hy : y ∈ closedBall 0 s) : |u y| ≤ U := by
      calc
        |u y| = |f y + (u y - f y)| := by rw [add_sub_cancel]
        _ ≤ |f y| + |u y - f y| := abs_add_le _ _
        _ ≤ U := add_le_add (by
          rw [← Real.norm_eq_abs]
          exact (hK y hy).trans (le_abs_self K)) ((hb y hy).1.trans (hd₁ j))
    obtain ⟨w, ht, he, ha⟩ := hA u hu fun y hy => ⟨hn y hy, (hb y hy).2⟩
    refine ⟨w, ht, ?_, ha⟩
    intro y hy
    rw [he hy]
    exact ⟨hn y (hD hy), (hb y (hD hy)).1⟩
  choose v hv hb ha using approx
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht (y : Point n) (hy : y ∈ ball 0 r) :
      Tendsto (fun j => v j y) atTop (𝓝 (f y)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [hδ.eventually_lt_const hε] with j hj
    rw [Real.dist_eq]
    exact (hb j y hy).2.trans_lt hj
  have hwD := hw.restrict isOpen_ball (hD.trans hsub)
  exact Classical.skolem.mp (fun i => WeakHessian.exists_row hwD hv
    (fun j y hy => (hb j y hy).1) ht i (fun j => ha j i))

end SurfaceEnergies
