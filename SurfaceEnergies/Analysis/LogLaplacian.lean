module

public import SurfaceEnergies.Analysis.LogVariation
import ASU.Analysis.SobolevLinear
import ASU.Analysis.SobolevLocality

/-! # Testing the distributional Laplacian on the strict logarithmic phase -/

open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {Ω U P : Set (Point n)} {u φ : Point n → ℝ} {G : Point n → Point n}

private theorem first_coordinate_derivative (φ : Point n → ℝ) (i : Fin n) (x : Point n) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, starRingEnd_apply,
    star_trivial, one_mul]

/-- The coordinate partials of a test still test the same region. -/
public theorem is_test.gradient_coord (hφ : is_test U φ) (i : Fin n) :
    is_test U (fun x => gradient φ x i) := by
  simp_rw [first_coordinate_derivative]
  exact ⟨(hφ.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hφ.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2⟩

private theorem weak_second_derivatives (h : ASU.wp 2 U u G) (hφ : is_test U φ) :
    (∫ x in U, u x * (∑ i : Fin n, gradient (fun t => gradient φ t i) x i)) =
      -(∫ x in U, ⟪G x, gradient φ x⟫) := by
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let ψ := fun (i : Fin n) x => gradient φ x i
  have ht (i : Fin n) : ASU.test U (ψ i) := hφ.gradient_coord i
  have hin (i : Fin n) := h.integrable_test (ht i) (e i)
  have he (x : Point n) : ⟪G x, gradient φ x⟫ = ∑ i, ⟪G x, e i⟫ * ψ i x := by
    rw [PiLp.inner_apply]
    simp only [ψ, e, RCLike.inner_apply, EuclideanSpace.inner_single_right, one_mul, mul_comm]
  simp_rw [he, Finset.mul_sum]
  have hgrad (i : Fin n) (x : Point n) :
      gradient (fun t => gradient φ t i) x i = fderiv ℝ (ψ i) x (e i) :=
    first_coordinate_derivative _ _ _
  simp_rw [hgrad]
  rw [integral_finsetSum _ (fun i _ => (hin i).1),
    integral_finsetSum _ (fun i _ => (hin i).2), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h.2.2.2.2 _ (ht i) (e i)

/-- Integration by parts on an arbitrary open subregion of the local Sobolev domain. -/
public theorem integral_mul_laplacian_of_wp_loc (h : ASU.wp_loc 2 Ω u G)
    (ho : IsOpen P) (hP : P ⊆ Ω) (hφ : is_test P φ) :
    (∫ x in P, u x * (∑ i : Fin n, gradient (fun t => gradient φ t i) x i)) =
      -(∫ x in P, ⟪G x, gradient φ x⟫) := by
  obtain ⟨K, hK, ht, hsub⟩ := exists_compact_between hφ.2.1 ho hφ.2.2
  let U := interior K
  have hc : closure U ⊆ K := closure_minimal interior_subset hK.isClosed
  have hU : ASU.interior_region U Ω :=
    ⟨isOpen_interior, hK.of_isClosed_subset isClosed_closure hc, hc.trans (hsub.trans hP)⟩
  have htφ : is_test U φ := ⟨hφ.1, hφ.2.1, ht⟩
  have left (V : Set (Point n)) (hv : is_test V φ) :
      (∫ x in V, u x * (∑ i : Fin n, gradient (fun t => gradient φ t i) x i)) =
        ∫ x, u x * (∑ i : Fin n, gradient (fun t => gradient φ t i) x i) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun i _ => ?_
    have hg := (hv.gradient_coord i).2.2
    rw [first_coordinate_derivative,
      fderiv_of_notMem_tsupport ℝ (fun hm => hx (hg hm)), zero_apply]
  have right (V : Set (Point n)) (hv : is_test V φ) :
      (∫ x in V, ⟪G x, gradient φ x⟫) = ∫ x, ⟪G x, gradient φ x⟫ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hg : gradient φ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ (fun hm => hx (hv.2.2 hm)), map_zero]
    rw [hg, inner_zero_right]
  rw [left _ hφ, ← left _ htφ, right _ hφ, ← right _ htφ]
  exact weak_second_derivatives (h.2.2 U hU) htφ

/-- The distributional equation on the strict logarithmic phase. -/
public theorem local_minimizer.log_laplacian (h : local_minimizer logPotential Ω u G)
    (hu : ContinuousOn u Ω) :
    let P := {x | x ∈ Ω ∧ 0 < u x ∧ u x < 1}
    ∀ φ, is_test P φ →
      (∫ x in P, u x * (∑ i : Fin n, gradient (fun t => gradient φ t i) x i)) =
        -(∫ x in P, φ x / u x) := by
  intro P φ hφ
  have ho : IsOpen P := hu.isOpen_inter_preimage h.1.2.1 isOpen_Ioo
  rw [integral_mul_laplacian_of_wp_loc h.1 ho inter_subset_left hφ,
    h.log_first_variation hu φ hφ]

end SurfaceEnergies
