module

public import SurfaceEnergies.Frozen.Point
public import SurfaceEnergies.Frozen.IsTest
public import ASU.Frozen.Wp
import ASU.Analysis.SobolevLinear
import Mathlib.MeasureTheory.Function.L2Space

/-! # The distributional trace of a weak Hessian -/

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {D : Set (Point n)} {G : Point n → Point n}
  {H : Fin n → Point n → Point n} {φ : Point n → ℝ}

/-- Each weak diagonal entry is square integrable. -/
public theorem weak_diagonal_memLp
    (hH : ∀ i, ASU.wp 2 D (fun x => G x i) (H i)) (i : Fin n) :
    MemLp (fun x => H i x i) 2 (volume.restrict D) := by
  have h := (hH i).2.2.2.1.inner_const (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
  simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    ENNReal.ofReal_ofNat] using h

private theorem diagonal_test
    (hH : ∀ i, ASU.wp 2 D (fun x => G x i) (H i)) (i : Fin n) (ht : is_test D φ) :
    IntegrableOn (fun x => H i x i * φ x) D ∧
    IntegrableOn (fun x => G x i * gradient φ x i) D ∧
    (∫ x in D, H i x i * φ x) = -(∫ x in D, G x i * gradient φ x i) := by
  let e := EuclideanSpace.single i (1 : ℝ)
  have hg (x : Point n) : gradient φ x i = fderiv ℝ φ x e := by
    rw [← inner_gradient_left]
    simp only [e, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  simp_rw [hg]
  obtain ⟨h₁, h₂⟩ := (hH i).integrable_test ht e
  have he := (hH i).2.2.2.2 φ ht e
  simp only [e, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial] at h₂ he
  exact ⟨h₂, h₁, eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (add_eq_zero_iff_eq_neg.mpr he))⟩

/-- The diagonal entries represent the corresponding weak derivatives of the gradient. -/
public theorem weak_diagonal_integral
    (hH : ∀ i, ASU.wp 2 D (fun x => G x i) (H i)) (i : Fin n) :
    LocallyIntegrableOn (fun x => H i x i) D ∧ ∀ φ, is_test D φ →
      (∫ x in D, H i x i * φ x) = -(∫ x in D, G x i * gradient φ x i) :=
  ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
    ((weak_diagonal_memLp hH i).locallyIntegrable one_le_two),
    fun _ ht => (diagonal_test hH i ht).2.2⟩

/-- Summing the coordinate identities gives the weak trace identity. -/
public theorem weak_trace_integral
    (hH : ∀ i, ASU.wp 2 D (fun x => G x i) (H i)) (ht : is_test D φ) :
    (∫ x in D, (∑ i, H i x i) * φ x) = -(∫ x in D, ⟪G x, gradient φ x⟫) := by
  have he (x : Point n) : ⟪G x, gradient φ x⟫ = ∑ i, G x i * gradient φ x i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  simp_rw [he, Finset.sum_mul]
  have hin (i : Fin n) := diagonal_test hH i ht
  rw [integral_finsetSum _ (fun i _ => (hin i).1),
    integral_finsetSum _ (fun i _ => (hin i).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hin i).2.2

end SurfaceEnergies
