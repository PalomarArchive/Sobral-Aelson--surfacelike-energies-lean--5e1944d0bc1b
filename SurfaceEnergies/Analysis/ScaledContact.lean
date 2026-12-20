module

public import SurfaceEnergies.Analysis.ScaledContactPhase
import SurfaceEnergies.Analysis.ScaledContactLevels

/-! # The scaled logarithmic equation across the contact set

The smooth-phase calculation determines the trace away from the cutoff.
On the cutoff itself, vanishing of all weak second derivatives gives the
required zero value without assuming the contact set has measure zero.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {D Ω : Set (Point n)} {f : Point n → ℝ}
  {G : Point n → Point n} {a d : ℝ}

/-- Identify the source on the full positive region, including the contact set,
and exhibit the diagonal entries in the distributional Laplacian. -/
public theorem local_minimizer.scaled_contact
    (h : local_minimizer (fun t => d * logPotential (a * t)) Ω f G)
    (ha : 0 < a) (hsub : D ⊆ Ω) (hc : ContinuousOn f D)
    (hp : ∀ x ∈ D, 0 < f x) (hw : ASU.wp 2 D f G)
    (hH : ∃ H : Fin n → Point n → Point n, ∀ i, ASU.wp 2 D (fun x => G x i) (H i)) :
    let rhs := fun x => if a * f x < 1 then d / f x else 0
    (∀ φ, is_test D φ →
      (∫ x in D, ⟪G x, gradient φ x⟫) = ∫ x in D, rhs x * φ x) ∧
    (∃ H : Fin n → Point n → ℝ,
      (∀ i, LocallyIntegrableOn (H i) D ∧ ∀ φ, is_test D φ →
        (∫ x in D, H i x * φ x) = -(∫ x in D, G x i * gradient φ x i)) ∧
      ∀ᵐ x ∂volume.restrict D, (∑ i, H i x) = -(rhs x)) := by
  intro rhs
  obtain ⟨H, hH⟩ := hH
  have ho := h.scaled_trace_off_contact ha hsub hc hp hw.2.1 hH
  have ht : ∀ᵐ x ∂volume.restrict D, (∑ i, H i x i) = -(rhs x) := by
    filter_upwards [ae_restrict_mem hw.2.1.measurableSet, ae_restrict_of_ae ho,
      wp_level_second_derivatives hw hH (1 / a)] with x hx he hk
    by_cases hcut : a * f x = 1
    · have hz := hk ((eq_div_iff ha.ne').mpr ((mul_comm _ _).trans hcut))
      simp only [rhs, hcut, lt_self_iff_false, ite_false, neg_zero, hz,
        PiLp.zero_apply, Finset.sum_const_zero]
    exact he hx hcut
  refine ⟨?_, fun i x => H i x i, weak_diagonal_integral hH, ht⟩
  intro φ hφ
  have he : (∫ x in D, (∑ i, H i x i) * φ x) = ∫ x in D, -(rhs x * φ x) := by
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx, neg_mul]
  rw [weak_trace_integral hH hφ, integral_neg] at he
  exact neg_injective he

end SurfaceEnergies
