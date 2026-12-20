module

public import ASU.Analysis.SobolevLocality
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space

/-! # Uniqueness of weak gradients for global and local Sobolev pairs

The rescaling argument must identify both gradient witnesses.
Here a fixed direction is tested before taking a finite family of coordinate directions.
-/

public section
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal
namespace ASU

variable {n : ℕ} {p : ℝ} {Ω : Set (E n)} {u v : E n → ℝ} {G H : E n → E n}

/-- The directional distributions identify the projected weak gradient a.e. -/
theorem wp.inner_ae_eq (hu : wp p Ω u G) (hv : wp p Ω v H)
    (e : u =ᵐ[volume.restrict Ω] v) (d : E n) :
    ∀ᵐ x ∂volume.restrict Ω, ⟪G x, d⟫ = ⟪H x, d⟫ := by
  have hp : 1 ≤ ENNReal.ofReal p :=
    ENNReal.one_le_ofReal.mpr (one_le_two.trans hu.1)
  have hg := (hu.2.2.2.1.inner_const (𝕜 := ℝ) d).locallyIntegrable hp
  have hh := (hv.2.2.2.1.inner_const (𝕜 := ℝ) d).locallyIntegrable hp
  have hloc : LocallyIntegrableOn (fun x => ⟪G x, d⟫ - ⟪H x, d⟫) Ω :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hg.sub hh)
  have hz : ∀ᵐ x ∂volume, x ∈ Ω → ⟪G x, d⟫ - ⟪H x, d⟫ = 0 := by
    apply hu.2.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφ hc hs
    have ht : test Ω φ := ⟨hφ, hc, hs⟩
    have heq : (∫ x in Ω, ⟪G x, d⟫ * φ x) = ∫ x in Ω, ⟪H x, d⟫ * φ x :=
      neg_injective (((hu.congr e EventuallyEq.rfl).2.2.2.2 φ ht d).symm.trans
        (hv.2.2.2.2 φ ht d))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), zero_smul])]
    simp only [smul_sub]
    rw [integral_sub (hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hc)
      (hh.integrable_smul_left_of_hasCompactSupport hφ.continuous hc), sub_eq_zero]
    simpa only [smul_eq_mul, mul_comm] using heq
  exact ((ae_restrict_iff' hu.2.1.measurableSet).mpr hz).mono fun _ h => sub_eq_zero.mp h

/-- Sobolev functions equal almost everywhere have equal weak gradients almost everywhere. -/
theorem wp.unique_ae (hu : wp p Ω u G) (hv : wp p Ω v H)
    (e : u =ᵐ[volume.restrict Ω] v) : G =ᵐ[volume.restrict Ω] H := by
  have coord (i : Fin n) := hu.inner_ae_eq hv e (EuclideanSpace.single i 1)
  filter_upwards [ae_all_iff.mpr coord] with x hx
  ext i
  simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
    using hx i

/-- No finite energy or global integrability on the outer region is needed. -/
theorem wp_loc.unique_ae (hu : wp_loc p Ω u G) (hv : wp_loc p Ω v H)
    (e : u =ᵐ[volume.restrict Ω] v) : G =ᵐ[volume.restrict Ω] H := by
  apply ae_of_forall_interior_region hu.2.1
  intro V hV
  exact (hu.2.2 V hV).unique_ae (hv.2.2 V hV)
    (ae_restrict_of_ae_restrict_of_subset hV.subset e)

end ASU
