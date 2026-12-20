/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import ASU.Background.STU.Definitions.HasWeakGradientOn
public import ASU.Background.STU.Definitions.LocallyMemLp
import ASU.Background.STU.Analysis.WeakAffine

/-! Smooth compact cutoffs localize the full raw Sobolev carrier globally.
-/
public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal
namespace STU

private theorem test_gradient_continuous {n : ℕ} {ψ : E n → ℝ} {Ω : Set (E n)}
    (hψ : is_test_function_on ψ Ω) : Continuous (gradient ψ) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
    (hψ.1.continuous_fderiv (by simp))

private theorem gradient_zero_off_support {n : ℕ} {ψ : E n → ℝ} {x : E n}
    (hx : x ∉ tsupport ψ) : gradient ψ x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

/-- A compact smooth cutoff gives the literal full-space weak product gradient. -/
theorem has_weak_gradient_on.mul_test_global {n : ℕ} {u ψ : E n → ℝ}
    {g : E n → E n} {Ω : TopologicalSpace.Opens (E n)}
    (hu : has_weak_gradient_on u g Ω) (hψ : is_test_function_on ψ Ω) :
    has_weak_gradient_on (fun x => u x * ψ x)
      (fun x => ψ x • g x + u x • gradient ψ x) ⊤ := by
  have hgrad := test_gradient_continuous hψ
  have hcu : Integrable (fun x => u x * ψ x) :=
    integrable_mul_of_locallyIntegrableOn_of_hasCompactSupport hu.1 hψ.1.continuous hψ.2.1 hψ.2.2
  have hcg : Integrable (fun x => ψ x • g x) := by
    have hk := (hu.2.1.integrableOn_compact_subset hψ.2.2 hψ.2.1).continuousOn_smul
      hψ.1.continuous.continuousOn hψ.2.1
    apply hk.integrable_of_forall_notMem_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hcd : Integrable (fun x => u x • gradient ψ x) := by
    have hk := (hu.1.integrableOn_compact_subset hψ.2.2 hψ.2.1).smul_continuousOn
      hgrad.continuousOn hψ.2.1
    apply hk.integrable_of_forall_notMem_eq_zero
    intro x hx
    rw [gradient_zero_off_support hx, smul_zero]
  refine ⟨hcu.locallyIntegrable.locallyIntegrableOn _,
    (hcg.add hcd).locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro φ hφ i
  have htest : is_test_function_on (fun x => ψ x * φ x) Ω :=
    ⟨hψ.1.mul hφ.1, hψ.2.1.mul_right, tsupport_mul_subset_left.trans hψ.2.2⟩
  have hdψ : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hA : Integrable (fun x => u x * (ψ x * fderiv ℝ φ x (EuclideanSpace.single i 1))) :=
    integrable_mul_of_locallyIntegrableOn_of_hasCompactSupport hu.1
      (hψ.1.continuous.mul hdφ) hψ.2.1.mul_right
      (tsupport_mul_subset_left.trans hψ.2.2)
  have hB : Integrable (fun x => u x * (fderiv ℝ ψ x (EuclideanSpace.single i 1) * φ x)) :=
    integrable_mul_of_locallyIntegrableOn_of_hasCompactSupport hu.1
      (hdψ.mul hφ.1.continuous) (hψ.2.1.fderiv_apply ℝ _).mul_right
      (tsupport_mul_subset_left.trans ((tsupport_fderiv_apply_subset ℝ _).trans hψ.2.2))
  have hgi : LocallyIntegrableOn (fun x => (g x) i) Ω :=
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ).locallyIntegrableOn_comp hu.2.1
  have hC : Integrable (fun x => (g x) i * (ψ x * φ x)) :=
    integrable_mul_of_locallyIntegrableOn_of_hasCompactSupport hgi
      htest.1.continuous htest.2.1 htest.2.2
  have hid := hu.2.2 (fun x => ψ x * φ x) htest i
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (fun hm => hx (htest.2.2 hm))]
      simp only [zero_apply, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hψ.2.2 hm)), zero_mul, mul_zero])] at hid
  have hsplit : (∫ x, u x * fderiv ℝ (fun y => ψ y * φ y) x (EuclideanSpace.single i 1)) =
      (∫ x, u x * (ψ x * fderiv ℝ φ x (EuclideanSpace.single i 1))) +
      ∫ x, u x * (fderiv ℝ ψ x (EuclideanSpace.single i 1) * φ x) := by
    rw [← integral_add hA hB]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [fderiv_fun_mul (hψ.1.differentiable (by simp) x) (hφ.1.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  rw [hsplit] at hid
  have hcoord : ∀ x, (gradient ψ x) i = fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    intro x
    rw [← inner_gradient_left]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hright : (∫ x, ((ψ x • g x + u x • gradient ψ x) i) * φ x) =
      (∫ x, (g x) i * (ψ x * φ x)) +
      ∫ x, u x * (fderiv ℝ ψ x (EuclideanSpace.single i 1) * φ x) := by
    rw [← integral_add hC hB]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoord]
      ring
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  rw [hright]
  have hleft : (∫ x, (u x * ψ x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x, u x * (ψ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => mul_assoc _ _ _
  rw [hleft]
  linarith only [hid]

/-- Local Lp of both original fields suffices for global Lp of the two literal cutoff fields. -/
theorem memLp_cutoff_fields {n : ℕ} {p : ℝ} {u ψ : E n → ℝ}
    {g : E n → E n} {Ω : TopologicalSpace.Opens (E n)}
    (hu : locally_mem_lp p u Ω) (hg : locally_mem_lp p g Ω)
    (hψ : is_test_function_on ψ Ω) :
    MemLp (fun x => u x * ψ x) (ENNReal.ofReal p) volume ∧
    MemLp (fun x => ψ x • g x + u x • gradient ψ x) (ENNReal.ofReal p) volume := by
  let K := tsupport ψ
  have hK : IsCompact K := hψ.2.1
  have huK := hu K hK hψ.2.2
  have hgK := hg K hK hψ.2.2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  have hψtop : MemLp ψ ∞ (volume.restrict K) :=
    memLp_top_of_bound hψ.1.continuous.aestronglyMeasurable C
      ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx)
  have hcgrad := test_gradient_continuous hψ
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hcgrad.continuousOn
  have hdtop : MemLp (gradient ψ) ∞ (volume.restrict K) :=
    memLp_top_of_bound hcgrad.aestronglyMeasurable D
      ((ae_restrict_mem hK.measurableSet).mono fun x hx => hD x hx)
  have huψ : MemLp (fun x => u x * ψ x) (ENNReal.ofReal p) (volume.restrict K) := huK.mul hψtop
  have hG : MemLp (fun x => ψ x • g x + u x • gradient ψ x)
      (ENNReal.ofReal p) (volume.restrict K) := (hψtop.smul hgK).add (huK.smul hdtop)
  constructor
  · have hi := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr huψ
    convert hi using 1
    ext x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · have hi := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hG
    convert hi using 1
    ext x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx,
        gradient_zero_off_support hx, zero_smul, smul_zero, add_zero]

end STU
