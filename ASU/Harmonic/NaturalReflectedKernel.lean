/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/-
Adapted for ASU from the Sobral–Teixeira–Urbano project, STU/Analysis/NaturalReflectedKernel.lean.

The ASU version includes p = 2 and uses the standing dimension condition where needed.
-/
module
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import ASU.Background.STU.Definitions.IsTestFunctionOn
public import ASU.Background.STU.Definitions.OpenBall
public import ASU.Background.STU.Analysis.NaturalEnergyCoefficient
import ASU.Background.STU.Analysis.NaturalEnergyCoefficientLp
import ASU.Background.STU.Analysis.NaturalFluxResidualTest
import ASU.Background.STU.Analysis.L2InnerPairing

/-! Test the actual constant-coefficient equation with the reflected
kernel. The global extension of the field is only used where it agrees
with the original gradient. -/

public noncomputable section
open MeasureTheory Set Metric
open STU
namespace ASU.Harmonic

/-- Reflection introduces exactly one minus sign. The reflected test
lies in the inner region where the original field was left unchanged. -/
theorem natural_reflected_kernel_pairing {n : ℕ} {p R : ℝ}
    (hp : 2 ≤ p) (hR : 0 < R) (a : E n) {k F : E n → E n}
    (hk : MemLp k 2 (volume.restrict (openBall (0 : E n) R)))
    (hsol : ∀ ψ : E n → ℝ, is_test_function_on ψ (openBall (0 : E n) R) →
      (∫ y in openBall (0 : E n) R,
        inner ℝ (naturalEnergyCoefficient p a (k y)) (gradient ψ y)) = 0)
    (hFk : EqOn F k (openBall (0 : E n) (3*R/4)))
    {η : E n → ℝ} (hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hs : tsupport η ⊆ closedBall (0 : E n) (R/8))
    {x : E n} (hx : x ∈ Metric.ball (0 : E n) (R/2)) :
    Integrable (fun y => inner ℝ (naturalEnergyCoefficient p a (F y)) (gradient η (x-y))) ∧
    (∫ y, inner ℝ (naturalEnergyCoefficient p a (F y)) (gradient η (x-y))) = 0 := by
  let ψ : E n → ℝ := fun y => η (x-y)
  have hsmall : tsupport ψ ⊆ closedBall x (R/8) := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hz : x-y ∈ closedBall (0 : E n) (R/8) := hs (subset_tsupport η hy)
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    simpa only [mem_closedBall, dist_zero_right] using hz
  have hsub : tsupport ψ ⊆ Metric.ball (0 : E n) (3*R/4) := by
    intro y hy
    have hyx : dist y x ≤ R/8 := hsmall hy
    rw [mem_ball] at hx ⊢
    linarith only [dist_triangle y x (0 : E n), hyx, hx, hR]
  have ht : is_test_function_on ψ (openBall (0 : E n) R) :=
    ⟨hη.comp (contDiff_const.sub contDiff_id),
      (isCompact_closedBall x (R/8)).of_isClosed_subset isClosed_closure hsmall,
      hsub.trans (ball_subset_ball (by linarith only [hR]))⟩
  have hgrad (y : E n) : gradient ψ y = -gradient η (x-y) := by
    have hs' := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have H := (((hη.differentiable (by simp)) (x-y)).hasFDerivAt).comp y hs'
    have H' : HasFDerivAt ψ (-fderiv ℝ η (x-y)) y := by
      apply H.congr_fderiv
      ext d
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, map_neg]
    rw [gradient, H'.fderiv, map_neg]
    rfl
  let G : E n → ℝ := fun y => inner ℝ (naturalEnergyCoefficient p a (k y)) (gradient ψ y)
  have hoff (y : E n) (hy : y ∉ tsupport ψ) : gradient ψ y = 0 := by
    rw [gradient, fderiv_of_notMem_tsupport ℝ hy, map_zero]
  have he (y : E n) :
      inner ℝ (naturalEnergyCoefficient p a (F y)) (gradient η (x-y)) = -G y := by
    rw [← neg_neg (gradient η (x-y)), ← hgrad y, inner_neg_right]
    by_cases hy : y ∈ tsupport ψ
    · rw [hFk (hsub hy)]
    · simp only [G, hoff y hy, inner_zero_right]
  have hout (y : E n) (hy : y ∉ (openBall (0 : E n) R : Set (E n))) : G y = 0 := by
    simp only [G, hoff y (fun h => hy (ht.2.2 h)), inner_zero_right]
  have hcoeff : MemLp (fun y => naturalEnergyCoefficient p a (k y)) 2
      (volume.restrict (openBall (0 : E n) R)) := by
    rcases hp.eq_or_lt with h | h
    · subst p
      simpa only [naturalEnergyCoefficient, sub_self, zero_smul, add_zero] using hk
    · exact memLp_naturalEnergyCoefficient h (aestronglyMeasurable_const (b := a)) hk
  have hI : IntegrableOn G (openBall (0 : E n) R) :=
    integrable_inner_of_memLp_two hcoeff (memLp_test_gradient_two ht)
  have hzero : (∫ y, G y) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    exact hsol ψ ht
  simp_rw [he]
  exact ⟨(hI.integrable_of_forall_notMem_eq_zero hout).neg, by rw [integral_neg, hzero, neg_zero]⟩

end ASU.Harmonic
