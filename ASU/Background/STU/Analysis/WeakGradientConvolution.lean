/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import ASU.Background.STU.Definitions.HasWeakGradientOn

/-! Smoothing the original distributional weak gradient by a smooth compact kernel. -/

public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set InnerProductSpace
open scoped Convolution

namespace STU

/-- Both convolution integrands are genuinely integrable under the local weak carrier. -/
theorem integrable_weak_gradient_convolution {n : ℕ}
    {u : E n → ℝ} {g : E n → E n} (hu : has_weak_gradient_on u g ⊤)
    {η : E n → ℝ} (hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hcη : HasCompactSupport η) (x : E n) :
    Integrable (fun y => u y * η (x - y)) ∧
    Integrable (fun y => η (x - y) • g y) := by
  have hlu : LocallyIntegrable u := locallyIntegrableOn_univ.mp hu.1
  have hlg : LocallyIntegrable g := locallyIntegrableOn_univ.mp hu.2.1
  constructor
  · exact hcη.convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hlu hη.continuous x
  · exact hcη.convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E n →L[ℝ] E n).flip hlg hη.continuous x

private theorem weak_gradient_reflected_test {n : ℕ}
    {u : E n → ℝ} {g : E n → E n} (hu : has_weak_gradient_on u g ⊤)
    {η : E n → ℝ} (hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hcη : HasCompactSupport η) (x : E n) (i : Fin n) :
    (∫ y, u y * fderiv ℝ η (x - y) (EuclideanSpace.single i 1)) =
      ∫ y, (g y) i * η (x - y) := by
  have ht : is_test_function_on (fun y => η (x - y)) (⊤ : TopologicalSpace.Opens (E n)) :=
    ⟨hη.comp (contDiff_const.sub contDiff_id),
      hcη.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩
  have hd (y : E n) : fderiv ℝ (fun z => η (x - z)) y =
      -(fderiv ℝ η (x - y)) := by
    have h := ((hη.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    convert! h.fderiv using 1
    ext a
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      zero_sub, map_neg, neg_apply, Pi.sub_apply, id_eq]
  have hw := hu.2.2 (fun y => η (x - y)) ht i
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, hd, neg_apply,
    mul_neg, integral_neg] at hw
  exact neg_injective hw

/-- The integral of the weak gradient is the actual gradient of the smoothed function. -/
theorem hasGradientAt_weak_gradient_convolution {n : ℕ}
    {u : E n → ℝ} {g : E n → E n} (hu : has_weak_gradient_on u g ⊤)
    {η : E n → ℝ} (hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hcη : HasCompactSupport η) (x : E n) :
    HasGradientAt (fun z => ∫ y, u y * η (z - y)) (∫ y, η (x - y) • g y) x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hlu : LocallyIntegrable u := locallyIntegrableOn_univ.mp hu.1
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hF := hcη.hasFDerivAt_convolution_right L hlu hη1 x
  have hgi := (integrable_weak_gradient_convolution hu hη hcη x).2
  have hvec : (toDual ℝ (E n)).symm ((u ⋆[L.precompR (E n), volume] fderiv ℝ η) x) =
      ∫ y, η (x - y) • g y := by
    ext i
    calc
      _ = inner ℝ ((toDual ℝ (E n)).symm
          ((u ⋆[L.precompR (E n), volume] fderiv ℝ η) x)) (EuclideanSpace.single i 1) := by
        simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      _ = (u ⋆[L.precompR (E n), volume] fderiv ℝ η) x (EuclideanSpace.single i 1) :=
        toDual_symm_apply
      _ = ∫ y, u y * fderiv ℝ η (x - y) (EuclideanSpace.single i 1) := by
        rw [convolution_precompR_apply L hlu (hcη.fderiv ℝ)
          (hη1.continuous_fderiv (by norm_num))]
        rfl
      _ = ∫ y, (g y) i * η (x - y) := weak_gradient_reflected_test hu hη hcη x i
      _ = (∫ y, η (x - y) • g y) i := by
        have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).integral_comp_comm hgi
        simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using h
  rw [← hvec]
  exact hF.hasGradientAt

end STU
