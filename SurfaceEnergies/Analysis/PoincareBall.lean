module

public import SurfaceEnergies.Analysis.Sobolev
import ASU.Analysis.SobolevAffine
import ASU.Analysis.EulerVariation
import ASU.Analysis.ZeroPoincare

/-! # Zero-trace Poincaré inequality on a ball in every positive dimension

Test the affine function x ↦ ⟪d,x−z⟫ against φ² in the unit direction d.
The one-direction argument does not require a Sobolev exponent below n.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {z : Point n} {R : ℝ}

private theorem affine_test_bound {d x : Point n} (hd : ‖d‖ = 1)
    (hx : x ∈ ball z R) {φ : Point n → ℝ} (hφ : ASU.test (ball z R) φ) :
    ‖(-⟪d, z⟫ + ⟪d, x⟫) * fderiv ℝ (fun y => φ y * φ y) x d‖ ≤
      (1 / 2 : ℝ) * ‖φ x‖ ^ 2 + (2 * R ^ 2) * ‖gradient φ x‖ ^ 2 := by
  have ha : |-⟪d, z⟫ + ⟪d, x⟫| ≤ R := by
    rw [add_comm, ← sub_eq_add_neg, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hd, one_mul, ← dist_eq_norm]
    exact (mem_ball.mp hx).le
  have hb : |fderiv ℝ φ x d| ≤ ‖gradient φ x‖ := by
    rw [← inner_gradient_left]
    simpa only [hd, mul_one] using abs_real_inner_le_norm (gradient φ x) d
  have hf := hφ.1.differentiable (by simp) x
  rw [fderiv_fun_mul hf hf, add_apply, smul_apply,
    smul_eq_mul, ← two_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine (mul_le_mul ha (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      zero_le_two) (by positivity) ((abs_nonneg _).trans ha)).trans ?_
  rw [Real.norm_eq_abs]
  nlinarith only [sq_nonneg (|φ x| - 2 * R * ‖gradient φ x‖)]

/-- The squared estimate for compactly supported tests, with the radius explicit. -/
public theorem test_poincare_sq {φ : Point n → ℝ} (hφ : ASU.test (ball z R) φ) :
    (∫ x in ball z R, ‖φ x‖ ^ 2) ≤ (2 * R) ^ 2 * ∫ x in ball z R, ‖gradient φ x‖ ^ 2 := by
  let d : Point n := EuclideanSpace.single ⟨0, n.pos⟩ 1
  have hd : ‖d‖ = 1 := by simp [d, EuclideanSpace.single, PiLp.norm_single]
  have ht : ASU.test (ball z R) (fun x => φ x * φ x) :=
    ⟨hφ.1.mul hφ.1, hφ.2.1.mul_right, tsupport_mul_subset_left.trans hφ.2.2⟩
  have hu := ASU.wp_affine (p := 2) le_rfl (isOpen_ball (x := z) (ε := R))
    isBounded_ball (-⟪d, z⟫) d
  have hi := hu.2.2.2.2 _ ht d
  simp only [real_inner_self_eq_norm_sq, hd, one_pow, one_mul] at hi
  let F := fun x => (-⟪d, z⟫ + ⟪d, x⟫) * fderiv ℝ (fun y => φ y * φ y) x d
  have h₁ := (hφ.memLp 2).norm.integrable_sq.const_mul (1 / 2 : ℝ)
  have h₂ := (hφ.memLp_gradient 2).norm.integrable_sq.const_mul (2 * R ^ 2)
  have hle : (∫ x in ball z R, ‖φ x‖ ^ 2) ≤
      ∫ x in ball z R, ((1 / 2 : ℝ) * ‖φ x‖ ^ 2 + 2 * R ^ 2 * ‖gradient φ x‖ ^ 2) := by
    calc
      _ ≤ ‖∫ x in ball z R, F x‖ := by
        dsimp only [F]
        rw [hi, norm_neg, Real.norm_eq_abs]
        simpa only [Real.norm_eq_abs, sq_abs, ← sq] using
          (le_abs_self (∫ x in ball z R, φ x ^ 2))
      _ ≤ ∫ x in ball z R, ‖F x‖ := norm_integral_le_integral_norm _
      _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (h₁.add h₂) ((ae_restrict_mem measurableSet_ball).mono fun _ hx =>
          affine_test_bound hd hx hφ)
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul] at hle
  linarith only [hle]

private theorem norm_two_eq_sqrt {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

/-- A uniform bound for all test functions on the given translated ball. -/
public theorem test_poincare_ball (hR : 0 < R) (φ : Point n → ℝ) (hφ : ASU.test (ball z R) φ) :
    eLpNorm φ 2 (volume.restrict (ball z R)) ≤
      ENNReal.ofReal (2 * R) * eLpNorm (gradient φ) 2 (volume.restrict (ball z R)) := by
  have h := Real.sqrt_le_sqrt (test_poincare_sq hφ)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
  rw [norm_two_eq_sqrt (hφ.memLp 2), norm_two_eq_sqrt (hφ.memLp_gradient 2),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- The same constant in the exponent convention of the weak-pair library. -/
public theorem test_poincare_ofReal (hR : 0 < R) (φ : Point n → ℝ)
    (hφ : ASU.test (ball z R) φ) :
    eLpNorm φ (ENNReal.ofReal 2) (volume.restrict (ball z R)) ≤
      ((2 * R).toNNReal : ℝ≥0∞) *
        eLpNorm (gradient φ) (ENNReal.ofReal 2) (volume.restrict (ball z R)) := by
  rw [ENNReal.ofReal_ofNat, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (by positivity)]
  exact test_poincare_ball hR φ hφ

/-- The zero-trace bound on weak pairs is valid also on intervals. -/
public theorem wp_zero_poincare_ball (hR : 0 < R) {f : Point n → ℝ} {G : Point n → Point n}
    (h : ASU.wp_zero 2 (ball z R) f G) :
    eLpNorm f 2 (volume.restrict (ball z R)) ≤
      ENNReal.ofReal (2 * R) * eLpNorm G 2 (volume.restrict (ball z R)) := by
  have he := h.poincare_of_test (test_poincare_ofReal hR)
  rw [ENNReal.ofReal_ofNat, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (by positivity)] at he
  exact he

/-- Poincaré on the paper's H¹ graph, with only the scalar zero-trace condition. -/
public theorem H1.poincare_ball (hR : 0 < R) (u : H1 (ball z R))
    (hu : zero_trace (ball z R) u.val.1) :
    eLpNorm u.val.1 2 (volume.restrict (ball z R)) ≤
      ENNReal.ofReal (2 * R) * eLpNorm u.val.2 2 (volume.restrict (ball z R)) :=
  wp_zero_poincare_ball hR ((zero_trace_iff_wp_zero u.wp).mp hu)

end SurfaceEnergies
