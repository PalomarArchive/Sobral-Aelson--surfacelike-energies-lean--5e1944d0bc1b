module

public import ASU.Frozen.WpZero
import ASU.Analysis.WeakTestExtension
import ASU.Analysis.ZeroLinear
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # ASU. Smooth and zero-trace tests against a constant field -/

open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)}

/-- A weak solution can be tested by any zero-trace pair, using its own trace as boundary data. -/
public theorem wp.test_zero {q : E n} {h w : E n → ℝ} {H W : E n → E n}
    (hh : wp p U h H)
    (heq : ∀ φ, test U φ → (∫ x in U, ‖H x + q‖ ^ (p - 2) * ⟪H x + q, gradient φ x⟫) = 0)
    (hμ : volume U ≠ ⊤) (hz : wp_zero p U w W) :
    IntegrableOn (fun x => ‖H x + q‖ ^ (p - 2) * ⟪H x + q, W x⟫) U ∧
      (∫ x in U, ‖H x + q‖ ^ (p - 2) * ⟪H x + q, W x⟫) = 0 := by
  have htrace : wp_zero p U (h - h) (H - H) := by
    simpa only [sub_self] using hz.sub hz
  have hr : replacement p q U h H h H := ⟨hh, htrace, heq⟩
  exact hr.test_zero hμ hz

/-- Integrating a directional derivative of a smooth test against the constant one gives zero. -/
public theorem test.integral_gradient_eq_zero {φ : E n → ℝ} (hφ : test U φ) (d : E n) :
    (∫ x in U, ⟪d, gradient φ x⟫) = 0 := by
  have hoff (x : E n) (hx : x ∉ U) : fderiv ℝ φ x d = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hφ.2.2 h)), zero_apply]
  simp only [real_inner_comm (gradient φ _) d, inner_gradient_left]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  have hD : Integrable (fun x => fderiv ℝ φ x d) :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ d)
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E n => (1 : ℝ)) (g := φ) (v := d)
    (by
      simp only [fderiv_const_apply, zero_apply, zero_mul]
      exact integrable_zero ..)
    (hD.const_mul 1) ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).const_mul 1)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.1.differentiable (by simp) x)
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] using hi

/-- The zero solution with constant shift `d` transfers the identity to all zero-trace pairs. -/
public theorem wp_zero.integral_gradient_eq_zero {u : E n → ℝ} {G : E n → E n}
    (hz : wp_zero p U u G) (hμ : volume U < ⊤) (d : E n) :
    (∫ x in U, ⟪d, G x⟫) = 0 := by
  by_cases hd : d = 0
  · simp only [hd, inner_zero_left, integral_zero]
  have hzero : wp p U 0 0 := by simpa only [sub_self] using (hz.sub hz).1
  have heq : ∀ φ, test U φ →
      (∫ x in U, ‖(0 : E n) + d‖ ^ (p - 2) * ⟪(0 : E n) + d, gradient φ x⟫) = 0 := by
    intro φ hφ
    rw [integral_const_mul, hφ.integral_gradient_eq_zero, mul_zero]
  have h := (hzero.test_zero (q := d) heq hμ.ne hz).2
  simp only [Pi.zero_apply, zero_add, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hd) _).ne'

end ASU
