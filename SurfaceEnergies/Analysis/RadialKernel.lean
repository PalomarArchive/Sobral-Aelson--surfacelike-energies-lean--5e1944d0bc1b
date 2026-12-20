module

public import SurfaceEnergies.Frozen.IsTest
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive pair of smooth radial kernels

The identity ∇ψ(y) = −η(y)y converts the derivative in the averaging radius
into a Laplacian. Both kernels vanish off the closed unit ball.
-/

open Metric MeasureTheory Set
open scoped RealInnerProductSpace ContDiff
namespace SurfaceEnergies

private theorem glue_derivative (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- Positive averaging kernel and its radial primitive, valid also for n = 1. -/
public theorem exists_radial_kernel_pair (n : ℕ+) :
    ∃ η ψ : Point n → ℝ, ContDiff ℝ ∞ η ∧ ContDiff ℝ ∞ ψ ∧
      tsupport η ⊆ closedBall 0 1 ∧ tsupport ψ ⊆ closedBall 0 1 ∧
      (∀ y, 0 ≤ η y) ∧ (∀ y, 0 ≤ ψ y) ∧ (∀ y ∈ ball 0 1, 0 < η y) ∧
      ∀ (y v : Point n), fderiv ℝ ψ y v = -η y * ⟪y, v⟫ := by
  let t := fun y : Point n => 1 - ‖y‖ ^ 2
  let ψ := fun y => expNegInvGlue (t y)
  let η := fun y => 2 * deriv expNegInvGlue (t y)
  have ht : ContDiff ℝ ∞ t := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hc : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have he (y : Point n) : η y = 2 * ((t y)⁻¹ ^ 2 * ψ y) := by
    simp only [η, ψ, (glue_derivative _).deriv]
  have hz (y : Point n) (h : y ∉ closedBall (0 : Point n) 1) : ψ y = 0 := by
    rw [mem_closedBall_zero_iff, not_le] at h
    exact expNegInvGlue.zero_of_nonpos (by unfold t; nlinarith)
  refine ⟨η, ψ, contDiff_const.mul ((contDiff_infty_iff_deriv.mp hc).2.comp ht), hc.comp ht,
    closure_minimal ?_ isClosed_closedBall, closure_minimal ?_ isClosed_closedBall, ?_,
    fun _ => expNegInvGlue.nonneg _, ?_, ?_⟩
  · intro x hx
    by_contra h
    exact hx (by rw [he x, hz x h, mul_zero, mul_zero])
  · intro x hx
    by_contra h
    exact hx (hz x h)
  · intro x
    rw [he]
    exact mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
  · intro x hx
    have htx : 0 < t x := by
      rw [mem_ball_zero_iff] at hx
      unfold t
      nlinarith [norm_nonneg x]
    rw [he]
    exact mul_pos zero_lt_two (mul_pos (by positivity) (expNegInvGlue.pos_of_pos htx))
  intro y v
  have hd := (glue_derivative (t y)).comp_hasFDerivAt y
    (((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq).const_sub 1)
  change fderiv ℝ (expNegInvGlue ∘ t) y v = _
  rw [hd.fderiv, he]
  simp [ψ, real_inner_comm v y]
  ring

end SurfaceEnergies
