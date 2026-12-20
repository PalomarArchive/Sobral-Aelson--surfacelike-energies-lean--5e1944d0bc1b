module

public import ASU.Frozen.Wp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Linearity of the weak gradient on open sets -/

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)} {u v : E n → ℝ} {G H : E n → E n}

/-- The two test integrals are finite even on an unbounded open set. -/
public theorem wp.integrable_test (h : wp p U u G) {φ : E n → ℝ} (hφ : test U φ) (d : E n) :
    Integrable (fun x => u x * fderiv ℝ φ x d) (volume.restrict U) ∧
    Integrable (fun x => ⟪G x, d⟫ * φ x) (volume.restrict U) := by
  have hp : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_two.trans h.1)
  have hu := h.2.2.1.locallyIntegrable hp
  have hG := (h.2.2.2.1.inner_const (𝕜 := ℝ) d).locallyIntegrable hp
  exact ⟨hu.integrable_smul_right_of_hasCompactSupport
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφ.2.1.fderiv_apply ℝ d),
    hG.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1⟩

/-- Adding two Sobolev functions adds the same chosen gradient fields. -/
public theorem wp.add (h : wp p U u G) (h' : wp p U v H) :
    wp p U (fun x => u x + v x) (fun x => G x + H x) := by
  refine ⟨h.1, h.2.1, h.2.2.1.add h'.2.2.1, h.2.2.2.1.add h'.2.2.2.1, ?_⟩
  intro φ hφ d
  obtain ⟨hu, hG⟩ := h.integrable_test hφ d
  obtain ⟨hv, hH⟩ := h'.integrable_test hφ d
  simp only [inner_add_left, add_mul]
  rw [integral_add hu hv, integral_add hG hH, h.2.2.2.2 φ hφ d, h'.2.2.2.2 φ hφ d, neg_add]

/-- Multiplication by a real constant preserves the weak gradient identity. -/
public theorem wp.const_smul (h : wp p U u G) (c : ℝ) :
    wp p U (fun x => c * u x) (fun x => c • G x) := by
  refine ⟨h.1, h.2.1, h.2.2.1.const_mul c, h.2.2.2.1.const_smul c, ?_⟩
  intro φ hφ d
  simp only [real_inner_smul_left, mul_assoc, integral_const_mul, h.2.2.2.2 φ hφ d, mul_neg]

/-- Subtraction of Sobolev functions and their weak gradients. -/
public theorem wp.sub (h : wp p U u G) (h' : wp p U v H) :
    wp p U (fun x => u x - v x) (fun x => G x - H x) := by
  simpa only [neg_one_mul, neg_one_smul, sub_eq_add_neg] using h.add (h'.const_smul (-1))

end ASU
