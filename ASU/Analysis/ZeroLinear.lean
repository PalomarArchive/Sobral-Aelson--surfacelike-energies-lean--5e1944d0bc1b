module

public import ASU.Frozen.WpZero
import ASU.Analysis.SobolevLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Smooth tests and zero-trace differences in the Dirichlet problem -/

open MeasureTheory Set
open scoped ENNReal

namespace ASU

variable {n : ℕ} {U : Set (E n)} {p : ℝ} {u v : E n → ℝ} {G H : E n → E n}

public theorem test.sub (hu : test U u) (hv : test U v) : test U (u - v) :=
  ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1,
    (tsupport_sub u v).trans (union_subset hu.2.2 hv.2.2)⟩

public theorem test.gradient_sub (hu : test U u) (hv : test U v) :
    gradient (u - v) = gradient u - gradient v := by
  funext x
  apply ext_inner_right ℝ
  intro d
  rw [Pi.sub_apply, inner_sub_left, inner_gradient_left, inner_gradient_left, inner_gradient_left,
    fderiv_sub (hu.1.differentiable (by simp) x) (hv.1.differentiable (by simp) x)]
  rfl

private theorem sub_approx {V : Type*} [NormedAddCommGroup V] {f g a b : E n → V}
    {ε : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (ha : eLpNorm (f - a) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal (ε / 2))
    (hb : eLpNorm (g - b) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal (ε / 2)) :
    eLpNorm (f - g - (a - b)) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε := by
  rw [sub_sub_sub_comm]
  refine (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr (one_le_two.trans hp))).trans_lt ?_
  have hh := (half_pos hε).le
  simpa only [← ENNReal.ofReal_add hh hh, add_halves] using ENNReal.add_lt_add ha hb

/-- Subtract smooth approximations at half tolerance in both components at once. -/
public theorem wp_zero.sub (hu : wp_zero p U u G) (hv : wp_zero p U v H) :
    wp_zero p U (u - v) (G - H) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  intro ε hε
  obtain ⟨φ, hφ, hu', hG'⟩ := hu.2 (ε / 2) (half_pos hε)
  obtain ⟨ψ, hψ, hv', hH'⟩ := hv.2 (ε / 2) (half_pos hε)
  refine ⟨φ - ψ, hφ.sub hψ, sub_approx hε hu.1.1 hu' hv', ?_⟩
  rw [hφ.gradient_sub hψ]
  exact sub_approx hε hu.1.1 hG' hH'

end ASU
