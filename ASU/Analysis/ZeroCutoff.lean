module

public import ASU.Frozen.WpZero
import ASU.Analysis.EulerVariation
import ASU.Analysis.SmoothApproxOn
import ASU.Analysis.ZeroClosure
import ASU.Analysis.ZeroVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Compactly supported multipliers of a Sobolev function

Smooth approximation is needed only on the support of the multiplier.
The product rule is closed in the two Lᵖ norms. -/

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace ContDiff Topology

namespace ASU

variable {n : ℕ} {U : Set (E n)} {p : ℝ} {u φ : E n → ℝ} {G : E n → E n}

private theorem test.smooth_mul (hφ : test U φ) (hp : 2 ≤ p) (ho : IsOpen U)
    (hu : ContDiff ℝ ∞ u) (he : ∀ x ∈ tsupport φ, gradient u x = G x) :
    wp_zero p U (φ * u) (φ • G + u • gradient φ) := by
  have ht : test U (φ * u) :=
    ⟨hφ.1.mul hu, hφ.2.1.mul_right, tsupport_mul_subset_left.trans hφ.2.2⟩
  have hgrad : gradient (φ * u) = φ • G + u • gradient φ := by
    funext x
    have heq : φ x • G x = φ x • gradient u x := by
      by_cases hx : x ∈ tsupport φ
      · rw [he x hx]
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
    change gradient (φ * u) x = φ x • G x + u x • gradient φ x
    rw [heq]
    apply ext_inner_right ℝ
    intro d
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_left,
      inner_gradient_left, inner_gradient_left,
      fderiv_mul (hφ.1.differentiable (by simp) x) (hu.differentiable (by simp) x)]
    rfl
  rw [← hgrad]
  exact ht.to_wp_zero hp ho

private theorem cutoff_mul_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure (E n)} {q : ℝ≥0∞} {a : ℕ → E n → X} {b : E n → X}
    (hq : 0 < q) (hφ : MemLp φ ⊤ μ)
    (h : Tendsto (fun i => eLpNorm (a i - b) q μ) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (φ • a i - φ • b) q μ) atTop (𝓝 0) := by
  have hb := ENNReal.Tendsto.const_mul h (Or.inr hφ.eLpNorm_ne_top)
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le) ?_
  intro i
  dsimp only
  rw [← smul_sub]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos hq

/-- Multiplication by any test gives the actual zero-trace pair and product gradient. -/
public theorem wp.mul_test_zero (hu : wp p U u G) (hμ : volume U < ⊤) (hφ : test U φ) :
    wp_zero p U (φ * u) (φ • G + u • gradient φ) := by
  obtain ⟨v, V, hs, he, _, _, hv, hV⟩ := hu.smooth_approx_on hμ hφ.2.1 hφ.2.2
  have hp := ENNReal.one_le_ofReal.mpr (one_le_two.trans hu.1)
  have hp0 := zero_lt_one.trans_le hp
  have hf := hφ.memLp ⊤
  have hg := hφ.memLp_gradient ⊤
  have ha := cutoff_mul_limit hp0 hf hV
  have hb := ENNReal.Tendsto.mul_const hv (Or.inr hg.eLpNorm_ne_top)
  rw [zero_mul] at hb
  have hsum := ha.add hb
  rw [add_zero] at hsum
  refine wp_zero.of_tendsto (fun i => hφ.smooth_mul hu.1 hu.2.1 (hs i) (he i))
    (hf.mul hu.2.2.1) ((hf.smul hu.2.2.2.1).add (hu.2.2.1.smul hg))
    (cutoff_mul_limit hp0 hf hv) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro i
  dsimp only
  rw [add_sub_add_comm, ← sub_smul]
  exact (eLpNorm_add_le hp).trans (add_le_add le_rfl (eLpNorm_smul_le_mul_eLpNorm_of_pos hp0))

end ASU
