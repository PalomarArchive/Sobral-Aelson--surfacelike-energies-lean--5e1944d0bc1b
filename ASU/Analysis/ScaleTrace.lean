module

public import ASU.Frozen.WpZero
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import ASU.Analysis.ScaleMeasure
import ASU.Analysis.ScalePull
import ASU.Analysis.SobolevLinear

/-! # Transport of zero-trace differences in Lemma 2.1 -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ASU

variable {n : ℕ} {U : Set (E n)} {φ : E n → ℝ}

/-- A constant multiple of a compactly supported test still tests the same region. -/
public theorem test.const_mul (h : test U φ) (c : ℝ) : test U (fun x => c * φ x) :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left (f := fun _ => c),
    (tsupport_mul_subset_right (f := fun _ => c)).trans h.2.2⟩

/-- A constant amplitude factor multiplies the gradient of a smooth test. -/
public theorem test.gradient_const_mul (h : test U φ) (c : ℝ) (x : E n) :
    gradient (fun y => c * φ y) x = c • gradient φ x := by
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left,
    fderiv_const_mul (h.1.differentiable (by simp) x)]
  rfl

private theorem eventually_scale_error {K : ℝ≥0∞} (hK : K ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ‖c‖ₑ * (K * ENNReal.ofReal δ) < ENNReal.ofReal ε := by
  have hc := (ENNReal.continuous_const_mul (enorm_ne_top (x := c))).comp
    ((ENNReal.continuous_const_mul hK).comp ENNReal.continuous_ofReal)
  apply ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const
  simpa only [Function.comp_apply, ENNReal.ofReal_zero, mul_zero] using ENNReal.ofReal_pos.mpr hε

variable {a : ℝ}

private theorem eventually_trace_pull_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ha : 0 < a) (z : E n) (U : Set (E n)) (q : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ f g : E n → F,
      eLpNorm (f - g) q (volume.restrict ((fun x => z + a • x) '' U)) < ENNReal.ofReal δ →
      eLpNorm ((fun x => c • f (z + a • x)) - (fun x => c • g (z + a • x))) q
        (volume.restrict U) < ENNReal.ofReal ε := by
  have hK : ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / q).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  filter_upwards [eventually_scale_error hK hε c] with δ hδ f g hfg
  have heq : (fun x => c • f (z + a • x)) - (fun x => c • g (z + a • x)) =
      c • (fun x => (f - g) (z + a • x)) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_sub]
  rw [heq, eLpNorm_const_smul, eLpNorm_comp_scale ha z U (f - g)]
  exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' le_rfl hfg.le)) hδ

/-- Pullback and amplitude scaling preserve the zero-trace condition.
One compactly supported test controls both the function and its gradient. -/
public theorem wp_zero.scale_pull {p : ℝ} {z : E n} {w : E n → ℝ} {G : E n → E n}
    (ha : 0 < a) (h : wp_zero p ((fun x => z + a • x) '' U) w G) (c : ℝ) :
    wp_zero p U (fun x => c * w (z + a • x)) (fun x => c • (a • G (z + a • x))) := by
  refine ⟨(wp.scale_pull ha h.1).const_smul c, ?_⟩
  intro ε hε
  have hu := eventually_trace_pull_lt (F := ℝ) ha z U (ENNReal.ofReal p) hε c
  have hG := eventually_trace_pull_lt (F := E n) ha z U (ENNReal.ofReal p) hε (c * a)
  obtain ⟨δ, ⟨huδ, hGδ⟩, hδ⟩ := ((hu.and hG).and eventually_mem_nhdsWithin).exists
  obtain ⟨φ, hφ, huφ, hGφ⟩ := h.2 δ hδ
  have hT := test.scale_pull ha hφ
  refine ⟨_, hT.const_mul c, huδ w φ huφ, ?_⟩
  have hd : gradient (fun x => c * φ (z + a • x)) =
      fun x => c • (a • gradient φ (z + a • x)) := by
    funext x
    rw [hT.gradient_const_mul c x, gradient_scale_pull ha hφ x]
  rw [hd]
  simpa only [mul_smul] using hGδ G (gradient φ) hGφ

end ASU
