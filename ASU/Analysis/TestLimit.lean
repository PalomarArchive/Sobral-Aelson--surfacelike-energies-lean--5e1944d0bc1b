/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

/- Adapted from ASU at 93fbea6d. Use the test Poincaré bound directly in any dimension. -/

public import ASU.Frozen.WpZero
import ASU.Analysis.WeakClosure
import ASU.Analysis.ZeroLinear
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # ASU. Limits of smooth tests with Cauchy gradients -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)}

/-- Realize the limit in the complete Lᵖ space by an actual field. -/
private theorem exists_memLp_limit {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {μ : Measure (E n)} {r : ℝ≥0∞} [Fact (1 ≤ r)] {f : ℕ → E n → X}
    (hf : ∀ i, MemLp (f i) r μ)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, eLpNorm (f i - f j) r μ < ε) :
    ∃ v : E n → X, MemLp v r μ ∧
      Tendsto (fun i => eLpNorm (f i - v) r μ) atTop (𝓝 0) := by
  have hC : CauchySeq (fun i => (hf i).toLp (f i)) := by
    rw [EMetric.cauchySeq_iff]
    simpa only [Lp.edist_toLp_toLp] using hc
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨v, Lp.memLp v, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf v (Lp.memLp v)).mp ?_⟩
  rw [Lp.toLp_coeFn]
  exact hv

/-- A sequence of smooth tests with Cauchy gradients converges to a zero-trace pair.
Poincaré controls the functions, so the same indices approximate both limits. -/
public theorem exists_test_limit_of_poincare {C : NNReal}
    (hC : ∀ φ : E n → ℝ, test U φ →
      eLpNorm φ (ENNReal.ofReal p) (volume.restrict U) ≤
        (C : ℝ≥0∞) * eLpNorm (gradient φ) (ENNReal.ofReal p) (volume.restrict U)) (hp : 2 ≤ p) (ho : IsOpen U)
    {φ : ℕ → E n → ℝ} (ht : ∀ i, test U (φ i))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      eLpNorm (gradient (φ i) - gradient (φ j)) (ENNReal.ofReal p) (volume.restrict U) < ε) :
    ∃ u G, wp_zero p U u G ∧
      Tendsto (fun i => eLpNorm (gradient (φ i) - G) (ENNReal.ofReal p) (volume.restrict U))
        atTop (𝓝 0) := by
  have hr : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (one_le_two.trans hp)⟩
  have hw (i) := (ht i).wp hp ho
  have hfun : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      eLpNorm (φ i - φ j) (ENNReal.ofReal p) (volume.restrict U) < ε := by
    intro ε hε
    have hsmall : ∀ᶠ δ : ℝ≥0∞ in 𝓝[>] 0, (C : ℝ≥0∞) * δ < ε := by
      apply (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousWithinAt.eventually_lt_const
      simpa only [mul_zero] using hε
    obtain ⟨δ, hδ, hδ₀⟩ := (hsmall.and eventually_mem_nhdsWithin).exists
    obtain ⟨N, hN⟩ := hc δ hδ₀
    refine ⟨N, fun i hi j hj => ?_⟩
    have hbound := hC _ ((ht i).sub (ht j))
    rw [(ht i).gradient_sub (ht j)] at hbound
    exact hbound.trans_lt ((mul_le_mul_right (hN i hi j hj).le _).trans_lt hδ)
  obtain ⟨u, hu, hlu⟩ := exists_memLp_limit (fun i => (hw i).2.2.1) hfun
  obtain ⟨G, hG, hlG⟩ := exists_memLp_limit (fun i => (hw i).2.2.2.1) hc
  refine ⟨u, G, ⟨wp.of_tendsto hw hu hG hlu hlG, ?_⟩, hlG⟩
  intro ε hε
  have he := ENNReal.ofReal_pos.mpr hε
  obtain ⟨i, hi, hi'⟩ := ((hlu.eventually_lt_const he).and (hlG.eventually_lt_const he)).exists
  exact ⟨φ i, ht i, (eLpNorm_sub_comm _ _ _ _).trans_lt hi,
    (eLpNorm_sub_comm _ _ _ _).trans_lt hi'⟩

end ASU
