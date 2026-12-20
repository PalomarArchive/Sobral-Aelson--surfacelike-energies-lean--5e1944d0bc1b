module

public import ASU.Frozen.WpZero
import ASU.Analysis.WeakClosure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Strong closure and simultaneous smooth approximation for zero trace -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)}

private theorem zero_trace_approx {V : Type*} [NormedAddCommGroup V]
    {f g a : E n → V} {ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hf : eLpNorm (a - f) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal (ε / 2))
    (hg : eLpNorm (a - g) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal (ε / 2)) :
    eLpNorm (f - g) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε := by
  have htri := eLpNorm_sub_le (f := a - g) (g := a - f) (μ := volume.restrict U)
    (ENNReal.one_le_ofReal.mpr (one_le_two.trans hp))
  rw [sub_sub_sub_cancel_left] at htri
  have hh := (half_pos hε).le
  exact htri.trans_lt (by
    simpa only [← ENNReal.ofReal_add hh hh, add_halves] using ENNReal.add_lt_add hg hf)

/-- The limit of zero-trace pairs in the two Lᵖ norms still has zero trace. -/
public theorem wp_zero.of_tendsto {u : ℕ → E n → ℝ} {G : ℕ → E n → E n}
    {v : E n → ℝ} {H : E n → E n} (h : ∀ i, wp_zero p U (u i) (G i))
    (hv : MemLp v (ENNReal.ofReal p) (volume.restrict U))
    (hH : MemLp H (ENNReal.ofReal p) (volume.restrict U))
    (hu : Tendsto (fun i => eLpNorm (u i - v) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0))
    (hG : Tendsto (fun i => eLpNorm (G i - H) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0)) :
    wp_zero p U v H := by
  have hw := wp.of_tendsto (fun i => (h i).1) hv hH hu hG
  refine ⟨hw, ?_⟩
  intro ε hε
  have he := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨i, hi, hi'⟩ := ((hu.eventually_lt_const he).and (hG.eventually_lt_const he)).exists
  obtain ⟨φ, hφ, huφ, hGφ⟩ := (h i).2 (ε / 2) (half_pos hε)
  exact ⟨φ, hφ, zero_trace_approx hw.1 hε hi huφ, zero_trace_approx hw.1 hε hi' hGφ⟩

/-- The same compactly supported tests converge in both the value and gradient norms. -/
public theorem wp_zero.exists_test_seq {u : E n → ℝ} {G : E n → E n} (h : wp_zero p U u G) :
    ∃ φ : ℕ → E n → ℝ, (∀ i, test U (φ i)) ∧
      Tendsto (fun i => eLpNorm (φ i - u) (ENNReal.ofReal p) (volume.restrict U))
        atTop (𝓝 0) ∧
      Tendsto (fun i => eLpNorm (gradient (φ i) - G) (ENNReal.ofReal p) (volume.restrict U))
        atTop (𝓝 0) := by
  choose φ hφ hu hG using fun i : ℕ => h.2 (1 / ((i : ℝ) + 1)) (by positivity)
  have ht : Tendsto (fun i : ℕ => ENNReal.ofReal (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨φ, hφ, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) fun i => (eLpNorm_sub_comm _ _ _ _).trans_le (hu i).le
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) fun i => (eLpNorm_sub_comm _ _ _ _).trans_le (hG i).le

end ASU
