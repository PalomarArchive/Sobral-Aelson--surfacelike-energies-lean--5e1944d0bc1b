/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong convergence of the bounded multiplier in the Sobolev chain rule

The subsequence argument for a fixed field follows the Sobral–Teixeira–Urbano
project, STU/Analysis/LpBoundedMultiplier.lean.
Here real dominated convergence gives the estimate, including p = 2, and the field also varies. -/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ASU

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : Measure α} {p C : ℝ} {c : ℝ → ℝ}
  {f : ℕ → α → ℝ} {u : α → ℝ} {G : ℕ → α → V} {H : α → V}

private theorem bounded_smul_le (hb : ∀ t, |c t| ≤ C) (t : ℝ) (x : V) :
    ‖c t • x‖ ≤ C * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg x)

/-- A bounded continuous function of a scalar Sobolev field is an Lᵖ multiplier. -/
public theorem memLp_bounded_multiplier {r : ℝ≥0∞} (hc : Continuous c) (hb : ∀ t, |c t| ≤ C)
    (hu : MemLp u r μ) (hH : MemLp H r μ) :
    MemLp (fun x => c (u x) • H x) r μ :=
  hH.of_le_mul ((hc.comp_aestronglyMeasurable hu.aestronglyMeasurable).smul
    hH.aestronglyMeasurable) (.of_forall fun x => bounded_smul_le hb (u x) (H x))

omit [NormedSpace ℝ V] in
private theorem dominated_multiplier_error (hp : 0 < p)
    (hG : ∀ i, MemLp (G i) (ENNReal.ofReal p) μ) (hH : MemLp H (ENNReal.ofReal p) μ)
    (hdom : ∀ i x, ‖G i x‖ ≤ ‖H x‖)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun i => G i x) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (G i) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hr := (ENNReal.ofReal_pos.mpr hp).ne'
  have hi {g : α → V} (hg : MemLp g (ENNReal.ofReal p) μ) :
      Integrable (fun x => ‖g x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp.le] using hg.integrable_norm_rpow hr ENNReal.ofReal_ne_top
  have ht : Tendsto (fun i => ∫ x, ‖G i x‖ ^ p ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero α ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence _ (fun i => (hi (hG i)).1) (hi hH)
      (fun i => .of_forall fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hdom i x) hp.le
    · filter_upwards [hae] with x hx
      simpa only [norm_zero, Real.zero_rpow hp.ne'] using hx.norm.rpow_const (Or.inr hp.le)
  have hlim := ENNReal.tendsto_ofReal (ht.rpow_const (Or.inr (inv_pos.mpr hp).le))
  rw [Real.zero_rpow (inv_pos.mpr hp).ne', ENNReal.ofReal_zero] at hlim
  refine hlim.congr fun i => ?_
  rw [← ofReal_lpNorm (hG i), lpNorm_eq_integral_norm_rpow_toReal hr ENNReal.ofReal_ne_top
    (hG i).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]

private theorem fixed_multiplier_limit (hp : 0 < p) (hc : Continuous c) (hb : ∀ t, |c t| ≤ C)
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ) (hu : MemLp u (ENNReal.ofReal p) μ)
    (hH : MemLp H (ENNReal.ofReal p) μ)
    (hfu : Tendsto (fun i => eLpNorm (f i - u) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm ((fun x => c (f i x) • H x) - (fun x => c (u x) • H x))
      (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hC := (abs_nonneg _).trans (hb 0)
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hp).ne' hfu
  refine tendsto_of_subseq_tendsto fun a ha => ?_
  obtain ⟨b, _, hlim⟩ := (hm.comp ha).exists_seq_tendsto_ae
  refine ⟨b, dominated_multiplier_error hp (fun i =>
    (memLp_bounded_multiplier hc hb (hf (a (b i))) hH).sub (memLp_bounded_multiplier hc hb hu hH))
    (hH.const_smul (C + C)) ?_ ?_⟩
  · intro i x
    rw [Pi.sub_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (add_nonneg hC hC), add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bounded_smul_le hb _ _) (bounded_smul_le hb _ _))
  · filter_upwards [hlim] with x hx
    have ht := (hc.continuousAt.tendsto.comp hx).smul_const (H x)
    simpa only [Pi.sub_apply, Function.comp_apply, sub_self] using ht.sub_const (c (u x) • H x)

/-- Convergence of both inputs in Lᵖ gives convergence of the full sequence of products. -/
public theorem tendsto_bounded_multiplier (hp : 2 ≤ p) (hc : Continuous c) (hb : ∀ t, |c t| ≤ C)
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ) (hu : MemLp u (ENNReal.ofReal p) μ)
    (hG : ∀ i, MemLp (G i) (ENNReal.ofReal p) μ) (hH : MemLp H (ENNReal.ofReal p) μ)
    (hfu : Tendsto (fun i => eLpNorm (f i - u) (ENNReal.ofReal p) μ) atTop (𝓝 0))
    (hGH : Tendsto (fun i => eLpNorm (G i - H) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    MemLp (fun x => c (u x) • H x) (ENNReal.ofReal p) μ ∧
    Tendsto (fun i => eLpNorm ((fun x => c (f i x) • G i x) - (fun x => c (u x) • H x))
      (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  refine ⟨memLp_bounded_multiplier hc hb hu hH, ?_⟩
  have hr := ENNReal.one_le_ofReal.mpr (one_le_two.trans hp)
  have h₁ := ENNReal.Tendsto.const_mul hGH (.inr (ENNReal.ofReal_ne_top (r := C)))
  have h₂ := fixed_multiplier_limit (zero_lt_two.trans_le hp) hc hb hf hu hH hfu
  have hsum := h₁.add h₂
  rw [mul_zero, zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro i
  let A := fun x => c (f i x) • G i x
  let B := fun x => c (f i x) • H x
  let D := fun x => c (u x) • H x
  have hAB : eLpNorm (A - B) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal C * eLpNorm (G i - H) (ENNReal.ofReal p) μ := by
    have hmem := (memLp_bounded_multiplier hc hb (hf i) (hG i)).sub
      (memLp_bounded_multiplier hc hb (hf i) hH)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmem.aestronglyMeasurable
    refine .of_forall fun x => ?_
    simp only [Pi.sub_apply, ← smul_sub]
    exact bounded_smul_le hb _ _
  have htri := eLpNorm_add_le (f := A - B) (g := B - D) (μ := μ) hr
  rw [sub_add_sub_cancel] at htri
  exact htri.trans (add_le_add_left hAB _)

end ASU
