/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
/- Imported from ASU at 93fbea6d. Narrow imports and use project options. -/
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Full extended Lp convergence from actual integrable domination.
This reusable public form preserves the dominated-limit argument. -/

public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace STU

/-- Actual a.e. convergence and domination by an Lp field imply full Lp convergence,
without any finiteness assumption on the ambient measure. -/
theorem tendsto_eLpNorm_of_ae_tendsto_of_norm_bound
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ} (hp : 0 < p)
    {v : ℕ → α → F} {G : α → F}
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hG : MemLp G (ENNReal.ofReal p) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, ‖v j x‖ ≤ ‖G x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (v j) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hfin : (∫⁻ x, ‖G x‖ₑ ^ p ∂μ) ≠ ⊤ := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top hG.eLpNorm_lt_top).ne
  have hpow : ∀ᵐ x ∂μ, Tendsto (fun j => ‖v j x‖ₑ ^ p) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    have hn : Tendsto (fun j => ‖v j x‖ₑ) atTop (𝓝 (‖(0 : F)‖ₑ)) :=
      continuous_enorm.continuousAt.tendsto.comp hx
    have hr := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hn
    simpa only [Function.comp_def, enorm_zero, ENNReal.zero_rpow_of_pos hp] using hr
  have hi : Tendsto (fun j => ∫⁻ x, ‖v j x‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
    have hd := tendsto_lintegral_of_dominated_convergence'
      (fun x => ‖G x‖ₑ ^ p) (fun j => (hv j).enorm.pow_const p)
      (fun j => (hb j).mono fun x hx =>
        ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr hx) hp.le) hfin hpow
    simpa only [lintegral_zero] using hd
  have heq (j : ℕ) : eLpNorm (v j) (ENNReal.ofReal p) μ =
      (∫⁻ x, ‖v j x‖ₑ ^ p ∂μ) ^ (1 / p) := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top (hv j)
  simp_rw [heq]
  have hr := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hi
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] using hr

end STU
