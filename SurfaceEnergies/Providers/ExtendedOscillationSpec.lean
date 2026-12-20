module

public import SurfaceEnergies.Frozen.ExtendedOscillation
import Mathlib.MeasureTheory.Integral.Average

/-! # The best constant approximation of a square-integrable gradient

The mean minimizes the squared error because the centered field integrates to zero.
On a finite measure space, subtracting a constant also preserves failure of L² membership.
-/

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies.Providers

variable {n : ℕ+} {μ : Measure (Point n)} {G : Point n → Point n}

private theorem eLpNorm_sq (hG : MemLp G 2 μ) :
    eLpNorm G 2 μ ^ 2 = ENNReal.ofReal (∫ y, ‖G y‖ ^ 2 ∂μ) := by
  have he : eLpNorm G 2 μ = ENNReal.ofReal (Real.sqrt (∫ y, ‖G y‖ ^ 2 ∂μ)) := by
    rw [hG.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  rw [he, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem centered_error_le [IsFiniteMeasure μ] (hG : MemLp G 2 μ)
    {m : Point n} (hzero : (∫ y, G y - m ∂μ) = 0) (a : Point n) :
    (∫ y, ‖G y - m‖ ^ 2 ∂μ) ≤ ∫ y, ‖G y - a‖ ^ 2 ∂μ := by
  have hm : MemLp (fun y => G y - m) 2 μ := hG.sub (memLp_const m)
  have ha : MemLp (fun y => G y - a) 2 μ := hG.sub (memLp_const a)
  have hi := hm.integrable one_le_two
  have he : Integrable (fun y => ⟪m - a, G y - m⟫) μ := hi.const_inner _
  have hle : (∫ y, ‖G y - m‖ ^ 2 + 2 * ⟪m - a, G y - m⟫ ∂μ) ≤
      ∫ y, ‖G y - a‖ ^ 2 ∂μ := by
    apply integral_mono (hm.norm.integrable_sq.add (he.const_mul 2)) ha.norm.integrable_sq
    intro y
    change ‖G y - m‖ ^ 2 + 2 * ⟪m - a, G y - m⟫ ≤ ‖G y - a‖ ^ 2
    rw [← sub_add_sub_cancel (G y) m a, norm_add_sq_real, real_inner_comm (G y - m)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rwa [integral_add hm.norm.integrable_sq (he.const_mul 2), integral_const_mul,
    integral_inner hi, hzero, inner_zero_right, mul_zero, add_zero] at hle

/-- Recover the squared integral about the mean and the infinite case on any ball. -/
public theorem extended_oscillation_spec :
    ∀ (n : ℕ+) (x : Point n) (s : ℝ) (hs : 0 < s), ∀ G : Point n → Point n,
      let B := ball x s
      let μ := volume.restrict B
      (MemLp G 2 μ →
        let m := (volume.real B)⁻¹ • (∫ y in B, G y)
        IntegrableOn G B ∧ IntegrableOn (fun y => ‖G y - m‖ ^ 2) B ∧
          extended_oscillation G x ⟨s, hs⟩ = ENNReal.ofReal (∫ y in B, ‖G y - m‖ ^ 2)) ∧
      (¬ MemLp G 2 μ → extended_oscillation G x ⟨s, hs⟩ = ⊤) := by
  intro n x s hs G B μ
  have hfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  constructor
  · intro hG m
    have hm : MemLp (fun y => G y - m) 2 μ := hG.sub (memLp_const m)
    refine ⟨hG.integrable one_le_two, hm.norm.integrable_sq, ?_⟩
    have hzero : (∫ y, G y - m ∂μ) = 0 := by
      simpa only [setAverage_eq] using setAverage_sub_setAverage hfin G
    unfold extended_oscillation
    refine le_antisymm (iInf_le_of_le m (eLpNorm_sq hm).le) (le_iInf fun a => ?_)
    have ha : MemLp (fun y => G y - a) 2 μ := hG.sub (memLp_const a)
    exact (ENNReal.ofReal_le_ofReal (centered_error_le hG hzero a)).trans_eq (eLpNorm_sq ha).symm
  · intro hG
    unfold extended_oscillation
    apply iInf_eq_top.mpr
    intro a
    have htop : eLpNorm (fun y => G y - a) 2 μ = ⊤ := by
      apply not_lt_top_iff.mp
      intro h
      have ha : MemLp (fun y => G y - a) 2 μ := memLp_iff.mpr h
      exact hG (by simpa only [Pi.add_def, sub_add_cancel] using ha.add (memLp_const a))
    exact (congrArg (fun z : ℝ≥0∞ => z ^ 2) htop).trans (ENNReal.top_pow two_ne_zero)

end SurfaceEnergies.Providers
