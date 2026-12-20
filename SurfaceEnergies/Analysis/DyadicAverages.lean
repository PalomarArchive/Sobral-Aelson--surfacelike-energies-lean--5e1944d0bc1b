module

public import SurfaceEnergies.Analysis.DyadicWeight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! # Comparing a scalar value with its ball average at a Lebesgue point -/

open Filter MeasureTheory Set
open scoped Topology
namespace SurfaceEnergies

/-- Telescope the differences of successive averages at dyadic scales. -/
public theorem abs_sub_le_dyadic_modulus {g a : ℝ → ℝ} {r u C : ℝ}
    (hg : AntitoneOn g (Ioc 0 1)) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hI : IntegrableOn g (Ioo 0 1))
    (hJ : ∀ s ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun t => g t / t) (Ioo s 1))
    (hC : 0 ≤ C) (ha : Tendsto a (𝓝[>] 0) (𝓝 u))
    (h : ∀ s ∈ Ioc (0 : ℝ) (1/2),
      |a s - a (s/2)| ≤ C * (s * (g s + ∫ t in Ioo s 1, g t / t)))
    (hr : r ∈ Ioc (0 : ℝ) (1/2)) :
    |u - a r| ≤ C * (4 * ((∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t))) := by
  let s := fun i : ℕ => r / 2 ^ i
  have hs (i : ℕ) : s i ∈ Ioc (0 : ℝ) (1/2) :=
    ⟨div_pos hr.1 (by positivity),
     (div_le_self hr.1.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hr.2⟩
  have ht : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two),
        .of_forall fun i => (hs i).1⟩
  refine le_of_tendsto ((ha.comp ht).sub (tendsto_const_nhds (x := a r))).abs ?_
  refine .of_forall fun k => ?_
  let b := fun i => a (s i)
  change |b k - a r| ≤ _
  rw [show a r = b 0 by simp [b, s], ← Finset.sum_range_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (dyadic_tail_le hg hpos hI hJ hr k) hC))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_sub_comm]
  simpa only [b, s, pow_succ, div_div] using h (s i) (hs i)

end SurfaceEnergies
