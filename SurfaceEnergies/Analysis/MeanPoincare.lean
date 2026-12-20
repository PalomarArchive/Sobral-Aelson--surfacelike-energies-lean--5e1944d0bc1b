module

public import SurfaceEnergies.Frozen.H1
import SurfaceEnergies.Analysis.Sobolev
import ASU.Analysis.WpPoincareMean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IsLUB

/-! # Mean Poincaré inequality up to the full open ball

The weak pair is given only on the original ball. Smooth approximation
on compact subballs and an exhaustion recover the estimate at the full radius.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {s : ℝ}

/-- Estimate around a fixed center in the range. Only the means vary as
the radii increase, and the resulting additive error tends to zero. -/
private theorem deviation_le_of_center {r : ℝ} {f : Point n → ℝ}
    (hf : IntegrableOn f (ball x r)) (a b : ℝ) :
    (∫ y in ball x r, |f y - b|) ≤
      (∫ y in ball x r, |f y - a|) + volume.real (ball x r) * |a - b| := by
  have hi (c : ℝ) : IntegrableOn (fun y => |f y - c|) (ball x r) :=
    (hf.sub (integrableOn_const measure_ball_lt_top.ne)).abs
  have hc : IntegrableOn (fun _ => |a - b|) (ball x r) := integrableOn_const measure_ball_lt_top.ne
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_add (hi a) hc]
  exact integral_mono (hi b) ((hi a).add hc) fun y => abs_sub_le (f y) a b

/-- Extend the integral estimate to the given ball by approximating its
radius from below. This uses no data outside the given ball. -/
private theorem poincare_mean_integral (hs : 0 < s) (u : H1 (ball x s)) :
    (∫ y in ball x s, |u.val.1 y - (⨍ z in ball x s, u.val.1 z)|) ≤
      2 * (2 : ℝ)^n.val * s * (∫ y in ball x s, ‖u.val.2 y‖) := by
  let B := fun r : ℝ => ball x r
  let m := fun r : ℝ => ⨍ y in B r, u.val.1 y
  have : IsFiniteMeasure (volume.restrict (ball x s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hu : IntegrableOn u.val.1 (B s) := (Lp.memLp u.val.1).integrable one_le_two
  have hG : IntegrableOn (fun y => ‖u.val.2 y‖) (B s) :=
    ((Lp.memLp u.val.2).integrable one_le_two).norm
  obtain ⟨r, hr, hmem, hr_lim⟩ := exists_seq_strictMono_tendsto' hs
  have hsub (i : ℕ) : B (r i) ⊆ B s := ball_subset_ball (hmem i).2.le
  have hcover : (⋃ i, B (r i)) = B s := by
    refine Subset.antisymm (iUnion_subset hsub) ?_
    intro y hy
    obtain ⟨i, hi⟩ := (hr_lim.eventually (lt_mem_nhds (mem_ball.mp hy))).exists
    exact mem_iUnion.mpr ⟨i, mem_ball.mpr hi⟩
  have hlim {g : Point n → ℝ} (hg : IntegrableOn g (B s)) :
      Tendsto (fun i => ∫ y in B (r i), g y) atTop (𝓝 (∫ y in B s, g y)) := by
    rw [← hcover] at hg ⊢
    exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_ball)
      (fun _ _ hij => ball_subset_ball (hr.monotone hij)) hg
  have hv : Tendsto (fun i => volume.real (B (r i))) atTop (𝓝 (volume.real (B s))) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      hlim (g := fun _ => 1) (integrableOn_const measure_ball_lt_top.ne)
  have hpos : 0 < volume.real (B s) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hs).ne' measure_ball_lt_top.ne
  have hm : Tendsto (fun i => m (r i)) atTop (𝓝 (m s)) := by
    simpa only [m, setAverage_eq, smul_eq_mul] using (hv.inv₀ hpos.ne').mul (hlim hu)
  have he := hv.mul (hm.sub_const (m s)).abs
  rw [sub_self, abs_zero, mul_zero] at he
  have ht := ((hr_lim.const_mul (2 * (2 : ℝ)^n.val)).mul (hlim hG)).add he
  rw [add_zero] at ht
  have hd : IntegrableOn (fun y => |u.val.1 y - m s|) (B s) :=
    (hu.sub (integrableOn_const measure_ball_lt_top.ne)).abs
  refine le_of_tendsto_of_tendsto' (hlim hd) ht fun i => ?_
  exact (deviation_le_of_center (hu.mono_set (hsub i)) (m (r i)) (m s)).trans
    (add_le_add_left (u.wp.mean_poincare_integral_lt (hmem i).1 (hmem i).2) _)

/-- The mean oscillation is controlled by the average gradient on the same
ball with a constant independent of its center, radius and Sobolev datum. -/
public theorem exists_mean_poincare (n : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (s : ℝ), 0 < s → ∀ u : H1 (ball x s),
      (⨍ y in ball x s, |u.val.1 y - (⨍ z in ball x s, u.val.1 z)|) ≤
        C * s * (⨍ y in ball x s, ‖u.val.2 y‖) := by
  refine ⟨2 * (2 : ℝ)^n.val, by positivity, ?_⟩
  intro x s hs u
  rw [setAverage_eq, setAverage_eq _ (fun y => ‖u.val.2 y‖),
    smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (poincare_mean_integral hs u) (inv_nonneg.mpr measureReal_nonneg)

end SurfaceEnergies
