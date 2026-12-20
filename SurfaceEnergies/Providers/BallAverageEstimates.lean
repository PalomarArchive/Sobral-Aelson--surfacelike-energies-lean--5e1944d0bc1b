module

public import SurfaceEnergies.Frozen.H1
import SurfaceEnergies.Analysis.MeanPoincare
import SurfaceEnergies.Analysis.SubballMean
import Mathlib.MeasureTheory.Integral.Prod

/-! # Ball averages for Sobolev functions

Center both copies at the same mean for the double average. For successive
means, compare the inner ball with the larger one by the exact volume ratio.
-/

open MeasureTheory Metric
open scoped ENNReal
namespace SurfaceEnergies.Providers

variable {n : ℕ+}

private theorem mean_mono {B : Set (Point n)} {f g : Point n → ℝ}
    (hf : IntegrableOn f B) (hg : IntegrableOn g B) (h : ∀ y, f y ≤ g y) :
    (⨍ y in B, f y) ≤ ⨍ y in B, g y := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono hf hg h) (inv_nonneg.mpr measureReal_nonneg)

/-- Pairwise distances cost at most twice the absolute deviation from a constant. -/
private theorem pairwise_mean_le {B : Set (Point n)} (hp : volume B ≠ 0)
    (hf : volume B ≠ ⊤) {u : Point n → ℝ} (hu : IntegrableOn u B) (m : ℝ) :
    (⨍ y in B, ⨍ z in B, |u z - u y|) ≤ 2 * (⨍ y in B, |u y - m|) := by
  let μ := volume.restrict B
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  have hi : Integrable u μ := hu
  have hi₂ : Integrable (fun p : Point n × Point n => |u p.2 - u p.1|) (μ.prod μ) :=
    ((hi.comp_snd μ).sub (hi.comp_fst μ)).abs
  have hpair : IntegrableOn (fun y => ⨍ z in B, |u z - u y|) B := by
    simp only [setAverage_eq, smul_eq_mul]
    exact hi₂.integral_prod_left.const_mul _
  let d := fun y => |u y - m|
  have hd : IntegrableOn d B := (hi.sub (integrable_const m)).abs
  have hc (a : ℝ) : IntegrableOn (fun _ => a) B := integrable_const a
  have hpt (y : Point n) : (⨍ z in B, |u z - u y|) ≤ (⨍ z in B, d z) + d y := by
    rw [← setAverage_const hp hf (d y), ← setAverage_add hd (hc (d y))]
    refine mean_mono (hi.sub (hc (u y))).abs (hd.add (hc (d y))) fun z => ?_
    change |u z - u y| ≤ |u z - m| + |u y - m|
    rw [abs_sub_comm (u y) m]
    exact abs_sub_le (u z) m (u y)
  refine (mean_mono hpair ((hc (⨍ z in B, d z)).add hd) hpt).trans_eq ?_
  rw [setAverage_add (hc _) hd, setAverage_const hp hf, two_mul]

/-- Equations (3.9) and (3.10) with a common dimension-dependent constant. -/
public theorem ball_average_estimates :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧
      ∀ (x : Point n) (s : ℝ), 0 < s → ∀ u : H1 (ball x s),
        let B := fun r : ℝ => ball x r
        let V := fun r => (volume.real (B r))⁻¹
        let m := fun r => V r * (∫ y in B r, u.val.1 y)
        let G := V s * (∫ y in B s, ‖u.val.2 y‖)
        V s * (∫ y in B s, V s * (∫ z in B s, |u.val.1 z - u.val.1 y|)) ≤ C * s * G ∧
        |m s - m (s/2)| ≤ C * s * G := by
  intro n
  obtain ⟨C, hC, hP⟩ := exists_mean_poincare n
  let K := max 2 ((2 : ℝ) ^ n.val)
  refine ⟨K * C, mul_pos (lt_of_lt_of_le zero_lt_two (le_max_left _ _)) hC, ?_⟩
  intro x s hs u B V m G
  have : IsFiniteMeasure (volume.restrict (B s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hu : IntegrableOn u.val.1 (B s) := (Lp.memLp u.val.1).integrable one_le_two
  let a := ⨍ y in B s, |u.val.1 y - (⨍ z in B s, u.val.1 z)|
  have ha : 0 ≤ a := integral_nonneg fun _ => abs_nonneg _
  have hmean : a ≤ C * s * G := by
    have H := hP x s hs u
    rw [setAverage_eq _ (fun y => ‖u.val.2 y‖), smul_eq_mul] at H
    exact H
  have hbound (c : ℝ) (hc : c ≤ K) : c * a ≤ K * C * s * G := by
    refine (mul_le_mul_of_nonneg_right hc ha).trans ?_
    rw [mul_assoc K C, mul_assoc K]
    exact mul_le_mul_of_nonneg_left hmean (zero_le_two.trans (le_max_left _ _))
  constructor
  · have H := pairwise_mean_le (measure_ball_pos volume x hs).ne' measure_ball_lt_top.ne
      hu (⨍ z in B s, u.val.1 z)
    have hpair := H.trans (hbound 2 (le_max_left _ _))
    simp only [setAverage_eq, smul_eq_mul] at hpair
    exact hpair
  · have H := abs_mean_sub_subball (x := x) (z := x) hs
      (ball_subset_ball (half_le_self hs.le)) hu
    have hsub := H.trans (hbound _ (le_max_right _ _))
    simp only [setAverage_eq, smul_eq_mul] at hsub
    exact hsub

end SurfaceEnergies.Providers
