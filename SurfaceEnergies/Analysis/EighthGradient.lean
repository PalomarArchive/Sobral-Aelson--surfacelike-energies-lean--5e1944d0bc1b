module

public import SurfaceEnergies.Analysis.HalfBallComparison
import ASU.Analysis.SobolevLocality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the bounded weak gradient branch to a value estimate

On small balls, the mean comparison used in Theorem 3.1 now has a
uniform gradient bound. A geometric sum gives linear growth of the
increment. On the outer half of the eighth ball the normalization suffices.
-/

open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {v : Point n → ℝ} {G : Point n → Point n} {x : Point n}
  {C s R : ℝ}

private theorem ball_average_bound (hs : 0 < s)
    (h : ∀ᵐ y ∂volume.restrict (ball x s), ‖v y‖ ≤ C) :
    ‖⨍ y in ball x s, v y‖ ≤ C := by
  have : IsFiniteMeasure (volume.restrict (ball x s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvol := ENNReal.toReal_pos (measure_ball_pos volume x hs).ne' measure_ball_lt_top.ne
  have h' := norm_integral_le_of_norm_le_const h
  rw [measureReal_restrict_apply_univ] at h'
  rw [setAverage_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  exact (inv_mul_le_iff₀ hvol).mpr (h'.trans_eq (mul_comm _ _))

private theorem mean_tendsto_value
    (hc : ContinuousOn v (ball (0 : Point n) 1))
    (hi : IntegrableOn v (ball 0 1))
    (hx : x ∈ ball (0 : Point n) (1/4)) :
    Tendsto (fun r : ℝ => ⨍ y in ball x r, v y) (𝓝[>] 0) (𝓝 (v x)) := by
  have hx' : x ∈ ball (0 : Point n) 1 := ball_subset_ball (by norm_num) hx
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (isOpen_ball.mem_nhds hx')) (ε/2) (half_pos hε)
  refine ⟨min δ (1/2), by positivity, ?_⟩
  intro r hr hrd
  change 0 < r at hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr, lt_min_iff] at hrd
  have hs : ball x r ⊆ ball 0 1 := ball_subset_ball' (by linarith [hrd.2, mem_ball.mp hx])
  have hi' : IntegrableOn (fun _ => v x) (ball x r) :=
    integrableOn_const measure_ball_lt_top.ne
  have he := setAverage_sub (hi.mono_set hs) hi'
  rw [setAverage_const (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne] at he
  rw [dist_eq_norm, ← he]
  refine lt_of_le_of_lt (ball_average_bound hr ?_) (half_lt_self hε)
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  simpa only [dist_eq_norm, Pi.sub_apply] using (h ((mem_ball.mp hy).trans hrd.1)).le

private theorem linear_telescope {m : ℝ → ℝ} {b : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (ht : Tendsto m (𝓝[>] 0) (𝓝 b))
    (h : ∀ s ∈ Ioc (0 : ℝ) R, |m s - m (s/2)| ≤ C * s) :
    |b - m R| ≤ 2 * C * R := by
  let s := fun i : ℕ => R / 2 ^ i
  have hs (i : ℕ) : s i ∈ Ioc (0 : ℝ) R :=
    ⟨div_pos hR (by positivity),
      div_le_self hR.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))⟩
  have hz : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two),
        .of_forall fun i => (hs i).1⟩
  have hk (k : ℕ) : |m R - m (s k)| ≤ 2 * C * (R - s k) := by
    induction k with
    | zero => simp [s]
    | succ k ih =>
      rw [show s (k+1) = s k / 2 by simp [s, pow_succ, div_div]]
      refine (abs_sub_le _ (m (s k)) _).trans ((add_le_add ih (h _ (hs k))).trans_eq ?_)
      ring
  rw [abs_sub_comm]
  apply le_of_tendsto ((tendsto_const_nhds.sub (ht.comp hz)).abs)
  exact .of_forall fun k => (hk k).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (hs k).1.le) (by positivity))

/-- The second alternative of Lemma 5.1 gives a uniform linear
increment relative to the center of the normalized ball. -/
public theorem exists_eighth_gradient_constant (n : ℕ+) (C : ℝ) (hC : 0 < C) :
    ∃ L : ℝ, 0 < L ∧ ∀ (v : Point n → ℝ) (G : Point n → Point n),
      ASU.wp 2 (ball 0 1) v G → ContinuousOn v (ball 0 1) →
      (∀ x ∈ ball (0 : Point n) 1, 0 ≤ v x ∧ v x ≤ 1) →
      eLpNorm G ⊤ (volume.restrict (ball 0 (1/8))) ≤ ENNReal.ofReal C →
      ∀ x ∈ ball (0 : Point n) (1/8), |v x - v 0| ≤ L * dist x 0 := by
  obtain ⟨A, hA, hhalf⟩ := exists_half_ball_comparison n
  let K := A * C
  have hK : 0 < K := mul_pos hA hC
  let L := max 16 (8 * K)
  refine ⟨L, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro v G hw hc hb hG x hx
  have hx' : x ∈ ball (0 : Point n) (1/4) := ball_subset_ball (by norm_num) hx
  have hz : (0 : Point n) ∈ ball 0 (1/4) := mem_ball_self (by norm_num)
  by_cases he : x = 0
  · simp [he]
  let d := dist x 0
  have hd : 0 < d := dist_pos.mpr he
  by_cases hd' : 1/16 ≤ d
  · obtain ⟨hx₁, hx₂⟩ := hb x (ball_subset_ball (by norm_num) hx)
    obtain ⟨hz₁, hz₂⟩ := hb 0 (mem_ball_self (by norm_num))
    refine (show |v x - v 0| ≤ 1 from abs_le.mpr ⟨by linarith, by linarith⟩).trans ?_
    exact le_trans (by linarith : 1 ≤ 16 * d) (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
  let a := fun (z : Point n) r => ⨍ y in ball z r, v y
  have ha (z : Point n) (hz : z ∈ ball (0 : Point n) (1/4))
      (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/2) (hsub : ball z s ⊆ ball 0 (1/8)) :
      |a z s - a z (s/2)| ≤ K * s ∧
      ∀ w : Point n, ball w (s/2) ⊆ ball z s → |a z s - a w (s/2)| ≤ K * s := by
    have hm := aestronglyMeasurable_of_eLpNorm_ne_top
      (hG.trans_lt ENNReal.ofReal_lt_top).ne
    rw [eLpNorm_exponent_top hm] at hG
    have hme : ∀ᵐ y ∂volume.restrict (ball (0 : Point n) (1/8)), ‖‖G y‖‖ ≤ C := by
      filter_upwards [ae_le_eLpNormEssSup (f := G)] with y hy
      rw [norm_norm, ← ENNReal.ofReal_le_ofReal_iff hC.le, ofReal_norm]
      exact hy.trans hG
    have hmean : (⨍ y in ball z s, ‖G y‖) ≤ C := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact ball_average_bound hs (ae_restrict_of_ae_restrict_of_subset hsub hme)
    have hval := hhalf v G hw.to_wp_loc z hz s ⟨hs, hs'⟩
    have hbd : A * s * (⨍ y in ball z s, ‖G y‖) ≤ K * s :=
      (mul_le_mul_of_nonneg_left hmean (by positivity)).trans_eq (mul_right_comm _ _ _)
    exact ⟨hval.1.trans hbd, fun w hw' => (hval.2 w hw').trans hbd⟩
  have : IsFiniteMeasure (volume.restrict (ball (0 : Point n) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn v (ball (0 : Point n) 1) :=
    hw.2.2.1.integrable (ENNReal.one_le_ofReal.mpr one_le_two)
  have hs : ball x d ⊆ ball 0 (2*d) := ball_subset_ball' (show d+d ≤ 2*d by linarith)
  have h₀ : 0 < 2*d := by positivity
  have h₁ : 2*d ≤ 1/8 := by linarith
  have h₂ : 2*d ≤ 1/2 := by linarith
  have hL : |v x - a x d| ≤ 2 * K * d :=
    linear_telescope hd hK.le (mean_tendsto_value hc hi hx') fun s h =>
      (ha x hx' s h.1 (h.2.trans (by linarith))
        ((ball_subset_ball h.2).trans (hs.trans (ball_subset_ball h₁)))).1
  have hR : |v 0 - a 0 (2*d)| ≤ 2 * K * (2*d) :=
    linear_telescope h₀ hK.le (mean_tendsto_value hc hi hz) fun s h =>
      (ha 0 hz s h.1 (h.2.trans h₂) (ball_subset_ball (h.2.trans h₁))).1
  have hm : |a 0 (2*d) - a x d| ≤ K * (2*d) := by
    simpa only [show 2 * d / 2 = d by ring] using
      (ha 0 hz (2*d) h₀ h₂ (ball_subset_ball h₁)).2 x
        (by simpa only [show 2 * d / 2 = d by ring] using hs)
  rw [abs_sub_comm] at hm hR
  refine (abs_sub_le _ (a x d) _).trans ((add_le_add hL
    ((abs_sub_le _ (a 0 (2*d)) _).trans (add_le_add hm hR))).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
  ring

end SurfaceEnergies
