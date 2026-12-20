module

public import SurfaceEnergies.Analysis.Rescale
public import SurfaceEnergies.Frozen.LogPotential
import ASU.Analysis.ScalePull
import ASU.Analysis.ScaleRegion
import ASU.Analysis.SobolevLinear
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Admissibility of normalized minimizers at every eighth scale -/

open MeasureTheory Metric Set
namespace SurfaceEnergies

/-- The threshold is independent of the index k. -/
public theorem exists_eighth_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ A : ℝ, T ≤ A → ∀ k : ℕ, 1 ≤ k →
      let r := (8 : ℝ)⁻¹ ^ k
      let a := A * k * r
      r ^ 2 / a ^ 2 * Real.log (Real.exp 1 / r) ≤ ε := by
  have h₈ : 0 < Real.log 8 := Real.log_pos (by norm_num)
  let T := Real.sqrt ((1 + Real.log 8) / ε)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T, hT, ?_⟩
  intro A hA k hk r a
  have hA' := hT.trans_le hA
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' := zero_lt_one.trans_le hkr
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 < a := by unfold a; positivity
  have hlog : Real.log (Real.exp 1 / r) = 1 + k * Real.log 8 := by
    rw [Real.log_div (Real.exp_pos _).ne' hr.ne', Real.log_exp]
    unfold r
    rw [Real.log_pow, Real.log_inv]
    ring
  have hq : 1 + Real.log 8 ≤ ε * A ^ 2 := by
    rw [mul_comm, ← div_le_iff₀ hε, ← Real.sq_sqrt (by positivity : 0 ≤ (1 + Real.log 8) / ε)]
    exact pow_le_pow_left₀ hT.le hA 2
  have hm : 1 + k * Real.log 8 ≤ ε * A ^ 2 * (k : ℝ) ^ 2 := by
    calc
      _ ≤ (1 + Real.log 8) * k := by linarith
      _ ≤ ε * A ^ 2 * (k : ℝ) ^ 2 := by
        exact mul_le_mul hq (by nlinarith) hk'.le (by positivity)
  rw [hlog, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < a^2)]
  exact (mul_le_mul_of_nonneg_left hm (sq_nonneg r)).trans_eq (by unfold a; ring)

public theorem eighth_radius_le {k : ℕ} (hk : 1 ≤ k) : (8 : ℝ)⁻¹ ^ k ≤ 1 / 8 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_eq (by norm_num)

variable {n : ℕ+} {f : Point n → ℝ} {G : Point n → Point n} {z : Point n} {r a : ℝ}

/-- Inclusion for the first and all subsequent normalized balls. -/
public theorem eighth_subball (hz : z ∈ ball (0 : Point n) (1/2)) (hr : r ≤ 1/8) :
    ball z r ⊆ ball 0 (5/8) :=
  ball_subset_ball' (by linarith [mem_ball.mp hz])

/-- Both the global weak pair and the local comparison survive at every
eighth scale. In particular no pointwise normalization is required here. -/
public theorem log_eighth_rescale (h : local_minimizer logPotential (ball 0 1) f G)
    (hz : z ∈ ball (0 : Point n) (1/2))
    (hr : 0 < r) (hr' : r ≤ 1/8) (ha : 0 < a) :
    let v := fun x => f (z + r • x) / a
    let H := fun x => (r / a) • G (z + r • x)
    ASU.wp 2 (ball 0 1) v H ∧
    local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) (ball 0 1) v H := by
  intro v H
  have hreg : ASU.interior_region (ball z r) (ball 0 1) := by
    refine ⟨isOpen_ball, isBounded_ball.isCompact_closure, ?_⟩
    intro y hy
    apply mem_ball.mpr
    linarith [mem_ball.mp hz, mem_closedBall.mp (closure_ball_subset_closedBall hy),
      dist_triangle y z 0]
  have hs : ball z r ⊆ ball 0 1 :=
    (eighth_subball hz hr').trans (ball_subset_ball (by norm_num))
  have hv : v = fun x => a⁻¹ * f (z + r • x) := by
    funext x
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  rw [hv]
  refine ⟨?_, h.rescale hr ha hs⟩
  have hw := h.1.2.2 _ hreg
  rw [← ASU.scale_image_ball_one z hr] at hw
  have hmul : a⁻¹ * r = r / a := (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  simpa only [H, ASU.B, smul_smul, hmul] using (hw.scale_pull hr).const_smul a⁻¹

end SurfaceEnergies
