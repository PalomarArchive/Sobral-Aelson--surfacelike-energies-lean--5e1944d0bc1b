module

public import SurfaceEnergies.Analysis.DyadicAverages
public import SurfaceEnergies.Analysis.SubballMean
import SurfaceEnergies.Analysis.IntegralModulus
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison at two Lebesgue points via the common midpoint ball -/

open MeasureTheory Metric Filter Set
open scoped Topology
namespace SurfaceEnergies

variable {n : ℕ+} {x y : Point n}

/-- The maximal distance needed for two points in the quarter ball. -/
public theorem dist_quarter_lt (hx : x ∈ ball (0 : Point n) (1/4))
    (hy : y ∈ ball (0 : Point n) (1/4)) : dist x y < 1/2 := by
  linarith [dist_triangle x 0 y, mem_ball.mp hx, mem_ball.mp hy, dist_comm y 0]

private theorem midpoint_ball_subset (x y : Point n) :
    ball (midpoint ℝ x y) (dist x y / 2) ⊆ ball x (dist x y) := by
  intro z hz
  apply mem_ball.mpr
  have h := dist_triangle z (midpoint ℝ x y) x
  rw [dist_midpoint_left] at h
  norm_num at h
  linarith [mem_ball.mp hz]

/-- Each value is within four units of its mean, and each mean within one unit
of the same central mean, in units of the weighted integral modulus. -/
public theorem modulus_at_mean_points {u : Point n → ℝ} {g : ℝ → ℝ} {A : ℝ}
    (hg : AntitoneOn g (Ioc 0 1)) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hI : IntegrableOn g (Ioo 0 1))
    (hJ : ∀ s ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun t => g t / t) (Ioo s 1))
    (hA : 0 ≤ A)
    (hc : ∀ z ∈ ball (0 : Point n) (1/4), ∀ s ∈ Ioc (0 : ℝ) (1/2),
      let a := fun (v : Point n) r => ⨍ q in ball v r, u q
      let b := A * (s * (g s + ∫ t in Ioo s 1, g t / t))
      |a z s - a z (s/2)| ≤ b ∧
      ∀ v : Point n, ball v (s/2) ⊆ ball z s → |a z s - a v (s/2)| ≤ b)
    (hx : x ∈ ball (0 : Point n) (1/4))
    (htx : Tendsto (fun r : ℝ => ⨍ q in ball x r, u q) (𝓝[>] 0) (𝓝 (u x)))
    (hy : y ∈ ball (0 : Point n) (1/4))
    (hty : Tendsto (fun r : ℝ => ⨍ q in ball y r, u q) (𝓝[>] 0) (𝓝 (u y))) :
    let r := dist x y
    |u x - u y| ≤ 10 * A * ((∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t)) := by
  by_cases he : x = y
  · subst y
    simp
  intro r
  have hr : r ∈ Ioc (0 : ℝ) (1/2) := ⟨dist_pos.mpr he, (dist_quarter_lt hx hy).le⟩
  let m := midpoint ℝ x y
  let a := fun (v : Point n) s => ⨍ q in ball v s, u q
  let W := (∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t)
  have one_side (z : Point n) (hz : z ∈ ball (0 : Point n) (1/4))
      (ht : Tendsto (a z) (𝓝[>] 0) (𝓝 (u z))) (hs : ball m (r/2) ⊆ ball z r) :
      |u z - a m (r/2)| ≤ 5 * A * W := by
    have hv := abs_sub_le_dyadic_modulus hg hpos hI hJ hA ht
      (fun s hs' => (hc z hz s hs').1) hr
    have hW : r * (g r + ∫ t in Ioo r 1, g t / t) ≤ W := by
      rw [mul_add]
      exact add_le_add (mul_le_integral_of_antitoneOn hI hg
        (r := r) ⟨hr.1, hr.2.trans (by norm_num)⟩) le_rfl
    have hm := ((hc z hz r hr).2 m hs).trans (mul_le_mul_of_nonneg_left hW hA)
    refine (abs_sub_le _ (a z r) _).trans ((add_le_add hv hm).trans_eq ?_)
    change A * (4 * W) + A * W = _
    ring
  have hx' := one_side x hx htx (midpoint_ball_subset x y)
  have hy' := one_side y hy hty (by
    simpa only [m, r, midpoint_comm (R := ℝ) y x, dist_comm y x] using midpoint_ball_subset y x)
  rw [abs_sub_comm] at hy'
  refine (abs_sub_le _ (a m (r/2)) _).trans ((add_le_add hx' hy').trans_eq ?_)
  change _ = 10 * A * W
  ring

end SurfaceEnergies
