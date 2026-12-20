/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/-
Adapted for ASU from the Sobral–Teixeira–Urbano project, STU/Analysis/DirectionalPeakFraction.lean.

The ASU version includes p = 2 and uses the standing dimension condition where needed.
-/
module
import Mathlib.Analysis.Calculus.MeanValue

/- Adapted from ASU at 93fbea6d to include every positive dimension. -/
public import ASU.Background.STU.Definitions.E
import ASU.Harmonic.DirectionalGradientBound

/-! Interior consequences of the fixed-direction Bernstein estimate.
The persistence radius is independent of the direction and the solution. -/

public noncomputable section
open Set Metric
open STU
namespace ASU.Harmonic

/-- The Bernstein bound controls actual increments on the smaller ball. -/
theorem abs_sub_le_of_directional_harmonic {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    (e : {e : E n // ‖e‖ = 1}) {f : E n → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    {a : E n} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hL : ∀ y ∈ ball a (2*r),
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (p - 2) * fderiv ℝ (fderiv ℝ f) y e.val e.val = 0)
    (hbound : ∀ y ∈ ball a (2*r), |f y| ≤ M)
    {x : E n} (hx : x ∈ ball a r) :
    |f x - f a| ≤ 2 * (2 * ((n : ℝ) + p - 2) + 12 * (p - 1) + 1) * M / r * ‖x - a‖ := by
  let K := 2 * (2 * ((n : ℝ) + p - 2) + 12 * (p - 1) + 1)
  have hd (z : E n) (hz : z ∈ ball a r) : ‖fderiv ℝ f z‖ ≤ K * M / r := by
    have h := norm_gradient_le_of_constant_direction_harmonic hn hp e hf hr hM hL hbound hz
    rwa [gradient, LinearIsometryEquiv.norm_map] at h
  rw [← Real.norm_eq_abs]
  exact (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) hd (mem_ball_self hr) hx

/-- A bounded multiple of the central value on the half ball yields
a structural inner ball where half its modulus persists. -/
theorem exists_directional_peak_fraction {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    ∃ l : ℝ, 0 < l ∧ l < 1/4 ∧ ∀ (e : {e : E n // ‖e‖ = 1}) (f : E n → ℝ),
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f →
    ∀ (a : E n) (δ : ℝ), 0 < δ →
    (∀ y ∈ ball a (δ/2),
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (p - 2) * fderiv ℝ (fderiv ℝ f) y e.val e.val = 0) →
    (∀ y ∈ ball a (δ/2), |f y| ≤ (2 : ℝ) ^ n * |f a|) →
    ∀ x ∈ ball a (l*δ), |f a| / 2 ≤ |f x| := by
  let K := 2 * (2 * ((n : ℝ) + p - 2) + 12 * (p - 1) + 1)
  let H := (2 : ℝ) ^ n
  let l := 1 / (8 * (K * H + 1))
  have hK : 0 < K := by
    dsimp only [K]
    linarith only [Nat.cast_nonneg (α := ℝ) n, hp]
  have hH : 0 < H := by dsimp only [H]; positivity
  have hl : 0 < l := by dsimp only [l]; positivity
  have hl4 : l < 1/4 := by
    dsimp only [l]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_pos hK hH]
  have hscale : 4 * K * H * l ≤ 1/2 := by
    dsimp only [l]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨l, hl, hl4, ?_⟩
  intro e f hf a δ hδ hL hbound x hx
  have hr : 0 < δ/4 := by positivity
  have hx4 : x ∈ ball a (δ/4) := by
    apply ball_subset_ball _ hx
    linarith only [mul_lt_mul_of_pos_right hl4 hδ]
  rw [← show 2 * (δ/4) = δ/2 by ring] at hL hbound
  have hd := abs_sub_le_of_directional_harmonic hn hp e hf hr
    (mul_nonneg hH.le (abs_nonneg (f a))) hL hbound hx4
  have hdist : ‖x - a‖ ≤ l * δ := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hx).le
  have hinc : |f x - f a| ≤ |f a| / 2 := by
    calc
      _ ≤ K * (H * |f a|) / (δ/4) * (l * δ) := hd.trans
        (mul_le_mul_of_nonneg_left hdist (by positivity))
      _ = 4 * K * H * l * |f a| := by field_simp
      _ ≤ 1/2 * |f a| := mul_le_mul_of_nonneg_right hscale (abs_nonneg _)
      _ = _ := by ring
  have htri := abs_sub_abs_le_abs_sub (f a) (f x)
  rw [abs_sub_comm (f a) (f x)] at htri
  linarith only [hinc, htri]

end ASU.Harmonic
