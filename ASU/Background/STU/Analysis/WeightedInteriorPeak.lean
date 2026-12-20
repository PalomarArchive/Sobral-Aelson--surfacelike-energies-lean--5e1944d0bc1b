/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module

/- Adapted from ASU at 93fbea6d to include every positive dimension. -/
public import ASU.Background.STU.Definitions.E

/-! An interior weighted maximum bounds a continuous function on a ball
at the scale of its distance to the boundary. The zero maximum is treated
without choosing a positive lower bound on any integral. -/

public noncomputable section
set_option autoImplicit false
open Set Metric
namespace STU

/-- Either f vanishes on the inner ball or an interior point simultaneously
controls that ball and a ball about the point itself. -/
theorem exists_weighted_interior_peak {n : ℕ} (hn : 1 ≤ n) {T : ℝ}
    (hT : 0 < T) {f : E n → ℝ} (hf : Continuous f) :
    (∀ x ∈ ball (0 : E n) (T/2), f x = 0) ∨
    ∃ y : E n,
      let δ := T - ‖y‖
      0 < δ ∧ 0 < |f y| ∧
      ball y (δ/2) ⊆ ball (0 : E n) T ∧
      (∀ x ∈ ball y (δ/2), |f x| ≤ (2 : ℝ) ^ n * |f y|) ∧
      ∀ x ∈ ball (0 : E n) (T/2), (T/2) ^ n * |f x| ^ 2 ≤ δ ^ n * |f y| ^ 2 := by
  let W (x : E n) := (T - ‖x‖) ^ n * |f x| ^ 2
  have hW : Continuous W :=
    ((continuous_const.sub continuous_norm).pow n).mul (hf.abs.pow 2)
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall (0 : E n) T).exists_isMaxOn
    ⟨0, mem_closedBall_self hT.le⟩ hW.continuousOn
  have hinner (x : E n) (hx : x ∈ ball (0 : E n) (T/2)) :
      (T/2) ^ n * |f x| ^ 2 ≤ W y := by
    have hnorm : ‖x‖ < T/2 := by simpa only [mem_ball, dist_zero_right] using hx
    have hxT : x ∈ closedBall (0 : E n) T := by
      rw [mem_closedBall, dist_zero_right]
      linarith only [hnorm, hT]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ T/2 by positivity)
        (show T/2 ≤ T - ‖x‖ by linarith only [hnorm]) n)
      (sq_nonneg _)).trans (hmax hxT)
  by_cases hypos : 0 < W y
  swap
  · left
    intro x hx
    by_contra h
    have hf0 := abs_pos.mpr h
    exact hypos (lt_of_lt_of_le (by positivity) (hinner x hx))
  let δ := T - ‖y‖
  have hδ : 0 < δ := by
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr (by simpa only [mem_closedBall, dist_zero_right] using hy)
    refine lt_of_le_of_ne hδ0 ?_
    intro h0
    change 0 < δ ^ n * |f y| ^ 2 at hypos
    rw [← h0, zero_pow (by omega : n ≠ 0), zero_mul] at hypos
    exact lt_irrefl _ hypos
  have hy0 : 0 < |f y| := by
    by_contra! h
    have hz := le_antisymm h (abs_nonneg _)
    simp [W, abs_eq_zero.mp hz] at hypos
  have hb (x : E n) (hx : x ∈ ball y (δ/2)) : δ/2 ≤ T - ‖x‖ := by
    have hdist : ‖x - y‖ < δ/2 := by simpa only [mem_ball, dist_eq_norm] using hx
    have hsum : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      linarith only [norm_sub_norm_le x y]
    dsimp only [δ] at hdist ⊢
    linarith only [hsum, hdist]
  have hsub : ball y (δ/2) ⊆ ball (0 : E n) T := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    linarith only [hb x hx, hδ]
  refine Or.inr ⟨y, hδ, hy0, hsub, ?_, hinner⟩
  intro x hx
  have hw : (δ/2) ^ n * |f x| ^ 2 ≤ δ ^ n * |f y| ^ 2 :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (hb x hx) n)
      (sq_nonneg _)).trans (hmax (ball_subset_closedBall (hsub hx)))
  have hu : |f x| ^ 2 ≤ (2 : ℝ) ^ n * |f y| ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (δ/2) ^ n by positivity)
    rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hw
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact hu.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num)) (sq_nonneg _))

end STU
