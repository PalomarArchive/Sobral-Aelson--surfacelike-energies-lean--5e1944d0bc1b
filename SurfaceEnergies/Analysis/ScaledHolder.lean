module

public import SurfaceEnergies.Analysis.InteriorHolder
import SurfaceEnergies.Analysis.LogPhase
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! # Uniform Hölder control and a positive neighborhood of the comparison ball -/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies

/-- Patch the interior estimates on small translated balls. For distant pairs
the pointwise range suffices. -/
public theorem exists_scaled_holder (n : ℕ+) {C : ℝ} (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ σ, admissible_at σ 1 → ∀ b, has_bracket σ 1 1 b → b ≤ 1 →
      ∀ (v : Point n → ℝ) (G : Point n → Point n),
        let B := fun s : ℝ => ball (0 : Point n) s
        (∀ᵐ x ∂volume.restrict (B 1), 0 ≤ v x ∧ v x ≤ 1) →
        local_minimizer σ (B 1) v G →
        eLpNorm G 2 (volume.restrict (B (3/8))) ≤ ENNReal.ofReal C →
        ∃ f, ASU.representative (B 1) v f ∧ (∀ x ∈ B 1, 0 ≤ f x ∧ f x ≤ 1) ∧
          ∀ x ∈ B (1/3), ∀ y ∈ B (1/3), |f x - f y| ≤ A * Real.sqrt (dist x y) := by
  obtain ⟨A,hA,h⟩ := exists_uniform_interior_holder n 1 zero_lt_one one_lt_two (1/24)
    (1+C) (by norm_num) (by positivity)
  refine ⟨max A 10, lt_max_of_lt_left hA, ?_⟩
  intro σ hσ b hb hb' v G B hv hm hG
  have h0 := hv.mono fun _ h => h.1
  obtain ⟨f,hf⟩ := hm.representative hσ h0
  have hr (x) (hx : x ∈ B 1) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨representative_nonneg hf isOpen_ball h0 x hx,
      representative_le hf isOpen_ball (hv.mono fun _ h => h.2) x hx⟩
  refine ⟨f, hf, hr, ?_⟩
  intro x hx y hy
  by_cases hxy : dist x y < 1/24 * (1/4)
  · have hsub : ball x (1/24) ⊆ B (3/8) := by
      refine ball_subset_ball' ?_
      change dist x 0 < 1/3 at hx
      linarith
    have hs : ball x (1/24) ⊆ B 1 := hsub.trans (ball_subset_ball (by norm_num))
    have hg := (eLpNorm_mono_measure G (Measure.restrict_mono hsub le_rfl) (p := 2)).trans
      (hG.trans (ENNReal.ofReal_le_ofReal (show C ≤ 1+C by linarith)))
    obtain ⟨g,hg',hd⟩ := h _ hσ _ hb (by linarith) _ _ hs _ _ h0 hm hg
    have he := representative_eqOn hf hg' isOpen_ball
      ((ball_subset_ball (show (1:ℝ)/24 * (1/4) ≤ 1/24 by norm_num)).trans hs) Subset.rfl
    have hx' := mem_ball_self (x := x) (show 0 < (1:ℝ)/24 * (1/4) by norm_num)
    have hy' := mem_ball.mpr (show dist y x < 1/24 * (1/4) by rwa [dist_comm])
    rw [he hx', he hy']
    exact (hd x hx' y hy').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.sqrt_nonneg _))
  · have hs : (1:ℝ)/10 ≤ Real.sqrt (dist x y) :=
      (Real.le_sqrt (by norm_num) dist_nonneg).mpr (by linarith)
    have hx' := hr x (ball_subset_ball (by norm_num : (1:ℝ)/3 ≤ 1) hx)
    have hy' := hr y (ball_subset_ball (by norm_num : (1:ℝ)/3 ≤ 1) hy)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A 10) (Real.sqrt_nonneg _))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Preserve half the lower bound on a slightly larger open neighborhood.
The enlargement may depend on the function. -/
public theorem exists_positive_neighborhood {n : ℕ+} {f : Point n → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ContinuousOn f (ball 0 1))
    (h : ∀ x ∈ ball (0 : Point n) (1/4), c ≤ f x) :
    ∃ (P : Set (Point n)) (R : ℝ), 1/4 < R ∧ closedBall 0 R ⊆ P ∧
      ASU.interior_region P (ball 0 1) ∧ ∀ x ∈ P, c/2 ≤ f x := by
  let P := ball (0 : Point n) (1/2) ∩ f ⁻¹' Ioi (c/2)
  have hs : closedBall (0 : Point n) (1/2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hs' := ball_subset_closedBall.trans hs
  have ho : IsOpen P := (hf.mono hs').isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have ht : closedBall (0 : Point n) (1/4) ⊆ P := by
    intro x hx
    have hx' : x ∈ ball (0 : Point n) (1/2) :=
      closedBall_subset_ball (by norm_num : (1:ℝ)/4 < 1/2) hx
    refine ⟨hx', lt_of_lt_of_le (half_lt_self hc) ?_⟩
    rw [← closure_ball _ (by norm_num : (1:ℝ)/4 ≠ 0)] at hx
    exact ContinuousWithinAt.closure_le hx continuousWithinAt_const
      ((hf x (hs' hx')).mono (ball_subset_ball (by norm_num))) h
  obtain ⟨δ,hδ,hd⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open ho ht
  rw [cthickening_closedBall hδ.le (by norm_num)] at hd
  have hh : closure P ⊆ closedBall (0 : Point n) (1/2) :=
    closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  exact ⟨P, _, by linarith, hd, ⟨ho, (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hh, hh.trans hs⟩, fun _ hx => le_of_lt hx.2⟩

end SurfaceEnergies
