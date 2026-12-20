module

public import SurfaceEnergies.Analysis.EighthIteration
import SurfaceEnergies.Analysis.Energy
import SurfaceEnergies.Analysis.InteriorHolder
import SurfaceEnergies.Supporting.LogMoment
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-! # Eighth-scale bounds from two interior norm levels

Use the larger scalar norm on B₇⁄₈ for the outer supremum, and the smaller
norm on B¾ for the normalization of every ball entering the iteration.
-/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {u f : Point n → ℝ} {G : Point n → Point n}

private theorem finite_scalar_norm (hm : local_minimizer logPotential (ball 0 1) u G)
    {r : ℝ} (hr : r < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ eLpNorm u 2 (volume.restrict (ball 0 r)) = ENNReal.ofReal L := by
  have hi : ASU.interior_region (ball (0 : Point n) r) (ball 0 1) :=
    ⟨isOpen_ball, isBounded_ball.isCompact_closure,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball hr)⟩
  have hf := (hm.1.2.2 _ hi).2.2.1
  rw [ENNReal.ofReal_ofNat] at hf
  exact ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm⟩

private theorem eighth_sup_bound {K M r : ℝ}
    (hm : local_minimizer logPotential (ball 0 1) u G)
    (hf : f =ᵐ[volume.restrict (ball 0 1)] u)
    (hn : ∀ x ∈ ball (0 : Point n) 1, 0 ≤ f x)
    (hr : r < 1) (hb : ∀ x ∈ ball (0 : Point n) r, f x ≤ K * (1 + M) / 8) :
    eLpNorm u ⊤ (volume.restrict (ball 0 r)) ≤ ENNReal.ofReal (K * (1 + M) / 8) := by
  have hsub : ball (0 : Point n) r ⊆ ball 0 1 := ball_subset_ball hr.le
  obtain ⟨_, _, heq⟩ := finite_scalar_norm hm hr
  have hms := aestronglyMeasurable_of_eLpNorm_ne_top (heq.trans_ne ENNReal.ofReal_ne_top)
  rw [eLpNorm_exponent_top hms]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae_restrict_of_subset hsub hf] with x hx hfx
  rw [← hfx, Real.norm_eq_abs, abs_of_nonneg (hn x (hsub hx))]
  exact hb x hx

/-- The two remaining inputs are the localized mean bound and Lemma 5.1.
All radius, amplitude, weak-pair and representative conditions are discharged. -/
public theorem eighth_scale_estimate_of_interior_bound
    (hi : ∀ n : ℕ+, ∃ K : ℝ, 0 < K ∧
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        ContinuousOn u (ball 0 1) → (∀ x ∈ ball (0 : Point n) 1, 0 ≤ u x) →
        local_minimizer logPotential (ball 0 1) u G →
        ∀ z ∈ ball (0 : Point n) (3/4), ∀ M : ℝ, 0 ≤ M →
          eLpNorm u 2 (volume.restrict (ball z (1/8))) ≤ ENNReal.ofReal M →
          u z ≤ K * (1 + M))
    (hs : ∀ n : ℕ+, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a → r ^ 2 / a ^ 2 * Real.log (Real.exp 1 / r) ≤ ε →
        let B := ball (0 : Point n) 1
        let D := ball (0 : Point n) (1/8)
        ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) B v G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] v) ∧ ASU.representative D v f ∧
            ((∀ x ∈ D, f x ≤ 1/8) ∨ eLpNorm G ⊤ (volume.restrict D) ≤ ENNReal.ofReal C)) :
    ∀ n : ℕ+, ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      let B := fun s : ℝ => ball (0 : Point n) s
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict (B 1), 0 ≤ u x) → local_minimizer logPotential (B 1) u G →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict (B 1)] u) ∧ ASU.representative (B (3/4)) u f ∧
          ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
            eLpNorm u 2 (volume.restrict (B (3/4))) = ENNReal.ofReal L ∧
            eLpNorm u 2 (volume.restrict (B (7/8))) = ENNReal.ofReal M ∧
            let A := K * (1 + L)
            eLpNorm u ⊤ (volume.restrict (B (3/4))) ≤ ENNReal.ofReal (K * (1 + M) / 8) ∧
            eLpNorm u ⊤ (volume.restrict (B (5/8))) ≤ ENNReal.ofReal (A / 8) ∧
            ∀ z ∈ B (1/2), ∀ k : ℕ, 1 ≤ k →
              let r := (8 : ℝ)⁻¹ ^ k
              let a := A * k * r
              let v := fun x => f (z + r • x) / a
              let H := fun x => (r / a) • G (z + r • x)
              ASU.wp 2 (B 1) v H ∧
              local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) (B 1) v H ∧
              ∀ x ∈ ball z r, |f x - f z| ≤ C * A * k * r := by
  intro n
  obtain ⟨J, hJ, hmean⟩ := hi n
  obtain ⟨T, C, hT, hC, hit⟩ := exists_eighth_iteration n (hs n)
  let K := max (8 * J) T
  have hK : 0 < K := by unfold K; positivity
  refine ⟨C, K, hC, hK, ?_⟩
  intro B u G hu hm
  obtain ⟨f, hf⟩ := hm.representative ((log_moment 1 zero_lt_one).2 one_lt_two) hu
  have hmin := hm.of_representative hf
  have hn : ∀ x ∈ B 1, 0 ≤ f x := by
    have ha : (fun x => min (f x) 0) =ᵐ[volume.restrict (B 1)] (fun _ => 0) := by
      filter_upwards [hf.1, hu] with x hx hux
      rw [hx, min_eq_right hux]
    exact fun x hx => min_eq_right_iff.mp
      (Measure.eqOn_open_of_ae_eq ha isOpen_ball (hf.2.inf continuousOn_const) continuousOn_const hx)
  have hs' (r s M : ℝ) (hr : r ≤ 3/4) (hsr : 1/8 + r ≤ s) (hs : s ≤ 1)
      (hM : 0 ≤ M) (he : eLpNorm u 2 (volume.restrict (B s)) = ENNReal.ofReal M) :
      ∀ x ∈ B r, f x ≤ K * (1 + M) / 8 := by
    have hf' : f =ᵐ[volume.restrict (B s)] u :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hs) hf.1
    intro x hx
    have hsub : ball x (1/8) ⊆ B s :=
      ball_subset_ball' ((add_le_add le_rfl (mem_ball.mp hx).le).trans hsr)
    have hb := eLpNorm_mono_measure (p := 2) f (Measure.restrict_mono_set volume hsub)
    rw [eLpNorm_congr_ae hf', he] at hb
    refine (hmean f G hf.2 hn hmin x (ball_subset_ball hr hx) M hM hb).trans ?_
    have hK' : 8 * J ≤ K := le_max_left _ _
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
      (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hK' (by positivity : 0 ≤ 1 + M)))
  obtain ⟨L, hL, heL⟩ := finite_scalar_norm hm (r := 3/4) (by norm_num)
  obtain ⟨M, hM, heM⟩ := finite_scalar_norm hm (r := 7/8) (by norm_num)
  have h₁ := hs' (5/8) (3/4) L (by norm_num) (by norm_num) (by norm_num) hL heL
  have h₂ := hs' (3/4) (7/8) M le_rfl (by norm_num) (by norm_num) hM heM
  have hsub : B (3/4) ⊆ B 1 := ball_subset_ball (by norm_num)
  refine ⟨f, hf.1, ⟨ae_restrict_of_ae_restrict_of_subset hsub hf.1, hf.2.mono hsub⟩,
    L, M, hL, hM, heL, heM, ?_⟩
  intro A
  refine ⟨eighth_sup_bound hm hf.1 hn (by norm_num) h₂,
    eighth_sup_bound hm hf.1 hn (by norm_num) h₁, ?_⟩
  intro z hz k hk r a v H
  have hTA : T ≤ A :=
    (show T ≤ K from le_max_right _ _).trans (le_mul_of_one_le_right hK.le (by linarith))
  have hA := hT.trans_le hTA
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 < a := by unfold a; positivity
  have hs := log_eighth_rescale hmin hz hr (eighth_radius_le hk) ha
  exact ⟨hs.1, hs.2, hit f G hf.2 hn hmin A hTA h₁ z hz k hk⟩

end SurfaceEnergies
