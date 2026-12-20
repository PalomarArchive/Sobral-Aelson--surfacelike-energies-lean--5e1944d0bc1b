module

public import SurfaceEnergies.Analysis.MeanGradientBound
public import SurfaceEnergies.Analysis.ModulusExtension
import ASU.Analysis.ScalarDifferentiation
import SurfaceEnergies.Analysis.HalfBallComparison
import SurfaceEnergies.Analysis.IntegralModulus
import SurfaceEnergies.Analysis.ModulusWeight
import SurfaceEnergies.Analysis.MeanPoints
import Mathlib.Tactic.Ring

/-! # The weighted modulus on the quarter ball -/

open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
namespace SurfaceEnergies.Providers

/-- Use the same finite gradient norm on every ball involved in the comparison. -/
public theorem weight_modulus :
    ∀ (n : ℕ+) (p : ℝ), 0 < p → p < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ → ℝ, admissible_at σ p →
        let B := ball (0 : Point n) 1
        let I := ball (0 : Point n) (3/4)
        let D := ball (0 : Point n) (1/4)
        ∃ w : ℝ → ℝ, (∀ t ∈ Ioo (0 : ℝ) 1, has_weight n σ p t (w t) ∧ 1 ≤ w t) ∧
          ∀ (u : Point n → ℝ) (G : Point n → Point n),
            (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
            ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
              ∃ L : ℝ, 0 ≤ L ∧ eLpNorm G 2 (volume.restrict I) = ENNReal.ofReal L ∧
                ∀ x ∈ D, ∀ y ∈ D,
                  let r := dist x y
                  let g := fun t => Real.sqrt (w t)
                  let W := (∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t)
                  (x = y ∧ |f x - f y| ≤ 0) ∨
                  (x ≠ y ∧ IntegrableOn g (Ioo 0 r) ∧ IntegrableOn (fun t => g t / t) (Ioo r 1) ∧
                    |f x - f y| ≤ C * (1 + L) * W) := by
  intro n p hp hp₂
  obtain ⟨A, hA, hhalf⟩ := exists_half_ball_comparison n
  obtain ⟨K, hK, hgrad⟩ := exists_mean_gradient_bound n p hp hp₂
  refine ⟨10 * (A * K), by positivity, ?_⟩
  intro σ hσ B I D
  obtain ⟨w, hw, hw₁, hanti, hbound⟩ := hgrad σ hσ
  refine ⟨w, fun t ht => ⟨hw t ht, hw₁ t ⟨ht.1, ht.2.le⟩⟩, ?_⟩
  intro u G hu hm
  have hI : ASU.interior_region I B := by
    refine ⟨isOpen_ball, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall, ?_⟩
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hG := (hm.1.2.2 _ hI).2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hG
  let L := (eLpNorm G 2 (volume.restrict I)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hn : eLpNorm G 2 (volume.restrict I) = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hG.ne).symm
  let g := fun t => Real.sqrt (w t)
  have hg : AntitoneOn g (Ioc 0 1) :=
    fun _ hx _ hy hxy => Real.sqrt_le_sqrt (hanti hx hy hxy)
  have hi : IntegrableOn g (Ioo 0 1) :=
    (hσ.integrable_weight_modulus hw (r := 1) ⟨zero_lt_one, le_rfl⟩).1
  have hj (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      IntegrableOn (fun t => g t / t) (Ioo s 1) := (hσ.integrable_weight_modulus hw hs).2
  let C := A * K * (1 + L)
  let W := fun r => 10 * C * ((∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t))
  have hc : ContinuousOn W (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_integral_modulus hi hj)
  let E := {x : Point n | Tendsto (fun r : ℝ => ⨍ y in ball x r, u y) (𝓝[>] 0) (𝓝 (u x))}
  have he : ∀ᵐ x ∂volume.restrict D, x ∈ E :=
    ae_restrict_of_ae_restrict_of_subset (show D ⊆ B from ball_subset_ball (by norm_num))
      (hm.1.ae_tendsto_mean n.pos)
  have hh : ∀ x ∈ D, x ∈ E → ∀ y ∈ D, y ∈ E → |u x - u y| ≤ W (dist x y) := by
    intro x hx htx y hy hty
    refine modulus_at_mean_points hg (fun _ _ => Real.sqrt_nonneg _) hi hj
      (show 0 ≤ C by unfold C; positivity) ?_ hx htx hy hty
    intro z hz s hs a b
    have hb : A * s * (⨍ q in ball z s, ‖G q‖) ≤ b := by
      refine (mul_le_mul_of_nonneg_left (hbound u G hu hm L hL hn.le z hz s hs)
        (mul_nonneg hA.le hs.1.le)).trans_eq ?_
      unfold b C g
      ring
    have h := hhalf u G hm.1 z hz s hs
    exact ⟨h.1.trans hb, fun v hv => (h.2 v hv).trans hb⟩
  obtain ⟨f, hf, hf', hest⟩ := exists_modulus_representative hc (by simp [W]) he hh
  refine ⟨f, hf, hf', L, hL, hn, ?_⟩
  intro x hx y hy r g' W'
  by_cases h : x = y
  · exact Or.inl ⟨h, by simp [h]⟩
  have hr : r ∈ Ioc (0 : ℝ) 1 :=
    ⟨dist_pos.mpr h, (dist_quarter_lt hx hy).le.trans (by norm_num)⟩
  refine Or.inr ⟨h, (hσ.integrable_weight_modulus hw hr).1, hj r hr, ?_⟩
  refine (hest x hx y hy).trans_eq ?_
  change 10 * C * W' = _
  unfold C
  ring

end SurfaceEnergies.Providers
