module

public import SurfaceEnergies.Analysis.InteriorScale
import ASU.Analysis.ScaleRegion
import Mathlib.Tactic.Ring

/-! # Uniform estimates after translating and shrinking the comparison ball -/

open MeasureTheory Set Metric
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {r : ℝ} {z : Point n} {u f : Point n → ℝ}

private theorem unscale_representative (hr : 0 < r)
    (hf : f =ᵐ[volume.restrict (ball 0 1)] fun x => u (z + r • x))
    (hc : ContinuousOn f (ball 0 (1/4))) :
    ASU.representative (ball z (r * (1/4))) u (fun x => f (r⁻¹ • (x - z))) := by
  constructor
  · apply ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (show r * (1/4) ≤ r by linarith))
    apply (ae_unit_scale hr z (fun x => f (r⁻¹ • (x - z)) = u x)).mpr
    filter_upwards [hf] with x hx
    simpa only [ASU.unscale_scale z hr] using hx
  · exact hc.comp (show Continuous (fun x : Point n => r⁻¹ • (x - z)) by fun_prop).continuousOn
      (fun x hx => (unscale_mem_ball_iff hr z x _).mpr hx)

/-- Uniformity in σ, u and the center, with fixed radius and a common data bound. -/
public theorem exists_uniform_interior_holder (n : ℕ+) (p : ℝ) (hp : 0 < p)
    (hp₂ : p < 2) (r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ σ : ℝ → ℝ, admissible_at σ p →
      ∀ b, has_bracket σ p 1 b → b ≤ M →
      ∀ (Ω : Set (Point n)) (z : Point n), ball z r ⊆ Ω →
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) → local_minimizer σ Ω u G →
        eLpNorm G 2 (volume.restrict (ball z r)) ≤ ENNReal.ofReal M →
        let D := ball z (r * (1/4))
        ∃ v : Point n → ℝ, ASU.representative D u v ∧
          ∀ x ∈ D, ∀ y ∈ D, |v x - v y| ≤ A * Real.sqrt (dist x y) := by
  obtain ⟨C, hC, h⟩ := exists_half_holder_bound n p hp hp₂
  let N := r * (((r ^ n.val)⁻¹) ^ (1/2 : ℝ) * M)
  have hN : 0 ≤ N := by unfold N; positivity
  have hC' : 0 < C := by linarith
  refine ⟨C * (1 + N) * (1 + Real.sqrt (r^2 * M)) * Real.sqrt r⁻¹, by positivity, ?_⟩
  intro σ hσ b hb hbm Ω z hz u G hu hm hg D
  have hs := hm.rescale hr zero_lt_one hz
  simp only [one_pow, div_one, inv_one, one_mul] at hs
  have hpos := (ae_unit_scale hr z (fun x => 0 ≤ u x)).mp
    (ae_restrict_of_ae_restrict_of_subset hz hu)
  obtain ⟨hσ', hb'⟩ := hσ.space_scale hb r
  obtain ⟨f, hf, hrep, L, hL, he, hxy⟩ := h _ hσ' _ hb' _ _ hpos hs
  have hLN : L ≤ N := norm_bound_of_restrict (ball_subset_ball (by norm_num)) he hN
    (gradient_norm_rescale hr hg)
  refine ⟨_, unscale_representative hr hf hrep.2, ?_⟩
  intro x hx y hy
  refine (hxy _ ((unscale_mem_ball_iff hr z x _).mpr hx)
    _ ((unscale_mem_ball_iff hr z y _).mpr hy)).trans ?_
  rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hr).le, dist_sub_right,
    Real.sqrt_mul (inv_pos.mpr hr).le, ← mul_assoc]
  gcongr

/-- Every nonnegative local minimizer has a continuous version on the whole open set. -/
public theorem local_minimizer.representative {p : ℝ} {σ : ℝ → ℝ} {Ω : Set (Point n)}
    {G : Point n → Point n} (h : local_minimizer σ Ω u G)
    (hσ : admissible_at σ p) (hu : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) :
    ∃ f, ASU.representative Ω u f := by
  apply exists_representative_of_local h.1.2.1
  intro x hx
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp h.1.2.1 x hx
  let r := R / 2
  have hr := half_pos hR
  have hB : ASU.interior_region (ball x r) Ω :=
    ⟨isOpen_ball, (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall, closure_ball_subset_closedBall.trans
        ((closedBall_subset_ball (half_lt_self hR)).trans hsub)⟩
  obtain ⟨b, hb⟩ := hσ.2.2.2.2.2
  have hG := (h.1.2.2 _ hB).2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hG
  let L := (eLpNorm G 2 (volume.restrict (ball x r))).toReal
  obtain ⟨_, _, hloc⟩ := exists_uniform_interior_holder n p hσ.1 hσ.2.1 r (max b L) hr
    (le_max_of_le_right ENNReal.toReal_nonneg)
  have he : eLpNorm G 2 (volume.restrict (ball x r)) ≤ ENNReal.ofReal (max b L) :=
    (ENNReal.ofReal_toReal hG.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right b L))
  obtain ⟨f, hf, _⟩ := hloc σ hσ b hb (le_max_left _ _) Ω x
    (subset_closure.trans hB.2.2) u G hu h he
  exact ⟨r * (1/4), mul_pos hr (by norm_num), f, hf⟩

end SurfaceEnergies
