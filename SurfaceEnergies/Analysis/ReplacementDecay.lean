module

public import SurfaceEnergies.Analysis.Sobolev
import ASU.Analysis.ConstantFlux
import ASU.Analysis.EulerVariation
import ASU.Analysis.ExcessTransfer
import ASU.Analysis.PowerError
import ASU.Analysis.SobolevAffine
import ASU.Analysis.SobolevLinear
import ASU.Background.STU.Analysis.L2InnerPairing
import ASU.Harmonic.HarmonicGradientDecay
import ASU.Harmonic.WeakGradientBridge

/-! # Oscillation of the gradient via harmonic replacement

Adapted from ASU at 93fbea6d, in particular the proof of
`ASU.Harmonic.exists_replacement_decay_two`. On centered balls the quadratic
gain holds in every positive dimension. Retaining the full gain gives the
estimate for each β in (0, 1) with the same comparison constant.
-/

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {R : ℝ}

/-- Subtracting an affine function preserves the weak harmonic equation. -/
private theorem shifted_equation {ψ h : H1 (ball (0 : Point n) R)}
    (hr : is_replacement ψ h) (a : Point n) {φ : Point n → ℝ}
    (hφ : ASU.test (ball (0 : Point n) R) φ) :
    (∫ x in ball (0 : Point n) R, ⟪h.val.2 x - a, gradient φ x⟫) = 0 := by
  have hI := STU.integrable_inner_of_memLp_two (Lp.memLp h.val.2) (hφ.memLp_gradient 2)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Point n) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hJ := STU.integrable_inner_of_memLp_two (memLp_const a) (hφ.memLp_gradient 2)
  simp only [inner_sub_left, integral_sub hI hJ, hφ.integral_gradient_eq_zero,
    sub_zero, hr.1 φ hφ]

/-- Undoing the averages contributes the volume ratio θⁿ. -/
private theorem unnormalize_decay {θ C I J : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hb : (volume.real (ball (0 : Point n) (θ * R)))⁻¹ * I ≤
      C * θ ^ 2 * ((volume.real (ball (0 : Point n) R))⁻¹ * J)) :
    I ≤ C * θ ^ (n.val + 2) * J := by
  have hs : 0 < volume.real (ball (0 : Point n) (θ * R)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (mul_pos hθ hR)).ne' measure_ball_lt_top.ne
  have hv : 0 < volume.real (ball (0 : Point n) R) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
  have he : volume.real (ball (0 : Point n) (θ * R)) =
      θ ^ n.val * volume.real (ball (0 : Point n) R) := by
    rw [measureReal_def, Measure.addHaar_ball_mul_of_pos volume (0 : Point n) hθ R,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hθ n.val).le]
    rfl
  refine ((inv_mul_le_iff₀ hs).mp hb).trans_eq ?_
  rw [he, pow_add]
  field_simp

/-- The outer slope may be chosen before applying the harmonic gradient estimate. -/
private theorem exists_small_decay (n : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ ψ h : H1 (ball (0 : Point n) R),
      is_replacement ψ h → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 12 →
        ∀ a : Point n, ∃ b : Point n,
          (∫ x in ball (0 : Point n) (θ * R), ‖h.val.2 x - b‖ ^ 2) ≤
            C * θ ^ (n.val + 2) * (∫ x in ball (0 : Point n) R, ‖h.val.2 x - a‖ ^ 2) := by
  obtain ⟨C, hC, hdec⟩ := ASU.Harmonic.exists_harmonic_gradient_decay n.pos
  refine ⟨C, hC, ?_⟩
  intro R hR ψ h hr θ hθ hθ₀ a
  have hf := h.wp.sub (ASU.wp_affine le_rfl isOpen_ball isBounded_ball 0 a)
  have h₁ := hf.2.2.1
  have h₂ := hf.2.2.2.1
  rw [ENNReal.ofReal_ofNat] at h₁ h₂
  obtain ⟨b, _, hb⟩ := hdec R hR _ _ hf.to_stu h₁ h₂
    (fun _ hφ => shifted_equation hr a hφ) θ hθ hθ₀
  refine ⟨a + b, ?_⟩
  simp only [← sub_sub]
  exact unnormalize_decay (n := n) hR hθ hb

/-- For comparable radii, the same slope on the two balls suffices. -/
private theorem exists_quadratic_decay (n : ℕ+) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 0 < R → ∀ ψ h : H1 (ball (0 : Point n) R),
      is_replacement ψ h → ∀ r : ℝ, 0 < r → r ≤ R →
        ∀ a : Point n, ∃ b : Point n,
          (∫ x in ball (0 : Point n) r, ‖h.val.2 x - b‖ ^ 2) ≤
            D * (r / R) ^ (n.val + 2) *
              (∫ x in ball (0 : Point n) R, ‖h.val.2 x - a‖ ^ 2) := by
  obtain ⟨C, hC, hsmall⟩ := exists_small_decay n
  let D := max C (12 ^ (n.val + 2))
  have hCD : C ≤ D := le_max_left _ _
  refine ⟨D, hC.trans_le hCD, ?_⟩
  intro R hR ψ h hh r hr hrR a
  let θ := r / R
  have hθ : 0 < θ := div_pos hr hR
  have hI : 0 ≤ ∫ x in ball (0 : Point n) R, ‖h.val.2 x - a‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rcases le_or_gt θ (1 / 12) with ht | ht
  · obtain ⟨b, hb⟩ := hsmall R hR ψ h hh θ hθ ht a
    rw [show θ * R = r from div_mul_cancel₀ _ hR.ne'] at hb
    exact ⟨b, hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (pow_pos hθ _).le) hI)⟩
  · have hscale : 1 ≤ D * θ ^ (n.val + 2) := by
      have hu : 1 ≤ 12 * θ := by linarith only [ht]
      have hpow : 1 ≤ (12 * θ) ^ (n.val + 2) := one_le_pow₀ hu
      rw [mul_pow] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos hθ _).le)
    have hm := ASU.integral_power_mono le_rfl measure_ball_lt_top
      h.wp.2.2.2.1 (ball_subset_ball hrR) a
    simp only [Real.rpow_two] at hm
    exact ⟨a, hm.trans (le_mul_of_one_le_left hI hscale)⟩

/-- One constant works for every radius, Sobolev datum and harmonic replacement. -/
public theorem exists_oscillation_decay_of_is_replacement (n : ℕ+) (β : ℝ)
    (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ ψ h : H1 (ball (0 : Point n) R),
      is_replacement ψ h → ∀ r : ℝ, 0 < r → r ≤ R →
        let B := fun s : ℝ => ball (0 : Point n) s
        let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, ψ.val.2 x)
        let osc := fun s => ∫ x in B s, ‖ψ.val.2 x - avg s‖ ^ 2
        osc r ≤ C * (r / R) ^ ((n : ℝ) + 2 * β) * osc R +
          C * (∫ x in B R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) := by
  obtain ⟨D, hD, hdec⟩ := exists_quadratic_decay n
  let C := (2 : ℝ) ^ (2 : ℝ) * 2 ^ ((2 : ℝ) - 1) * (1 + D * 2 ^ ((2 : ℝ) - 1))
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro R hR ψ h hh r hr hrR
  have hθ := div_pos hr hR
  have hθ₁ := (div_le_one hR).mpr hrR
  let t := (r / R) ^ ((n : ℝ) + 2 * β)
  have ht : 0 ≤ t := Real.rpow_nonneg hθ.le _
  have ht₁ : t ≤ 1 := Real.rpow_le_one hθ.le hθ₁ (by positivity)
  have hpow : (r / R) ^ (n.val + 2) ≤ t := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hθ hθ₁
    push_cast
    linarith only [hβ₁]
  have hfield : ∀ a : Point n, ∃ b : Point n,
      (∫ x in ball (0 : Point n) r, ‖h.val.2 x - b‖ ^ (2 : ℝ)) ≤
        D * t * (∫ x in ball (0 : Point n) R, ‖h.val.2 x - a‖ ^ (2 : ℝ)) := by
    simp only [Real.rpow_two]
    intro a
    obtain ⟨b, hb⟩ := hdec R hR ψ h hh r hr hrR a
    exact ⟨b, hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD.le)
      (integral_nonneg fun _ => sq_nonneg _))⟩
  have hc := ASU.excess_transfer le_rfl (measure_ball_pos _ _ hr) measure_ball_lt_top
    (ball_subset_ball hrR) ψ.wp.2.2.2.1 h.wp.2.2.2.1 hD.le ht ht₁ hfield
  simpa only [C, t, Real.rpow_two, setAverage_eq] using hc

end SurfaceEnergies
