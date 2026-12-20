module

public import SurfaceEnergies.Analysis.OscillationBalls
public import SurfaceEnergies.Analysis.WeightScale
public import SurfaceEnergies.Analysis.Energy
import SurfaceEnergies.Analysis.WeightMonotone
import SurfaceEnergies.Analysis.CenteredOscillation
import SurfaceEnergies.Analysis.Translation

/-! # Oscillation decay on all contained open balls

For r ≤ R/2, apply local comparison at radius R/2 and enlarge the resulting
oscillation and weighted error to radius R. For r ≥ R/2 monotonicity alone
suffices. Neither step assumes finite energy on a tangent ball.
-/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {C R r : ℝ} {w : ℝ → ℝ}

/-- The factor s^n W(s) increases since n ≥ 1 and s W(s) increases. -/
private theorem scaled_weight_le (n : ℕ+)
    (hw : ∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ w s)
    (hm : MonotoneOn (fun s => s * w s) (Ioc 0 1))
    (hr : r ∈ Ioc (0 : ℝ) 1) (hR : R ∈ Ioc (0 : ℝ) 1) (hle : r ≤ R) :
    r ^ n.val * w r ≤ R ^ n.val * w R := by
  have h := mul_le_mul (pow_le_pow_left₀ hr.1.le hle (n.val - 1))
    (hm hr hR hle) (mul_nonneg hr.1.le (zero_le_one.trans (hw r hr)))
    (pow_nonneg hR.1.le _)
  simpa only [← mul_assoc, ← pow_succ, Nat.sub_add_cancel n.pos] using h

private theorem enlarge_scale (k : ℕ) (hR : 0 < R) (hr : 0 < r)
    (h : R / 2 ≤ r) (hC : (2 : ℝ) ^ k ≤ C) :
    1 ≤ ENNReal.ofReal C * ENNReal.ofReal ((r / R) ^ k) := by
  have hp := (pow_pos zero_lt_two k).le.trans hC
  rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have he : 1 ≤ 2 * (r / R) := by
    rw [← mul_div_assoc, le_div_iff₀ hR]
    linarith only [h]
  have he' := one_le_pow₀ he (n := k)
  rw [mul_pow] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg (div_pos hr hR).le _))

private theorem tangent_bound (G : Point n → Point n) (x : Point n) (hC : 0 < C)
    (hw : ∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ w s)
    (hm : MonotoneOn (fun s => s * w s) (Ioc 0 1))
    (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 1)
    (hinner : ∀ hs : r ≤ R / 2,
      extended_oscillation G x ⟨r, hr⟩ ≤ ENNReal.ofReal C *
        (ENNReal.ofReal ((r / (R / 2)) ^ (n.val + 1)) *
          extended_oscillation G x ⟨R / 2, hr.trans_le hs⟩ +
          ENNReal.ofReal ((R / 2) ^ n.val * w (R / 2)))) :
    let D := max (2 ^ (n.val + 1)) (C * 2 ^ (n.val + 1))
    extended_oscillation G x ⟨r, hr⟩ ≤ ENNReal.ofReal D *
      (ENNReal.ofReal ((r / R) ^ (n.val + 1)) * extended_oscillation G x ⟨R, hr.trans_le hrR⟩ +
        ENNReal.ofReal (R ^ n.val * w R)) := by
  intro D
  have hR₀ := hr.trans_le hrR
  have hs := half_pos hR₀
  have hsR := (half_lt_self hR₀).le
  have hCD : C * 2 ^ (n.val + 1) ≤ D := le_max_right _ _
  have hD : C ≤ D := (le_mul_of_one_le_right hC.le (one_le_pow₀ one_le_two)).trans hCD
  rw [mul_add, ← mul_assoc]
  rcases le_total r (R / 2) with h | h
  · refine (hinner h).trans ?_
    rw [mul_add, ← mul_assoc]
    apply add_le_add
    · apply mul_le_mul' _ (extended_oscillation_mono G x hs hR₀ hsR)
      rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (hC.le.trans hD)]
      apply ENNReal.ofReal_le_ofReal
      rw [show r / (R / 2) = 2 * (r / R) by ring, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCD (pow_nonneg (div_pos hr hR₀).le _)
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal hD) (ENNReal.ofReal_le_ofReal
        (scaled_weight_le n hw hm ⟨hs, hsR.trans hR⟩ ⟨hR₀, hR⟩ hsR))
  · refine (extended_oscillation_mono G x hr hR₀ hrR).trans ?_
    exact le_add_right (le_mul_of_one_le_left' (enlarge_scale _ hR₀ hr h (le_max_left _ _)))


private theorem center_region {Ω : Set (Point n)} {x : Point n} (hR : 0 < R)
    (hb : ball x R ⊆ Ω) :
    ASU.interior_region (ball (0 : Point n) (R / 2)) ((fun y => x + y) ⁻¹' Ω) := by
  refine ⟨isOpen_ball, isBounded_ball.isCompact_closure, ?_⟩
  intro y hy
  have hy' := closedBall_subset_ball (half_lt_self hR) (closure_ball_subset_closedBall hy)
  apply hb
  simpa [mem_ball, dist_eq_norm] using hy'

/-- Equation (3.5) for arbitrary centers in any ambient domain. Even the unit
radius is allowed. The same weight controls every minimizer and every ball. -/
public theorem exists_contained_oscillation_estimate (n : ℕ+) (p : ℝ)
    (hp : 0 < p) (hp₂ : p < 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ σ : ℝ → ℝ, admissible_at σ p →
      ∃ w : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (w s)) ∧
        (∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ w s) ∧ AntitoneOn w (Ioc 0 1) ∧
        (∀ s ∈ Ioc (0 : ℝ) 1,
          let α := min (1 / p) 1
          let g := fun t : ℝ => σ (s ^ α * t ^ α) * (1 - t) ^ (n.val - 1)
          IntegrableOn g (Ioo 0 1) ∧ w s = (∫ t in Ioo 0 1, g t) + s ^ (2 * α - 2)) ∧
        ∀ (Ω : Set (Point n)) (u : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) → local_minimizer σ Ω u G →
          ∀ (x : Point n) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R), R ≤ 1 → ball x R ⊆ Ω →
            extended_oscillation G x ⟨r, hr⟩ ≤ ENNReal.ofReal C *
              (ENNReal.ofReal ((r / R) ^ (n.val + 1)) *
                extended_oscillation G x ⟨R, hr.trans_le hrR⟩ +
                ENNReal.ofReal (R ^ n.val * w R)) := by
  obtain ⟨C, hC, hcenter⟩ := exists_centered_oscillation_estimate n p hp hp₂
  refine ⟨max (2 ^ (n.val + 1)) (C * 2 ^ (n.val + 1)),
    (one_le_pow₀ one_le_two).trans (le_max_left _ _), ?_⟩
  intro σ hσ
  obtain ⟨w, hw, hw₁, hw₂, hw₃⟩ := hσ.exists_weight n
  obtain ⟨v, hv, _, _, _, hdec⟩ := hcenter σ hσ
  refine ⟨w, hw, hw₁, hw₂, hw₃, ?_⟩
  intro Ω u G hu hm x r R hr hrR hR hb
  apply tangent_bound G x hC hw₁ (monotoneOn_mul_weight hσ n hw₃) hr hrR hR
  intro hs
  have hR₀ := hr.trans_le hrR
  have hhalf : R / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨half_pos hR₀, (half_lt_self hR₀).trans_le hR⟩
  have hs₁ : R / 2 ∈ Ioc (0 : ℝ) 1 := ⟨hhalf.1, hhalf.2.le⟩
  have hreg := center_region hR₀ hb
  have ht := hm.translate x
  have hgt := (ht.1.2.2 _ hreg).2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hgt
  have hgr := hgt.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hs))
  have h := hdec _ _ _ ht (ae_nonneg_translate hu x) _ hs₁ hreg r hr hs
  rw [(hv _ hhalf).unique (hw _ hhalf)] at h
  have hw₀ := zero_le_one.trans (hw₁ _ hs₁)
  have hscale := (pow_pos (div_pos hr hhalf.1) (n.val + 1)).le
  have hcost := mul_nonneg (pow_nonneg hhalf.1.le n.val) hw₀
  have hosc := integral_nonneg (μ := volume.restrict (ball (0 : Point n) (R / 2)))
    (fun y => sq_nonneg ‖G (x + y) - (volume.real (ball (0 : Point n) (R / 2)))⁻¹ •
      (∫ z in ball (0 : Point n) (R / 2), G (x + z))‖)
  rw [← extended_oscillation_translate G x hr, ← extended_oscillation_translate G x hhalf.1,
    extended_oscillation_eq hr hgr, extended_oscillation_eq hhalf.1 hgt,
    ← ENNReal.ofReal_mul hscale, ← ENNReal.ofReal_add (mul_nonneg hscale hosc) hcost,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal h

end SurfaceEnergies
