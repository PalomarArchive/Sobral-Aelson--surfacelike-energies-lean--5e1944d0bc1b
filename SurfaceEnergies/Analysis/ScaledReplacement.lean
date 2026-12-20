module

public import SurfaceEnergies.Supporting.ScaledLogMoment
public import SurfaceEnergies.Frozen.LocalMinimizer
public import SurfaceEnergies.Frozen.IsReplacement
public import ASU.Frozen.Representative
import SurfaceEnergies.Analysis.BarrierComparison
import SurfaceEnergies.Analysis.HarmonicMinimizer
import SurfaceEnergies.Analysis.PoincareBall
import SurfaceEnergies.Analysis.ReplacementInterior
import SurfaceEnergies.Analysis.ReplacementMaximum
import SurfaceEnergies.Analysis.ReplacementMinimum
import SurfaceEnergies.Analysis.ScaledBarrier
import ASU.Analysis.SobolevLocality
import Mathlib.Tactic.Linarith

/-! # Harmonic comparison on the rescaled half ball

A scaled distance competitor controls the full gradient error.
Poincaré on the half ball has constant one. The weak Caccioppoli bound
on the replacement controls the original gradient on the three-eighths ball.
-/

open MeasureTheory Metric Filter Set
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+}

private theorem eLpNorm_two_le_of_sq {U : Set (Point n)} {G : Point n → Point n}
    {A : ℝ} (hg : MemLp G 2 (volume.restrict U))
    (ha : (∫ x in U, ‖G x‖ ^ 2) ≤ A) :
    eLpNorm G 2 (volume.restrict U) ≤ ENNReal.ofReal (Real.sqrt A) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ha)

private theorem comparison_l2 {u h : H1 (ball (0 : Point n) (1/2))}
    {A K q : ℝ} (hK : 0 < K) (hq : q ≤ 1) (hr : is_replacement u h)
    (he : (∫ x in ball (0 : Point n) (1/2), ‖u.val.2 x - h.val.2 x‖ ^ 2) ≤ K * q)
    (hi : (∫ x in ball (0 : Point n) (3/8), ‖h.val.2 x‖ ^ 2) ≤ A) :
    let B := fun s : ℝ => ball (0 : Point n) s
    eLpNorm (⇑u.val.1 - ⇑h.val.1) 2 (volume.restrict (B (1/2))) ≤
      ENNReal.ofReal (Real.sqrt (K * q)) ∧
    eLpNorm u.val.2 2 (volume.restrict (B (3/8))) ≤
      ENNReal.ofReal (Real.sqrt K + Real.sqrt A) := by
  intro B
  have hd := eLpNorm_two_le_of_sq ((Lp.memLp u.val.2).sub (Lp.memLp h.val.2)) he
  constructor
  · have hp := wp_zero_poincare_ball one_half_pos ((is_replacement_iff_wp_zero u h).mp hr).2
    change eLpNorm (⇑h.val.1 - ⇑u.val.1) 2 _ ≤ _ * eLpNorm (⇑h.val.2 - ⇑u.val.2) 2 _ at hp
    rw [eLpNorm_sub_comm, eLpNorm_sub_comm h.val.2, show (2 : ℝ) * (1/2) = 1 by norm_num,
      ENNReal.ofReal_one, one_mul] at hp
    exact hp.trans hd
  · have hsub : B (3/8) ⊆ B (1/2) := ball_subset_ball (by norm_num)
    have hμ := Measure.restrict_mono_set (volume : Measure (Point n)) hsub
    have hx := eLpNorm_two_le_of_sq ((Lp.memLp h.val.2).mono_measure hμ) hi
    have hy := hd.trans (ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (mul_le_of_le_one_right hK.le hq)))
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    conv_lhs => rw [← sub_add_cancel (⇑u.val.2) (⇑h.val.2)]
    exact (eLpNorm_add_le one_le_two).trans
      (add_le_add ((eLpNorm_mono_measure _ hμ).trans hy) hx)

/-- First quantitative comparison for the scaled problem. The last estimate
is invariant under any later choice of continuous version of v. -/
public theorem exists_scaled_replacement_bound (n : ℕ+) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a →
        let d := r ^ 2 / a ^ 2
        let q := d * Real.log (Real.exp 1 / r)
        let σ := fun t => d * logPotential (a * t)
        let B := fun s : ℝ => ball (0 : Point n) s
        q ≤ 1 → ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict (B 1), 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer σ (B 1) v G →
          r ≤ a ∧ admissible_at σ 1 ∧ (∃ b, has_bracket σ 1 1 b ∧ b ≤ q) ∧
          ∃ h : H1 (B (1/2)),
            (∀ φ, is_test (B (1/2)) φ → (∫ x in B (1/2), ⟪h.val.2 x, gradient φ x⟫) = 0) ∧
            zero_trace (B (1/2)) (fun x => h.val.1 x - v x) ∧
            (∫ x in B (1/2), ‖G x - h.val.2 x‖ ^ 2) ≤ C * q ∧
            eLpNorm G 2 (volume.restrict (B (3/8))) ≤ ENNReal.ofReal C ∧
            ∃ g : Point n → ℝ, ASU.representative (B (1/2)) h.val.1 g ∧
              (∀ x ∈ B (1/2), 0 ≤ g x ∧ g x ≤ 1) ∧
              (∀ φ, is_test (B (1/2)) φ →
                (∫ x in B (1/2), g x * (∑ i : Fin n, gradient (fun w => gradient φ w i) x i)) = 0) ∧
              ∀ f : Point n → ℝ, f =ᵐ[volume.restrict (B 1)] v →
                eLpNorm (f - g) 2 (volume.restrict (B (1/2))) ≤
                  ENNReal.ofReal (Real.sqrt (C * q)) := by
  obtain ⟨K, hK, hbar⟩ := exists_scaled_barrier n
  obtain ⟨A, _, hinner⟩ := exists_replacement_interior_energy (0 : Point n)
    (r := 3/8) (R := 1/2) (by norm_num) (by norm_num)
  let C := max K (Real.sqrt K + Real.sqrt A)
  have hKC : K ≤ C := le_max_left _ _
  refine ⟨C, hK.trans_le hKC, ?_⟩
  intro r a hr hr₁ ha d q σ B hq v G hv hm
  obtain ⟨hra, hs, b, hb, hb₁, hb₂⟩ := scaled_log_moment r a hr hr₁ ha hq
  refine ⟨hra, hs, ⟨b, hb, hb₁.trans hb₂⟩, ?_⟩
  have hq₀ : 0 ≤ q := le_trans (mul_nonneg
    (show 0 ≤ d by unfold d; positivity) (add_nonneg zero_le_one (le_max_right _ _))) hb₂
  have hcomp := mul_le_mul_of_nonneg_right hKC hq₀
  have hU : ASU.interior_region (B (1/2)) (B 1) :=
    ⟨isOpen_ball, isBounded_ball.isCompact_closure,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))⟩
  obtain ⟨u, hf, hd⟩ := hm.exists_h1 hU
  have hu : ∀ᵐ x ∂volume.restrict (B (1/2)), 0 ≤ u.val.1 x ∧ u.val.1 x ≤ 1 := by
    filter_upwards [hf, ae_restrict_of_ae_restrict_of_subset hU.subset hv] with x hx hy
    exact hx ▸ hy
  have hu₀ := hu.mono fun _ hx => hx.1
  let h := harmonicReplacement 0 (1/2) one_half_pos u
  have hh : is_replacement u h :=
    (is_replacement_iff_eq_harmonicReplacement n 0 (1/2) one_half_pos u h).mpr rfl
  have hbound := (hh.lower_bound one_half_pos hu₀).and
    (hh.upper_bound one_half_pos (hu.mono fun _ hx => hx.2))
  obtain ⟨ψ, V, hw, hψ, hi, hcost⟩ := hbar r a hr hr₁ ha
  have herr := (hm.replacement_error hs one_half_pos hU hf hd hu₀ hw hψ hi).trans hcost
  obtain ⟨hL, hG⟩ := comparison_l2 hK hq hh herr (hinner u h hh hbound)
  obtain ⟨g, hg, hbg, hΔ⟩ := exists_bounded_harmonic_representative
    h.wp.to_wp_loc hh.1 hbound
  refine ⟨h, hh.1, hh.2.congr ?_, ?_, ?_, g, hg, hbg, hΔ, ?_⟩
  · exact hf.mono fun x hx => congrArg (h.val.1 x - ·) hx.symm
  · refine le_trans (le_of_eq (integral_congr_ae ?_)) (herr.trans hcomp)
    filter_upwards [hd] with x hx
    rw [hx]
  · have hsub : B (3/8) ⊆ B (1/2) := ball_subset_ball (by norm_num)
    rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hd)]
    exact hG.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · intro f hfv
    have he := EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hU.subset hfv) hf
    rw [eLpNorm_congr_ae (he.sub hg.1)]
    exact hL.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hcomp))

end SurfaceEnergies
