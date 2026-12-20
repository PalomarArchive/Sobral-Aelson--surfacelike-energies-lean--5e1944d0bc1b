/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

/- Adapted from ASU at 93fbea6d. Use the test Poincaré bound directly in any dimension. -/

public import ASU.Frozen.Replacement
import ASU.Analysis.ShiftedGap
import ASU.Analysis.ZeroLinear
import ASU.Analysis.ZeroPoincare

/-! # Almost-everywhere uniqueness of shifted replacements -/

open MeasureTheory
open scoped ENNReal

namespace ASU

variable {n : ℕ} {p : ℝ} {q : E n} {U : Set (E n)}
  {ψ h k : E n → ℝ} {P H K : E n → E n}

/-- The two energy comparisons identify the gradients. Poincaré then identifies
the functions using their common Sobolev boundary data. -/
public theorem replacement.unique_ae_of_poincare (hr : replacement p q U ψ P h H)
    (hs : replacement p q U ψ P k K) {C : NNReal}
    (hC : ∀ φ : E n → ℝ, test U φ →
      eLpNorm φ (ENNReal.ofReal p) (volume.restrict U) ≤
        (C : ℝ≥0∞) * eLpNorm (gradient φ) (ENNReal.ofReal p) (volume.restrict U)) (hμ : volume U < ⊤) :
    h =ᵐ[volume.restrict U] k ∧ H =ᵐ[volume.restrict U] K := by
  have hd : wp_zero p U (h - k) (H - K) := by
    simpa only [sub_sub_sub_cancel_right] using hr.2.1.sub hs.2.1
  have hd' : wp_zero p U (k - h) (K - H) := by
    simpa only [sub_sub_sub_cancel_right] using hs.2.1.sub hr.2.1
  have hr' : replacement p q U k K h H := ⟨hr.1, hd, hr.2.2⟩
  have hs' : replacement p q U h H k K := ⟨hs.1, hd', hs.2.2⟩
  have hc : 0 < (2 : ℝ) ^ (1 - p) := Real.rpow_pos_of_pos zero_lt_two _
  have hle : (∫ x in U, (‖H x + q‖ ^ p - ‖K x + q‖ ^ p)) ≤ 0 := by
    rw [← neg_nonneg, ← integral_neg]
    simp only [neg_sub]
    exact (mul_nonneg hc.le
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans
        (hr'.shifted_gap hμ.ne hs.1)
  have hz : (∫ x in U, ‖H x - K x‖ ^ p) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right ((hs'.shifted_gap hμ.ne hr.1).trans hle) hc)
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hp := zero_lt_two.trans_le hr.1.1
  have hp' := (ENNReal.ofReal_pos.mpr hp).ne'
  have hG : eLpNorm (H - K) (ENNReal.ofReal p) (volume.restrict U) = 0 := by
    rw [hd.1.2.2.2.1.eLpNorm_eq_integral_rpow_norm hp' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, Pi.sub_def, hz, Real.zero_rpow (inv_pos.mpr hp).ne',
      ENNReal.ofReal_zero]
  have hu := hd.poincare_of_test hC
  rw [hG, mul_zero] at hu
  rw [← sub_ae_eq_zero h k, ← sub_ae_eq_zero H K, ← eLpNorm_eq_zero_iff hp',
    ← eLpNorm_eq_zero_iff hp']
  exact ⟨le_antisymm hu bot_le, hG⟩

end ASU
