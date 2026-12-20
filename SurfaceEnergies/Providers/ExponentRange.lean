module

public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasWeight
public import SurfaceEnergies.Frozen.IsReplacement
import SurfaceEnergies.Analysis.BarrierTrace
import SurfaceEnergies.Analysis.ReplacementCompetitor
import SurfaceEnergies.Analysis.WeightMonotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The admissible range for the power barrier -/

open Set Metric MeasureTheory
namespace SurfaceEnergies.Providers

/-- Remark 3.2. The weight and the competitor have different data requirements. -/
public theorem exponent_range :
    ∀ (n : ℕ+) (p : ℝ), 0 < p →
      IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioo 0 1) ∧
      (p < 2 →
        (∀ σ : ℝ → ℝ, admissible_at σ p →
          ∃ w : ↥(Ioo (0 : ℝ) 1) → ℝ, (∀ s : ↥(Ioo (0 : ℝ) 1), has_weight n σ p s.val (w s)) ∧ Antitone w) ∧
        (∀ R : ℝ, 0 < R →
          let B := ball (0 : Point n) R
          let ψ := fun x : Point n => (R - ‖x‖) ^ min (1 / p) 1
          zero_trace B ψ ∧
          ∀ u : H1 B, ∃ h v : H1 B, (∀ k, is_replacement u k ↔ k = h) ∧
            (∀ᵐ x ∂volume.restrict B, v.val.1 x = h.val.1 x + ψ x) ∧
            zero_trace B (fun x => v.val.1 x - u.val.1 x))) := by
  intro n p hp
  refine ⟨?_, fun hp₂ => ⟨fun _ h => h.exists_antitone_weight n, ?_⟩⟩
  · exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith only [hp])
  intro R hR B ψ
  have hα : 1 / 2 < min (1 / p) 1 :=
    lt_min (one_div_lt_one_div_of_lt hp hp₂) (by norm_num)
  have ht : zero_trace B ψ := zero_trace_barrier hR hα (min_le_right _ _)
  exact ⟨ht, exists_replacement_competitor hR ht⟩

end SurfaceEnergies.Providers
