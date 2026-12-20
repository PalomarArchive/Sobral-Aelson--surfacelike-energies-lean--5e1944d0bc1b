module

public import SurfaceEnergies.Frozen.ExistsUniqueReplacement
import SurfaceEnergies.Analysis.ReplacementDecay

/-! # Decay with one common replacement at all subradii -/

open MeasureTheory Metric
namespace SurfaceEnergies.Providers

/-- Decay with one common replacement at all subradii. -/
public theorem oscillation_decay :
    ∀ (n : ℕ+) (β : ℝ), 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 0 < R → ∀ ψ : H1 (ball (0 : Point n) R),
        ∃ h : H1 (ball (0 : Point n) R), (∀ k, is_replacement ψ k ↔ k = h) ∧
          ∀ r : ℝ, 0 < r → r ≤ R →
            let B := fun s : ℝ => ball (0 : Point n) s
            let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, ψ.val.2 x)
            let osc := fun s => ∫ x in B s, ‖ψ.val.2 x - avg s‖ ^ 2
            osc r ≤ C * (r / R) ^ ((n : ℝ) + 2 * β) * osc R +
              C * (∫ x in B R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) := by
  intro n β hβ hβ₁
  obtain ⟨C, hC, hdec⟩ := exists_oscillation_decay_of_is_replacement n β hβ hβ₁
  refine ⟨C, hC, ?_⟩
  intro R hR ψ
  obtain ⟨h, hh, hu⟩ := existsUnique_replacement n 0 R hR ψ
  exact ⟨h, fun k => ⟨hu k, fun e => e.symm ▸ hh⟩, hdec R hR ψ h hh⟩

end SurfaceEnergies.Providers
