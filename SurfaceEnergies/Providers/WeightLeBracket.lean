module

public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasWeight
import SurfaceEnergies.Analysis.Weight

/-! # Comparison of the oscillation weight with the truncated moment -/

open MeasureTheory Set
namespace SurfaceEnergies.Providers

/-- Equation (3.4) on the defining interval of the weight. -/
public theorem weight_le_bracket :
    ∀ (n : ℕ+) (p : ℝ) (σ : ℝ → ℝ), admissible_at σ p →
      ∀ s ∈ Ioo (0 : ℝ) 1,
        let α := min (1 / p) 1
        ∃ w b : ℝ, has_weight n σ p s w ∧ has_bracket σ p (s ^ α) b ∧
          w ≤ (1 / α) * s⁻¹ * b + s ^ (2 * α - 2) := by
  intro n p σ h s hs α
  obtain ⟨b, hb, hi, hle⟩ := h.weight_integral_le n (s := s) ⟨hs.1, hs.2.le⟩
  exact ⟨_, b, ⟨h.1, hs.1, hs.2, hi, rfl⟩, hb, add_le_add_left hle _⟩

end SurfaceEnergies.Providers
