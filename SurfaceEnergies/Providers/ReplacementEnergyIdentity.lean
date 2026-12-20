module

public import SurfaceEnergies.Frozen.ExistsUniqueReplacement
import SurfaceEnergies.Analysis.ReplacementEnergy

/-! # Dirichlet orthogonality for the unique solution -/

open MeasureTheory Metric
namespace SurfaceEnergies.Providers

/-- Dirichlet orthogonality for the unique solution. -/
public theorem replacement_energy_identity :
    ∀ (n : ℕ+) (R : ℝ), 0 < R → ∀ ψ : H1 (ball (0 : Point n) R),
      ∃ h : H1 (ball (0 : Point n) R), (∀ k, is_replacement ψ k ↔ k = h) ∧
        (∫ x in ball (0 : Point n) R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) =
          ∫ x in ball (0 : Point n) R, (‖ψ.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) := by
  intro n R hR ψ
  obtain ⟨h, hh, hu⟩ := existsUnique_replacement n 0 R hR ψ
  exact ⟨h, fun k => ⟨hu k, fun e => e.symm ▸ hh⟩, hh.energy_identity measure_ball_lt_top.ne⟩

end SurfaceEnergies.Providers
