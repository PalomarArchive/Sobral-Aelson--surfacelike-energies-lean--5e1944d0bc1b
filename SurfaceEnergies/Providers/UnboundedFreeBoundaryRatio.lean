module

public import SurfaceEnergies.Analysis.LogPhase
public import SurfaceEnergies.Frozen.SmoothDomain
public import ASU.Frozen.FreeBoundary
import SurfaceEnergies.Supporting.PhaseAndContactRay
import SurfaceEnergies.Analysis.ContactRatio

/-! # Unbounded positive-phase distance ratios -/

open MeasureTheory Metric
namespace SurfaceEnergies.Providers

/-- The fixed amplitude on a contact ray gives arbitrarily large ratios near its boundary point. -/
public theorem unbounded_free_boundary_ratio :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      ¬ (u =ᵐ[volume.restrict Ω] 0) →
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) →
      local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let F := ASU.free_boundary Ω f
          ∀ x₀ ∈ F, ∀ ρ : ℝ, 0 < ρ → ∀ L : ℝ, 0 < L →
            ∃ x ∈ ball x₀ ρ ∩ Ω, x ≠ x₀ ∧ 0 < f x ∧
              0 < infDist x F ∧ L * infDist x F < f x := by
  intro n Ω hΩ u G _ hu hm
  obtain ⟨f, hf, _, _, _, hray⟩ := SurfaceEnergies.phase_and_contact_ray n Ω hΩ u G hu hm
  exact ⟨f, hf, unbounded_ratio_of_contact_ray hΩ.1 hf.2 hray⟩

end SurfaceEnergies.Providers
