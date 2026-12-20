module

public import SurfaceEnergies.Supporting.UnboundedFreeBoundaryRatio

/-! # Theorem 5.1. Failure of linear growth at the free boundary -/

open MeasureTheory Metric
namespace SurfaceEnergies.Providers

/-- Specialize the local ratio conclusion to the manuscript radius. -/
public theorem no_linear_growth :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      ¬ (u =ᵐ[volume.restrict Ω] 0) →
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) →
      local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let F := ASU.free_boundary Ω f
          ∀ x₀ ∈ F, ¬ ∃ L : ℝ, 0 < L ∧
            ∀ x ∈ ball x₀ (1/2) ∩ Ω, f x ≤ L * infDist x F := by
  intro n Ω hΩ u G hne hu hm
  obtain ⟨f, hf, hratio⟩ := unbounded_free_boundary_ratio n Ω hΩ u G hne hu hm
  refine ⟨f, hf, ?_⟩
  rintro F z hz ⟨L, hL, hb⟩
  obtain ⟨x, hx, _, _, _, hgt⟩ := hratio z hz _ one_half_pos L hL
  exact hgt.not_ge (hb x hx)

end SurfaceEnergies.Providers
