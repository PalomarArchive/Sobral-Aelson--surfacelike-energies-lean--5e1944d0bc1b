module

public import SurfaceEnergies.Analysis.LogPhase
public import SurfaceEnergies.Frozen.SmoothDomain
public import ASU.Frozen.FreeBoundary
import SurfaceEnergies.Analysis.AnnularComparison
import SurfaceEnergies.Analysis.PoissonPotential
import SurfaceEnergies.Analysis.KernelMean
import SurfaceEnergies.Analysis.ClassicalLaplacian

/-! # The classical logarithmic phase and the quantitative contact ray -/

open MeasureTheory Metric Filter Set
open scoped Topology RealInnerProductSpace
namespace SurfaceEnergies.Providers

/-- The distributional equation first gives C¹, then C² by differentiating
the inverse of the strictly positive solution locally. -/
public theorem phase_and_contact_ray :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) → local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let P := {x | x ∈ Ω ∧ 0 < f x ∧ f x < 1}
          let F := ASU.free_boundary Ω f
          (∀ φ, is_test P φ →
            (∫ x in P, ⟪G x, gradient φ x⟫) = ∫ x in P, φ x / f x) ∧
          ContDiffOn ℝ 2 f P ∧
          (∀ x ∈ P, (∑ i : Fin n, gradient (fun t => gradient f t i) x i) = -(f x)⁻¹) ∧
          ∀ z ∈ F, ∃ r ∈ Ioo (0 : ℝ) (1/2), closedBall z r ⊆ Ω ∧
            (∀ x ∈ ball z r, f x < 1) ∧
            ∀ y ∈ ball z (r/4), 0 < f y →
              let τ := infDist y F
              0 < τ ∧ τ < r/4 ∧ ball y τ ⊆ P ∩ ball z (r/2) ∧
              ∃ b ∈ F, dist y b = τ ∧ ∃ a : ℝ, 0 < a ∧
                ∀ s ∈ Ioo (0 : ℝ) (τ / Real.exp 1),
                  let x := b + (s / τ) • (y - b)
                  x ∈ ball z (1/2) ∩ Ω ∧ infDist x F ≤ s ∧
                    a * s * Real.sqrt (Real.log (τ / s)) ≤ f x := by
  intro n Ω hΩ u G hu hm
  obtain ⟨f, hf, hn, hw, hd⟩ := hm.log_phase_equations hu
  refine ⟨f, hf, ?_⟩
  intro P F
  have ho : IsOpen P := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hN := hΩ.1.mem_nhds hx.1
    have hc := hf.2.continuousAt hN
    exact inter_mem hN (inter_mem (hc.eventually (lt_mem_nhds hx.2.1))
      (hc.eventually (gt_mem_nhds hx.2.2)))
  have hc : ContinuousOn f P := hf.2.mono (fun _ hx => hx.1)
  have hi : ContinuousOn (fun x => (f x)⁻¹) P := hc.inv₀ (fun _ hx => hx.2.1.ne')
  obtain ⟨η, ψ, hη, hψ, hsη, hsψ, hpos, _, hp, he⟩ := exists_radial_kernel_pair n
  have hC : ContDiffOn ℝ 2 f P := by
    refine poisson_interior_regularity ho hc (fun _ hx => hx.2.1)
      hη hψ hsη hsψ (kernel_mass_pos hη.continuous hsη hpos hp) ?_
    intro x R hR hx
    refine kernel_representation hη hψ hsη hsψ he hc hi ?_ hR hx
    intro φ hφ
    simpa only [div_eq_mul_inv] using hd φ hφ
  have hl : ∀ x ∈ P, (∑ i : Fin n, gradient (fun t => gradient f t i) x i) = -(f x)⁻¹ := by
    refine coordinate_laplacian_eq_of_distribution ho hC hi.neg ?_
    intro φ hφ
    rw [hd φ hφ, ← integral_neg]
    exact integral_congr_ae (.of_forall fun y => by
      simp only [div_eq_mul_inv, mul_neg, mul_comm])
  exact ⟨hw, hC, hl, contact_ray_of_classical hΩ.1 hf.2 hn hC hl⟩

end SurfaceEnergies.Providers
