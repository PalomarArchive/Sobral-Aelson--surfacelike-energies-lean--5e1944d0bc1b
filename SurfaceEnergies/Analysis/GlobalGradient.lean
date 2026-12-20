module

public import SurfaceEnergies.Supporting.GradientEstimates

/-! # Gradient estimates with a finite unit-ball norm -/

open MeasureTheory Metric Set
namespace SurfaceEnergies

/-- Equations (3.6)–(3.8) with the printed unit-ball norm. Its finiteness
is assumed only for this corollary. One value of M works at all centers. -/
public theorem gradient_estimates_of_memLp :
    ∀ n : ℕ+, ∃ A : ℝ, 0 < A ∧ ∀ p : ℝ, 0 < p → p < 2 →
      ∃ K : ℝ, 0 < K ∧
        ∀ σ : ℝ → ℝ, admissible_at σ p →
          let B := fun (x : Point n) (s : ℝ) => ball x s
          let D := B 0 1
          let α := min (1 / p) 1
          ∃ wt : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (wt s)) ∧
            (let g := fun t : ℝ => σ (t ^ α) * (1 - t) ^ ((n : ℕ) - 1)
             IntegrableOn g (Ioo 0 1) ∧ wt 1 = (∫ t in Ioo 0 1, g t) + 1) ∧
            ∀ (u : Point n → ℝ) (G : Point n → Point n),
              (∀ᵐ y ∂volume.restrict D, 0 ≤ u y) → local_minimizer σ D u G →
              MemLp G 2 (volume.restrict D) →
              let m := fun x s => (volume.real (B x s))⁻¹ • (∫ y in B x s, G y)
              let Φ := fun x s => ∫ y in B x s, ‖G y - m x s‖ ^ 2
              ∃ M : ℝ, 0 ≤ M ∧ eLpNorm G 2 (volume.restrict D) = ENNReal.ofReal M ∧
              ∀ x ∈ B 0 (1/2),
                let H := Real.sqrt ((volume.real D)⁻¹ * K * (M ^ 2 + 1))
                (∀ r ∈ Ioc (0 : ℝ) (1/2),
                  Φ x r ≤ K * (M ^ 2 + 1) * r ^ (n : ℕ) * wt r) ∧
                (x ∈ B 0 (1/4) → ∀ s ∈ Ioc (0 : ℝ) (1/2),
                  Real.sqrt ((volume.real (B x s))⁻¹ * Φ x s) ≤ H * Real.sqrt (wt s) ∧
                  (∃ N : ℕ, 2 ^ N * s ∈ Icc (1/4 : ℝ) (1/2)) ∧
                  ∀ N : ℕ, 2 ^ N * s ∈ Icc (1/4 : ℝ) (1/2) →
                    ‖m x s‖ ≤ A * (M +
                      H * ∑ j ∈ Finset.range N, Real.sqrt (wt (2 ^ j * s)))) := by
  intro n
  obtain ⟨A, hA, hgrad⟩ := gradient_estimates n
  refine ⟨A, hA, ?_⟩
  intro p hp hp₂
  obtain ⟨_, K, _, hK, hest⟩ := hgrad p hp hp₂
  refine ⟨K, hK, ?_⟩
  intro σ hσ B D α
  obtain ⟨w, hw, hw₁, hlocal⟩ := hest σ hσ
  refine ⟨w, hw, hw₁, ?_⟩
  intro u G hu hm hG m Φ
  have heq := (ENNReal.ofReal_toReal hG.eLpNorm_ne_top).symm
  refine ⟨_, ENNReal.toReal_nonneg, heq, ?_⟩
  intro x hx
  have hsub : B x (1/2) ⊆ D :=
    ball_subset_ball' ((add_le_add le_rfl (mem_ball.mp hx).le).trans_eq (add_halves 1))
  exact (hlocal u G hu hm).2 x hx _ ENNReal.toReal_nonneg
    ((eLpNorm_mono_measure G (Measure.restrict_mono_set volume hsub)).trans_eq heq)

end SurfaceEnergies
