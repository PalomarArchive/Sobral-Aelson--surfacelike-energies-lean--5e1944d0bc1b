module

public import SurfaceEnergies.Analysis.TangentBalls
import SurfaceEnergies.Analysis.GradientMeans
import SurfaceEnergies.Analysis.OscillationIteration

/-! # Gradient estimates in the proof of Theorem 3.1 -/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies.Providers

/-- Equations (3.5)–(3.8), with tangent balls allowed in (3.5). -/
public theorem gradient_estimates :
    ∀ n : ℕ+, ∃ A : ℝ, 0 < A ∧ ∀ p : ℝ, 0 < p → p < 2 →
      ∃ C K : ℝ, 1 ≤ C ∧ 0 < K ∧
        ∀ σ : ℝ → ℝ, admissible_at σ p →
          let B := fun (x : Point n) (s : ℝ) => ball x s
          let D := B 0 1
          let α := min (1 / p) 1
          ∃ wt : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (wt s)) ∧
            (let g := fun t : ℝ => σ (t ^ α) * (1 - t) ^ ((n : ℕ) - 1)
             IntegrableOn g (Ioo 0 1) ∧ wt 1 = (∫ t in Ioo 0 1, g t) + 1) ∧
            ∀ (u : Point n → ℝ) (G : Point n → Point n),
              (∀ᵐ y ∂volume.restrict D, 0 ≤ u y) → local_minimizer σ D u G →
              let m := fun x s => (volume.real (B x s))⁻¹ • (∫ y in B x s, G y)
              let Φ := fun x s => ∫ y in B x s, ‖G y - m x s‖ ^ 2
              (∀ x ∈ B 0 (1/2), ∀ (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R),
                R ≤ 1 → B x R ⊆ D →
                extended_oscillation G x ⟨r, hr⟩ ≤ ENNReal.ofReal C *
                  (ENNReal.ofReal ((r / R) ^ ((n : ℕ) + 1)) * extended_oscillation G x ⟨R, lt_of_lt_of_le hr hrR⟩ +
                   ENNReal.ofReal (R ^ (n : ℕ) * wt R))) ∧
              (∀ x ∈ B 0 (1/2), ∀ M : ℝ, 0 ≤ M →
                eLpNorm G 2 (volume.restrict (B x (1/2))) ≤ ENNReal.ofReal M →
                let H := Real.sqrt ((volume.real D)⁻¹ * K * (M ^ 2 + 1))
                (∀ r ∈ Ioc (0 : ℝ) (1/2),
                  Φ x r ≤ K * (M ^ 2 + 1) * r ^ (n : ℕ) * wt r) ∧
                (x ∈ B 0 (1/4) → ∀ s ∈ Ioc (0 : ℝ) (1/2),
                  Real.sqrt ((volume.real (B x s))⁻¹ * Φ x s) ≤ H * Real.sqrt (wt s) ∧
                  (∃ N : ℕ, 2 ^ N * s ∈ Icc (1/4 : ℝ) (1/2)) ∧
                  ∀ N : ℕ, 2 ^ N * s ∈ Icc (1/4 : ℝ) (1/2) →
                    ‖m x s‖ ≤ A * (M +
                      H * ∑ j ∈ Finset.range N, Real.sqrt (wt (2 ^ j * s))))) := by
  intro n
  obtain ⟨A, hA, hmeans⟩ := exists_gradient_means n
  refine ⟨A, hA, ?_⟩
  intro p hp hp₂
  obtain ⟨C, hC, hdec⟩ := exists_contained_oscillation_estimate n p hp hp₂
  obtain ⟨K, hK, hit⟩ := exists_oscillation_iteration n C hC
  refine ⟨C, K, hC, hK, ?_⟩
  intro σ hσ B D α
  obtain ⟨w, hw, hw₁, hanti, formula, hlocal⟩ := hdec σ hσ
  refine ⟨w, hw, ?_, ?_⟩
  · simpa only [Real.one_rpow, one_mul] using formula 1 ⟨zero_lt_one, le_rfl⟩
  intro u G hu hm m Φ
  have h := hlocal D u G hu hm
  refine ⟨fun x _ => h x, ?_⟩
  intro x hx M hM hbound H
  have hsub : ball x (1/2) ⊆ D := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt
      ((add_lt_add (mem_ball.mp hy) (mem_ball.mp hx)).trans_le (by norm_num)))
  have hG : MemLp G 2 (volume.restrict (B x (1/2))) :=
    memLp_iff.mpr (hbound.trans_lt ENNReal.ofReal_lt_top)
  have hreal (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (1/2)) :
      extended_oscillation G x ⟨s, hs.1⟩ = ENNReal.ofReal (Φ x s) :=
    extended_oscillation_eq hs.1
      (hG.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hs.2)))
  have hΦ (s : ℝ) (_ : s ∈ Ioc (0 : ℝ) (1/2)) : 0 ≤ Φ x s :=
    integral_nonneg fun _ => sq_nonneg _
  have hw' (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (1/2)) :=
    hw₁ s ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hest : ∀ r ∈ Ioc (0 : ℝ) (1/2),
      Φ x r ≤ K * (M ^ 2 + 1) * r ^ n.val * w r := by
    refine hit (Φ x) w M hw' (hanti.mono (Ioc_subset_Ioc_right (by norm_num)))
      hΦ ?_ ?_
    · apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp
      rw [← hreal _ ⟨one_half_pos, le_rfl⟩, ENNReal.ofReal_pow hM]
      exact (extended_oscillation_le G x one_half_pos).trans (pow_le_pow_left₀ bot_le hbound _)
    · intro r R hr hrR hR
      have hpR := hr.trans_le hrR
      have ht := h x r R hr hrR (hR.trans (by norm_num)) ((ball_subset_ball hR).trans hsub)
      have hC₀ := zero_lt_one.trans_le hC
      have hw₀ := zero_lt_one.trans_le (hw' R ⟨hpR, hR⟩)
      have hΦ₀ := hΦ R ⟨hpR, hR⟩
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ← hreal r ⟨hr, hrR.trans hR⟩,
        ← hreal R ⟨hpR, hR⟩]
      exact ht
  exact ⟨hest, fun _ => hmeans G x M K w hM hK hbound hw' hanti hest⟩

end SurfaceEnergies.Providers
