module

public import SurfaceEnergies.Frozen.UniversalRegularity
import SurfaceEnergies.Analysis.Modulus

/-! # The original estimate when the unit-ball norm is finite -/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies

/-- Restriction gives the manuscript's unit-ball form with the very same constant.
The equality with the extended norm includes the case M = 0. -/
public theorem universal_regularity_of_memLp (n : ℕ+) (p : ℝ) (hp : 0 < p) (hp₂ : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ → ℝ, admissible_at σ p →
      let B := ball (0 : Point n) 1
      let D := ball (0 : Point n) (1/4)
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
        MemLp G 2 (volume.restrict B) →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
          ∃ M : ℝ, 0 ≤ M ∧ eLpNorm G 2 (volume.restrict B) = ENNReal.ofReal M ∧
            ∀ x ∈ D, ∀ y ∈ D,
              (x = y ∧ |f x - f y| ≤ 0) ∨
              (x ≠ y ∧ ∃ m, has_modulus σ p (dist x y) m ∧
                |f x - f y| ≤ C * (1 + M) * m) := by
  obtain ⟨C, hC, h⟩ := universal_regularity n p hp hp₂
  refine ⟨C, hC, ?_⟩
  intro σ hσ B D u G hu hm hG
  obtain ⟨f, hf, hrep, L, _, hn, hmod⟩ := h σ hσ u G hu hm
  let M := (eLpNorm G 2 (volume.restrict B)).toReal
  have hM : eLpNorm G 2 (volume.restrict B) = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hG.eLpNorm_ne_top).symm
  have hle : L ≤ M := by
    have hsub : ball (0 : Point n) (3/4) ⊆ B := ball_subset_ball (by norm_num)
    have hbound := eLpNorm_mono_measure (p := 2) G (Measure.restrict_mono_set volume hsub)
    rw [hn, hM] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hbound
  refine ⟨f, hf, hrep, M, ENNReal.toReal_nonneg, hM, ?_⟩
  intro x hx y hy
  rcases hmod x hx y hy with he | ⟨hne, m, hm', hest⟩
  · exact Or.inl he
  exact Or.inr ⟨hne, m, hm', hest.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hC.le) hm'.nonneg)⟩

end SurfaceEnergies
