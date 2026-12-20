module

public import SurfaceEnergies.Supporting.WeightModulus
public import SurfaceEnergies.Analysis.ModulusWeight
import SurfaceEnergies.Analysis.MeanPoints
import Mathlib.Tactic.Ring

/-! # Theorem 3.1. Universal regularity -/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies.Providers

/-- Convert the weighted estimate to the printed integral modulus.
The conversion changes only the multiplicative constant. -/
public theorem universal_regularity :
    ∀ (n : ℕ+) (p : ℝ), 0 < p → p < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ → ℝ, admissible_at σ p →
        let B := ball (0 : Point n) 1
        let I := ball (0 : Point n) (3/4)
        let D := ball (0 : Point n) (1/4)
        ∀ (u : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
            ∃ L : ℝ, 0 ≤ L ∧ eLpNorm G 2 (volume.restrict I) = ENNReal.ofReal L ∧
              ∀ x ∈ D, ∀ y ∈ D,
                (x = y ∧ |f x - f y| ≤ 0) ∨
                (x ≠ y ∧ ∃ m, has_modulus σ p (dist x y) m ∧
                  |f x - f y| ≤ C * (1 + L) * m) := by
  intro n p hp hp₂
  obtain ⟨A, hA, hA'⟩ := weight_modulus n p hp hp₂
  obtain ⟨C, hC, hc⟩ := exists_weight_modulus_comparison p hp hp₂
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  intro σ hσ B I D u G hu hm
  obtain ⟨w, hw, h⟩ := hA' σ hσ
  obtain ⟨f, hf, hf', L, hL, hn, hest⟩ := h u G hu hm
  refine ⟨f, hf, hf', L, hL, hn, ?_⟩
  intro x hx y hy
  rcases hest x hx y hy with he | ⟨hne, _, _, hxy⟩
  · exact Or.inl he
  have hr : dist x y ∈ Ioc (0 : ℝ) 1 :=
    ⟨dist_pos.mpr hne, (dist_quarter_lt hx hy).le.trans (by norm_num)⟩
  obtain ⟨m, ⟨hm', _, hbound⟩, _⟩ := hc n σ hσ w hw _ hr
  refine Or.inr ⟨hne, m, hm', hxy.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ A * (1 + L))).trans_eq ?_
  ring

end SurfaceEnergies.Providers
