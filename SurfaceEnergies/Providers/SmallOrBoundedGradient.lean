module

public import SurfaceEnergies.Supporting.ScaledComparison

import Mathlib.Tactic.NormNum

/-! # Lemma 5.1. The smallness or bounded gradient alternative -/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies.Providers

public theorem small_or_bounded_gradient :
    ∀ n : ℕ+, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a → r ^ 2 / a ^ 2 * Real.log (Real.exp 1 / r) ≤ ε →
        let B := ball (0 : Point n) 1
        let D := ball (0 : Point n) (1/8)
        ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) B v G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] v) ∧ ASU.representative D v f ∧
            ((∀ x ∈ D, f x ≤ 1/8) ∨ eLpNorm G ⊤ (volume.restrict D) ≤ ENNReal.ofReal C) := by
  intro n
  obtain ⟨ε,C,c,hε,_,hC,_,h⟩ := scaled_comparison n
  refine ⟨ε,C,hε,hC,?_⟩
  intro r a hr hr' ha hq B D v G hv hm
  obtain ⟨_, _, _, _, _, _, _, f, _, hf, hf', _, _, _, _, hpos⟩ :=
    h r a hr hr' ha hq v G hv hm
  have hs : D ⊆ ball (0 : Point n) (1/3) := ball_subset_ball (by norm_num)
  refine ⟨f, hf, ⟨ae_restrict_of_ae_restrict_of_subset hs hf'.1, hf'.2.mono hs⟩, ?_⟩
  by_cases ht : ∃ x ∈ D, 1/8 < f x
  · exact Or.inr (hpos ht).2.2.2.2.2.2
  · exact Or.inl fun x hx => le_of_not_gt fun hgt => ht ⟨x,hx,hgt⟩

end SurfaceEnergies.Providers
