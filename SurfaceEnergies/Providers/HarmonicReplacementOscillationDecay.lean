module

public import SurfaceEnergies.Frozen.IsReplacementIffEqHarmonicReplacement
public import SurfaceEnergies.Frozen.OscillationDecay

/-! # The unique harmonic replacement on balls -/

open MeasureTheory Metric
namespace SurfaceEnergies.Providers

/-- Lemma 2.2, evaluated at the harmonic replacement operator. -/
public theorem harmonicReplacement_oscillation_decay :
    ∀ (n : ℕ+) (β : ℝ), 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ) (hR : 0 < R) (ψ : H1 (ball (0 : Point n) R)),
        let h := harmonicReplacement 0 R hR ψ
        ∀ r : ℝ, 0 < r → r ≤ R →
          let B := fun s : ℝ => ball (0 : Point n) s
          let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, ψ.val.2 x)
          let osc := fun s => ∫ x in B s, ‖ψ.val.2 x - avg s‖ ^ 2
          osc r ≤ C * (r / R) ^ ((n : ℝ) + 2 * β) * osc R +
            C * (∫ x in B R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) := by
  intro n β hβ hβ₁
  obtain ⟨C, hC, hd⟩ := oscillation_decay n β hβ hβ₁
  refine ⟨C, hC, ?_⟩
  intro R hR ψ
  obtain ⟨h, hk, he⟩ := hd R hR ψ
  have eq := (is_replacement_iff_eq_harmonicReplacement n 0 R hR ψ h).mp ((hk h).mpr rfl)
  subst h
  exact he

end SurfaceEnergies.Providers
