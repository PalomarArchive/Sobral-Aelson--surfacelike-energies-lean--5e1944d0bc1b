module

public import SurfaceEnergies.Frozen.IsReplacementIffEqHarmonicReplacement
public import SurfaceEnergies.Frozen.ReplacementEnergyIdentity

/-! # The unique harmonic replacement on balls -/

open MeasureTheory Metric
namespace SurfaceEnergies.Providers

/-- Lemma 2.1, evaluated at the harmonic replacement operator. -/
public theorem harmonicReplacement_energy_identity :
    ∀ (n : ℕ+) (R : ℝ) (hR : 0 < R) (ψ : H1 (ball (0 : Point n) R)),
      let h := harmonicReplacement 0 R hR ψ
      (∫ x in ball (0 : Point n) R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) =
        ∫ x in ball (0 : Point n) R, (‖ψ.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) := by
  intro n R hR ψ
  obtain ⟨h, hk, he⟩ := replacement_energy_identity n R hR ψ
  have eq := (is_replacement_iff_eq_harmonicReplacement n 0 R hR ψ h).mp ((hk h).mpr rfl)
  subst h
  exact he

end SurfaceEnergies.Providers
