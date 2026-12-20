module

public import SurfaceEnergies.Frozen.HarmonicReplacement
public import SurfaceEnergies.Frozen.ExistsUniqueReplacement

/-! # The unique harmonic replacement on balls -/

open MeasureTheory Metric
namespace SurfaceEnergies.Providers

/-- §2. Full Dirichlet characterization, including uniqueness. -/
public theorem is_replacement_iff_eq_harmonicReplacement :
    ∀ (n : ℕ+) (z : Point n) (R : ℝ) (hR : 0 < R) (u h : H1 (ball z R)),
      is_replacement u h ↔ h = harmonicReplacement z R hR u := by
  intro n z R hR u h
  have hu := existsUnique_replacement n z R hR u
  have hh : is_replacement u (harmonicReplacement z R hR u) :=
    Classical.choose_spec hu.exists
  exact ⟨fun hk => hu.unique hk hh, fun e => e.symm ▸ hh⟩

end SurfaceEnergies.Providers
