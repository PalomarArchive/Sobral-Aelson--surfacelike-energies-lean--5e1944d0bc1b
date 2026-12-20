module

public import SurfaceEnergies.Frozen.ReplacementEnergyIdentity
public import SurfaceEnergies.Frozen.OscillationDecay
import SurfaceEnergies.Examples.Affine

/-! # One witness for both replacement estimates on an interval -/

open MeasureTheory Metric Filter
namespace SurfaceEnergies.Examples

/-- Specialize both estimates to the first coordinate at β = 3/4.
The two existential conclusions identify the same Sobolev class. -/
public theorem joint_replacement_dim_one :
    let B := fun r : ℝ => ball (0 : Point 1) r
    ∃ C : ℝ, 0 < C ∧ ∃ u h : H1 (B 1),
      (∀ᵐ x ∂volume.restrict (B 1), u.val.1 x = x.ofLp 0 ∧ ‖u.val.2 x‖ = 1) ∧
      is_replacement u h ∧
      let err := ∫ x in B 1, ‖u.val.2 x - h.val.2 x‖ ^ 2
      let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, u.val.2 x)
      let osc := fun s => ∫ x in B s, ‖u.val.2 x - avg s‖ ^ 2
      err = (∫ x in B 1, (‖u.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2)) ∧
        ∀ r : ℝ, 0 < r → r ≤ 1 → osc r ≤ C * r ^ (5 / 2 : ℝ) * osc 1 + C * err := by
  obtain ⟨C, hC, hd⟩ := oscillation_decay 1 (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨u, hu, _⟩ := affine_dirichlet_dim_one 0 1 zero_lt_one
  obtain ⟨h, hh, he⟩ := replacement_energy_identity 1 1 zero_lt_one u
  obtain ⟨k, hk, hdec⟩ := hd 1 zero_lt_one u
  have eq := (hh k).mp ((hk k).mpr rfl)
  subst k
  refine ⟨C, hC, u, h, hu, (hh h).mpr rfl, he, ?_⟩
  intro r hr hr₁
  have hx : ((↑(1 : ℕ+) : ℝ) + 2 * (3 / 4)) = 5 / 2 := by norm_num
  simpa only [div_one, hx] using hdec r hr hr₁

end SurfaceEnergies.Examples
