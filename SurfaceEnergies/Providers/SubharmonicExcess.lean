module

public import SurfaceEnergies.Analysis.ExcessLimit
import SurfaceEnergies.Analysis.InteriorHolder
import SurfaceEnergies.Analysis.Energy
import SurfaceEnergies.Supporting.LogMoment

/-! # Distributional subharmonicity for arbitrary Sobolev representatives -/

open MeasureTheory Set Metric Filter
namespace SurfaceEnergies.Providers

/-- Apply the superlevel argument to the continuous representative and
transport the pairing back by almost-everywhere equality. -/
public theorem subharmonic_excess :
    ∀ n : ℕ+, let B := ball (0 : Point n) 1
               ∀ (u : Point n → ℝ) (G : Point n → Point n),
                 (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) →
                 local_minimizer logPotential B u G →
                 ∀ φ, is_test B φ → (∀ x ∈ B, 0 ≤ φ x) →
                   0 ≤ ∫ x in B, max (u x - 1) 0 *
                     (∑ i : Fin n, gradient (fun t => gradient φ t i) x i) := by
  intro n B u G hu hm φ ht hp
  obtain ⟨f, hf⟩ := hm.representative ((log_moment 1 zero_lt_one).2 one_lt_two) hu
  have h := (hm.of_representative hf).excess_subharmonic hf.2 ht hp
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [hf.1] with x hx
  rw [hx]

end SurfaceEnergies.Providers
