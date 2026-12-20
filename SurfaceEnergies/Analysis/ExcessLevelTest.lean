module

public import SurfaceEnergies.Analysis.ExcessCutoff
public import SurfaceEnergies.Analysis.LogVariation
import SurfaceEnergies.Analysis.Energy
import ASU.Analysis.ConstantFlux
import ASU.Analysis.SobolevLocality
import Mathlib.Tactic.Linarith

/-! # Testing harmonicity above the cutoff

A smooth test on U can be kept unchanged near all points of U above
level 1 + δ, while moving its support strictly into the harmonic region.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {Ω U : Set (Point n)} {u φ : Point n → ℝ} {G : Point n → Point n}

/-- Keep the original test locally unchanged beyond the gap δ. -/
public theorem exists_superlevel_test (hΩ : IsOpen Ω)
    (hU : ASU.interior_region U Ω) (hc : ContinuousOn u Ω)
    (hφ : is_test U φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ, ASU.test (U ∩ {x | 1 < u x}) ψ ∧
      ∀ x ∈ U, 1 + δ < u x → ψ =ᶠ[𝓝 x] φ := by
  let K := closure U \ (Ω ∩ u ⁻¹' Iio (1 + δ))
  have hK : IsCompact K :=
    hU.2.1.diff (hc.isOpen_inter_preimage hΩ isOpen_Iio)
  have hs : K ⊆ Ω ∩ u ⁻¹' Ioi 1 := by
    intro x hx
    have hxΩ := hU.2.2 hx.1
    refine ⟨hxΩ, ?_⟩
    exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (not_lt.mp fun h => hx.2 ⟨hxΩ, h⟩)
  obtain ⟨χ, hχ, he⟩ := exists_inner_cutoff hK (hc.isOpen_inter_preimage hΩ isOpen_Ioi) hs
  refine ⟨χ * φ, ⟨hχ.1.mul hφ.1, hχ.2.1.mul_right, ?_⟩, ?_⟩
  · intro x hx
    exact ⟨hφ.2.2 (tsupport_mul_subset_right hx), (hχ.2.2 (tsupport_mul_subset_left hx)).2⟩
  intro x hx hu
  have hxK : x ∈ K := ⟨subset_closure hx, fun h => hu.not_ge (le_of_lt h.2)⟩
  filter_upwards [he x hxK] with y hy
  rw [Pi.mul_apply, hy, one_mul]

/-- The above-one variational identity extends to weak zero-trace tests
on the superlevel region inside an arbitrary inner open set. -/
public theorem local_minimizer.above_one_test_zero
    (h : local_minimizer logPotential Ω u G) (hc : ContinuousOn u Ω)
    (hU : ASU.interior_region U Ω) {w : Point n → ℝ} {W : Point n → Point n}
    (hz : ASU.wp_zero 2 (U ∩ {x | 1 < u x}) w W) :
    let V := U ∩ {x | 1 < u x}
    IntegrableOn (fun x => ⟪G x, W x⟫) V ∧ (∫ x in V, ⟪G x, W x⟫) = 0 := by
  intro V
  have ho : IsOpen V := (hc.mono hU.subset).isOpen_inter_preimage hU.1 isOpen_Ioi
  have hw := (h.1.2.2 _ hU).restrict ho (show V ⊆ U from inter_subset_left)
  have he := (h.restrict hU.1 hU.subset).above_one_first_variation (hc.mono hU.subset)
  have hμ : volume V ≠ ⊤ := ((measure_mono
    (show V ⊆ closure U from inter_subset_left.trans subset_closure)).trans_lt
      hU.2.1.measure_lt_top).ne
  have hp : ∀ ψ, ASU.test V ψ →
      (∫ x in V, ‖G x + (0 : Point n)‖ ^ ((2 : ℝ) - 2) * ⟪G x + 0, gradient ψ x⟫) = 0 := by
    intro ψ hψ
    simp only [add_zero, sub_self, Real.rpow_zero, one_mul]
    exact he ψ hψ
  simpa only [add_zero, sub_self, Real.rpow_zero, one_mul] using hw.test_zero hp hμ hz

end SurfaceEnergies
