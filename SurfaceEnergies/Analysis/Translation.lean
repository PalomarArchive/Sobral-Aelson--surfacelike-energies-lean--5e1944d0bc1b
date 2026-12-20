module

public import SurfaceEnergies.Frozen.LocalMinimizer
import ASU.Analysis.ScaleMeasure
import ASU.Analysis.ScalePull
import ASU.Analysis.ScaleTrace
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Translation of the local comparison problem

At unit scale the ASU pullback preserves both weak gradients and zero traces.
Translation preserves the two masses of the signed energy separately.
-/

open MeasureTheory Set
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {Ω U : Set (Point n)} {σ : ℝ → ℝ}
  {u : Point n → ℝ} {G : Point n → Point n}

/-- Translation preserves the graph of the signed energy, including at
infinite values of the energy of a competitor. -/
public theorem has_energy.translate_iff {J : EReal} (z : Point n) :
    has_energy σ (Set.image (fun y => z + y) U) u G J ↔
      has_energy σ U (fun y => u (z + y)) (fun y => G (z + y)) J := by
  have hT : MeasurableEmbedding (fun y : Point n => z + y) := by
    simpa only [one_smul] using ASU.measurableEmbedding_scale zero_lt_one z
  have hμ : volume.restrict (Set.image (fun y => z + y) U) =
      (volume.restrict U).map (fun y => z + y) := by
    simpa only [one_smul, one_pow, ENNReal.ofReal_one] using
      ASU.volume_restrict_image_scale zero_lt_one z U
  unfold has_energy
  dsimp only
  rw [hμ, hT.aemeasurable_map_iff, hT.lintegral_map, hT.lintegral_map]
  rfl

private theorem translate_region (z : Point n)
    (hU : ASU.interior_region U ((fun y => z + y) ⁻¹' Ω)) :
    ASU.interior_region (Set.image (fun y => z + y) U) Ω := by
  let e := Homeomorph.addLeft z
  change ASU.interior_region (Set.image e U) Ω
  unfold ASU.interior_region
  rw [← e.image_closure]
  exact ⟨e.isOpenMap _ hU.1, hU.2.1.image e.continuous, image_subset_iff.mpr hU.2.2⟩

private theorem translate_wp (z : Point n)
    (hu : ASU.wp 2 (Set.image (fun y => z + y) U) u G) :
    ASU.wp 2 U (fun y => u (z + y)) (fun y => G (z + y)) := by
  simpa only [one_smul] using ASU.wp.scale_pull (z := z) (U := U) (u := u) (G := G)
    (p := 2) zero_lt_one (by simpa only [one_smul] using hu)

private theorem translate_wp_zero (z : Point n)
    (hu : ASU.wp_zero 2 (Set.image (fun y => z + y) U) u G) :
    ASU.wp_zero 2 U (fun y => u (z + y)) (fun y => G (z + y)) := by
  simpa only [one_smul, one_mul] using ASU.wp_zero.scale_pull (z := z) (U := U)
    (w := u) (G := G) (p := 2) zero_lt_one (by simpa only [one_smul] using hu) 1

/-- Translation preserves the same finite minimizing energy on each inner region.
Transport each competitor and its zero-trace difference by the inverse translation. -/
public theorem local_minimizer.translate (h : local_minimizer σ Ω u G) (z : Point n) :
    local_minimizer σ ((fun y => z + y) ⁻¹' Ω) (fun y => u (z + y))
      (fun y => G (z + y)) := by
  refine ⟨⟨h.1.1, h.1.2.1.preimage (Homeomorph.addLeft z).continuous, ?_⟩, ?_⟩
  · intro V hV
    exact translate_wp z (h.1.2.2 _ (translate_region z hV))
  intro V hV
  obtain ⟨J, hJ, hmin⟩ := h.2 _ (translate_region z hV)
  refine ⟨J, (has_energy.translate_iff z).mp hJ, ?_⟩
  intro v H hv ht
  have hinv : Set.image (fun y => -z + y) (Set.image (fun y => z + y) V) = V := by
    rw [image_add_left (a := z)]
    exact (add_left_surjective (-z)).image_preimage _
  have hv' := translate_wp (-z) (hinv.symm ▸ hv :
    ASU.wp 2 (Set.image (fun y => -z + y) (Set.image (fun y => z + y) V)) v H)
  have ht' : ASU.wp_zero 2 (Set.image (fun y => z + y) V)
      ((fun y => v (-z + y)) - u) ((fun y => H (-z + y)) - G) := by
    rw [← hinv] at ht
    simpa only [Pi.sub_apply, add_neg_cancel_left, Pi.sub_def] using translate_wp_zero (-z) ht
  obtain ⟨K, hK, he⟩ := hmin _ _ hv' ht'
  refine ⟨K, ?_, he⟩
  simpa only [neg_add_cancel_left] using (has_energy.translate_iff z).mp hK

/-- The nonnegativity premise travels on the translated open set. -/
public theorem ae_nonneg_translate (hu : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ u y) (z : Point n) :
    ∀ᵐ y ∂volume.restrict ((fun y => z + y) ⁻¹' Ω), 0 ≤ u (z + y) := by
  have he := ASU.ae_image_scale_iff zero_lt_one z ((fun y => z + y) ⁻¹' Ω)
    (fun y => 0 ≤ u y)
  simp only [one_smul, (add_left_surjective z).image_preimage] at he
  exact he.mp hu

end SurfaceEnergies
