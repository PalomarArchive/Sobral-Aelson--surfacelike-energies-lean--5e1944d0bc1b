module

public import SurfaceEnergies.Analysis.LogLaplacian
public import ASU.Frozen.Representative
import SurfaceEnergies.Analysis.InteriorHolder
import SurfaceEnergies.Analysis.Energy
import SurfaceEnergies.Supporting.LogMoment
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # One continuous version for both phase equations

Pointwise bounds use the open-set argument of ASU.Analysis.FreeBoundaryData
at 93fbea6d. The gradient in both equations is the original weak field. -/

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {Ω : Set (Point n)} {u f : Point n → ℝ} {G : Point n → Point n}

/-- Nonnegativity transfers from the a.e. datum to the whole open set. -/
public theorem representative_nonneg (hf : ASU.representative Ω u f) (ho : IsOpen Ω)
    (hu : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) : ∀ x ∈ Ω, 0 ≤ f x := by
  have he : (fun x => max 0 (f x)) =ᵐ[volume.restrict Ω] f := by
    filter_upwards [hf.1, hu] with x hx hx'
    exact max_eq_right (hx.symm ▸ hx')
  have heq := Measure.eqOn_open_of_ae_eq he ho ((continuousOn_const (c := (0 : ℝ))).sup hf.2) hf.2
  exact fun _ hx => (le_max_left _ _).trans_eq (heq hx)

/-- A constant a.e. upper bound on the datum holds pointwise on the open set. -/
public theorem representative_le {a : ℝ} (hf : ASU.representative Ω u f) (ho : IsOpen Ω)
    (hu : ∀ᵐ x ∂volume.restrict Ω, u x ≤ a) : ∀ x ∈ Ω, f x ≤ a := by
  have he : (fun x => min (f x) a) =ᵐ[volume.restrict Ω] f := by
    filter_upwards [hf.1, hu] with x hx hx'
    exact min_eq_left (hx.symm ▸ hx')
  have heq := Measure.eqOn_open_of_ae_eq he ho (hf.2.inf continuousOn_const) hf.2
  exact fun _ hx => (heq hx).symm.le.trans (min_le_right _ _)

/-- The same representative satisfies the Euler equation and the distributional
Laplacian identity on the open logarithmic phase. -/
public theorem local_minimizer.log_phase_equations (h : local_minimizer logPotential Ω u G)
    (hu : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) :
    ∃ f : Point n → ℝ, ASU.representative Ω u f ∧ (∀ x ∈ Ω, 0 ≤ f x) ∧
      let P := {x | x ∈ Ω ∧ 0 < f x ∧ f x < 1}
      (∀ φ, is_test P φ →
        (∫ x in P, ⟪G x, gradient φ x⟫) = ∫ x in P, φ x / f x) ∧
      (∀ φ, is_test P φ →
        (∫ x in P, f x * (∑ i : Fin n, gradient (fun t => gradient φ t i) x i)) =
          -(∫ x in P, φ x / f x)) := by
  obtain ⟨f, hf⟩ := h.representative ((log_moment 1 zero_lt_one).2 one_lt_two) hu
  have hm := h.of_representative hf
  exact ⟨f, hf, representative_nonneg hf h.1.2.1 hu, hm.log_first_variation hf.2,
    hm.log_laplacian hf.2⟩

end SurfaceEnergies
