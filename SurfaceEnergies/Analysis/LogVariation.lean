module

public import SurfaceEnergies.Analysis.SmoothPhaseVariation
public import SurfaceEnergies.Frozen.LogPotential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Equations on the two open phases of the logarithmic potential -/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
namespace SurfaceEnergies

variable {n : ℕ+} {Ω : Set (Point n)} {u : Point n → ℝ} {G : Point n → Point n}

private theorem logPotential_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt logPotential (-t⁻¹) t := by
  refine (Real.hasDerivAt_log ht.1.ne').neg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact (ite_eq_left (show 0 < x ∧ x < 1 from hx)).trans (Real.log_inv x)

private theorem logPotential_hasDerivAt_above {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) :
    HasDerivAt logPotential 0 t := by
  refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
  exact ite_eq_right (fun h => not_lt_of_ge (le_of_lt hx) h.2)

/-- First variation is taken strictly between the two cutoffs. -/
public theorem local_minimizer.log_first_variation (h : local_minimizer logPotential Ω u G)
    (hu : ContinuousOn u Ω) :
    let P := {x | x ∈ Ω ∧ 0 < u x ∧ u x < 1}
    ∀ φ, is_test P φ → (∫ x in P, ⟪G x, gradient φ x⟫) = ∫ x in P, φ x / u x := by
  intro P φ hφ
  have ho : IsOpen P := hu.isOpen_inter_preimage h.1.2.1 isOpen_Ioo
  have hm : MapsTo u P (Ioo 0 1) := fun _ hx => hx.2
  have hd : ContinuousOn (fun t : ℝ => -t⁻¹) (Ioo 0 1) :=
    (continuousOn_id.inv₀ fun _ ht => ht.1.ne').neg
  rw [h.first_variation ho inter_subset_left (hu.mono inter_subset_left)
    isOpen_Ioo hm hd (fun _ ht => logPotential_hasDerivAt ht) hφ]
  simp only [neg_mul, integral_neg, neg_neg]
  simp only [div_eq_mul_inv, mul_comm]

/-- The potential is locally constant above the upper cutoff. -/
public theorem local_minimizer.above_one_first_variation
    (h : local_minimizer logPotential Ω u G) (hu : ContinuousOn u Ω) :
    let P := {x | x ∈ Ω ∧ 1 < u x}
    ∀ φ, is_test P φ → (∫ x in P, ⟪G x, gradient φ x⟫) = 0 := by
  intro P φ hφ
  have ho : IsOpen P := hu.isOpen_inter_preimage h.1.2.1 isOpen_Ioi
  have hm : MapsTo u P (Ioi 1) := fun _ hx => hx.2
  rw [h.first_variation ho inter_subset_left (hu.mono inter_subset_left)
    isOpen_Ioi hm (continuousOn_const (c := (0 : ℝ)))
    (fun _ ht => logPotential_hasDerivAt_above ht) hφ]
  simp only [zero_mul, integral_zero, neg_zero]

end SurfaceEnergies
