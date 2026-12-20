module

public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.HasWeight
import SurfaceEnergies.Analysis.Weight
import SurfaceEnergies.Analysis.WeightMonotone

/-! # The oscillation weight up to radius one

Use the same radial integral at the endpoint as at interior scales. The
potential term is nonnegative, and the power term alone is at least one.
-/

open MeasureTheory Set
namespace SurfaceEnergies

variable {σ : ℝ → ℝ} {p : ℝ}

/-- The weight in (3.3) extends to the unit radius with a finite integral, the
lower bound used in (3.6), and antitonicity on the full half-open interval. -/
public theorem admissible_at.exists_weight (h : admissible_at σ p) (n : ℕ+) :
    let α := min (1 / p) 1
    ∃ w : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (w s)) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ w s) ∧ AntitoneOn w (Ioc 0 1) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1,
        let g := fun t : ℝ => σ (s ^ α * t ^ α) * (1 - t) ^ (n.val - 1)
        IntegrableOn g (Ioo 0 1) ∧ w s = (∫ t in Ioo 0 1, g t) + s ^ (2 * α - 2)) := by
  intro α
  let g := fun s t : ℝ => σ (s ^ α * t ^ α) * (1 - t) ^ (n.val - 1)
  let w := fun s : ℝ => (∫ t in Ioo 0 1, g s t) + s ^ (2 * α - 2)
  have hi (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : IntegrableOn (g s) (Ioo 0 1) := by
    obtain ⟨_, _, hfin, _⟩ := h.weight_integral_le n hs
    exact hfin
  have hw (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : has_weight n σ p s (w s) :=
    ⟨h.1, hs.1, hs.2, hi s ⟨hs.1, hs.2.le⟩, rfl⟩
  have hα : 0 < α := lt_min (one_div_pos.mpr h.1) zero_lt_one
  have hpow (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : 1 ≤ s ^ (2 * α - 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2
      (sub_nonpos.mpr (mul_le_of_le_one_right zero_le_two (min_le_right _ _)))
  refine ⟨w, hw, ?_, ?_, fun s hs => ⟨hi s hs, rfl⟩⟩
  · intro s hs
    refine (hpow s hs).trans (le_add_of_nonneg_left ?_)
    exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
      mul_nonneg (h.2.2.1 _) (pow_nonneg (sub_nonneg.mpr ht.2.le) _)
  · intro r hr s hs hrs
    rcases hs.2.eq_or_lt with rfl | hs₁
    · dsimp only [w]
      rw [Real.one_rpow]
      refine add_le_add ?_ (hpow r hr)
      apply setIntegral_mono_on (hi 1 hs) (hi r hr) measurableSet_Ioo
      intro t ht
      dsimp only [g]
      rw [Real.one_rpow, one_mul]
      have htα := Real.rpow_pos_of_pos ht.1 α
      exact mul_le_mul_of_nonneg_right (h.2.2.2.1
        (mul_pos (Real.rpow_pos_of_pos hr.1 α) htα) htα
        (mul_le_of_le_one_left htα.le (Real.rpow_le_one hr.1.le hr.2 hα.le)))
        (pow_nonneg (sub_nonneg.mpr ht.2.le) _)
    · exact (hw r ⟨hr.1, hrs.trans_lt hs₁⟩).antitone h (hw s ⟨hs.1, hs₁⟩) hrs

end SurfaceEnergies
