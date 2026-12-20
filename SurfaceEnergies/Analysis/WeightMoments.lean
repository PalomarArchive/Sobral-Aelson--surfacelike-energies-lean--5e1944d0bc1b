module

public import SurfaceEnergies.Frozen.AdmissibleAt
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Truncated moments under assumption [A]

The positive and nonpositive rays give Borel measurability separately. Restricting
the unit integral produces the moments at smaller radii, including their order
in the radius and their reversed order in the exponent.
-/

open MeasureTheory Set Filter
namespace SurfaceEnergies

variable {σ : ℝ → ℝ} {p r s a b : ℝ}

/-- The shape conditions of [A] imply Borel measurability even at the cutoff. -/
public theorem admissible_at.measurable (h : admissible_at σ p) : Measurable σ := by
  apply measurable_of_restrict_of_restrict_compl (measurableSet_Ioi (a := (0 : ℝ)))
  · exact Antitone.measurable (fun x y hxy => h.2.2.2.1 x.property y.property hxy)
  · have he : (Ioi (0 : ℝ))ᶜ.domRestrict σ = fun _ => 0 := by
      funext t
      exact h.2.2.2.2.1 _ (le_of_not_gt t.property)
    rw [he]
    exact measurable_const

/-- The finite unit integral supplies a bracket at every smaller positive radius. -/
public theorem admissible_at.has_bracket (h : admissible_at σ p) (hs : s ∈ Ioc (0 : ℝ) 1) :
    SurfaceEnergies.has_bracket σ p s (∫ t in Ioo 0 s, σ t / t * t ^ p) := by
  obtain ⟨_, _, _, _, _, _, _, _, hi, _⟩ := h
  exact ⟨hs.1, hs.2, hi.mono_set (Ioo_subset_Ioo_right hs.2), rfl⟩

public theorem has_bracket.unique (ha : has_bracket σ p s a) (hb : has_bracket σ p s b) :
    a = b :=
  ha.2.2.2.trans hb.2.2.2.symm

public theorem has_bracket.nonneg (ha : has_bracket σ p r a) (h : admissible_at σ p) :
    0 ≤ a := by
  rw [ha.2.2.2]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
    mul_nonneg (div_nonneg (h.2.2.1 t) ht.1.le) (Real.rpow_nonneg ht.1.le _)

/-- In particular, the unit bracket bounds every truncated one. -/
public theorem has_bracket.mono (ha : has_bracket σ p r a) (hb : has_bracket σ p s b)
    (h : admissible_at σ p) (hrs : r ≤ s) : a ≤ b := by
  rw [ha.2.2.2, hb.2.2.2]
  refine setIntegral_mono_set hb.2.2.1 ?_ (Eventually.of_forall fun _ ht =>
    Ioo_subset_Ioo_right hrs ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact mul_nonneg (div_nonneg (h.2.2.1 t) ht.1.le) (Real.rpow_nonneg ht.1.le _)

/-- Domination by a nonnegative integrable function controls both integrability and mass. -/
public theorem integrableOn_Ioo_of_le {f g : ℝ → ℝ} (hg : IntegrableOn g (Ioo r s))
    (hf : Measurable f) (hle : ∀ t ∈ Ioo r s, 0 ≤ f t ∧ f t ≤ g t) :
    IntegrableOn f (Ioo r s) ∧ (∫ t in Ioo r s, f t) ≤ ∫ t in Ioo r s, g t := by
  have hi : IntegrableOn f (Ioo r s) := by
    apply Integrable.mono' hg hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (hle t ht).1]
    exact (hle t ht).2
  exact ⟨hi, setIntegral_mono_on hi hg measurableSet_Ioo fun t ht => (hle t ht).2⟩

/-- Raising the moment exponent on the unit interval decreases its value. -/
public theorem has_bracket.of_le_exponent {q : ℝ} (hb : has_bracket σ p s b)
    (h : admissible_at σ p) (hpq : p ≤ q) :
    ∃ a, has_bracket σ q s a ∧ a ≤ b := by
  have hm : Measurable (fun t : ℝ => σ t / t * t ^ q) :=
    (h.measurable.div measurable_id).mul (measurable_id.pow_const _)
  obtain ⟨hi, hle⟩ := integrableOn_Ioo_of_le hb.2.2.1 hm (by
    intro t ht
    have hn := div_nonneg (h.2.2.1 t) ht.1.le
    exact ⟨mul_nonneg hn (Real.rpow_nonneg ht.1.le _), mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.le.trans hb.2.1) hpq) hn⟩)
  exact ⟨_, ⟨hb.1, hb.2.1, hi, rfl⟩, hle.trans_eq hb.2.2.2.symm⟩

end SurfaceEnergies
