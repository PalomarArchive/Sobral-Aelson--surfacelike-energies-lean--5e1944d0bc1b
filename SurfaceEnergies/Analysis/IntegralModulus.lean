module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Continuity of the integral modulus

Represent both terms by a single integral against a bounded kernel.
This avoids requiring integrability of g(t)/t at the origin.
-/

open MeasureTheory Set
namespace SurfaceEnergies

variable {g : ℝ → ℝ}

private theorem integral_modulus_kernel (hI : IntegrableOn g (Ioo 0 1))
    (hJ : ∀ s ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun t => g t / t) (Ioo s 1))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun t => g t * min 1 (r / t)) (Ioc 0 1) ∧
      (∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t) =
        ∫ t in Ioc (0 : ℝ) 1, g t * min 1 (r / t) := by
  rcases hr.1.eq_or_lt with h | h
  · subst r
    simp
  have h₁ : EqOn (fun t => g t * min 1 (r / t)) g (Ioc 0 r) := by
    intro t ht
    simp only [min_eq_left ((one_le_div ht.1).mpr ht.2), mul_one]
  have h₂ : EqOn (fun t => g t * min 1 (r / t)) (fun t => r * (g t / t)) (Ioc r 1) := by
    intro t ht
    dsimp only
    rw [min_eq_right ((div_le_one (h.trans ht.1)).mpr ht.1.le),
      ← mul_div_assoc, mul_comm (g t), mul_div_assoc]
  have i₁ : IntegrableOn g (Ioc 0 r) :=
    Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo (hI.mono_set (Ioo_subset_Ioo_right hr.2))
  have i₂ : IntegrableOn (fun t => g t / t) (Ioc r 1) :=
    Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo (hJ r ⟨h, hr.2⟩)
  have f₁ := i₁.congr_fun h₁.symm measurableSet_Ioc
  have f₂ := IntegrableOn.congr_fun (i₂.const_mul r) h₂.symm measurableSet_Ioc
  rw [← Ioc_union_Ioc_eq_Ioc hr.1 hr.2]
  refine ⟨f₁.union f₂, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc f₁ f₂,
    setIntegral_congr_fun measurableSet_Ioc h₁, setIntegral_congr_fun measurableSet_Ioc h₂,
    integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

/-- Continuity of the integral modulus, including its zero value at the origin. -/
public theorem continuousOn_integral_modulus (hI : IntegrableOn g (Ioo 0 1))
    (hJ : ∀ s ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun t => g t / t) (Ioo s 1)) :
    ContinuousOn (fun r : ℝ => (∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t))
      (Icc 0 1) := by
  have hi : IntegrableOn g (Ioc 0 1) := Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo hI
  refine (continuousOn_of_dominated (F := fun r t => g t * min 1 (r / t))
    (s := Icc 0 1) (fun r hr => (integral_modulus_kernel hI hJ hr).1.aestronglyMeasurable)
    ?_ hi.norm ?_).congr (fun _ hr => (integral_modulus_kernel hI hJ hr).2)
  · intro r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hr.1 ht.1.le))]
    exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)
  · exact Filter.Eventually.of_forall fun t =>
      (continuous_const.mul (continuous_const.min (continuous_id.div_const t))).continuousOn

/-- The integral of an antitone function dominates the right endpoint rectangle. -/
public theorem mul_le_integral_of_antitoneOn (hI : IntegrableOn g (Ioo 0 1))
    (hg : AntitoneOn g (Ioc 0 1)) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    r * g r ≤ ∫ t in Ioo 0 r, g t := by
  have hi : IntegrableOn (fun _ => g r) (Ioo 0 r) := integrableOn_const measure_Ioo_lt_top.ne
  have h := setIntegral_mono_on hi (hI.mono_set (Ioo_subset_Ioo_right hr.2)) measurableSet_Ioo
    (fun _ ht => hg ⟨ht.1, ht.2.le.trans hr.2⟩ hr ht.2.le)
  rwa [setIntegral_const, Real.volume_real_Ioo_of_le hr.1.le, sub_zero, smul_eq_mul] at h

end SurfaceEnergies
