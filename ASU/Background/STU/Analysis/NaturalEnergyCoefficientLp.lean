/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Analysis.NaturalEnergyCoefficient
import Mathlib.MeasureTheory.Function.L2Space

/-! Measurability and actual Lp stability of the fixed natural-energy
coefficient. Total real division gives the same projection formula at zero. -/

public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal
namespace STU

/-- The total projection formula agrees with the original coefficient at zero. -/
theorem naturalEnergyCoefficient_eq_add_projection {n : ℕ} (p : ℝ) (v d : E n) :
    naturalEnergyCoefficient p v d = d + (p - 2) • ((inner ℝ v d / ‖v‖ ^ 2) • v) := by
  classical
  by_cases hv : v = 0
  · subst v
    simp only [naturalEnergyCoefficient_zero, smul_zero, add_zero]
  · simp only [naturalEnergyCoefficient, ite_eq_right hv]

/-- Actual measurable vector fields give a measurable coefficient action,
including the entire zero set of the original natural gradient. -/
theorem aestronglyMeasurable_naturalEnergyCoefficient {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (p : ℝ) {V D : X → E n}
    (hV : AEStronglyMeasurable V μ) (hD : AEStronglyMeasurable D μ) :
    AEStronglyMeasurable (fun x => naturalEnergyCoefficient p (V x) (D x)) μ := by
  have hscalar : AEStronglyMeasurable (fun x => inner ℝ (V x) (D x) / ‖V x‖ ^ 2) μ :=
    ((hV.inner hD).aemeasurable.div (hV.norm.aemeasurable.pow_const 2)).aestronglyMeasurable
  have h := hD.add ((hscalar.smul hV).const_smul (p - 2))
  change AEStronglyMeasurable (fun x => D x +
    (p - 2) • ((inner ℝ (V x) (D x) / ‖V x‖ ^ 2) • V x)) μ at h
  simpa only [naturalEnergyCoefficient_eq_add_projection] using h

/-- The proved uniform operator norm bound preserves every actual Lp class. -/
theorem memLp_naturalEnergyCoefficient {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} {p : ℝ} (hp : 2 < p) {q : ℝ≥0∞} {V D : X → E n}
    (hV : AEStronglyMeasurable V μ) (hD : MemLp D q μ) :
    MemLp (fun x => naturalEnergyCoefficient p (V x) (D x)) q μ := by
  apply hD.of_le_mul (c := p - 1)
    (aestronglyMeasurable_naturalEnergyCoefficient p hV hD.aestronglyMeasurable)
  exact Eventually.of_forall fun x => norm_naturalEnergyCoefficient_le hp (V x) (D x)

end STU
