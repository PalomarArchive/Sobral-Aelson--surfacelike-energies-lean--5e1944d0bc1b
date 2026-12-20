/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

public import ASU.Frozen.WpZero
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Poincaré inequality for zero-trace pairs -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)}

/-- The smooth test estimate passes to the zero-trace closure with the same constant. -/
public theorem wp_zero.poincare_of_test {u : E n → ℝ} {G : E n → E n}
    (h : wp_zero p U u G) {C : ℝ≥0}
    (hC : ∀ φ : E n → ℝ, test U φ →
      eLpNorm φ (ENNReal.ofReal p) (volume.restrict U) ≤
        (C : ℝ≥0∞) * eLpNorm (gradient φ) (ENNReal.ofReal p) (volume.restrict U)) :
    eLpNorm u (ENNReal.ofReal p) (volume.restrict U) ≤
      (C : ℝ≥0∞) * eLpNorm G (ENNReal.ofReal p) (volume.restrict U) := by
  let a := ENNReal.ofReal p
  let μ := volume.restrict U
  have ha : 1 ≤ a := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_two.trans h.1.1)
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ε +
      (C : ℝ≥0∞) * (ENNReal.ofReal ε + eLpNorm G a μ)) (𝓝[>] 0)
      (𝓝 ((C : ℝ≥0∞) * eLpNorm G a μ)) := by
    have hε : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_add] using hε.add (ENNReal.Tendsto.const_mul
      (hε.add_const (eLpNorm G a μ)) (Or.inr (ENNReal.coe_ne_top (r := C))))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  obtain ⟨φ, hφ, hu, hG⟩ := h.2 ε hε
  have hu' : eLpNorm u a μ ≤ ENNReal.ofReal ε + eLpNorm φ a μ := by
    have ht := eLpNorm_add_le (f := u - φ) (g := φ) (μ := μ) ha
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add_left hu.le _)
  have hG' : eLpNorm (gradient φ) a μ ≤ ENNReal.ofReal ε + eLpNorm G a μ := by
    have ht := eLpNorm_add_le (f := gradient φ - G) (g := G) (μ := μ) ha
    rw [sub_add_cancel, eLpNorm_sub_comm] at ht
    exact ht.trans (add_le_add_left hG.le _)
  exact hu'.trans (add_le_add_right ((hC φ hφ).trans (mul_le_mul_right hG' _)) _)

end ASU
