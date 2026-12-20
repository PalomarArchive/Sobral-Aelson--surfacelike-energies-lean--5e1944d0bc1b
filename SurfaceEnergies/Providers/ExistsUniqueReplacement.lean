module

public import SurfaceEnergies.Frozen.IsReplacement
import SurfaceEnergies.Analysis.PoincareBall
import SurfaceEnergies.Analysis.ReplacementEnergy
import SurfaceEnergies.Analysis.Energy
import SurfaceEnergies.Supporting.H1Ext
import ASU.Analysis.ZeroVariation
import ASU.Analysis.ReplacementUnique

/-! # Solvability of the weak Dirichlet problem on translated balls -/

open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace
namespace SurfaceEnergies.Providers

/-- Pass from the minimizing pair to an H¹ class without changing the boundary
condition or the equation. The chosen L² representatives need only agree a.e. -/
private theorem lift_replacement {n : ℕ+} {U : Set (Point n)} {u : H1 U}
    {v : Point n → ℝ} {H : Point n → Point n}
    (hr : ASU.replacement 2 0 U u.val.1 u.val.2 v H) :
    ∃ h : H1 U, is_replacement u h := by
  obtain ⟨h, hv, hH⟩ := exists_h1_of_wp hr.1
  refine ⟨h, ?_, ?_⟩
  · intro φ hφ
    have he : (∫ x in U, ⟪H x, gradient φ x⟫) = 0 := by
      simpa only [add_zero, sub_self, Real.rpow_zero, one_mul] using hr.2.2 φ hφ
    refine (integral_congr_ae ?_).trans he
    filter_upwards [hH] with x hx
    rw [hx]
  · have ht := (zero_trace_iff_wp_zero hr.2.1.1).mpr hr.2.1
    exact ht.congr (hv.sub ae_eq_rfl)

/-- The test bound with constant 2R supplies coercivity for both the
minimizing sequence and the comparison of any two solutions. -/
public theorem existsUnique_replacement :
    ∀ (n : ℕ+) (z : Point n) (R : ℝ), 0 < R → ∀ u : H1 (ball z R),
      ∃! h : H1 (ball z R), is_replacement u h := by
  intro n z R hR u
  have hc := test_poincare_ofReal (z := z) hR
  obtain ⟨v, H, hr⟩ := ASU.replacement_exists_of_poincare hc 0 measure_ball_lt_top u.wp
  obtain ⟨h, hh⟩ := lift_replacement (u := u) hr
  refine ⟨h, hh, ?_⟩
  intro k hk
  have h₁ := (is_replacement_iff_asu u k).mp hk
  have h₂ := (is_replacement_iff_asu u h).mp hh
  have he := h₁.unique_ae_of_poincare h₂ hc measure_ball_lt_top
  exact h1_ext n (ball z R) k h (Lp.ext he.1)

end SurfaceEnergies.Providers
