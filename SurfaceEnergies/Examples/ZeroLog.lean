module

public import SurfaceEnergies.Analysis.Energy
public import SurfaceEnergies.Supporting.H1Ext
public import SurfaceEnergies.Frozen.LogPotential

/-! # A concrete test of the logarithmic energy and the one-dimensional comparison -/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace

namespace SurfaceEnergies.Examples

/-- Equality of the scalar components determines the two gradients. -/
public theorem gradient_eq_of_scalar_eq (n : ℕ+) (U : Set (Point n)) (x y : H1 U) (h : x.val.1 = y.val.1) :
    x.val.2 = y.val.2 :=
  congrArg (fun z : H1 U => z.val.2) (h1_ext n U x y h)

/-- The zero function minimizes the cutoff energy in every positive dimension. -/
public theorem zero_log_minimizer {n : ℕ+} :
    local_minimizer logPotential (Set.univ : Set (Point n)) (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨le_rfl, isOpen_univ, ?_⟩, ?_⟩
  · intro U hU
    refine ⟨le_rfl, hU.1, MemLp.zero, MemLp.zero, ?_⟩
    intro φ hφ d
    simp only [inner_zero_left, zero_mul, integral_zero, neg_zero]
  intro U hU
  refine ⟨0, ?_, ?_⟩
  · simp [has_energy, logPotential, aemeasurable_const]
  intro v G hv _ht
  let F := fun x => ‖G x‖ ^ 2 / 2 + logPotential (v x)
  have hm : Measurable logPotential := by
    unfold logPotential
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id |>.inter
      (measurableSet_lt measurable_id measurable_const))
      measurable_id.inv.log measurable_const
  have hf : AEMeasurable F (volume.restrict U) :=
    ((hv.2.2.2.1.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ)).div_const 2).add
      (hm.comp_aemeasurable hv.2.2.1.aestronglyMeasurable.aemeasurable)
  have hn : ∀ x, 0 ≤ F x := by
    intro x
    apply add_nonneg (by positivity : 0 ≤ ‖G x‖ ^ 2 / 2)
    unfold logPotential
    split
    · rename_i h
      exact Real.log_nonneg ((one_lt_inv₀ h.1).mpr h.2).le
    · exact le_rfl
  have hz : (∫⁻ x in U, ENNReal.ofReal (-F x)) = 0 := by
    have hzero (x : Point n) : ENNReal.ofReal (-F x) = 0 :=
      ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hn x))
    simp only [hzero, lintegral_zero]
  refine ⟨((∫⁻ x in U, ENNReal.ofReal (F x)) : ℝ≥0∞), ⟨hf, Or.inr ?_, ?_⟩,
    EReal.coe_ennreal_nonneg _⟩
  · exact ne_top_of_le_ne_top ENNReal.zero_ne_top hz.le
  · change (_ : EReal) = (_ : EReal) - (((∫⁻ x in U, ENNReal.ofReal (-F x)) : ℝ≥0∞) : EReal)
    rw [hz, EReal.coe_ennreal_zero, sub_zero]

/-- On the one-dimensional unit ball, a zero-energy class is its own harmonic
replacement and compares to every replacement. -/
public theorem zero_comparison_dim_one :
    ∃ u : H1 (ball (0 : Point 1) 1), is_replacement u u ∧
      has_energy logPotential (ball 0 1) u.val.1 u.val.2 0 ∧
      ∀ v : H1 (ball (0 : Point 1) 1), is_replacement u v →
        ∃ K, has_energy logPotential (ball 0 1) v.val.1 v.val.2 K ∧ 0 ≤ K := by
  let B := ball (0 : Point 1) 1
  have h : ASU.interior_region B univ :=
    ⟨isOpen_ball, isBounded_ball.isCompact_closure, subset_univ _⟩
  obtain ⟨u, hu, hg, J, hJ, cmp⟩ := zero_log_minimizer.compare_replacements h
  have h0 : has_energy logPotential B (fun _ => 0) (fun _ => 0) 0 := by
    simp [has_energy, logPotential, aemeasurable_const]
  have value := h0.congr hu hg
  refine ⟨u, ⟨?_, ?_⟩, value, ?_⟩
  · intro φ hφ
    have e : (fun x => ⟪u.val.2 x, gradient φ x⟫) =ᵐ[volume.restrict B] fun _ => (0 : ℝ) := by
      filter_upwards [hg] with x hx
      rw [← hx, inner_zero_left]
    exact (integral_congr_ae e).trans (integral_zero _ _)
  · refine ⟨u, ?_, ?_⟩
    · simpa only [sub_self] using hu
    intro ε hε
    refine ⟨fun _ => 0, ⟨contDiff_const, ?_, ?_⟩, ?_⟩
    · exact HasCompactSupport.zero
    · simp
    have e : (fun x => u.val.1 x - (0 : ℝ)) =ᵐ[volume.restrict B] 0 := by
      filter_upwards [hu] with x hx
      rw [← hx, sub_zero]
      rfl
    have d : (fun x => u.val.2 x - gradient (fun _ => (0 : ℝ)) x) =ᵐ[volume.restrict B] 0 := by
      filter_upwards [hg] with x hx
      rw [← hx, gradient_fun_const, sub_zero]
      rfl
    rw [eLpNorm_congr_ae e, eLpNorm_congr_ae d, eLpNorm_zero, eLpNorm_zero, zero_add]
    exact ENNReal.ofReal_pos.mpr hε
  · rw [← hJ.unique value]
    exact cmp

end SurfaceEnergies.Examples
