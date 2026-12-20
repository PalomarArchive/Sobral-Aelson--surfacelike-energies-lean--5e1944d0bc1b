module

public import SurfaceEnergies.Supporting.GradientEstimates
import ASU.Analysis.ConstantFlux
import ASU.Analysis.SobolevAffine
import ASU.Analysis.SobolevLocality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A nonconstant minimizer and an internally tangent interval

With zero potential, testing the constant field against the zero-trace
difference gives minimality without a regularity assumption on the competitor.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies.Examples

variable {n : ℕ+}

private theorem zero_potential_energy {U : Set (Point n)} (v : Point n → ℝ)
    {G : Point n → Point n} (hG : MemLp G 2 (volume.restrict U)) :
    has_energy (fun _ => 0) U v G (((∫ y in U, ‖G y‖ ^ 2) / 2 : ℝ) : EReal) := by
  have hi := hG.norm.integrable_sq.div_const (2 : ℝ)
  have hp (y : Point n) : 0 ≤ ‖G y‖ ^ 2 / 2 := div_nonneg (sq_nonneg _) zero_le_two
  have hz (y : Point n) : ENNReal.ofReal (-(‖G y‖ ^ 2 / 2)) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hp y))
  unfold has_energy
  simp only [add_zero, hz, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
  refine ⟨hi.aemeasurable, Or.inr ENNReal.zero_ne_top, ?_⟩
  rw [← integral_div, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hp)]

private theorem affine_minimizer (d : Point n) :
    local_minimizer (fun _ => 0) (ball 0 1) (fun y => 1 + ⟪d, y⟫) (fun _ => d) := by
  refine ⟨(ASU.wp_affine le_rfl isOpen_ball isBounded_ball 1 d).to_wp_loc, ?_⟩
  intro U hU
  have hμ : volume U < ⊤ := (measure_mono hU.subset).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hμ.ne
  have hd : MemLp (fun _ => d) 2 (volume.restrict U) := memLp_const d
  refine ⟨_, zero_potential_energy _ hd, ?_⟩
  intro v H hv hz
  have hH : MemLp H 2 (volume.restrict U) := by
    simpa only [ENNReal.ofReal_ofNat] using hv.2.2.2.1
  refine ⟨_, zero_potential_energy v hH, EReal.coe_le_coe_iff.mpr
    (div_le_div_of_nonneg_right ?_ zero_le_two)⟩
  have hi : Integrable (fun y => ⟪d, H y - d⟫) (volume.restrict U) :=
    ((hH.sub hd).integrable one_le_two).const_inner d
  have hle : (∫ y in U, ‖d‖ ^ 2 + 2 * ⟪d, H y - d⟫) ≤ ∫ y in U, ‖H y‖ ^ 2 := by
    refine integral_mono (hd.norm.integrable_sq.add (hi.const_mul 2)) hH.norm.integrable_sq ?_
    intro y
    change ‖d‖ ^ 2 + 2 * ⟪d, H y - d⟫ ≤ ‖H y‖ ^ 2
    have h := sq_nonneg ‖d - H y‖
    rw [norm_sub_sq_real] at h
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith only [h]
  have hzero := hz.integral_gradient_eq_zero hμ d
  simp only [Pi.sub_apply] at hzero
  rw [integral_add hd.norm.integrable_sq (hi.const_mul 2), integral_const_mul, hzero,
    mul_zero, add_zero] at hle
  exact hle

/-- The zero potential has vanishing moment at exponent one. -/
public theorem zero_admissible_one : admissible_at (fun _ => 0) 1 := by
  refine ⟨zero_lt_one, one_lt_two, fun _ => le_rfl, fun _ _ _ _ _ => le_rfl,
    fun _ _ => rfl, 0, ?_⟩
  unfold has_bracket
  simp

/-- On the unit ball the affine datum is nonnegative and separates two interior points. -/
public theorem affine_unit_data (d : Point n) (hd : ‖d‖ = 1) :
    let D := ball (0 : Point n) 1
    let u := fun y => 1 + ⟪d, y⟫
    let x := (1 / 4 : ℝ) • d
    (∀ᵐ y ∂volume.restrict D, 0 ≤ u y) ∧
    local_minimizer (fun _ => 0) D u (fun _ => d) ∧
    x ∈ D ∧ u 0 < u x := by
  intro D u x
  refine ⟨?_, affine_minimizer d, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (isOpen_ball (x := (0 : Point n)) (ε := 1)).measurableSet]
      with y hy
    have h := (abs_real_inner_le_norm d y).trans (by
      rw [hd, one_mul]
      exact (mem_ball_zero_iff.mp hy).le : ‖d‖ * ‖y‖ ≤ 1)
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp h).1
  · norm_num [D, x, mem_ball_zero_iff, norm_smul, hd]
  · norm_num [u, x, real_inner_smul_right, real_inner_self_eq_norm_sq, hd]

/-- The outer interval touches the boundary at the positive endpoint.
At the origin one dyadic step reaches radius 1/4. The resulting estimate
controls a gradient mean of norm one. -/
public theorem affine_tangent_estimates :
    let d : Point 1 := EuclideanSpace.single 0 1
    let x := (1 / 4 : ℝ) • d
    let G := fun _ : Point 1 => d
    let D := ball (0 : Point 1) 1
    let M := (eLpNorm G 2 (volume.restrict (ball 0 (1 / 2)))).toReal
    dist x 0 + 3 / 4 = 1 ∧ ball x (3 / 4) ⊆ D ∧
    ∃ A C K : ℝ, 0 < A ∧ 1 ≤ C ∧ 0 < K ∧
      extended_oscillation G x ⟨1 / 8, by norm_num⟩ ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (((1 / 8 : ℝ) / (3 / 4)) ^ 2) *
          extended_oscillation G x ⟨3 / 4, by norm_num⟩ + ENNReal.ofReal (3 / 4)) ∧
      1 ≤ A * (M + Real.sqrt ((volume.real D)⁻¹ * K * (M ^ 2 + 1))) := by
  intro d x G D M
  have hd : ‖d‖ = 1 := by
    unfold d EuclideanSpace.single
    rw [PiLp.norm_single, norm_one]
  have hx : dist x 0 = 1 / 4 := by norm_num [x, norm_smul, hd]
  have hsub : ball x (3 / 4) ⊆ D := ball_subset_ball' (by rw [hx]; norm_num)
  obtain ⟨hu, hmin, _⟩ := affine_unit_data d hd
  obtain ⟨A, hA, h⟩ := gradient_estimates 1
  obtain ⟨C, K, hC, hK, h⟩ := h 1 zero_lt_one one_lt_two
  obtain ⟨wt, hw, _, h⟩ := h (fun _ => 0) zero_admissible_one
  obtain ⟨hosc, hmean⟩ := h _ G hu hmin
  have hw1 (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : wt s = 1 := by
    simpa using (hw s hs).2.2.2.2
  refine ⟨by rw [hx]; norm_num, hsub, A, C, K, hA, hC, hK, ?_, ?_⟩
  · have hx' : x ∈ ball (0 : Point 1) (1 / 2) := by rw [mem_ball, hx]; norm_num
    have ho := hosc x hx' (1 / 8) (3 / 4) (by norm_num) (by norm_num) (by norm_num) hsub
    rw [hw1 _ (by constructor <;> norm_num)] at ho
    simpa only [PNat.val_ofNat, pow_one, mul_one] using ho
  · have : IsFiniteMeasure (volume.restrict (ball (0 : Point 1) (1 / 2))) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hG : MemLp G 2 (volume.restrict (ball 0 (1 / 2))) := memLp_const d
    have hM : eLpNorm G 2 (volume.restrict (ball 0 (1 / 2))) ≤ ENNReal.ofReal M :=
      (ENNReal.ofReal_toReal (ne_of_lt hG.eLpNorm_lt_top)).symm.le
    have hb := (hmean 0 (mem_ball_self (by norm_num)) M ENNReal.toReal_nonneg hM).2
      (mem_ball_self (by norm_num)) (1 / 8) (by constructor <;> norm_num)
    have h₁ := hb.2.2 1 (by constructor <;> norm_num)
    have hm : (volume.real (ball (0 : Point 1) (1 / 8)))⁻¹ •
        (∫ y in ball 0 (1 / 8), G y) = d := by
      rw [← setAverage_eq]
      exact setAverage_const (measure_ball_pos volume _ (by norm_num)).ne'
        measure_ball_lt_top.ne d
    dsimp only at h₁
    rw [hm, hd, Finset.sum_range_one, pow_zero, one_mul, hw1 _ (by constructor <;> norm_num),
      Real.sqrt_one, mul_one] at h₁
    exact h₁

end SurfaceEnergies.Examples
