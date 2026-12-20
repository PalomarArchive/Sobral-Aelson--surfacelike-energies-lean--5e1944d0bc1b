module

public import SurfaceEnergies.Analysis.LogLaplacian
public import SurfaceEnergies.Analysis.WeightMoments
import Mathlib.Analysis.Calculus.Deriv.Slope
import ASU.Analysis.EulerVariation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # The variational bound across the upper cutoff -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace
namespace SurfaceEnergies

private theorem derivative_bound_of_lower {F : ℝ → ℝ} {D A : ℝ} (hd : HasDerivAt F D 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), F 0 ≤ F t + |t| * A) : |D| ≤ A := by
  refine abs_le.mpr ⟨ge_of_tendsto hd.tendsto_slope_zero_right ?_,
    le_of_tendsto hd.tendsto_slope_zero_left ?_⟩
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    have ht₀ : 0 < t := ht'
    rw [zero_add, smul_eq_mul, le_inv_mul_iff₀ ht₀]
    rw [abs_of_pos ht₀] at ht
    linarith
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    have ht₀ : t < 0 := ht'
    rw [zero_add, smul_eq_mul, inv_mul_eq_div, div_le_iff_of_neg ht₀]
    rw [abs_of_neg ht₀] at ht
    linarith

private theorem scaled_log_rise {c a d v w : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hv : c/2 ≤ v) (hw : c/2 ≤ w) :
    d * logPotential (a * w) ≤ d * logPotential (a * v) + (2/c) * |w - v| := by
  have hv' := (half_pos hc).trans_le hv
  have hw' := (half_pos hc).trans_le hw
  have hz (x : ℝ) (hx : 0 < x) : logPotential x = max (-Real.log x) 0 := by
    by_cases ht : x < 1
    · rw [logPotential, ite_eq_left ⟨hx, ht⟩, Real.log_inv,
        max_eq_left (neg_nonneg.mpr (Real.log_nonpos hx.le ht.le))]
    · rw [logPotential, ite_eq_right (fun h => ht h.2),
        max_eq_right (neg_nonpos.mpr (Real.log_nonneg (le_of_not_gt ht)))]
  have hpos : 0 ≤ (2/c) * |w - v| := by positivity
  have he : Real.log (a*v) - Real.log (a*w) ≤ (2/c) * |w - v| := by
    rw [← Real.log_div (by positivity) (by positivity), mul_div_mul_left _ _ ha.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hv' hw')).trans ?_
    rw [div_sub_one hw'.ne', div_le_iff₀ hw']
    have hle : 1 ≤ 2 / c * w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    calc
      _ ≤ |w - v| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ _ := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_left (abs_nonneg _) hle
  rw [hz _ (mul_pos ha hw'), hz _ (mul_pos ha hv')]
  have hm : max (-Real.log (a*w)) 0 ≤ max (-Real.log (a*v)) 0 + (2/c) * |w - v| :=
    max_le (by linarith [le_max_left (-Real.log (a*v)) 0])
      (add_nonneg (le_max_right _ _) hpos)
  refine (mul_le_mul_of_nonneg_left hm hd).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left hpos hd')

/-- Test in both directions, bounding the change of the potential even when a
positive perturbation crosses the upper cutoff. -/
public theorem local_minimizer.scaled_distribution_bound
    {n : ℕ+} {Ω U : Set (Point n)} {u : Point n → ℝ} {G : Point n → Point n}
    {a d c : ℝ} (hm : local_minimizer (fun t => d * logPotential (a*t)) Ω u G)
    (hσ : admissible_at (fun t => d * logPotential (a*t)) 1)
    (ha : 0 < a) (hd : 0 ≤ d) (hd' : d ≤ 1) (hU : ASU.interior_region U Ω)
    (hf : ContinuousOn u U) (hc : 0 < c) (hpos : ∀ x ∈ U, c ≤ u x) :
    ∀ φ, is_test U φ → (∀ x ∈ U, 0 ≤ φ x) →
      |∫ x in U, u x * ∑ i : Fin n, gradient (fun y => gradient φ y i) x i| ≤
        2/c * (∫ x in U, φ x) := by
  intro φ hφ hn
  rw [integral_mul_laplacian_of_wp_loc hm.1 hU.1 (subset_closure.trans hU.2.2) hφ, abs_neg]
  have hG := (hm.1.2.2 _ hU).2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hG
  have ht : ASU.test U φ := hφ
  apply derivative_bound_of_lower (hasDerivAt_quadratic_integral hG (ht.memLp_gradient 2))
  let σ := fun t => d * logPotential (a*t)
  have hi (v : Point n → ℝ) (hv : ContinuousOn v U) (hv' : ∀ x ∈ U, c/2 ≤ v x) :
      IntegrableOn (fun x => σ (v x)) U := by
    have hfin := (measure_mono (subset_closure (s := U)) : volume U ≤ volume (closure U)).trans_lt
      hU.2.1.measure_lt_top
    refine (integrableOn_const (C := σ (c/2)) hfin.ne).mono'
      (hσ.measurable.comp_aemeasurable
        (hv.aestronglyMeasurable hU.1.measurableSet).aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU.1.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hσ.2.2.1 (v x))]
    exact hσ.2.2.2.1 (half_pos hc) ((half_pos hc).trans_le (hv' x hx)) (hv' x hx)
  have hu (x) (hx : x ∈ U) : c/2 ≤ u x := (half_le_self hc.le).trans (hpos x hx)
  have hiu := hi _ hf hu
  obtain ⟨N,hN⟩ := hU.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * N < c/2 :=
    (show Continuous (fun t : ℝ => |t| * N) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hc))
  filter_upwards [hsmall] with t hts
  have hs (x) (hx : x ∈ U) : c/2 ≤ u x + t * φ x := by
    have hl := mul_le_mul_of_nonneg_left (hN x (subset_closure hx)) (abs_nonneg t)
    rw [Real.norm_eq_abs, ← abs_mul] at hl
    linarith [neg_le_abs (t * φ x), hpos x hx]
  have hiv := hi _ (hf.add (continuousOn_const.mul hφ.1.continuous.continuousOn)) hs
  have hE := hm.energy_add_test hU hφ t hiu hiv
  have hip : IntegrableOn φ U := memLp_one_iff_integrable.mp (ht.memLp 1)
  have hib := (hip.const_mul (2/c)).const_mul |t|
  have hle : (∫ x in U, σ (u x + t * φ x)) ≤
      ∫ x in U, σ (u x) + |t| * (2/c * φ x) := by
    refine setIntegral_mono_on hiv (hiu.add hib) hU.1.measurableSet ?_
    intro x hx
    have h := scaled_log_rise hc ha hd hd' (hu x hx) (hs x hx)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (hn x hx), mul_left_comm (2/c)] at h
    exact h
  rw [integral_add hiu hib, integral_const_mul |t|, integral_const_mul (2/c)] at hle
  simp only [zero_smul, add_zero]
  linarith

end SurfaceEnergies
