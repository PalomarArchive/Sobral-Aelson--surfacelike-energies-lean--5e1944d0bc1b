module

public import SurfaceEnergies.Supporting.ExtendedOscillationSpec
public import SurfaceEnergies.Supporting.GradientEstimates
import SurfaceEnergies.Analysis.DyadicWeight
import SurfaceEnergies.Analysis.ModulusWeight
import SurfaceEnergies.Analysis.WeightEndpoint
import SurfaceEnergies.Analysis.WeightMonotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mean gradient bound for the scalar oscillation estimate

Use Jensen on the deviation from the gradient mean, then apply (3.8) to
the mean itself. The resulting constant depends only on dimension and p.
-/

open MeasureTheory Set Metric
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+}

private theorem mean_norm_le_rms_add {G : Point n → Point n} {x : Point n} {s : ℝ}
    (hs : 0 < s) (hG : MemLp G 2 (volume.restrict (ball x s))) :
    let B := ball x s
    let m := (volume.real B)⁻¹ • (∫ y in B, G y)
    (⨍ y in B, ‖G y‖) ≤ Real.sqrt ((volume.real B)⁻¹ * (∫ y in B, ‖G y - m‖ ^ 2)) + ‖m‖ := by
  intro B m
  have hp : volume B ≠ 0 := (measure_ball_pos volume x hs).ne'
  have hf : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hf
  obtain ⟨hi, hsq, _⟩ := (extended_oscillation_spec n x s hs G).1 hG
  have hd : IntegrableOn (fun y => ‖G y - m‖) B := (hi.sub (integrable_const m)).norm
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_set_average_le (f := fun y => ‖G y - m‖)
    (continuous_id.pow 2).continuousOn isClosed_Ici hp hf
    (.of_forall fun _ => norm_nonneg _) hd hsq
  have hc : IntegrableOn (fun _ => ‖m‖) B := integrable_const _
  calc
    _ ≤ ⨍ y in B, ‖G y - m‖ + ‖m‖ := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mono hi.norm (hd.add hc) fun y => norm_le_norm_sub_add _ _)
        (inv_nonneg.mpr measureReal_nonneg)
    _ = (⨍ y in B, ‖G y - m‖) + ‖m‖ := by
      rw [setAverage_fun_add hd hc, setAverage_const hp hf]
    _ ≤ _ := by
      apply add_le_add_left
      apply Real.le_sqrt_of_sq_le
      simpa only [setAverage_eq, smul_eq_mul] using hj

private theorem combine_mean_gradient_bounds {A D L g t S : ℝ} (hA : 0 < A) (hD : 0 ≤ D)
    (hL : 0 ≤ L) (hg : 1 ≤ g) (ht : 0 ≤ t) (hS : S ≤ g + 2 * t) :
    let H := Real.sqrt (D * (L ^ 2 + 1))
    H * g + A * (L + H * S) ≤
      (Real.sqrt D + A * (1 + 2 * Real.sqrt D)) * (1 + L) * (g + t) := by
  intro H
  have hH : H ≤ Real.sqrt D * (1 + L) := by
    rw [show H = _ from Real.sqrt_mul hD (L ^ 2 + 1)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hL]⟩) (Real.sqrt_nonneg _)
  have hgt : 1 ≤ g + t := hg.trans (le_add_of_nonneg_right ht)
  have hl : L ≤ (1 + L) * (g + t) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity) hgt)
  have hs : H * S ≤ Real.sqrt D * (1 + L) * (2 * (g + t)) :=
    (mul_le_mul_of_nonneg_left (hS.trans (by linarith only [hg] : g + 2 * t ≤ 2 * (g + t)))
      (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right hH (by positivity))
  calc
    _ ≤ Real.sqrt D * (1 + L) * (g + t) +
        A * ((1 + L) * (g + t) + Real.sqrt D * (1 + L) * (2 * (g + t))) :=
      add_le_add (mul_le_mul hH (le_add_of_nonneg_right ht) (zero_le_one.trans hg) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hl hs) hA.le)
    _ = _ := by ring

/-- Bound the average norm of the gradient with linear dependence on its
L² norm in the three-quarter ball. The same weight works for every minimizer. -/
public theorem exists_mean_gradient_bound (n : ℕ+) (p : ℝ) (hp : 0 < p) (hp₂ : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ → ℝ, admissible_at σ p →
      ∃ w : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (w s)) ∧
        (∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ w s) ∧ AntitoneOn w (Ioc 0 1) ∧
        ∀ (u : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict (ball (0 : Point n) 1), 0 ≤ u x) →
          local_minimizer σ (ball 0 1) u G →
          ∀ L : ℝ, 0 ≤ L →
            eLpNorm G 2 (volume.restrict (ball (0 : Point n) (3/4))) ≤ ENNReal.ofReal L →
            ∀ x ∈ ball (0 : Point n) (1/4), ∀ s ∈ Ioc (0 : ℝ) (1/2),
              let g := fun t => Real.sqrt (w t)
              (⨍ y in ball x s, ‖G y‖) ≤ C * (1 + L) * (g s + ∫ t in Ioo s 1, g t / t) := by
  obtain ⟨A, hA, hgrad⟩ := gradient_estimates n
  obtain ⟨_, K, _, hK, hest⟩ := hgrad p hp hp₂
  let D := (volume.real (ball (0 : Point n) 1))⁻¹ * K
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.mpr measureReal_nonneg) hK.le
  refine ⟨Real.sqrt D + A * (1 + 2 * Real.sqrt D), by positivity, ?_⟩
  intro σ hσ
  obtain ⟨w, hw, hwunit, hbound⟩ := hest σ hσ
  obtain ⟨v, hv, hv₁, hvanti, hvformula⟩ := hσ.exists_weight n
  have he : EqOn w v (Ioc (0 : ℝ) 1) := by
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · subst t
      exact hwunit.2.trans (by simpa only [Real.one_rpow, one_mul] using (hvformula 1 ht).2.symm)
    · exact (hw t ⟨ht.1, h⟩).unique (hv t ⟨ht.1, h⟩)
  have hw₁ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 1 ≤ w t := (hv₁ t ht).trans_eq (he ht).symm
  have hanti : AntitoneOn w (Ioc 0 1) := by
    intro a ha b hb hab
    rw [he ha, he hb]
    exact hvanti ha hb hab
  refine ⟨w, hw, hw₁, hanti, ?_⟩
  intro u G hu hmin L hL hnorm x hx s hs g
  have hreg : ASU.interior_region (ball (0 : Point n) (3/4)) (ball 0 1) :=
    ⟨isOpen_ball, isBounded_ball.isCompact_closure,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))⟩
  have hG : MemLp G 2 (volume.restrict (ball (0 : Point n) (3/4))) := by
    simpa only [ENNReal.ofReal_ofNat] using (hmin.1.2.2 _ hreg).2.2.2.1
  have hsub : ball x (1/2) ⊆ ball (0 : Point n) (3/4) :=
    ball_subset_ball' (by linarith only [mem_ball.mp hx])
  have hGs := hG.mono_measure
    (Measure.restrict_mono_set volume ((ball_subset_ball hs.2).trans hsub))
  have hl := (eLpNorm_mono_measure G (Measure.restrict_mono_set volume hsub)).trans hnorm
  have hx' : x ∈ ball (0 : Point n) (1/2) := ball_subset_ball (by norm_num : (1/4 : ℝ) ≤ 1/2) hx
  obtain ⟨hrms, ⟨N, hN⟩, hm⟩ := ((hbound u G hu hmin).2 x hx' L hL hl).2 hx s hs
  have hs₁ : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hg : AntitoneOn g (Ioc 0 1) := fun _ ha _ hb hab => Real.sqrt_le_sqrt (hanti ha hb hab)
  have hI := (hσ.integrable_weight_modulus hw hs₁).2
  have hS := dyadic_sum_le_integral hg (fun _ _ => Real.sqrt_nonneg _) hs hI hN
  have ht : 0 ≤ ∫ t in Ioo s 1, g t / t :=
    setIntegral_nonneg measurableSet_Ioo fun _ h =>
      div_nonneg (Real.sqrt_nonneg _) (hs.1.trans h.1).le
  exact (mean_norm_le_rms_add hs.1 hGs).trans ((add_le_add hrms (hm N hN)).trans
    (combine_mean_gradient_bounds hA hD hL (Real.one_le_sqrt.mpr (hw₁ s hs₁)) ht hS))

end SurfaceEnergies
