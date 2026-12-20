module

public import SurfaceEnergies.Frozen.LocalMinimizer
public import ASU.Frozen.Representative
public import SurfaceEnergies.Frozen.LogPotential
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from eighth scales to the logarithmic modulus

Use the first power of 1/8 below or equal to the distance. The preceding
ball then contains both points strictly, even at an exact eighth scale.
-/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies

/-- The first strictly larger eighth scale has controlled size and index. -/
public theorem exists_eighth_scale {d : ℝ} (hd : 0 < d) (hd' : d < 1/8) :
    ∃ k : ℕ, 1 ≤ k ∧ d < (8 : ℝ)⁻¹ ^ k ∧ (8 : ℝ)⁻¹ ^ k ≤ 8 * d ∧
      (k : ℝ) ≤ 2 * Real.log (Real.exp 1 / d) := by
  have h : ∃ k : ℕ, (8 : ℝ)⁻¹ ^ (k + 1) ≤ d := by
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hd (show (8 : ℝ)⁻¹ < 1 by norm_num)
    exact ⟨i, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)).trans hi.le⟩
  let k := Nat.find h
  have hk : (8 : ℝ)⁻¹ ^ (k + 1) ≤ d := Nat.find_spec h
  have hk₁ : 1 ≤ k := by
    by_contra! hlt
    rw [show k = 0 by omega, zero_add, pow_one, ← one_div] at hk
    exact hd'.not_ge hk
  have hdk : d < (8 : ℝ)⁻¹ ^ k := by
    have hn := Nat.find_min h (m := k - 1) (show k - 1 < k by omega)
    simpa only [Nat.sub_add_cancel hk₁, not_le] using hn
  refine ⟨k, hk₁, hdk, ?_, ?_⟩
  · rw [pow_succ] at hk
    linarith
  have hlog := Real.log_le_log hd hdk.le
  rw [Real.log_pow, Real.log_inv] at hlog
  rw [Real.log_div (Real.exp_pos _).ne' hd.ne', Real.log_exp]
  have hlow : 1 / 2 ≤ Real.log 8 := by
    exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1 - 8⁻¹)
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  linarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) k)]

variable {n : ℕ+} {R : ℝ} {f u : Point n → ℝ}

/-- An essential upper bound is a pointwise bound on a continuous
representative over an open set. -/
public theorem continuous_bound_of_essSup {U : Set (Point n)} (ho : IsOpen U)
    (he : f =ᵐ[volume.restrict U] u) (hc : ContinuousOn f U)
    (hR : 0 ≤ R) (hu : eLpNorm u ⊤ (volume.restrict U) ≤ ENNReal.ofReal R) :
    ∀ x ∈ U, |f x| ≤ R := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (hu.trans_lt ENNReal.ofReal_lt_top).ne
  rw [eLpNorm_exponent_top hm] at hu
  have hmin : (fun x => min |f x| R) =ᵐ[volume.restrict U] (fun x => |f x|) := by
    filter_upwards [he, ae_le_eLpNormEssSup (f := u)] with x hx hb
    rw [hx, ← Real.norm_eq_abs]
    apply min_eq_left
    rw [← ENNReal.ofReal_le_ofReal_iff hR, ofReal_norm]
    exact hb.trans hu
  exact fun x hx => min_eq_left_iff.mp
    (Measure.eqOn_open_of_ae_eq hmin ho (hc.abs.inf continuousOn_const) hc.abs hx)

/-- Interpolation from discrete radii. Distances at least 1/8 are
controlled by the uniform bound on the values. -/
public theorem log_bound_of_eighth_scales {C A : ℝ}
    (hC : 0 < C) (hA : 0 < A)
    (hb : ∀ x ∈ ball (0 : Point n) (1/2), |f x| ≤ A/8)
    (hs : ∀ z ∈ ball (0 : Point n) (1/2), ∀ k : ℕ, 1 ≤ k →
      ∀ x ∈ ball z ((8 : ℝ)⁻¹ ^ k), |f x - f z| ≤ C * A * k * (8 : ℝ)⁻¹ ^ k)
    (x : Point n) (hx : x ∈ ball (0 : Point n) (1/2))
    (y : Point n) (hy : y ∈ ball (0 : Point n) (1/2)) :
    |f x - f y| ≤ max (16 * C) 2 * A *
      (if x = y then 0 else dist x y * Real.log (Real.exp 1 / dist x y)) := by
  by_cases hxy : x = y
  · simp [hxy]
  rw [ite_eq_right hxy]
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hxy
  have hd₁ : d ≤ 1 := by
    unfold d
    linarith [dist_triangle x 0 y, mem_ball.mp hx, mem_ball.mp hy, dist_comm y 0]
  let l := Real.log (Real.exp 1 / d)
  have hl : 1 ≤ l := by
    unfold l
    rw [Real.log_div (Real.exp_pos _).ne' hd.ne', Real.log_exp]
    linarith [Real.log_nonpos hd.le hd₁]
  have hl₀ := zero_lt_one.trans_le hl
  change _ ≤ max (16 * C) 2 * A * (d * l)
  rcases lt_or_ge d (1/8) with hlt | hge
  · obtain ⟨k, hk, hdR, hR, hkl⟩ := exists_eighth_scale hd hlt
    refine (hs y hy k hk x (mem_ball.mpr hdR)).trans ?_
    calc
      _ ≤ C * A * (2 * l) * (8 * d) := by gcongr
      _ = (16 * C) * A * (d * l) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hdl : 1 / 8 ≤ d * l := hge.trans (le_mul_of_one_le_right hd.le hl)
    calc
      _ ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ A/8 + A/8 := add_le_add (hb _ hx) (hb _ hy)
      _ = 2 * A * (1/8) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- End of Theorem 5.2 assuming the eighth-scale estimate, with the
unchanged scalar norm on B¾. -/
public theorem log_lipschitz_of_eighth_scale_estimate
    (he : ∀ n : ℕ+, ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      let B := fun s : ℝ => ball (0 : Point n) s
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict (B 1), 0 ≤ u x) → local_minimizer logPotential (B 1) u G →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict (B 1)] u) ∧ ASU.representative (B (3/4)) u f ∧
          ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
            eLpNorm u 2 (volume.restrict (B (3/4))) = ENNReal.ofReal L ∧
            eLpNorm u 2 (volume.restrict (B (7/8))) = ENNReal.ofReal M ∧
            let A := K * (1 + L)
            eLpNorm u ⊤ (volume.restrict (B (3/4))) ≤ ENNReal.ofReal (K * (1 + M) / 8) ∧
            eLpNorm u ⊤ (volume.restrict (B (5/8))) ≤ ENNReal.ofReal (A / 8) ∧
            ∀ z ∈ B (1/2), ∀ k : ℕ, 1 ≤ k →
              let r := (8 : ℝ)⁻¹ ^ k
              let a := A * k * r
              let v := fun x => f (z + r • x) / a
              let H := fun x => (r / a) • G (z + r • x)
              ASU.wp 2 (B 1) v H ∧
              local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) (B 1) v H ∧
              ∀ x ∈ ball z r, |f x - f z| ≤ C * A * k * r) :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧
      let B := ball (0 : Point n) 1
      let I := ball (0 : Point n) (3/4)
      let D := ball (0 : Point n) (1/2)
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer logPotential B u G →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
          ∃ L : ℝ, 0 ≤ L ∧ eLpNorm u 2 (volume.restrict I) = ENNReal.ofReal L ∧
            ∀ x ∈ D, ∀ y ∈ D,
              |f x - f y| ≤ C * (1 + L) * (if x = y then 0 else
                dist x y * Real.log (Real.exp 1 / dist x y)) := by
  intro n
  obtain ⟨C, K, hC, hK, h⟩ := he n
  refine ⟨max (16 * C) 2 * K, by positivity, ?_⟩
  intro B I D u G hu hm
  obtain ⟨f, hf, hrep, L, _, hL, _, heq, _, _, hsup, hs⟩ := h u G hu hm
  have hDI : D ⊆ I := ball_subset_ball (by norm_num)
  have hDB : D ⊆ B := ball_subset_ball (by norm_num)
  have hc : ContinuousOn f D := hrep.2.mono hDI
  refine ⟨f, hf, ⟨ae_restrict_of_ae_restrict_of_subset hDB hf, hc⟩, L, hL, heq, ?_⟩
  let A := K * (1 + L)
  have hA : 0 < A := by unfold A; positivity
  have hsub : D ⊆ ball (0 : Point n) (5/8) := ball_subset_ball (by norm_num)
  have hb : ∀ x ∈ D, |f x| ≤ A / 8 :=
    continuous_bound_of_essSup isOpen_ball (ae_restrict_of_ae_restrict_of_subset hDB hf)
      hc (by positivity) ((eLpNorm_mono_measure u (Measure.restrict_mono_set volume hsub)).trans hsup)
  intro x hx y hy
  rw [mul_assoc _ K (1 + L)]
  exact log_bound_of_eighth_scales hC hA hb (fun z hz k hk => (hs z hz k hk).2.2) x hx y hy

end SurfaceEnergies
