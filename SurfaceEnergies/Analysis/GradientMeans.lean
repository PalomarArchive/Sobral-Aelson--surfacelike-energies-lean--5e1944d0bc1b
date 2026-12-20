module

public import SurfaceEnergies.Supporting.ExtendedOscillationSpec
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gradient means at nested scales

The mean-square estimate adapts the Jensen and nested average arguments of
ASU.Analysis.CampanatoAverages and ASU.Analysis.BmoGrowth at 93fbea6d to
exponent two, with a radius-dependent weight.
-/

open MeasureTheory Set Metric
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {G : Point n → Point n} {x : Point n} {s M K : ℝ}

/-- An admissible dyadic stopping index, including the case N = 0. -/
public theorem exists_dyadic_stopping_index (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ N : ℕ, 2 ^ N * s ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  have h : 1 ≤ (1 / 2) / s := (one_le_div hs.1).mpr hs.2
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near h one_lt_two
  refine ⟨N, ?_, (le_div_iff₀ hs.1).mp hN⟩
  rw [div_lt_iff₀ hs.1, pow_succ', mul_assoc] at hN'
  linarith only [hN']

private theorem mean_sub_sq_le (hs : 0 < s) {U : Set (Point n)} (hU : ball x s ⊆ U)
    (hg : MemLp G 2 (volume.restrict U)) (a : Point n)
    (hi : IntegrableOn (fun y => ‖G y - a‖ ^ 2) U) :
    ‖(volume.real (ball x s))⁻¹ • (∫ y in ball x s, G y) - a‖ ^ 2 ≤
      (volume.real (ball x s))⁻¹ * ∫ y in U, ‖G y - a‖ ^ 2 := by
  have hp := (measure_ball_pos volume x hs).ne'
  have hf : volume (ball x s) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball x s)) := isFiniteMeasure_restrict.mpr hf
  have hg' := (hg.mono_measure (Measure.restrict_mono_set volume hU)).integrable one_le_two
  have ha : IntegrableOn (fun _ : Point n => a) (ball x s) := integrable_const a
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_set_average_le (f := fun y => ‖G y - a‖)
    (continuous_id.pow 2).continuousOn isClosed_Ici hp hf
    (.of_forall fun _ => norm_nonneg _) (hg'.sub ha).norm (hi.mono_set hU)
  have ht : ‖(⨍ y in ball x s, G y) - a‖ ≤ ⨍ y in ball x s, ‖G y - a‖ := by
    rw [← setAverage_const hp hf a, ← setAverage_sub hg' ha, setAverage_const hp hf a]
    exact norm_integral_le_integral_norm _
  have hb := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hj
  rw [setAverage_eq, setAverage_eq, smul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _) (.of_forall hU))
    (inv_nonneg.mpr measureReal_nonneg))

/-- Successive means differ by at most √(2ⁿ) times the outer RMS oscillation. -/
public theorem gradient_mean_doubling (hs : 0 < s)
    (hg : MemLp G 2 (volume.restrict (ball x (2 * s)))) :
    let B := fun r => ball x r
    let m := fun r => (volume.real (B r))⁻¹ • (∫ y in B r, G y)
    ‖m s - m (2 * s)‖ ≤ Real.sqrt (2 ^ n.val) *
      Real.sqrt ((volume.real (B (2 * s)))⁻¹ *
        (∫ y in B (2 * s), ‖G y - m (2 * s)‖ ^ 2)) := by
  intro B m
  have hi := ((extended_oscillation_spec n x (2 * s) (mul_pos zero_lt_two hs) G).1 hg).2.1
  have hsub : B s ⊆ B (2 * s) := ball_subset_ball (by linarith only [hs])
  have hb := mean_sub_sq_le hs hsub hg (m (2 * s)) hi
  have hv : volume.real (B (2 * s)) = (2 : ℝ) ^ n.val * volume.real (B s) := by
    dsimp only [B]
    rw [Measure.addHaar_real_ball_center volume x s, measureReal_def,
      Measure.addHaar_ball_mul_of_pos volume x zero_lt_two s, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos zero_lt_two n.val).le]
    rfl
  rw [← Real.sqrt_mul (pow_pos zero_lt_two n.val).le, hv, mul_inv, ← mul_assoc,
    mul_inv_cancel_left₀ (pow_pos zero_lt_two n.val).ne']
  exact Real.le_sqrt_of_sq_le hb

private theorem terminal_mean (hM : 0 ≤ M)
    (hg : MemLp G 2 (volume.restrict (ball x (1 / 2))))
    (hle : eLpNorm G 2 (volume.restrict (ball x (1 / 2))) ≤ ENNReal.ofReal M)
    (hs : s ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    ‖(volume.real (ball x s))⁻¹ • (∫ y in ball x s, G y)‖ ≤
      Real.sqrt (volume.real (ball (0 : Point n) (1 / 4)))⁻¹ * M := by
  have hq : 0 < (1 / 4 : ℝ) := by norm_num
  have hvol : 0 < volume.real (ball (0 : Point n) (1 / 4)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hq).ne' measure_ball_lt_top.ne
  have hV : volume.real (ball (0 : Point n) (1 / 4)) ≤ volume.real (ball x s) := by
    rw [Measure.addHaar_real_ball_center volume x s]
    exact measureReal_mono (ball_subset_ball hs.1) measure_ball_lt_top.ne
  have hi : IntegrableOn (fun y => ‖G y - 0‖ ^ 2) (ball x (1 / 2)) := by
    simpa only [IntegrableOn, sub_zero] using hg.norm.integrable_sq
  have hb := mean_sub_sq_le (hq.trans_le hs.1) (ball_subset_ball hs.2) hg 0 hi
  simp only [sub_zero] at hb
  have he : eLpNorm G 2 (volume.restrict (ball x (1 / 2))) =
      ENNReal.ofReal (Real.sqrt (∫ y in ball x (1 / 2), ‖G y‖ ^ 2)) := by
    rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  rw [he, ENNReal.ofReal_le_ofReal_iff hM] at hle
  refine (Real.le_sqrt_of_sq_le hb).trans ?_
  rw [Real.sqrt_mul (inv_nonneg.mpr measureReal_nonneg)]
  exact mul_le_mul (Real.sqrt_le_sqrt (inv_anti₀ hvol hV)) hle (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

private theorem normalize_oscillation {F w : ℝ} (hs : 0 < s) (hK : 0 < K) (hw : 1 ≤ w)
    (hb : F ≤ K * (M ^ 2 + 1) * s ^ n.val * w) :
    Real.sqrt ((volume.real (ball x s))⁻¹ * F) ≤
      Real.sqrt ((volume.real (ball (0 : Point n) 1))⁻¹ * K * (M ^ 2 + 1)) *
        Real.sqrt w := by
  have hv : volume.real (ball x s) = s ^ n.val * volume.real (ball (0 : Point n) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hs, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hs n.val).le]
    rfl
  have h0 : 0 ≤ (volume.real (ball (0 : Point n) 1))⁻¹ * K * (M ^ 2 + 1) := by positivity
  rw [← Real.sqrt_mul h0, Real.sqrt_le_sqrt_iff (mul_nonneg h0 (zero_le_one.trans hw))]
  refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr measureReal_nonneg)).trans_eq ?_
  rw [hv, mul_inv]
  have hne := (pow_pos hs n.val).ne'
  field_simp

private theorem telescope_means {m : ℝ → Point n} {wt : ℝ → ℝ} {A H : ℝ}
    (hbase : ∀ r ∈ Icc (1 / 4 : ℝ) (1 / 2), ‖m r‖ ≤ A * M)
    (hd : ∀ r, 0 < r → 2 * r ≤ 1 / 2 →
      ‖m r - m (2 * r)‖ ≤ A * (H * Real.sqrt (wt r)))
    (hs : 0 < s) (N : ℕ) (hN : 2 ^ N * s ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    ‖m s‖ ≤ A * (M + H * ∑ j ∈ Finset.range N, Real.sqrt (wt (2 ^ j * s))) := by
  let a := fun j : ℕ => m (2 ^ j * s)
  have he : m s = a N + ∑ j ∈ Finset.range N, (a j - a (j + 1)) := by
    rw [Finset.sum_range_sub', add_sub_cancel, show a 0 = m s by simp only [a, pow_zero, one_mul]]
  have hi (j : ℕ) (hj : j ∈ Finset.range N) :
      ‖a j - a (j + 1)‖ ≤ A * (H * Real.sqrt (wt (2 ^ j * s))) := by
    dsimp only [a]
    rw [pow_succ', mul_assoc]
    apply hd _ (mul_pos (pow_pos zero_lt_two j) hs)
    rw [← mul_assoc, ← pow_succ']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
      (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) hs.le).trans hN.2
  rw [he, mul_add, Finset.mul_sum, Finset.mul_sum]
  exact (norm_add_le _ _).trans (add_le_add (hbase _ hN)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum hi)))

/-- Equations (3.7) and (3.8) from a local oscillation estimate and an L² bound.
The same dimensional constant applies to every allowed stopping index. -/
public theorem exists_gradient_means (n : ℕ+) :
    ∃ A : ℝ, 0 < A ∧ ∀ (G : Point n → Point n) (x : Point n) (M K : ℝ) (wt : ℝ → ℝ),
      0 ≤ M → 0 < K →
      eLpNorm G 2 (volume.restrict (ball x (1 / 2))) ≤ ENNReal.ofReal M →
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), 1 ≤ wt s) → AntitoneOn wt (Ioc (0 : ℝ) 1) →
      let B := fun r => ball x r
      let m := fun s => (volume.real (B s))⁻¹ • (∫ y in B s, G y)
      let Φ := fun s => ∫ y in B s, ‖G y - m s‖ ^ 2
      let H := Real.sqrt ((volume.real (ball (0 : Point n) 1))⁻¹ * K * (M ^ 2 + 1))
      (∀ r ∈ Ioc (0 : ℝ) (1 / 2), Φ r ≤ K * (M ^ 2 + 1) * r ^ n.val * wt r) →
      ∀ s ∈ Ioc (0 : ℝ) (1 / 2),
        Real.sqrt ((volume.real (B s))⁻¹ * Φ s) ≤ H * Real.sqrt (wt s) ∧
        (∃ N : ℕ, 2 ^ N * s ∈ Icc (1 / 4 : ℝ) (1 / 2)) ∧
        ∀ N : ℕ, 2 ^ N * s ∈ Icc (1 / 4 : ℝ) (1 / 2) →
          ‖m s‖ ≤ A * (M + H * ∑ j ∈ Finset.range N, Real.sqrt (wt (2 ^ j * s))) := by
  let A := max (Real.sqrt (volume.real (ball (0 : Point n) (1 / 4)))⁻¹)
    (Real.sqrt (2 ^ n.val))
  have hA : 0 < A := (Real.sqrt_pos.mpr (pow_pos zero_lt_two n.val)).trans_le (le_max_right _ _)
  refine ⟨A, hA, ?_⟩
  intro G x M K wt hM hK hG hw₁ hanti B m Φ H hosc s hs
  have hg : MemLp G 2 (volume.restrict (B (1 / 2))) :=
    memLp_iff.mpr (hG.trans_lt ENNReal.ofReal_lt_top)
  have hn (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
      Real.sqrt ((volume.real (B t))⁻¹ * Φ t) ≤ H * Real.sqrt (wt t) :=
    normalize_oscillation ht.1 hK (hw₁ t ht) (hosc t ht)
  refine ⟨hn s hs, exists_dyadic_stopping_index hs, telescope_means ?_ ?_ hs.1⟩
  · intro r hr
    exact (terminal_mean hM hg hG hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
  intro r hr hr'
  have hr₂ : 0 < 2 * r := mul_pos zero_lt_two hr
  have hgr : MemLp G 2 (volume.restrict (B (2 * r))) :=
    hg.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hr'))
  have hr₁ : 2 * r ≤ 1 := hr'.trans (by norm_num)
  have hrr : r ≤ 2 * r := by linarith only [hr]
  have hw := hanti ⟨hr, hrr.trans hr₁⟩ ⟨hr₂, hr₁⟩ hrr
  have hle := (hn _ ⟨hr₂, hr'⟩).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _))
  exact (gradient_mean_doubling hr hgr).trans
    (mul_le_mul (le_max_right _ _) hle (Real.sqrt_nonneg _) hA.le)

end SurfaceEnergies
