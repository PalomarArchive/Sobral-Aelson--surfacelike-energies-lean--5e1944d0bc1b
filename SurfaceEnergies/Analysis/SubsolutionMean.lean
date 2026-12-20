module

public import SurfaceEnergies.Analysis.KernelMean
import ASU.Analysis.ScaleMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Local L² control of continuous distributional subsolutions -/

open MeasureTheory Set Metric
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {R M : ℝ} {f : Point n → ℝ}

public theorem scaled_L2_le (hR : 0 < R) (hM : 0 ≤ M)
    (hn : eLpNorm f 2 (volume.restrict (closedBall x R)) ≤ ENNReal.ofReal M) :
    let V := closedBall (0 : Point n) 1
    let g := fun y => f (x + R • y)
    MemLp g (ENNReal.ofReal 2) (volume.restrict V) ∧
    (∫ y in V, g y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ((R ^ n.val)⁻¹) ^ (1 / 2 : ℝ) * M := by
  intro V g
  have ht : eLpNorm g 2 (volume.restrict V) ≤
      ENNReal.ofReal (((R ^ n.val)⁻¹) ^ (1/2 : ℝ) * M) := by
    unfold g V
    rw [ASU.eLpNorm_comp_scale hR, image_closedBall_scale x hR,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hn _
  have hg : MemLp g 2 (volume.restrict V) := memLp_iff.mpr (ht.trans_lt ENNReal.ofReal_lt_top)
  rw [ENNReal.ofReal_ofNat]
  refine ⟨hg, ?_⟩
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div] using ht

public theorem subsolution_L2_estimate (n : ℕ+) (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : Set (Point n)) (f : Point n → ℝ),
      ContinuousOn f U → (∀ y ∈ U, 0 ≤ f y) →
      (∀ φ, is_test U φ → (∀ y ∈ U, 0 ≤ φ y) →
        0 ≤ ∫ y in U, f y * (∑ i : Fin n, gradient (fun t => gradient φ t i) y i)) →
      ∀ x, closedBall x R ⊆ U → ∀ M : ℝ, 0 ≤ M →
        eLpNorm f 2 (volume.restrict (closedBall x R)) ≤ ENNReal.ofReal M →
          f x ≤ K * M := by
  obtain ⟨η, ψ, hη, hψ, hsη, hsψ, hn, hnψ, hp, hgrad⟩ := exists_radial_kernel_pair n
  let V := closedBall (0 : Point n) 1
  let m := ∫ y in V, η y
  have hm : 0 < m := kernel_mass_pos hη.continuous hsη hn hp
  let A := (∫ y in V, η y ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  let B := ((R ^ n.val)⁻¹) ^ (1 / 2 : ℝ)
  have hA : 0 ≤ A := Real.rpow_nonneg
    (integral_nonneg (fun y => Real.rpow_nonneg (hn y) _)) _
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(1 + A) * B / m, by positivity, ?_⟩
  intro U f hf hpos hd x hx M hM hnorm
  let g := fun y => f (x + R • y)
  have hgn : 0 ≤ᵐ[volume.restrict V] g := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    apply hpos _ (hx _)
    rw [← image_closedBall_scale x hR]
    exact ⟨y, hy, rfl⟩
  have hi : MemLp η (ENNReal.ofReal 2) (volume.restrict V) :=
    hη.continuous.memLp_of_hasCompactSupport
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsη)
  obtain ⟨hig, hg⟩ := scaled_L2_le hR hM hnorm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (show 0 ≤ᵐ[volume.restrict V] η from .of_forall hn) hgn hi hig
  have hval := kernel_submean hη hψ hsη hsψ hnψ hgrad hf hd hR hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm (f x), mul_assoc]
  exact (hval.trans hcs).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    hg (Real.rpow_nonneg (integral_nonneg (fun _ => by rw [Real.rpow_two]; positivity)) _)
    (by positivity))

end SurfaceEnergies
