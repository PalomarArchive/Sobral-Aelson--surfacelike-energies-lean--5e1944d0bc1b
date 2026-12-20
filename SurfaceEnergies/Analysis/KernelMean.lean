module

public import SurfaceEnergies.Analysis.KernelAverages
import SurfaceEnergies.Analysis.CompactParameter
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Mean inequalities and representation for distributional equations -/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {U : Set (Point n)} {x : Point n} {r R : ℝ} {η ψ f g : Point n → ℝ}

public theorem kernel_mass_pos (hc : Continuous η) (hs : tsupport η ⊆ closedBall 0 1)
    (hn : ∀ x, 0 ≤ η x) (hp : ∀ y ∈ ball 0 1, 0 < η y) :
    0 < ∫ y in closedBall (0 : Point n) 1, η y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs) hn
    (hp 0 (mem_ball_self zero_lt_one)).ne'

public theorem scaled_is_test (hc : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ closedBall 0 1)
    (hr : 0 < r) (hU : closedBall x r ⊆ U) :
    is_test U (fun y => ψ (r⁻¹ • (y - x))) :=
  ⟨hc.comp (show ContDiff ℝ ∞ (fun y => r⁻¹ • (y - x)) by fun_prop),
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) (kernel_support hs x hr),
    (kernel_support hs x hr).trans hU⟩

public theorem continuousOn_average_radius (hc : Continuous η) (hf : ContinuousOn f U)
    (hU : closedBall x R ⊆ U) :
    ContinuousOn (fun t : ℝ => ∫ y in closedBall (0 : Point n) 1, η y * f (x + t • y))
      (Icc 0 R) := by
  refine continuousOn_kernel_integral isCompact_Icc (isCompact_closedBall _ _)
    ((hc.comp continuous_snd).continuousOn.mul (hf.comp
      (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn ?_))
  intro p hp
  apply hU
  change dist (x + p.1 • p.2) x ≤ R
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp.1.1]
  exact (mul_le_of_le_one_right hp.1.1 (mem_closedBall_zero_iff.mp hp.2)).trans hp.1.2

/-- Weighted submean inequality from the distributional inequality on U. -/
public theorem kernel_submean (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hsη : tsupport η ⊆ closedBall 0 1) (hsψ : tsupport ψ ⊆ closedBall 0 1)
    (hpψ : ∀ y, 0 ≤ ψ y)
    (hg : ∀ y v, fderiv ℝ ψ y v = -η y * ⟪y, v⟫)
    (hf : ContinuousOn f U)
    (h : ∀ φ, is_test U φ → (∀ y ∈ U, 0 ≤ φ y) →
      0 ≤ ∫ y in U, f y * (∑ i : Fin n, gradient (fun t => gradient φ t i) y i))
    (hR : 0 < R) (hU : closedBall x R ⊆ U) :
    (∫ y in closedBall (0 : Point n) 1, η y) * f x ≤
      ∫ y in closedBall (0 : Point n) 1, η y * f (x + R • y) := by
  have hd := fun r hr => differentiable_average_radius hη hψ hsη hsψ hg hf hU (r := r) hr
  have hh := continuousOn_average_radius hη.continuous hf hU
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hh (by
    rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (by
    rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    exact mul_nonneg (mul_nonneg ht.1.le (pow_nonneg (inv_nonneg.mpr ht.1.le) _))
      (h _ (scaled_is_test hψ hsψ ht.1 ((closedBall_subset_closedBall ht.2.le).trans hU))
        (fun _ _ => hpψ _)))
  simpa only [zero_smul, add_zero, integral_mul_const] using
    hm (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR.le

/-- Integration in the radius for −Δf = g. -/
public theorem kernel_representation (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hsη : tsupport η ⊆ closedBall 0 1) (hsψ : tsupport ψ ⊆ closedBall 0 1)
    (hg : ∀ y v, fderiv ℝ ψ y v = -η y * ⟪y, v⟫)
    (hf : ContinuousOn f U) (hcg : ContinuousOn g U)
    (h : ∀ φ, is_test U φ →
      (∫ y in U, f y * (∑ i : Fin n, gradient (fun t => gradient φ t i) y i)) =
        -(∫ y in U, φ y * g y))
    (hR : 0 < R) (hU : closedBall x R ⊆ U) :
    (∫ y in closedBall (0 : Point n) 1, η y) * f x =
      (∫ y in closedBall (0 : Point n) 1, η y * f (x + R • y)) +
        ∫ s in (0 : ℝ)..R, s * ∫ y in closedBall (0 : Point n) 1, ψ y * g (x + s • y) := by
  let A := fun t : ℝ => ∫ y in closedBall (0 : Point n) 1, η y * f (x + t • y)
  let B := fun t : ℝ => t * ∫ y in closedBall (0 : Point n) 1, ψ y * g (x + t • y)
  have hb : ContinuousOn B (Icc 0 R) :=
    continuousOn_id.mul (continuousOn_average_radius hψ.continuous hcg hU)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt A (-B r) r := by
    have hs := (closedBall_subset_closedBall hr.2.le).trans hU
    have he := normalized_kernel_integral hsψ hr.1 hs g
    simp_rw [mul_assoc (r⁻¹ ^ n.val), integral_const_mul] at he
    refine (differentiable_average_radius hη hψ hsη hsψ hg hf hU hr).congr_deriv ?_
    unfold B
    rw [h _ (scaled_is_test hψ hsψ hr.1 hs), ← he, mul_neg, mul_assoc]
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := A) hR.le
    (continuousOn_average_radius hη.continuous hf hU) hd
    (hb.neg.intervalIntegrable_of_Icc hR.le)
  have h0 : A 0 = (∫ y in closedBall (0 : Point n) 1, η y) * f x := by
    simp only [A, zero_smul, add_zero, integral_mul_const]
  rw [intervalIntegral.integral_neg, h0] at ht
  change _ = A R + ∫ s in (0 : ℝ)..R, B s
  linarith

end SurfaceEnergies
