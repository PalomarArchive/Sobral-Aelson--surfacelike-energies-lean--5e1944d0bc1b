module

public import SurfaceEnergies.Analysis.KernelTest
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Differentiation of the averaging kernel in its center

At a fixed positive radius write the average as a convolution, using the
zero extension from a compact set just as in ASU.Analysis.SmoothApproxOn.
The factor of the radius in the potential cancels the reciprocal radius
from the chain rule.
-/

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Convolution
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {s : ℝ} {g φ : Point n → ℝ} {K : Set (Point n)}

private theorem poisson_scaled_convolution (hφ : tsupport φ ⊆ closedBall 0 1)
    (hs : 0 < s) (hK : IsCompact K) (h : closedBall x s ⊆ K) (g : Point n → ℝ) :
    (∫ y, K.indicator g y * (s⁻¹ ^ n.val * φ (s⁻¹ • -(x - y)))) =
      ∫ y in closedBall (0 : Point n) 1, φ y * g (x + s • y) := by
  rw [← normalized_kernel_integral hφ hs h g, ← integral_indicator hK.measurableSet]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy, indicator_of_mem hy, neg_sub, mul_comm]
  rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]

private theorem poisson_scaled_derivative (hφ : ContDiff ℝ ∞ φ) (hs : 0 < s)
    (x v : Point n) :
    let k := fun w : Point n => s⁻¹ ^ n.val * φ (s⁻¹ • -w)
    s * (fderiv ℝ k x v) = -(s⁻¹ ^ n.val * fderiv ℝ φ (s⁻¹ • -x) v) := by
  intro k
  let A := ContinuousLinearMap.id ℝ (Point n)
  let B := s⁻¹ • (-A)
  have hd := ((hφ.differentiable (by simp) (B x)).hasFDerivAt.comp x B.hasFDerivAt).const_mul
    (s⁻¹ ^ n.val)
  change s * (fderiv ℝ (fun w => s⁻¹ ^ n.val * (φ ∘ B) w) x v) = _
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, B, A, neg_apply,
    ContinuousLinearMap.id_apply, map_smul, map_neg]
  field_simp

private theorem poisson_scaled_integrable (hφ : ContDiff ℝ ∞ φ) (hs : 0 < s)
    (hg : ContinuousOn g K) (h : closedBall x s ⊆ K) :
    IntegrableOn (fun y => g (x + s • y) • (-fderiv ℝ φ y)) (closedBall (0 : Point n) 1) := by
  let B := closedBall (0 : Point n) 1
  have hmb : MapsTo (fun y => x + s • y) B K := by
    intro y hy
    apply h
    rw [← image_closedBall_scale x hs]
    exact ⟨y, hy, rfl⟩
  have hu : ContinuousOn (fun y : Point n => x + s • y) B := by fun_prop
  have hw : ContinuousOn (fun y : Point n => g (x + s • y)) B := hg.comp hu hmb
  have he : ContinuousOn (fun y : Point n => -fderiv ℝ φ y) B :=
    (hφ.continuous_fderiv (by simp)).neg.continuousOn
  have hc : ContinuousOn (fun y : Point n => g (x + s • y) • (-fderiv ℝ φ y)) B :=
    hw.smul he
  exact hc.integrableOn_compact (isCompact_closedBall (0 : Point n) 1)

private theorem poisson_scaled_center (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ closedBall 0 1) (hs : 0 < s) (hK : IsCompact K)
    (hg : ContinuousOn g K) (h : closedBall x s ⊆ K) (v : Point n) :
    let B := closedBall (0 : Point n) 1
    let k := fun w : Point n => s⁻¹ ^ n.val * φ (s⁻¹ • -w)
    (∫ y in B, g (x + s • y) • (-fderiv ℝ φ y)) v =
      s * ∫ y, K.indicator g y * fderiv ℝ k (x - y) v := by
  intro B k
  have hi := poisson_scaled_integrable hφ hs hg h
  apply (ContinuousLinearMap.integral_apply hi v).trans
  have hv := (tsupport_fderiv_apply_subset ℝ v (f := φ)).trans hφs
  have hev := poisson_scaled_convolution hv hs hK h g
  calc
    _ = -(∫ y in B, fderiv ℝ φ y v * g (x + s • y)) := by
      rw [← integral_neg]
      exact integral_congr_ae (.of_forall fun y => by simp [smul_apply, mul_comm])
    _ = -(∫ y, K.indicator g y * (s⁻¹ ^ n.val * fderiv ℝ φ (s⁻¹ • -(x - y)) v)) :=
      congrArg Neg.neg hev.symm
    _ = _ := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      have hd : s * fderiv ℝ k (x - y) v = -(s⁻¹ ^ n.val * fderiv ℝ φ (s⁻¹ • -(x - y)) v) :=
        poisson_scaled_derivative hφ hs _ _
      rw [mul_left_comm s, hd, mul_neg]

/-- Smoothness at fixed radius and the center derivative after multiplication
by the radius. Only continuity of the data on the compact set is required. -/
public theorem poisson_kernel_average (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ closedBall 0 1) (hs : 0 < s) (hK : IsCompact K)
    (hg : ContinuousOn g K) (h : ∀ᶠ z in 𝓝 x, closedBall z s ⊆ K) :
    let B := closedBall (0 : Point n) 1
    let F := fun z => ∫ y in B, φ y * g (z + s • y)
    ContDiffAt ℝ 2 F x ∧
      HasFDerivAt (fun z => s * F z)
        (∫ y in B, g (x + s • y) • (-fderiv ℝ φ y)) x := by
  intro B F
  let G := K.indicator g
  let k := fun w : Point n => s⁻¹ ^ n.val * φ (s⁻¹ • -w)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hG : LocallyIntegrable G volume :=
    ((hg.integrableOn_compact hK).integrable_indicator hK.measurableSet).locallyIntegrable
  have hk : ContDiff ℝ ∞ k := contDiff_const.mul
    (hφ.comp (contDiff_id.neg.const_smul _))
  have hc : HasCompactSupport k := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 s) ?_
    intro w hw
    have ht := hφs (subset_tsupport φ (show s⁻¹ • -w ∈ Function.support φ from
      right_ne_zero_of_mul (show k w ≠ 0 from hw)))
    rwa [mem_closedBall_zero_iff, norm_smul, norm_neg, Real.norm_of_nonneg (inv_pos.mpr hs).le,
      inv_mul_le_iff₀ hs, mul_one, ← mem_closedBall_zero_iff] at ht
  have he : F =ᶠ[𝓝 x] G ⋆[L, volume] k :=
    h.mono fun z hz => (poisson_scaled_convolution hφs hs hK hz g).symm
  refine ⟨((hc.contDiff_convolution_right L hG hk).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.congr_of_eventuallyEq he, ?_⟩
  have hd := hc.hasFDerivAt_convolution_right L hG (hk.of_le (by simp)) x
  have hfi := hd.congr_of_eventuallyEq he
  suffices hder : (∫ y in B, g (x + s • y) • (-fderiv ℝ φ y)) =
      s • (G ⋆[L.precompR (Point n), volume] fderiv ℝ k) x by
    rw [hder]
    exact hfi.const_smul s
  ext v
  rw [smul_apply, smul_eq_mul,
    convolution_precompR_apply L hG (hc.fderiv ℝ) (hk.continuous_fderiv (by simp))]
  exact poisson_scaled_center hφ hφs hs hK hg h.self_of_nhds v

end SurfaceEnergies
