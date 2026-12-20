module

public import SurfaceEnergies.Analysis.KernelTest
import SurfaceEnergies.Analysis.CompactParameter
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiating averages against radial kernels -/

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {r R : ℝ} {η ψ f : Point n → ℝ}

private theorem continuousOn_laplace_scaled
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hg : ∀ y v, fderiv ℝ ψ y v = -η y * ⟪y, v⟫)
    (x : Point n) {I : Set ℝ} (hi : ∀ t ∈ I, 0 < t) {K : Set (Point n)} :
    ContinuousOn (fun p : ℝ × Point n => ∑ i : Fin n, gradient
      (fun u => gradient (fun w => ψ (p.1⁻¹ • (w - x))) u i) p.2 i) (I ×ˢ K) := by
  have ht : ContinuousOn (fun p : ℝ × Point n => p.1⁻¹) (I ×ˢ K) :=
    continuousOn_fst.inv₀ (fun _ hp => (hi _ hp.1).ne')
  have hz := ht.smul (continuousOn_snd.sub (continuousOn_const (c := x)))
  have he := hη.continuous.comp_continuousOn hz
  have hd := (hη.continuous_fderiv (by simp)).comp_continuousOn hz
  refine continuousOn_finsetSum _ fun i _ => ?_
  simp_rw [radial_second_derivative hη hψ hg]
  exact (ht.pow 2).neg.mul (((hd.clm_apply continuousOn_const).mul
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).continuous.comp_continuousOn hz)).add he)

/-- The normalized average is differentiable in the radius even for a continuous datum. -/
public theorem differentiable_average_radius
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hsη : tsupport η ⊆ closedBall 0 1) (hsψ : tsupport ψ ⊆ closedBall 0 1)
    (hg : ∀ y v, fderiv ℝ ψ y v = -η y * ⟪y, v⟫)
    {U : Set (Point n)} (hf : ContinuousOn f U) (hsub : closedBall x R ⊆ U)
    (hr : r ∈ Ioo (0 : ℝ) R) :
    HasDerivAt (fun s : ℝ => ∫ w in closedBall (0 : Point n) 1, η w * f (x + s • w))
      (r * r⁻¹ ^ n.val * ∫ y in U, f y * ∑ i : Fin n,
        gradient (fun u => gradient (fun w => ψ (r⁻¹ • (w - x))) u i) y i) r := by
  let K := closedBall x R
  let I := Icc (r/2) R
  have hrI : I ∈ 𝓝 r := Icc_mem_nhds (half_lt_self hr.1) hr.2
  have hi (t : ℝ) (ht : t ∈ I) : 0 < t := (half_pos hr.1).trans_le ht.1
  have ht : ContinuousOn (fun p : ℝ × Point n => p.1⁻¹) (I ×ˢ K) :=
    continuousOn_fst.inv₀ (fun _ hp => (hi _ hp.1).ne')
  have hd := hη.continuous.comp_continuousOn (ht.smul (continuousOn_snd.sub
    (continuousOn_const (c := x))))
  have hf' := hf.comp (continuousOn_snd (s := I ×ˢ K)) (fun _ h => hsub h.2)
  let F := fun s : ℝ => fun y => s⁻¹ ^ n.val * η (s⁻¹ • (y - x)) * f y
  let G := fun s : ℝ => fun y => (s * s⁻¹ ^ n.val * ∑ i : Fin n,
    gradient (fun u => gradient (fun w => ψ (s⁻¹ • (w - x))) u i) y i) * f y
  have h := hasDerivAt_kernel_integral (F := F) (G := G) isCompact_Icc
    (isCompact_closedBall x R) (((ht.pow n.val).mul hd).mul hf')
    (((continuousOn_fst.mul (ht.pow n.val)).mul
      (continuousOn_laplace_scaled hη hψ hg x hi)).mul hf')
    (fun t ht' y _ => (hasDerivAt_normalized_kernel hη hψ hg x y (hi _ ht')).mul_const (f y))
    hrI
  have hs := (kernel_support hsψ x hr.1).trans (closedBall_subset_closedBall hr.2.le)
  rw [laplace_setIntegral (hs.trans hsub), ← laplace_setIntegral hs, ← integral_const_mul]
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · apply setIntegral_congr_fun measurableSet_closedBall
    intro y _
    unfold G
    ring
  · filter_upwards [hrI] with t ht'
    exact (normalized_kernel_integral hsη (hi t ht') (closedBall_subset_closedBall ht'.2) f).symm

end SurfaceEnergies
