module

public import SurfaceEnergies.Analysis.PoissonPotentialAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Differentiating the integral in the radius -/

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {R : ℝ} {P U K : Set (Point n)} {g ψ : Point n → ℝ}

public theorem poisson_sample_mem (hsub : ∀ z ∈ U, closedBall z R ⊆ K) :
    ∀ z ∈ U, ∀ s ∈ Icc (0 : ℝ) R, ∀ y ∈ closedBall (0 : Point n) 1, z + s • y ∈ K := by
  intro z hz s hs y hy
  refine hsub z hz ?_
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_right hs.1 (mem_closedBall_zero_iff.mp hy)).trans hs.2

private theorem poisson_radius_continuous (hU : IsCompact U) (hg : ContinuousOn g K)
    (hψ : Continuous ψ) (hsub : ∀ z ∈ U, closedBall z R ⊆ K) :
    ContinuousOn (fun p : Point n × ℝ => p.2 * ∫ y in closedBall (0 : Point n) 1,
      ψ y * g (p.1 + p.2 • y)) (U ×ˢ Icc (0 : ℝ) R) := by
  have hc := poisson_average_continuous hU isCompact_Icc hg hψ (poisson_sample_mem hsub)
  refine continuousOn_snd.mul ?_
  simpa only [smul_eq_mul, mul_comm (g _)] using hc

/-- Gain one center derivative from the radius weight. At radius zero
the transformed derivative need only extend continuously, since this
single parameter has measure zero. -/
public theorem poisson_radius_center (hc : ContinuousOn g K)
    (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ closedBall 0 1)
    (hU : IsCompact U) (hK : IsCompact K)
    (hsub : ∀ z ∈ U, closedBall z R ⊆ K) (hx : x ∈ interior U) :
    HasFDerivAt (fun z => ∫ s in Icc (0 : ℝ) R, s *
      ∫ y in closedBall (0 : Point n) 1, ψ y * g (z + s • y))
      (∫ s in Icc (0 : ℝ) R, ∫ y in closedBall (0 : Point n) 1,
        g (x + s • y) • (-fderiv ℝ ψ y)) x := by
  let B := closedBall (0 : Point n) 1
  let I := Icc (0 : ℝ) R
  have hI : IsCompact I := isCompact_Icc
  let a := fun y => -fderiv ℝ ψ y
  have ha : Continuous a := (hψ.continuous_fderiv (by simp)).neg
  let H := fun z (s : ℝ) => s * ∫ y in B, ψ y * g (z + s • y)
  let D := fun z (s : ℝ) => ∫ y in B, g (z + s • y) • a y
  have hm := poisson_sample_mem hsub
  have hcH : ContinuousOn (Function.uncurry H) (U ×ˢ I) :=
    poisson_radius_continuous hU hc hψ.continuous hsub
  have hcD : ContinuousOn (Function.uncurry D) (U ×ˢ I) :=
    poisson_average_continuous hU hI hc ha hm
  refine poisson_integral_derivative_interior hI hcH hcD ?_ hx
  filter_upwards [ae_restrict_mem hI.measurableSet, ae_restrict_of_ae (volume.ae_ne (0 : ℝ))]
    with s hs hne
  intro w hw
  have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
  have hw' : ∀ᶠ t in 𝓝 w, closedBall t s ⊆ K :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hw) fun t ht =>
      (closedBall_subset_closedBall hs.2).trans (hsub t ht)
  exact (poisson_kernel_average hψ hsψ hpos hK hc hw').2

/-- A continuous source gives a C¹ potential and a C¹ source gives C². -/
public theorem poisson_radius_integral {k : ℕ} (hk : k = 0 ∨ k = 1) (hP : IsOpen P)
    (hg : ContDiffOn ℝ k g P)
    (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ closedBall 0 1)
    (hU : IsCompact U) (hK : IsCompact K) (hKP : K ⊆ P)
    (hsub : ∀ z ∈ U, closedBall z R ⊆ K) (hx : x ∈ interior U) :
    ContDiffAt ℝ (k + 1) (fun z => ∫ s in Icc (0 : ℝ) R, s *
      ∫ y in closedBall (0 : Point n) 1, ψ y * g (z + s • y)) x := by
  let B := closedBall (0 : Point n) 1
  let I := Icc (0 : ℝ) R
  have hI : IsCompact I := isCompact_Icc
  let a := fun y => -fderiv ℝ ψ y
  have ha : Continuous a := (hψ.continuous_fderiv (by simp)).neg
  let D := fun z (s : ℝ) => ∫ y in B, g (z + s • y) • a y
  have hc := hg.continuousOn.mono hKP
  have hm := poisson_sample_mem hsub
  have hcD : ContinuousOn (Function.uncurry D) (U ×ˢ I) :=
    poisson_average_continuous hU hI hc ha hm
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun z => ∫ s in I, D z s,
    ⟨interior U, isOpen_interior.mem_nhds hx, fun z hz => ?_⟩, ?_⟩
  · exact poisson_radius_center hc hψ hsψ hU hK hsub hz
  rcases hk with rfl | rfl
  · rw [Nat.cast_zero]
    exact contDiffAt_zero.mpr ⟨U, mem_interior_iff_mem_nhds.mp hx,
      poisson_continuous_integral hU hI hcD⟩
  rw [Nat.cast_one] at hg ⊢
  have hcg := (hg.continuousOn_fderiv_of_isOpen hP le_rfl).mono hKP
  exact poisson_average_contDiff hU hI hc ha hm hcg (fun z hz =>
    ((hg.contDiffAt (hP.mem_nhds (hKP hz))).differentiableAt one_ne_zero).hasFDerivAt) hx

end SurfaceEnergies
