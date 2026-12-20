module

public import SurfaceEnergies.Analysis.PoissonPotentialRadius
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Interior regularity from the Poisson representation

The potential gains one center derivative on each application. Positivity
makes the reciprocal data continuously differentiable after the first pass.
-/

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {P : Set (Point n)} {f η ψ : Point n → ℝ}

/-- On an open positive phase the integral representation for the source
`1 / f` implies classical twice continuous differentiability. -/
public theorem poisson_interior_regularity (hP : IsOpen P) (hf : ContinuousOn f P)
    (hp : ∀ x ∈ P, 0 < f x)
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hsη : tsupport η ⊆ closedBall 0 1) (hsψ : tsupport ψ ⊆ closedBall 0 1)
    {m : ℝ} (hm : 0 < m)
    (h : ∀ x : Point n, ∀ R : ℝ, 0 < R → closedBall x R ⊆ P →
      m * f x = (∫ y in closedBall (0 : Point n) 1, η y * f (x + R • y)) +
        ∫ s in (0 : ℝ)..R, s * ∫ y in closedBall (0 : Point n) 1, ψ y * (f (x + s • y))⁻¹) :
    ContDiffOn ℝ 2 f P := by
  have step (k : ℕ) (hk : k = 0 ∨ k = 1) (hfk : ContDiffOn ℝ k f P) :
      ContDiffOn ℝ (k + 1) f P := by
    intro x hx
    obtain ⟨δ, hδ, hKP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hP.mem_nhds hx)
    let R := δ / 2
    have hR : 0 < R := half_pos hδ
    let U := closedBall x R
    let K := closedBall x δ
    have hU : IsCompact U := isCompact_closedBall _ _
    have hK : IsCompact K := isCompact_closedBall _ _
    have hxU : U ∈ 𝓝 x := closedBall_mem_nhds x hR
    have hsub (z : Point n) (hz : z ∈ U) : closedBall z R ⊆ K :=
      closedBall_subset_closedBall' ((add_le_add_right (mem_closedBall.mp hz) R).trans_eq
        (add_halves δ))
    let A := fun z => ∫ y in closedBall (0 : Point n) 1, η y * f (z + R • y)
    let T := fun z => ∫ s in Icc (0 : ℝ) R, s *
      ∫ y in closedBall (0 : Point n) 1, ψ y * (f (z + s • y))⁻¹
    have ha : ContDiffAt ℝ 2 A x :=
      (poisson_kernel_average hη hsη hR hK (hf.mono hKP)
        (Filter.eventually_of_mem hxU hsub)).1
    have hg := hfk.inv (fun z hz => (hp z hz).ne')
    have ht : ContDiffAt ℝ (k + 1) T x :=
      poisson_radius_integral hk hP hg hψ hsψ hU hK hKP hsub
        (mem_interior_iff_mem_nhds.mpr hxU)
    have hle : (k : ℕ∞ω) + 1 ≤ 2 := by
      rcases hk with rfl | rfl <;> simp [one_add_one_eq_two]
    have he : f =ᶠ[𝓝 x] fun z => m⁻¹ * (A z + T z) := by
      filter_upwards [hxU] with z hz
      have hz' := h z R hR ((hsub z hz).trans hKP)
      rw [intervalIntegral.integral_of_le hR.le, ← integral_Icc_eq_integral_Ioc] at hz'
      change m * f z = A z + T z at hz'
      rw [← hz', inv_mul_cancel_left₀ hm.ne']
    exact (contDiffAt_const.mul ((ha.of_le hle).add ht)).congr_of_eventuallyEq he
      |>.contDiffWithinAt
  have h₁ : ContDiffOn ℝ 1 f P := by
    simpa using step 0 (.inl rfl) (by simpa using (contDiffOn_zero (𝕜 := ℝ)).mpr hf)
  simpa [one_add_one_eq_two] using step 1 (.inr rfl) (by simpa using h₁)

end SurfaceEnergies
